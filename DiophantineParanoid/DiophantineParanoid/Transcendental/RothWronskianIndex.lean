import DiophantineParanoid.Transcendental.ZeroEstimate
import DiophantineParanoid.Transcendental.SiegelLemma
import DiophantineParanoid.Cert.IntervalTrans

/-!
# Sprint 23 (`DP-SPRINT23-ROTH-WRONSKIAN-INDEX`): Bivariate Polynomial Index, Siegel–Roth Auxiliary Engine & Roth's `2 × 2` Wronskian Lemma

Paranoid-grade, zero-`sorry`, zero-Mathlib (`Init`-only) formalization of the two-variable
differential-index algebra underlying Thue–Siegel–Dyson–Roth Diophantine approximation:
1. **Bivariate Polynomial Algebra `ℚ[X, Y]` & Mixed Hasse–Schmidt Partial Operators `D^{(u, v)}`**:
   - `BivPoly` (`List (List Rat)`), `bivCoeff`, `bivEval`, `bivAdd`, `bivScale`, `bivSub`, `bivMul`,
     and rank-1 tensor product `bivTensor f g = f(X) g(Y)`.
   - `bivShift P x₀ y₀` & `bivHasseEval P x₀ y₀ u v = D^{(u, v)} P(x₀, y₀)`:
     Exact 2D Taylor-shift evaluation `bivEval (bivShift P x₀ y₀) U V = bivEval P (x₀ + U) (y₀ + V)`
     and monomial partial operator `bivPartial P a b`.
2. **Weighted Bivariate Index & Siegel–Roth High-Index Auxiliary Polynomial Existence**:
   - `HasOriginWeightedIndex`, `HasWeightedIndexAtLeast`, `originWeightedIndex_add`,
     `originWeightedIndex_sub`, `originWeightedIndex_mul` (`θ₁ + θ₂`), and
     `originWeightedIndex_partial` (`θ - a / r₁ - b / r₂`).
   - `roth_auxiliary_high_index_int_poly`: Constructive Siegel's Lemma existence of a non-zero
     integer-coefficient bivariate polynomial `P ∈ ℤ[X, Y]` of bidegree `≤ (r₁, r₂)` vanishing on any
     prescribed list of `M < (r₁ + 1)(r₂ + 1)` mixed Hasse-jet pairs `(u_k, v_k)` at `(p₁/q₁, p₂/q₂)`
     with explicit Thue–Siegel Weil height control.
3. **Roth's `2 × 2` Wronskian `W₂(P) = P · D^{(1,1)} P - D^{(1,0)} P · D^{(0,1)} P`**:
   - `roth_wronskian2_index_lower_bound`: If `P` has weighted index `≥ θ` with weights `(r₁, r₂)`,
     then `rothWronskian2 P` has weighted index `≥ 2 θ - 1 / r₁ - 1 / r₂`.
   - `roth_wronskian2_rank2_factorization`: Exact Cauchy–Wronskian identity on rank-2 sums:
     `W₂(f₁ ⊗ g₁ + f₂ ⊗ g₂)(X, Y) ≈ W₁(f₁, f₂)(X) ⊗ W₁(g₁, g₂)(Y)`.
4. **Paranoid Negative Control (`control_roth_wronskian2_tensor_collapse`)**:
   - Every rank-1 tensor product `P(X, Y) = f(X) g(Y)` satisfies `BivIsZero (rothWronskian2 (bivTensor f g))`,
     contrasted with irreducible non-vanishing witness `roth_wronskian2_nonZero_witness`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. Bivariate Polynomial Ring `ℚ[X, Y]` Represented as `List (List Rat)` -/

/-- Bivariate polynomial `∑_i (∑_j c_{i, j} Y^j) X^i` over `Rat`. -/
abbrev BivPoly := List (List Rat)

/-- Coefficient `[X^i Y^j] P` of `P : BivPoly`. -/
def bivCoeff : BivPoly → Nat → Nat → Rat
  | [], _, _ => 0
  | row :: _, 0, j => polyCoeff row j
  | _ :: rows, i + 1, j => bivCoeff rows i j

/-- Extensional equality of bivariate polynomials. -/
def BivEq (P Q : BivPoly) : Prop :=
  ∀ i j : Nat, bivCoeff P i j = bivCoeff Q i j

/-- Predicate asserting `P` is the zero bivariate polynomial. -/
def BivIsZero (P : BivPoly) : Prop :=
  ∀ i j : Nat, bivCoeff P i j = 0

/-- Bidegree bound `deg_X P ≤ r₁` and `deg_Y P ≤ r₂`. -/
def BivBoundedDeg (P : BivPoly) (r₁ r₂ : Nat) : Prop :=
  ∀ i j : Nat, (r₁ < i ∨ r₂ < j) → bivCoeff P i j = 0

/-- Evaluation `P(x, y)` of `P : BivPoly` at `(x, y) ∈ ℚ²`. -/
def bivEval : BivPoly → Rat → Rat → Rat
  | [], _, _ => 0
  | row :: rows, x, y => polyEval row y + x * bivEval rows x y

/-- Pointwise addition in `ℚ[X, Y]`. -/
def bivAdd : BivPoly → BivPoly → BivPoly
  | [], Q => Q
  | P, [] => P
  | rP :: restP, rQ :: restQ => polyAdd rP rQ :: bivAdd restP restQ

/-- Scalar multiplication `c • P` in `ℚ[X, Y]`. -/
def bivScale (c : Rat) (P : BivPoly) : BivPoly :=
  P.map (polyScale c)

/-- Subtraction `P - Q = P + (-1) • Q` in `ℚ[X, Y]`. -/
def bivSub (P Q : BivPoly) : BivPoly :=
  bivAdd P (bivScale (-1) Q)

/-- Multiply a `Y`-polynomial `row : List Rat` into every `X`-coefficient of `Q : BivPoly`. -/
def bivScaleY (row : List Rat) (Q : BivPoly) : BivPoly :=
  Q.map (polyMul row)

/-- Cauchy multiplication `P * Q` in `ℚ[X, Y]`. -/
def bivMul : BivPoly → BivPoly → BivPoly
  | [], _ => []
  | row :: rows, Q => bivAdd (bivScaleY row Q) ([] :: bivMul rows Q)

/-- Rank-1 tensor product `(f ⊗ g)(X, Y) = f(X) · g(Y)`. -/
def bivTensor (f g : List Rat) : BivPoly :=
  f.map (fun c => polyScale c g)

/-- Coefficient formula for `bivAdd`. -/
theorem bivCoeff_add :
    ∀ (P Q : BivPoly) (i j : Nat),
      bivCoeff (bivAdd P Q) i j = bivCoeff P i j + bivCoeff Q i j
  | [], Q, i, j => by
    change bivCoeff Q i j = 0 + bivCoeff Q i j
    grind
  | rP :: restP, [], i, j => by
    change bivCoeff (rP :: restP) i j = bivCoeff (rP :: restP) i j + 0
    grind
  | rP :: restP, rQ :: restQ, 0, j => by
    dsimp only [bivAdd, bivCoeff]
    exact polyCoeff_add rP rQ j
  | _ :: restP, _ :: restQ, i + 1, j =>
    bivCoeff_add restP restQ i j

/-- Coefficient formula for `bivScale`. -/
theorem bivCoeff_scale :
    ∀ (c : Rat) (P : BivPoly) (i j : Nat),
      bivCoeff (bivScale c P) i j = c * bivCoeff P i j
  | c, [], _, _ => by
    change (0 : Rat) = c * 0
    grind
  | c, row :: _, 0, j => by
    dsimp only [bivScale, List.map_cons, bivCoeff]
    exact polyCoeff_scale c row j
  | c, _ :: rows, i + 1, j => bivCoeff_scale c rows i j

/-- Coefficient formula for `bivSub`. -/
theorem bivCoeff_sub (P Q : BivPoly) (i j : Nat) :
    bivCoeff (bivSub P Q) i j = bivCoeff P i j - bivCoeff Q i j := by
  unfold bivSub
  rw [bivCoeff_add, bivCoeff_scale]
  grind

/-- Coefficient formula for `bivScaleY`. -/
theorem bivCoeff_scaleY :
    ∀ (row : List Rat) (Q : BivPoly) (i j : Nat),
      bivCoeff (bivScaleY row Q) i j =
        finSum (j + 1) (fun v => polyCoeff row v * bivCoeff Q i (j - v))
  | row, [], i, j => by
    have h0 : bivCoeff (bivScaleY row []) i j = 0 := by cases i <;> rfl
    rw [h0]
    have hz : finSum (j + 1) (fun v => polyCoeff row v * bivCoeff [] i (j - v)) = finSum (j + 1) (fun _ => 0) :=
      finSum_congr (j + 1) (fun v _ => by have hb : bivCoeff [] i (j - v) = 0 := by { cases i <;> rfl }; rw [hb]; grind)
    rw [hz, finSum_const_zero]
  | row, rQ :: _, 0, j => by
    dsimp only [bivScaleY, List.map_cons, bivCoeff]
    exact polyCoeff_mul row rQ j
  | row, _ :: restQ, i + 1, j =>
    bivCoeff_scaleY row restQ i j

/-- Exact 2D Cauchy convolution formula for `bivCoeff (bivMul P Q) i j`. -/
theorem bivCoeff_mul :
    ∀ (P Q : BivPoly) (i j : Nat),
      bivCoeff (bivMul P Q) i j =
        finSum (i + 1) (fun u =>
          finSum (j + 1) (fun v => bivCoeff P u v * bivCoeff Q (i - u) (j - v)))
  | [], Q, i, j => by
    dsimp only [bivMul, bivCoeff]
    have hz : finSum (i + 1) (fun u =>
        finSum (j + 1) (fun v => (0 : Rat) * bivCoeff Q (i - u) (j - v))) = finSum (i + 1) (fun _ => 0) := by
      refine finSum_congr (i + 1) ?_
      intro u _
      have hz2 : finSum (j + 1) (fun v => (0 : Rat) * bivCoeff Q (i - u) (j - v)) =
          finSum (j + 1) (fun _ => 0) := finSum_congr (j + 1) (fun _ _ => by grind)
      rw [hz2, finSum_const_zero]
    rw [hz, finSum_const_zero]
  | row :: rows, Q, 0, j => by
    unfold bivMul
    rw [bivCoeff_add, bivCoeff_scaleY]
    have hr : bivCoeff ([] :: bivMul rows Q) 0 j = 0 := rfl
    rw [hr]
    rw [finSum_succ 0, finSum_zero]
    dsimp only [Nat.sub_zero, bivCoeff]
    grind
  | row :: rows, Q, i + 1, j => by
    unfold bivMul
    rw [bivCoeff_add, bivCoeff_scaleY]
    change finSum (j + 1) (fun v => polyCoeff row v * bivCoeff Q (i + 1) (j - v)) +
        bivCoeff (bivMul rows Q) i j = _
    rw [bivCoeff_mul rows Q i j, finSum_succ_left (i + 1)]
    dsimp only [Nat.sub_zero, bivCoeff]
    have htail : finSum (i + 1) (fun u =>
          finSum (j + 1) (fun v => bivCoeff rows u v * bivCoeff Q (i - u) (j - v))) =
        finSum (i + 1) (fun u =>
          finSum (j + 1) (fun v => bivCoeff rows u v * bivCoeff Q (i + 1 - (u + 1)) (j - v))) := by
      refine finSum_congr (i + 1) ?_
      intro u _
      have hsub : i + 1 - (u + 1) = i - u := Nat.succ_sub_succ i u
      rw [hsub]
    rw [htail]

/-- Coefficient formula for `bivTensor f g`: `[X^i Y^j] (f ⊗ g) = f_i · g_j`. -/
theorem bivCoeff_tensor :
    ∀ (f g : List Rat) (i j : Nat),
      bivCoeff (bivTensor f g) i j = polyCoeff f i * polyCoeff g j
  | [], g, i, j => by
    have h0 : bivCoeff (bivTensor [] g) i j = 0 := by cases i <;> rfl
    have hp : polyCoeff [] i = 0 := rfl
    rw [h0, hp]; grind
  | c :: _, g, 0, j => by
    dsimp only [bivTensor, List.map_cons, bivCoeff, polyCoeff]
    exact polyCoeff_scale c g j
  | _ :: cs, g, i + 1, j => bivCoeff_tensor cs g i j

/-- Evaluation homomorphism for `bivAdd`. -/
theorem bivEval_add :
    ∀ (P Q : BivPoly) (x y : Rat),
      bivEval (bivAdd P Q) x y = bivEval P x y + bivEval Q x y
  | [], Q, x, y => by
    change bivEval Q x y = 0 + bivEval Q x y
    grind
  | rP :: restP, [], x, y => by
    change bivEval (rP :: restP) x y = bivEval (rP :: restP) x y + 0
    grind
  | rP :: restP, rQ :: restQ, x, y => by
    dsimp only [bivAdd, bivEval]
    rw [polyEval_add, bivEval_add restP restQ x y]
    grind

/-- Evaluation homomorphism for `bivScale`. -/
theorem bivEval_scale :
    ∀ (c : Rat) (P : BivPoly) (x y : Rat),
      bivEval (bivScale c P) x y = c * bivEval P x y
  | c, [], _, _ => by
    change (0 : Rat) = c * 0
    grind
  | c, row :: rows, x, y => by
    change polyEval (polyScale c row) y + x * bivEval (bivScale c rows) x y =
      c * (polyEval row y + x * bivEval rows x y)
    rw [polyEval_scale, bivEval_scale c rows x y]
    grind

/-- Evaluation homomorphism for `bivScaleY`. -/
theorem bivEval_scaleY :
    ∀ (row : List Rat) (Q : BivPoly) (x y : Rat),
      bivEval (bivScaleY row Q) x y = polyEval row y * bivEval Q x y
  | row, [], x, y => by
    change (0 : Rat) = polyEval row y * 0
    grind
  | row, rQ :: restQ, x, y => by
    change polyEval (polyMul row rQ) y + x * bivEval (bivScaleY row restQ) x y =
      polyEval row y * (polyEval rQ y + x * bivEval restQ x y)
    rw [polyEval_mul, bivEval_scaleY row restQ x y]
    grind

/-- Evaluation homomorphism for `bivMul`. -/
theorem bivEval_mul :
    ∀ (P Q : BivPoly) (x y : Rat),
      bivEval (bivMul P Q) x y = bivEval P x y * bivEval Q x y
  | [], Q, x, y => by
    change (0 : Rat) = 0 * bivEval Q x y
    grind
  | row :: rows, Q, x, y => by
    unfold bivMul
    rw [bivEval_add, bivEval_scaleY]
    dsimp only [bivEval, polyEval]
    rw [bivEval_mul rows Q x y]
    grind

/-- Evaluation of rank-1 tensor product `(f ⊗ g)(x, y) = f(x) · g(y)`. -/
theorem bivEval_tensor :
    ∀ (f g : List Rat) (x y : Rat),
      bivEval (bivTensor f g) x y = polyEval f x * polyEval g y
  | [], g, _, y => by
    change (0 : Rat) = 0 * polyEval g y
    grind
  | c :: cs, g, x, y => by
    change polyEval (polyScale c g) y + x * bivEval (bivTensor cs g) x y =
      (c + x * polyEval cs x) * polyEval g y
    rw [polyEval_scale, bivEval_tensor cs g x y]
    grind

/-! ### 2. Bivariate Taylor Shift & Mixed Hasse–Schmidt Partial Operators `D^{(u, v)}` -/

/-- Bivariate Horner–Hasse Taylor shift `P(x₀ + U, y₀ + V)` in `ℚ[U, V]`. -/
def bivShift : BivPoly → Rat → Rat → BivPoly
  | [], _, _ => []
  | row :: rows, x₀, y₀ =>
    bivAdd [taylorShift row y₀] (bivMul [[x₀], [1]] (bivShift rows x₀ y₀))

/-- Mixed Hasse–Schmidt partial derivative evaluated at `(x₀, y₀)`:
`D^{(u, v)} P(x₀, y₀) = [U^u V^v] P(x₀ + U, y₀ + V)`. -/
def bivHasseEval (P : BivPoly) (x₀ y₀ : Rat) (u v : Nat) : Rat :=
  bivCoeff (bivShift P x₀ y₀) u v

/-- **Exact 2D Taylor Shift Evaluation Identity (`bivEval_bivShift`)**:
`bivEval (bivShift P x₀ y₀) U V = bivEval P (x₀ + U) (y₀ + V)`. -/
theorem bivEval_bivShift :
    ∀ (P : BivPoly) (x₀ y₀ U V : Rat),
      bivEval (bivShift P x₀ y₀) U V = bivEval P (x₀ + U) (y₀ + V)
  | [], _, _, _, _ => rfl
  | row :: rows, x₀, y₀, U, V => by
    unfold bivShift
    rw [bivEval_add, bivEval_mul, bivEval_bivShift rows x₀ y₀ U V]
    dsimp only [bivEval, polyEval]
    rw [polyEval_taylorShift]
    grind

/-- Inner `Y`-row partial Hasse builder. -/
def bivPartialRow (row : List Rat) (cX : Rat) (b : Nat) : Nat → Nat → List Rat
  | 0, _ => []
  | fuel + 1, j =>
    (cX * ((certBinom (j + b) b : Nat) : Rat) * polyCoeff row (j + b)) ::
      bivPartialRow row cX b fuel (j + 1)

/-- Outer `X`-loop constructing `D^{(a, b)} P : BivPoly`. -/
def bivPartialLoop (P : BivPoly) (a b maxY : Nat) : Nat → Nat → BivPoly
  | 0, _ => []
  | fuel + 1, i =>
    let cX : Rat := ((certBinom (i + a) a : Nat) : Rat)
    let row_ia : List Rat := P.getD (i + a) []
    bivPartialRow row_ia cX b maxY 0 :: bivPartialLoop P a b maxY fuel (i + 1)

/-- Maximum inner `Y`-list length of `P : BivPoly`. -/
def bivMaxYLen : BivPoly → Nat
  | [] => 0
  | r :: rs => Nat.max r.length (bivMaxYLen rs)

/-- Polynomial-level mixed Hasse–Schmidt operator `D^{(a, b)} P : BivPoly`. -/
def bivPartial (P : BivPoly) (a b : Nat) : BivPoly :=
  bivPartialLoop P a b (bivMaxYLen P) P.length 0

/-- Helper: `polyCoeff (bivPartialRow row cX b fuel start) j`. -/
theorem polyCoeff_bivPartialRow (row : List Rat) (cX : Rat) (b : Nat) :
    ∀ (fuel start j : Nat),
      row.length ≤ start + b + fuel →
      polyCoeff (bivPartialRow row cX b fuel start) j =
        cX * ((certBinom (start + j + b) b : Nat) : Rat) * polyCoeff row (start + j + b)
  | 0, start, j, hlen => by
    dsimp only [bivPartialRow, polyCoeff]
    have h0 : polyCoeff row (start + j + b) = 0 :=
      polyCoeff_eq_zero_of_length_le row (by omega)
    rw [h0]; grind
  | fuel + 1, start, 0, _ => by
    unfold bivPartialRow
    simp only [polyCoeff_cons_zero, Nat.add_zero]
  | fuel + 1, start, j + 1, hlen => by
    unfold bivPartialRow
    simp only [polyCoeff_cons_succ]
    rw [polyCoeff_bivPartialRow row cX b fuel (start + 1) j (by omega)]
    have hidx : start + 1 + j + b = start + (j + 1) + b := by omega
    rw [hidx]

/-- Helper: `(P.getD k []).length ≤ bivMaxYLen P` and `polyCoeff (P.getD k []) m = bivCoeff P k m`. -/
theorem getD_bivCoeff_and_len :
    ∀ (P : BivPoly) (k m : Nat),
      (P.getD k []).length ≤ bivMaxYLen P ∧
      polyCoeff (P.getD k []) m = bivCoeff P k m
  | [], _, _ => ⟨Nat.zero_le _, rfl⟩
  | r :: _, 0, _ => ⟨Nat.le_max_left r.length _, rfl⟩
  | _ :: rs, k + 1, m => by
    rcases getD_bivCoeff_and_len rs k m with ⟨h1, h2⟩
    exact ⟨Nat.le_trans h1 (Nat.le_max_right _ _), h2⟩

/-- `bivCoeff Q k m = 0` when `Q.length ≤ k`. -/
theorem bivCoeff_eq_zero_of_length_le :
    ∀ (Q : BivPoly) {k : Nat} (m : Nat), Q.length ≤ k → bivCoeff Q k m = 0
  | [], _, _, _ => rfl
  | _ :: _, 0, _, hk => absurd hk (Nat.not_le_of_gt (Nat.succ_pos _))
  | _ :: qs, _ + 1, m, hk =>
    bivCoeff_eq_zero_of_length_le qs m (Nat.le_of_succ_le_succ hk)

/-- Helper: `bivCoeff (bivPartialLoop P a b maxY fuel start) i j`. -/
theorem bivCoeff_bivPartialLoop (P : BivPoly) (a b maxY : Nat) (hmax : bivMaxYLen P ≤ maxY) :
    ∀ (fuel start i j : Nat),
      P.length ≤ start + a + fuel →
      bivCoeff (bivPartialLoop P a b maxY fuel start) i j =
        ((certBinom (start + i + a) a : Nat) : Rat) *
        ((certBinom (j + b) b : Nat) : Rat) *
        bivCoeff P (start + i + a) (j + b)
  | 0, start, i, j, hlen => by
    have h0 : bivCoeff [] i j = 0 := by cases i <;> rfl
    dsimp only [bivPartialLoop]
    rw [h0, bivCoeff_eq_zero_of_length_le P (k := start + i + a) (j + b) (by omega)]
    grind
  | fuel + 1, start, 0, j, _ => by
    unfold bivPartialLoop
    dsimp only [bivCoeff]
    rcases getD_bivCoeff_and_len P (start + a) (j + b) with ⟨hrlen, hrcoeff⟩
    rw [polyCoeff_bivPartialRow (P.getD (start + a) []) _ b maxY 0 j (by omega)]
    have h0 : 0 + j + b = j + b := by omega
    have hs0 : start + 0 + a = start + a := by omega
    rw [h0, hs0, hrcoeff]
  | fuel + 1, start, i + 1, j, hlen => by
    unfold bivPartialLoop
    dsimp only [bivCoeff]
    rw [bivCoeff_bivPartialLoop P a b maxY hmax fuel (start + 1) i j (by omega)]
    have hidx : start + 1 + i + a = start + (i + 1) + a := by omega
    rw [hidx]

/-- **Exact Monomial Coefficient Formula for `bivPartial` (`bivCoeff_bivPartial`)**:
`[X^i Y^j] (D^{(a, b)} P) = C(i + a, a) · C(j + b, b) · [X^{i + a} Y^{j + b}] P`. -/
theorem bivCoeff_bivPartial (P : BivPoly) (a b i j : Nat) :
    bivCoeff (bivPartial P a b) i j =
      ((certBinom (i + a) a : Nat) : Rat) *
      ((certBinom (j + b) b : Nat) : Rat) *
      bivCoeff P (i + a) (j + b) := by
  unfold bivPartial
  have h := bivCoeff_bivPartialLoop P a b (bivMaxYLen P) (Nat.le_refl _) P.length 0 i j (by omega)
  have hs0 : 0 + i + a = i + a := by omega
  rwa [hs0] at h

/-- Linearity of `bivPartial` on `bivAdd`. -/
theorem bivPartial_add (P Q : BivPoly) (a b : Nat) :
    BivEq (bivPartial (bivAdd P Q) a b) (bivAdd (bivPartial P a b) (bivPartial Q a b)) := by
  intro i j
  rw [bivCoeff_bivPartial, bivCoeff_add, bivCoeff_add, bivCoeff_bivPartial, bivCoeff_bivPartial]
  grind

/-- 1D Hasse derivative polynomial `D^{(a)} f : List Rat`. -/
def polyHasse (f : List Rat) (a : Nat) : List Rat :=
  bivPartialRow f 1 a f.length 0

/-- Coefficient formula for 1D `polyHasse`: `[X^i] (D^{(a)} f) = C(i + a, a) f_{i + a}`. -/
theorem polyCoeff_polyHasse (f : List Rat) (a i : Nat) :
    polyCoeff (polyHasse f a) i = ((certBinom (i + a) a : Nat) : Rat) * polyCoeff f (i + a) := by
  unfold polyHasse
  rw [polyCoeff_bivPartialRow f 1 a f.length 0 i (by omega)]
  have h0 : 0 + i + a = i + a := by omega
  rw [h0]
  grind

/-- Tensor-product separation of `bivPartial (bivTensor f g) a b`. -/
theorem bivPartial_tensor (f g : List Rat) (a b : Nat) :
    BivEq (bivPartial (bivTensor f g) a b) (bivTensor (polyHasse f a) (polyHasse g b)) := by
  intro i j
  rw [bivCoeff_bivPartial, bivCoeff_tensor, bivCoeff_tensor, polyCoeff_polyHasse, polyCoeff_polyHasse]
  grind

/-! ### 3. Weighted Bivariate Index & Roth's `2 × 2` Wronskian Lemma -/

/-- Weighted bivariate index condition at `(0, 0)`:
`HasOriginWeightedIndex P r₁ r₂ θ` holds iff `bivCoeff P u v = 0` whenever `u / r₁ + v / r₂ < θ`. -/
def HasOriginWeightedIndex (P : BivPoly) (r₁ r₂ : Nat) (θ : Rat) : Prop :=
  ∀ u v : Nat,
    (((u : Nat) : Rat) / ((r₁ : Nat) : Rat) + ((v : Nat) : Rat) / ((r₂ : Nat) : Rat) < θ) →
      bivCoeff P u v = 0

/-- Weighted bivariate index at arbitrary rational center `(x₀, y₀) ∈ ℚ²`. -/
def HasWeightedIndexAtLeast (P : BivPoly) (x₀ y₀ : Rat) (r₁ r₂ : Nat) (θ : Rat) : Prop :=
  HasOriginWeightedIndex (bivShift P x₀ y₀) r₁ r₂ θ

/-- Index preservation under `bivAdd`. -/
theorem originWeightedIndex_add {P Q : BivPoly} {r₁ r₂ : Nat} {θ : Rat}
    (hP : HasOriginWeightedIndex P r₁ r₂ θ) (hQ : HasOriginWeightedIndex Q r₁ r₂ θ) :
    HasOriginWeightedIndex (bivAdd P Q) r₁ r₂ θ := by
  intro u v hlt
  rw [bivCoeff_add, hP u v hlt, hQ u v hlt]
  grind

/-- Index preservation under `bivSub`. -/
theorem originWeightedIndex_sub {P Q : BivPoly} {r₁ r₂ : Nat} {θ : Rat}
    (hP : HasOriginWeightedIndex P r₁ r₂ θ) (hQ : HasOriginWeightedIndex Q r₁ r₂ θ) :
    HasOriginWeightedIndex (bivSub P Q) r₁ r₂ θ := by
  intro u v hlt
  rw [bivCoeff_sub, hP u v hlt, hQ u v hlt]
  grind

/-- **Index Super-Additivity under Multiplication (`originWeightedIndex_mul`)**:
If `P` has weighted index `≥ θ₁` and `Q` has weighted index `≥ θ₂`, then `P * Q` has weighted
index `≥ θ₁ + θ₂`. -/
theorem originWeightedIndex_mul {P Q : BivPoly} {r₁ r₂ : Nat} {θ₁ θ₂ : Rat}
    (hP : HasOriginWeightedIndex P r₁ r₂ θ₁) (hQ : HasOriginWeightedIndex Q r₁ r₂ θ₂) :
    HasOriginWeightedIndex (bivMul P Q) r₁ r₂ (θ₁ + θ₂) := by
  intro i j hlt
  rw [bivCoeff_mul]
  have hz : finSum (i + 1) (fun u =>
        finSum (j + 1) (fun v => bivCoeff P u v * bivCoeff Q (i - u) (j - v))) =
      finSum (i + 1) (fun _ => 0) := by
    refine finSum_congr (i + 1) ?_
    intro u hu
    have hz2 : finSum (j + 1) (fun v => bivCoeff P u v * bivCoeff Q (i - u) (j - v)) =
        finSum (j + 1) (fun _ => 0) := by
      refine finSum_congr (j + 1) ?_
      intro v hv
      have hu_le : u ≤ i := by omega
      have hv_le : v ≤ j := by omega
      have hi_split : ((i : Nat) : Rat) = ((u : Nat) : Rat) + (((i - u : Nat) : Rat)) := by
        rw [← Rat.natCast_add]; congr 1; omega
      have hj_split : ((j : Nat) : Rat) = ((v : Nat) : Rat) + (((j - v : Nat) : Rat)) := by
        rw [← Rat.natCast_add]; congr 1; omega
      have hsum_wt :
          (((u : Nat) : Rat) / ((r₁ : Nat) : Rat) + ((v : Nat) : Rat) / ((r₂ : Nat) : Rat)) +
          ((((i - u : Nat) : Rat) / ((r₁ : Nat) : Rat) + (((j - v : Nat) : Rat) / ((r₂ : Nat) : Rat)))) =
          (((i : Nat) : Rat) / ((r₁ : Nat) : Rat) + ((j : Nat) : Rat) / ((r₂ : Nat) : Rat)) := by
        rw [hi_split, hj_split]
        simp only [Rat.div_def]
        grind
      by_cases h1 : (((u : Nat) : Rat) / ((r₁ : Nat) : Rat) + ((v : Nat) : Rat) / ((r₂ : Nat) : Rat)) < θ₁
      · rw [hP u v h1]; grind
      · have h2 : (((i - u : Nat) : Rat) / ((r₁ : Nat) : Rat) +
            ((j - v : Nat) : Rat) / ((r₂ : Nat) : Rat)) < θ₂ := by grind
        rw [hQ (i - u) (j - v) h2]; grind
    rw [hz2, finSum_const_zero]
  rw [hz, finSum_const_zero]

/-- **Index Shift under Mixed Partial Derivative `D^{(a, b)}` (`originWeightedIndex_partial`)**. -/
theorem originWeightedIndex_partial {P : BivPoly} {r₁ r₂ : Nat} {θ : Rat}
    (a b : Nat) (hP : HasOriginWeightedIndex P r₁ r₂ θ) :
    HasOriginWeightedIndex (bivPartial P a b) r₁ r₂
      (θ - ((a : Nat) : Rat) / ((r₁ : Nat) : Rat) - ((b : Nat) : Rat) / ((r₂ : Nat) : Rat)) := by
  intro i j hlt
  rw [bivCoeff_bivPartial]
  have hwt : (((i + a : Nat) : Rat) / ((r₁ : Nat) : Rat) +
      ((j + b : Nat) : Rat) / ((r₂ : Nat) : Rat)) < θ := by
    rw [Rat.natCast_add, Rat.natCast_add]
    simp only [Rat.div_def] at *
    grind
  rw [hP (i + a) (j + b) hwt]
  grind

/-- **Roth's `2 × 2` Bivariate Wronskian (`rothWronskian2`)**:
`W₂(P) = P · D^{(1, 1)} P - D^{(1, 0)} P · D^{(0, 1)} P`. -/
def rothWronskian2 (P : BivPoly) : BivPoly :=
  bivSub (bivMul P (bivPartial P 1 1)) (bivMul (bivPartial P 1 0) (bivPartial P 0 1))

/-- **Roth's `2 × 2` Wronskian Index-Inheritance Inequality (`roth_wronskian2_index_lower_bound`)**:
If `P` has weighted index `≥ θ` with weights `(r₁, r₂)`, then `rothWronskian2 P` has weighted
index `≥ 2 θ - 1 / r₁ - 1 / r₂`. -/
theorem roth_wronskian2_index_lower_bound {P : BivPoly} {r₁ r₂ : Nat} {θ : Rat}
    (hP : HasOriginWeightedIndex P r₁ r₂ θ) :
    HasOriginWeightedIndex (rothWronskian2 P) r₁ r₂
      (2 * θ - (1 : Rat) / ((r₁ : Nat) : Rat) - (1 : Rat) / ((r₂ : Nat) : Rat)) := by
  unfold rothWronskian2
  have h11 := originWeightedIndex_partial 1 1 hP
  have h10 := originWeightedIndex_partial 1 0 hP
  have h01 := originWeightedIndex_partial 0 1 hP
  have hm1 := originWeightedIndex_mul hP h11
  have hm2 := originWeightedIndex_mul h10 h01
  have hc1 : ((1 : Nat) : Rat) = 1 := rfl
  have hc0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [hc1] at hm1 hm2
  rw [hc0] at hm2
  have heq1 : θ + (θ - 1 / ((r₁ : Nat) : Rat) - 1 / ((r₂ : Nat) : Rat)) =
      2 * θ - 1 / ((r₁ : Nat) : Rat) - 1 / ((r₂ : Nat) : Rat) := by
    simp only [Rat.div_def]; grind
  have heq2 : (θ - 1 / ((r₁ : Nat) : Rat) - 0 / ((r₂ : Nat) : Rat)) +
      (θ - 0 / ((r₁ : Nat) : Rat) - 1 / ((r₂ : Nat) : Rat)) =
      2 * θ - 1 / ((r₁ : Nat) : Rat) - 1 / ((r₂ : Nat) : Rat) := by
    simp only [Rat.div_def]; grind
  rw [heq1] at hm1
  rw [heq2] at hm2
  exact originWeightedIndex_sub hm1 hm2

/-- 1D Wronskian `W₁(f₁, f₂) = f₁ · f₂' - f₁' · f₂` on `List Rat`. -/
def wronskian1D (f₁ f₂ : List Rat) : List Rat :=
  polyAdd (polyMul f₁ (polyHasse f₂ 1)) (polyScale (-1) (polyMul (polyHasse f₁ 1) f₂))

/-- Index reversal on `finSum (m + 1)`: `∑_{u=0}^m G(u) = ∑_{u=0}^m G(m - u)`. -/
theorem rwi_finSum_rev :
    ∀ (m : Nat) (G : Nat → Rat),
      finSum (m + 1) G = finSum (m + 1) (fun u => G (m - u))
  | 0, G => by simp [finSum]
  | m + 1, G => by
    rw [finSum_succ (m + 1) G, rwi_finSum_rev m G, finSum_succ_left (m + 1)]
    have h0 : m + 1 - 0 = m + 1 := rfl
    rw [h0]
    have htail : finSum (m + 1) (fun u => G (m - u)) =
        finSum (m + 1) (fun u => G (m + 1 - (u + 1))) :=
      finSum_congr (m + 1) (fun u _ => by rw [Nat.succ_sub_succ])
    rw [htail]
    grind

/-- Commutativity of 1D Cauchy multiplication `polyMul a b ≈ polyMul b a`. -/
theorem rwi_polyMul_comm (a b : List Rat) (m : Nat) :
    polyCoeff (polyMul a b) m = polyCoeff (polyMul b a) m := by
  rw [polyCoeff_mul, polyCoeff_mul, rwi_finSum_rev m (fun u => polyCoeff a u * polyCoeff b (m - u))]
  refine finSum_congr (m + 1) ?_
  intro u hu
  have hsub : m - (m - u) = u := by omega
  rw [hsub]
  grind

/-- Coefficient of `bivMul (bivTensor a₁ b₁) (bivTensor a₂ b₂)` equals `bivTensor (a₁ * a₂) (b₁ * b₂)`. -/
theorem bivMul_tensor (a₁ b₁ a₂ b₂ : List Rat) :
    BivEq (bivMul (bivTensor a₁ b₁) (bivTensor a₂ b₂))
          (bivTensor (polyMul a₁ a₂) (polyMul b₁ b₂)) := by
  intro i j
  rw [bivCoeff_mul, bivCoeff_tensor, polyCoeff_mul, polyCoeff_mul]
  let S := finSum (j + 1) (fun v => polyCoeff b₁ v * polyCoeff b₂ (j - v))
  have hrhs : ∀ K : Nat, ∀ F : Nat → Rat,
      finSum K F * S = finSum K (fun u => F u * S) := by
    intro K F; induction K with
    | zero => simp [finSum]
    | succ k ih => rw [finSum_succ, finSum_succ, ← ih]; grind
  change _ = finSum (i + 1) (fun u => polyCoeff a₁ u * polyCoeff a₂ (i - u)) * S
  rw [hrhs (i + 1)]
  refine finSum_congr (i + 1) ?_
  intro u _
  dsimp only [S]
  rw [← finSum_const_mul]
  refine finSum_congr (j + 1) ?_
  intro v _
  rw [bivCoeff_tensor, bivCoeff_tensor]
  grind

/-- Congruence of `bivMul` with respect to `BivEq`. -/
theorem bivMul_congr {A₁ A₂ B₁ B₂ : BivPoly} (hA : BivEq A₁ A₂) (hB : BivEq B₁ B₂) :
    BivEq (bivMul A₁ B₁) (bivMul A₂ B₂) := by
  intro i j
  rw [bivCoeff_mul, bivCoeff_mul]
  refine finSum_congr (i + 1) ?_
  intro u _
  refine finSum_congr (j + 1) ?_
  intro v _
  rw [hA u v, hB (i - u) (j - v)]

/-- **Exact Rank-2 Cauchy–Wronskian Factorization (`roth_wronskian2_rank2_factorization`)**:
For any four 1D polynomials `f₁, g₁, f₂, g₂ ∈ ℚ[X]`,
`W₂(f₁ ⊗ g₁ + f₂ ⊗ g₂) ≈ W₁(f₁, f₂) ⊗ W₁(g₁, g₂)`! -/
theorem roth_wronskian2_rank2_factorization (f₁ g₁ f₂ g₂ : List Rat) :
    BivEq (rothWronskian2 (bivAdd (bivTensor f₁ g₁) (bivTensor f₂ g₂)))
          (bivTensor (wronskian1D f₁ f₂) (wronskian1D g₁ g₂)) := by
  unfold rothWronskian2
  let T₁ := bivTensor f₁ g₁
  let T₂ := bivTensor f₂ g₂
  have hp11 : BivEq (bivPartial (bivAdd T₁ T₂) 1 1)
      (bivAdd (bivTensor (polyHasse f₁ 1) (polyHasse g₁ 1))
              (bivTensor (polyHasse f₂ 1) (polyHasse g₂ 1))) := by
    intro i j
    rw [bivPartial_add T₁ T₂ 1 1 i j, bivCoeff_add, bivCoeff_add,
        bivPartial_tensor f₁ g₁ 1 1 i j, bivPartial_tensor f₂ g₂ 1 1 i j]
  have hp10 : BivEq (bivPartial (bivAdd T₁ T₂) 1 0)
      (bivAdd (bivTensor (polyHasse f₁ 1) (polyHasse g₁ 0))
              (bivTensor (polyHasse f₂ 1) (polyHasse g₂ 0))) := by
    intro i j
    rw [bivPartial_add T₁ T₂ 1 0 i j, bivCoeff_add, bivCoeff_add,
        bivPartial_tensor f₁ g₁ 1 0 i j, bivPartial_tensor f₂ g₂ 1 0 i j]
  have hp01 : BivEq (bivPartial (bivAdd T₁ T₂) 0 1)
      (bivAdd (bivTensor (polyHasse f₁ 0) (polyHasse g₁ 1))
              (bivTensor (polyHasse f₂ 0) (polyHasse g₂ 1))) := by
    intro i j
    rw [bivPartial_add T₁ T₂ 0 1 i j, bivCoeff_add, bivCoeff_add,
        bivPartial_tensor f₁ g₁ 0 1 i j, bivPartial_tensor f₂ g₂ 0 1 i j]
  have hh0 : ∀ h : List Rat, ∀ k : Nat, polyCoeff (polyHasse h 0) k = polyCoeff h k := by
    intro h k
    rw [polyCoeff_polyHasse]
    have hc : certBinom (k + 0) 0 = 1 := by cases (k + 0) <;> rfl
    rw [hc]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Nat.add_zero]
    grind
  have hp10' : BivEq (bivPartial (bivAdd T₁ T₂) 1 0)
      (bivAdd (bivTensor (polyHasse f₁ 1) g₁) (bivTensor (polyHasse f₂ 1) g₂)) := by
    intro i j
    rw [hp10 i j, bivCoeff_add, bivCoeff_add, bivCoeff_tensor, bivCoeff_tensor,
        bivCoeff_tensor, bivCoeff_tensor, hh0 g₁ j, hh0 g₂ j]
  have hp01' : BivEq (bivPartial (bivAdd T₁ T₂) 0 1)
      (bivAdd (bivTensor f₁ (polyHasse g₁ 1)) (bivTensor f₂ (polyHasse g₂ 1))) := by
    intro i j
    rw [hp01 i j, bivCoeff_add, bivCoeff_add, bivCoeff_tensor, bivCoeff_tensor,
        bivCoeff_tensor, bivCoeff_tensor, hh0 f₁ i, hh0 f₂ i]
  intro i j
  rw [bivCoeff_sub,
      bivMul_congr (fun _ _ => rfl) hp11 i j,
      bivMul_congr hp10' hp01' i j]
  have hbilin : ∀ A₁ A₂ B₁ B₂ : BivPoly,
      bivCoeff (bivMul (bivAdd A₁ A₂) (bivAdd B₁ B₂)) i j =
      bivCoeff (bivMul A₁ B₁) i j + bivCoeff (bivMul A₁ B₂) i j +
      bivCoeff (bivMul A₂ B₁) i j + bivCoeff (bivMul A₂ B₂) i j := by
    intro A₁ A₂ B₁ B₂
    simp only [bivCoeff_mul, ← finSum_add]
    refine finSum_congr (i + 1) ?_
    intro u _
    refine finSum_congr (j + 1) ?_
    intro v _
    rw [bivCoeff_add, bivCoeff_add]
    grind
  rw [hbilin, hbilin]
  rw [bivMul_tensor f₁ g₁ (polyHasse f₁ 1) (polyHasse g₁ 1) i j,
      bivMul_tensor f₁ g₁ (polyHasse f₂ 1) (polyHasse g₂ 1) i j,
      bivMul_tensor f₂ g₂ (polyHasse f₁ 1) (polyHasse g₁ 1) i j,
      bivMul_tensor f₂ g₂ (polyHasse f₂ 1) (polyHasse g₂ 1) i j,
      bivMul_tensor (polyHasse f₁ 1) g₁ f₁ (polyHasse g₁ 1) i j,
      bivMul_tensor (polyHasse f₁ 1) g₁ f₂ (polyHasse g₂ 1) i j,
      bivMul_tensor (polyHasse f₂ 1) g₂ f₁ (polyHasse g₁ 1) i j,
      bivMul_tensor (polyHasse f₂ 1) g₂ f₂ (polyHasse g₂ 1) i j]
  dsimp only [wronskian1D]
  rw [bivCoeff_tensor, bivCoeff_tensor, bivCoeff_tensor, bivCoeff_tensor,
      bivCoeff_tensor, bivCoeff_tensor, bivCoeff_tensor, bivCoeff_tensor,
      bivCoeff_tensor]
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_scale, polyCoeff_scale]
  rw [rwi_polyMul_comm (polyHasse f₁ 1) f₁ i,
      rwi_polyMul_comm (polyHasse f₁ 1) f₂ i,
      rwi_polyMul_comm (polyHasse f₂ 1) f₁ i,
      rwi_polyMul_comm (polyHasse f₂ 1) f₂ i,
      rwi_polyMul_comm (polyHasse g₁ 1) g₂ j]
  generalize polyCoeff (polyMul f₁ (polyHasse f₁ 1)) i = XF11
  generalize polyCoeff (polyMul f₁ (polyHasse f₂ 1)) i = XF12
  generalize polyCoeff (polyMul f₂ (polyHasse f₁ 1)) i = XF21
  generalize polyCoeff (polyMul f₂ (polyHasse f₂ 1)) i = XF22
  generalize polyCoeff (polyMul g₁ (polyHasse g₁ 1)) j = YG11
  generalize polyCoeff (polyMul g₁ (polyHasse g₂ 1)) j = YG12
  generalize polyCoeff (polyMul g₂ (polyHasse g₁ 1)) j = YG21
  generalize polyCoeff (polyMul g₂ (polyHasse g₂ 1)) j = YG22
  grind

/-! ### 4. Siegel–Roth High-Index Auxiliary Polynomial Existence over `ℤ[X, Y]` & Controls -/

/-- Integer coefficient at `(u, v)` of the cleared mixed Hasse jet
`q₁^{r₁} q₂^{r₂} D^{(u, v)} P(p₁ / q₁, p₂ / q₂)` for a bivariate polynomial with `ℤ` coefficients
indexed by `c : Nat → Int` (`idx = i * (r₂ + 1) + j`, `0 ≤ i ≤ r₁`, `0 ≤ j ≤ r₂`). -/
def clearedBivJetCoeff (r₁ r₂ : Nat) (p₁ : Int) (q₁ : Nat) (p₂ : Int) (q₂ : Nat)
    (u v idx : Nat) : Int :=
  let i := idx / (r₂ + 1)
  let j := idx % (r₂ + 1)
  if i < u || j < v || r₁ < i || r₂ < j then 0
  else
    ((certBinom i u * certBinom j v : Nat) : Int) *
      (p₁ ^ (i - u)) * ((q₁ : Int) ^ (r₁ - (i - u))) *
      (p₂ ^ (j - v)) * ((q₂ : Int) ^ (r₂ - (j - v)))

/-- **Siegel–Roth Auxiliary High-Index Integer Polynomial Existence (`roth_auxiliary_high_index_int_poly`)**:
Given bidegree `(r₁, r₂)`, rational center `(p₁ / q₁, p₂ / q₂)`, and any list
`jets : List (Nat × Nat)` of `M < (r₁ + 1)(r₂ + 1)` mixed Hasse-jet orders `(u_k, v_k)` with uniform
row-`L¹` bound `L` and box bound `1 ≤ B` satisfying `L ^ M ≤ (B + 1) ^ ((r₁ + 1)(r₂ + 1) - M)`,
there exists a non-trivial integer bivariate polynomial `c : Nat → Int` annihilating every
prescribed mixed jet at `(p₁ / q₁, p₂ / q₂)` with `|c_idx| ≤ B` and `ratPlaceSystem` Weil height `≤ B`. -/
theorem roth_auxiliary_high_index_int_poly (r₁ r₂ L B : Nat)
    (p₁ : Int) (q₁ : Nat) (p₂ : Int) (q₂ : Nat)
    (jets : List (Nat × Nat))
    (hM_lt : jets.length < (r₁ + 1) * (r₂ + 1))
    (hB : 1 ≤ B)
    (hL : ∀ k < jets.length,
      rowL1 (fun row idx =>
        let uv := jets.getD row (0, 0)
        clearedBivJetCoeff r₁ r₂ p₁ q₁ p₂ q₂ uv.1 uv.2 idx) ((r₁ + 1) * (r₂ + 1)) k ≤ L)
    (hexp : L ^ jets.length ≤ (B + 1) ^ ((r₁ + 1) * (r₂ + 1) - jets.length)) :
    let N := (r₁ + 1) * (r₂ + 1)
    let M := jets.length
    let A : Nat → Nat → Int := fun k idx =>
      let uv := jets.getD k (0, 0)
      clearedBivJetCoeff r₁ r₂ p₁ q₁ p₂ q₂ uv.1 uv.2 idx
    ∃ c : Nat → Int,
      (∃ idx < N, c idx ≠ 0) ∧
      (∀ k < M, intFinSum N (fun idx => A k idx * c idx) = 0) ∧
      (∀ idx < N, (c idx).natAbs ≤ B) ∧
      (∀ idx < N, weilHeight ratPlaceSystem (c idx : Rat) ≤ ((B : Nat) : Rat)) :=
  siegel_lemma_thue_exponent _ jets.length ((r₁ + 1) * (r₂ + 1)) L B hM_lt hB hL hexp

/-- **Positive Non-Vanishing Witness (`roth_wronskian2_nonZero_witness`)**:
On the irreducible bivariate quadratic `P(X, Y) = -2 + X^2 + X Y + Y^2`,
`W₂(P)(0, 0) = (-2) · 1 - 0 · 0 = -2 ≠ 0`, certifying `¬ BivIsZero (rothWronskian2 P)`. -/
theorem roth_wronskian2_nonZero_witness :
    let P : BivPoly := [[-2, 0, 1], [0, 1], [1]]
    bivCoeff (rothWronskian2 P) 0 0 = -2 ∧ ¬ BivIsZero (rothWronskian2 P) := by
  dsimp only
  let P : BivPoly := [[-2, 0, 1], [0, 1], [1]]
  have hc : bivCoeff (rothWronskian2 P) 0 0 = -2 := by
    unfold rothWronskian2
    rw [bivCoeff_sub, bivCoeff_mul, bivCoeff_mul]
    simp only [finSum_succ, finSum_zero, Nat.sub_zero]
    rw [bivCoeff_bivPartial, bivCoeff_bivPartial, bivCoeff_bivPartial]
    have hp00 : bivCoeff P 0 0 = -2 := rfl
    have hp11 : bivCoeff P 1 1 = 1 := rfl
    have hp10 : bivCoeff P 1 0 = 0 := rfl
    have hp01 : bivCoeff P 0 1 = 0 := rfl
    have hb1 : (((certBinom 1 1 : Nat) : Rat)) = 1 := rfl
    have hb0 : (((certBinom 0 0 : Nat) : Rat)) = 1 := rfl
    simp only [Nat.zero_add]
    rw [hp00, hp11, hp10, hp01, hb1, hb0]
    grind
  refine ⟨hc, ?_⟩
  intro hz
  have h0 := hz 0 0
  rw [hc] at h0
  exact (show (-2 : Rat) ≠ 0 by decide) h0

/-- **Negative Control 23A (`control_roth_wronskian2_tensor_collapse`)**:
Every rank-1 tensor product `P(X, Y) = f(X) · g(Y)` collapses `rothWronskian2 (bivTensor f g)`
identically to `0` (`BivIsZero`). -/
theorem control_roth_wronskian2_tensor_collapse (f g : List Rat) :
    BivIsZero (rothWronskian2 (bivTensor f g)) := by
  have hadd : BivEq (bivTensor f g) (bivAdd (bivTensor f g) (bivTensor [] [])) := by
    intro i j
    rw [bivCoeff_add, bivCoeff_tensor [] [] i j]
    dsimp only [polyCoeff]
    grind
  have hcongr : BivEq (rothWronskian2 (bivTensor f g))
      (rothWronskian2 (bivAdd (bivTensor f g) (bivTensor [] []))) := by
    intro i j
    unfold rothWronskian2
    rw [bivCoeff_sub, bivCoeff_sub]
    have hp : ∀ a b : Nat, BivEq (bivPartial (bivTensor f g) a b)
        (bivPartial (bivAdd (bivTensor f g) (bivTensor [] [])) a b) := by
      intro a b u v
      rw [bivCoeff_bivPartial, bivCoeff_bivPartial, hadd (u + a) (v + b)]
    rw [bivMul_congr hadd (hp 1 1) i j, bivMul_congr (hp 1 0) (hp 0 1) i j]
  intro i j
  rw [hcongr i j, roth_wronskian2_rank2_factorization f g [] [] i j, bivCoeff_tensor]
  have hw0 : polyCoeff (wronskian1D f []) i = 0 := by
    unfold wronskian1D
    rw [polyCoeff_add, polyCoeff_scale, polyCoeff_mul, polyCoeff_mul]
    have hz1 : finSum (i + 1) (fun u => polyCoeff f u * polyCoeff (polyHasse [] 1) (i - u)) =
        finSum (i + 1) (fun _ => 0) :=
      finSum_congr (i + 1) (fun u _ => by
        have hp0 : polyCoeff (polyHasse [] 1) (i - u) = 0 := rfl
        rw [hp0]; grind)
    have hz2 : finSum (i + 1) (fun u => polyCoeff (polyHasse f 1) u * polyCoeff [] (i - u)) =
        finSum (i + 1) (fun _ => 0) :=
      finSum_congr (i + 1) (fun u _ => by
        have hp0 : polyCoeff [] (i - u) = 0 := rfl
        rw [hp0]; grind)
    rw [hz1, finSum_const_zero, hz2, finSum_const_zero]
    grind
  rw [hw0]
  grind

end DiophantineParanoid.Transcendental
