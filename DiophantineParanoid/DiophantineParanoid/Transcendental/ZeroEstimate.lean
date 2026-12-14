import DiophantineParanoid.Core.WeilHeight
import DiophantineParanoid.Transcendental.SiegelLemma

/-!
# Sprint 7 (`DP-SPRINT7-ZERO-EST-EXTRAP`): Hasse–Schmidt Multiplicity, 1D Zero Estimate & Baker–Gelfond Extrapolation

Paranoid-grade, zero-`sorry` formalization of:
1. **Characteristic-Free Horner–Hasse Taylor Shift & Hasse–Leibniz Algebra**:
   - `taylorShift P α` and `hasseEval P α k = D^{(k)} P(α)` over `ℚ[X]`, avoiding `k!` division.
   - `polyEval_taylorShift`: `polyEval (taylorShift P α) t = polyEval P (α + t)`.
   - `hasseEval_mul` (Hasse–Leibniz rule):
     `D^{(k)}(P · Q)(α) = ∑_{i=0}^k D^{(i)} P(α) · D^{(k - i)} Q(α)`.
   - `taylorShift_comp`: Group law `taylorShift (taylorShift P α) β ≈ taylorShift P (α + β)`.
2. **Jet-Multiplicity Factorization & Global 1D Zero Estimate**:
   - `jet_vanishing_factorization`: `(∀ k < T, hasseEval P α k = 0) → ∃ R, P ≈ (X - α)^T · R`.
   - `total_jet_multiplicity_le_deg`: For pairwise distinct `nodes : List Rat` and `HasExactDeg P d`,
     jet vanishing to order `mult α` at every `α ∈ nodes` implies `∑_{α ∈ nodes} mult α ≤ d`.
   - `zero_of_jet_multiplicity_gt_deg`: Exceeding the degree budget (`d < ∑ mult α`) forces `P ≡ 0`.
3. **Baker–Gelfond Height-vs-Analytic Extrapolation Engine**:
   - `baker_gelfond_extrapolation_zero`: On any `PlaceSystem K`, `weilHeight P_sys Δ ≤ B` combined
     with strict local smallness `‖Δ‖_v^{d_v} < 1 / B` at *any* place `v ∈ M_K` forces `Δ = 0`.
   - `baker_gelfond_global_jet_collapse`: Chaining local place smallness vs Weil height across
     `nodes` with `d < ∑ mult α` forces every Hasse jet to vanish and collapses `P ≡ 0`.
4. **Paranoid Negative Controls**:
   - `control_zero_estimate_needs_distinct_nodes`: Dropping `nodes.Nodup` allows `P(X) = X - 1`
     (`deg = 1`) to have multiplicity sum `2 > 1` on `[1, 1]` without vanishing.
   - `control_extrapolation_strict_lt_sharp`: Replacing `< 1 / B` with `≤ 1 / B` fails at `Δ = -1 / 2`
     (`H(-1/2) = 2`, `|-1/2|_∞ = 1/2 = 1/2`, `Δ ≠ 0`).
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core

/-! ### 1. Polynomial Coefficient Algebra over `ℚ` -/

/-- `k`-th coefficient of a rational polynomial represented as `List Rat`. -/
def polyCoeff : List Rat → Nat → Rat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

/-- Empty polynomial has zero coefficients. -/
@[simp] theorem polyCoeff_nil (k : Nat) : polyCoeff [] k = 0 := rfl

/-- `0`-th coefficient of `c :: cs`. -/
@[simp] theorem polyCoeff_cons_zero (c : Rat) (cs : List Rat) :
    polyCoeff (c :: cs) 0 = c := rfl

/-- `(k + 1)`-th coefficient of `c :: cs`. -/
@[simp] theorem polyCoeff_cons_succ (c : Rat) (cs : List Rat) (k : Nat) :
    polyCoeff (c :: cs) (k + 1) = polyCoeff cs k := rfl

/-- `polyCoeff P k = 0` beyond `P.length`. -/
theorem polyCoeff_eq_zero_of_length_le :
    ∀ (P : List Rat) {k : Nat}, P.length ≤ k → polyCoeff P k = 0
  | [], _, _ => rfl
  | _ :: cs, 0, h => absurd h (Nat.not_le_of_gt (Nat.succ_pos cs.length))
  | _ :: cs, _ + 1, h =>
    polyCoeff_eq_zero_of_length_le cs (Nat.le_of_succ_le_succ h)

/-- Extensional equality of polynomials modulo trailing zeros. -/
def PolyEq (P Q : List Rat) : Prop :=
  ∀ k : Nat, polyCoeff P k = polyCoeff Q k

/-- Predicate asserting `P` is the zero polynomial. -/
def PolyIsZero (P : List Rat) : Prop :=
  ∀ k : Nat, polyCoeff P k = 0

/-- Predicate asserting `deg(P) ≤ d` (all coefficients above `d` vanish). -/
def PolyBoundedDeg (P : List Rat) (d : Nat) : Prop :=
  ∀ k : Nat, d < k → polyCoeff P k = 0

/-- Predicate asserting `P` is non-zero of exact degree `d`. -/
def HasExactDeg (P : List Rat) (d : Nat) : Prop :=
  polyCoeff P d ≠ 0 ∧ PolyBoundedDeg P d

/-- Reflexivity of `PolyEq`. -/
theorem polyEq_refl (P : List Rat) : PolyEq P P := fun _ => rfl

/-- Symmetry of `PolyEq`. -/
theorem polyEq_symm {P Q : List Rat} (h : PolyEq P Q) : PolyEq Q P :=
  fun k => (h k).symm

/-- Transitivity of `PolyEq`. -/
theorem polyEq_trans {P Q R : List Rat} (h₁ : PolyEq P Q) (h₂ : PolyEq Q R) : PolyEq P R :=
  fun k => (h₁ k).trans (h₂ k)

/-- `HasExactDeg` is preserved across `PolyEq`. -/
theorem hasExactDeg_congr {P Q : List Rat} {d : Nat} (hPQ : PolyEq P Q) (hd : HasExactDeg P d) :
    HasExactDeg Q d := by
  refine ⟨?_, ?_⟩
  · rw [← hPQ d]
    exact hd.1
  · intro k hk
    rw [← hPQ k]
    exact hd.2 k hk

/-- Every non-zero polynomial bounded in degree by `D` has an exact degree `d ≤ D`. -/
theorem exists_hasExactDeg_of_bounded :
    ∀ (D : Nat) (P : List Rat),
      PolyBoundedDeg P D →
      (∃ k ≤ D, polyCoeff P k ≠ 0) →
      ∃ d ≤ D, HasExactDeg P d
  | 0, P, hbd, ⟨k, hk0, hne⟩ => by
    have hk : k = 0 := by omega
    subst hk
    exact ⟨0, Nat.le_refl 0, hne, hbd⟩
  | D + 1, P, hbd, ⟨k, hk, hne⟩ => by
    by_cases htop : polyCoeff P (D + 1) = 0
    · have hbd' : PolyBoundedDeg P D := by
        intro m hm
        by_cases hm_eq : m = D + 1
        · subst hm_eq; exact htop
        · exact hbd m (by omega)
      have hk_le : k ≤ D := by
        by_cases hk_eq : k = D + 1
        · subst hk_eq; exact absurd htop hne
        · omega
      rcases exists_hasExactDeg_of_bounded D P hbd' ⟨k, hk_le, hne⟩ with ⟨d, hdD, hdeg⟩
      exact ⟨d, by omega, hdeg⟩
    · exact ⟨D + 1, Nat.le_refl (D + 1), htop, hbd⟩

/-- Horner polynomial evaluation over `Rat`. -/
def polyEval : List Rat → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

/-- Equation lemma for `polyEval []`. -/
@[simp] theorem polyEval_nil (x : Rat) : polyEval [] x = 0 := rfl

/-- Equation lemma for `polyEval (c :: cs)`. -/
@[simp] theorem polyEval_cons (c : Rat) (cs : List Rat) (x : Rat) :
    polyEval (c :: cs) x = c + x * polyEval cs x := rfl

/-- Pointwise addition of rational coefficient lists. -/
def polyAdd : List Rat → List Rat → List Rat
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

/-- Scalar multiplication `c • P`. -/
def polyScale (c : Rat) (P : List Rat) : List Rat :=
  P.map (fun a => c * a)

/-- Equation lemma for `polyScale` on `[]`. -/
@[simp] theorem polyScale_nil (c : Rat) : polyScale c [] = [] := rfl

/-- Equation lemma for `polyScale` on `p :: ps`. -/
@[simp] theorem polyScale_cons (c p : Rat) (ps : List Rat) :
    polyScale c (p :: ps) = (c * p) :: polyScale c ps := rfl

/-- Convolution product `P * Q` of rational coefficient lists. -/
def polyMul : List Rat → List Rat → List Rat
  | [], _ => []
  | c :: cs, Q => polyAdd (polyScale c Q) (0 :: polyMul cs Q)

/-- Equation lemma for `polyMul []`. -/
@[simp] theorem polyMul_nil (Q : List Rat) : polyMul [] Q = [] := rfl

/-- Equation lemma for `polyMul (c :: cs)`. -/
@[simp] theorem polyMul_cons (c : Rat) (cs Q : List Rat) :
    polyMul (c :: cs) Q = polyAdd (polyScale c Q) (0 :: polyMul cs Q) := rfl

/-- Monomial power `P ^ n` in `ℚ[X]`. -/
def polyPow : List Rat → Nat → List Rat
  | _, 0 => [1]
  | P, n + 1 => polyMul P (polyPow P n)

/-- Equation lemma for `polyPow P 0`. -/
@[simp] theorem polyPow_zero (P : List Rat) : polyPow P 0 = [1] := rfl

/-- Equation lemma for `polyPow P (n + 1)`. -/
@[simp] theorem polyPow_succ (P : List Rat) (n : Nat) :
    polyPow P (n + 1) = polyMul P (polyPow P n) := rfl

/-- Coefficient formula for `polyAdd`. -/
theorem polyCoeff_add :
    ∀ (P Q : List Rat) (k : Nat),
      polyCoeff (polyAdd P Q) k = polyCoeff P k + polyCoeff Q k
  | [], Q, k => by
    change polyCoeff Q k = 0 + polyCoeff Q k
    grind
  | p :: ps, [], k => by
    change polyCoeff (p :: ps) k = polyCoeff (p :: ps) k + 0
    grind
  | _ :: _, _ :: _, 0 => rfl
  | _ :: ps, _ :: qs, k + 1 => polyCoeff_add ps qs k

/-- Coefficient formula for `polyScale`. -/
theorem polyCoeff_scale :
    ∀ (c : Rat) (P : List Rat) (k : Nat),
      polyCoeff (polyScale c P) k = c * polyCoeff P k
  | c, [], _ => by
    change (0 : Rat) = c * 0
    grind
  | _, _ :: _, 0 => rfl
  | c, _ :: ps, k + 1 => polyCoeff_scale c ps k

/-- Evaluation homomorphism for `polyAdd`. -/
theorem polyEval_add :
    ∀ (P Q : List Rat) (x : Rat),
      polyEval (polyAdd P Q) x = polyEval P x + polyEval Q x
  | [], Q, x => by
    change polyEval Q x = 0 + polyEval Q x
    grind
  | p :: ps, [], x => by
    change polyEval (p :: ps) x = polyEval (p :: ps) x + 0
    grind
  | p :: ps, q :: qs, x => by
    change (p + q) + x * polyEval (polyAdd ps qs) x =
      (p + x * polyEval ps x) + (q + x * polyEval qs x)
    rw [polyEval_add ps qs x]
    grind

/-- Evaluation homomorphism for `polyScale`. -/
theorem polyEval_scale :
    ∀ (c : Rat) (P : List Rat) (x : Rat),
      polyEval (polyScale c P) x = c * polyEval P x
  | c, [], _ => by
    change (0 : Rat) = c * 0
    grind
  | c, p :: ps, x => by
    rw [polyScale_cons, polyEval_cons, polyEval_cons, polyEval_scale c ps x]
    grind

/-- Evaluation homomorphism for `polyMul`. -/
theorem polyEval_mul :
    ∀ (P Q : List Rat) (x : Rat),
      polyEval (polyMul P Q) x = polyEval P x * polyEval Q x
  | [], Q, x => by
    rw [polyMul_nil, polyEval_nil]
    grind
  | c :: cs, Q, x => by
    rw [polyMul_cons, polyEval_add, polyEval_scale, polyEval_cons, polyEval_cons, polyEval_mul cs Q x]
    grind

/-- Shifting a `finSum` from the left: `finSum (k + 1) f = f 0 + finSum k (fun i => f (i + 1))`. -/
theorem finSum_succ_left :
    ∀ (k : Nat) (f : Nat → Rat),
      finSum (k + 1) f = f 0 + finSum k (fun i => f (i + 1))
  | 0, f => by
    simp only [finSum_succ, finSum_zero]
    grind
  | k + 1, f => by
    rw [finSum_succ (k + 1) f, finSum_succ_left k f, finSum_succ k (fun i => f (i + 1))]
    grind

/-- Exact Cauchy convolution formula for `polyCoeff (polyMul P Q) k`. -/
theorem polyCoeff_mul :
    ∀ (P Q : List Rat) (k : Nat),
      polyCoeff (polyMul P Q) k =
        finSum (k + 1) (fun i => polyCoeff P i * polyCoeff Q (k - i))
  | [], Q, k => by
    rw [polyMul_nil, polyCoeff_nil]
    have h0 : finSum (k + 1) (fun i => polyCoeff [] i * polyCoeff Q (k - i)) =
        finSum (k + 1) (fun _ => 0) :=
      finSum_congr (k + 1) (fun _ _ => by simp only [polyCoeff_nil]; grind)
    rw [h0, finSum_const_zero]
  | c :: cs, Q, 0 => by
    rw [polyMul_cons, polyCoeff_add, polyCoeff_scale]
    simp only [finSum_succ, finSum_zero, Nat.sub_zero, polyCoeff_cons_zero]
    grind
  | c :: cs, Q, k + 1 => by
    rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, polyCoeff_cons_succ, polyCoeff_mul cs Q k]
    rw [finSum_succ_left (k + 1)]
    simp only [Nat.sub_zero, polyCoeff_cons_zero]
    have htail :
        finSum (k + 1) (fun i => polyCoeff cs i * polyCoeff Q (k - i)) =
        finSum (k + 1) (fun i => polyCoeff (c :: cs) (i + 1) * polyCoeff Q (k + 1 - (i + 1))) := by
      refine finSum_congr (k + 1) ?_
      intro i _
      rw [polyCoeff_cons_succ, Nat.succ_sub_succ k i]
    rw [htail]

/-- Congruence of `polyAdd` under `PolyEq`. -/
theorem polyAdd_congr {P₁ P₂ Q₁ Q₂ : List Rat} (hP : PolyEq P₁ P₂) (hQ : PolyEq Q₁ Q₂) :
    PolyEq (polyAdd P₁ Q₁) (polyAdd P₂ Q₂) := by
  intro k
  rw [polyCoeff_add, polyCoeff_add, hP k, hQ k]

/-- Congruence of `polyMul` under `PolyEq`. -/
theorem polyMul_congr {P₁ P₂ Q₁ Q₂ : List Rat} (hP : PolyEq P₁ P₂) (hQ : PolyEq Q₁ Q₂) :
    PolyEq (polyMul P₁ Q₁) (polyMul P₂ Q₂) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  refine finSum_congr (k + 1) ?_
  intro i _
  rw [hP i, hQ (k - i)]

/-- Exact degree additivity `deg(P * Q) = deg(P) + deg(Q)` in `ℚ[X]`. -/
theorem hasExactDeg_mul {P Q : List Rat} {d₁ d₂ : Nat}
    (hP : HasExactDeg P d₁) (hQ : HasExactDeg Q d₂) :
    HasExactDeg (polyMul P Q) (d₁ + d₂) := by
  refine ⟨?_, ?_⟩
  · rw [polyCoeff_mul]
    have hpoint : ∀ n : Nat, n ≤ d₁ + d₂ + 1 →
        finSum n (fun i => polyCoeff P i * polyCoeff Q (d₁ + d₂ - i)) =
        if d₁ < n then polyCoeff P d₁ * polyCoeff Q d₂ else 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [finSum_succ, ih (by omega)]
        by_cases hmd : m < d₁
        · have hq0 : polyCoeff Q (d₁ + d₂ - m) = 0 := hQ.2 _ (by omega)
          have hnm : ¬ (d₁ < m + 1) := by omega
          have hnm0 : ¬ (d₁ < m) := by omega
          simp only [hnm, hnm0, ↓reduceIte, hq0]
          grind
        · by_cases hmeq : m = d₁
          · subst hmeq
            have hlt1 : m < m + 1 := Nat.lt_succ_self m
            have hlt0 : ¬ (m < m) := Nat.lt_irrefl m
            have hsub : m + d₂ - m = d₂ := Nat.add_sub_cancel_left m d₂
            simp only [hlt1, hlt0, ↓reduceIte, hsub]
            grind
          · have hp0 : polyCoeff P m = 0 := hP.2 m (by omega)
            have hgt1 : d₁ < m + 1 := by omega
            have hgt0 : d₁ < m := by omega
            simp only [hgt1, hgt0, ↓reduceIte, hp0]
            grind
    rw [hpoint (d₁ + d₂ + 1) (Nat.le_refl _)]
    have hlt : d₁ < d₁ + d₂ + 1 := by omega
    simp only [hlt, ↓reduceIte]
    intro hzero
    have hp_pos : (0 : Rat) < ratAbs (polyCoeff P d₁) := ratAbs_pos_of_ne_zero hP.1
    have hq_pos : (0 : Rat) < ratAbs (polyCoeff Q d₂) := ratAbs_pos_of_ne_zero hQ.1
    have hprod_pos := rat_mul_pos hp_pos hq_pos
    rw [← ratAbs_mul, hzero] at hprod_pos
    have hr0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [hr0] at hprod_pos
    grind
  · intro k hk
    rw [polyCoeff_mul]
    have hzero : finSum (k + 1) (fun i => polyCoeff P i * polyCoeff Q (k - i)) =
        finSum (k + 1) (fun _ => 0) := by
      refine finSum_congr (k + 1) ?_
      intro i _
      by_cases hi : d₁ < i
      · rw [hP.2 i hi]
        grind
      · rw [hQ.2 (k - i) (by omega)]
        grind
    rw [hzero, finSum_const_zero]

/-- Exact degree of `(X - α)^T` is `T`. -/
theorem hasExactDeg_linear_pow (α : Rat) :
    ∀ T : Nat, HasExactDeg (polyPow [-α, 1] T) T
  | 0 => by
    refine ⟨show (1 : Rat) ≠ 0 by decide, ?_⟩
    intro k hk
    exact polyCoeff_eq_zero_of_length_le [1] (by simp; omega)
  | T + 1 => by
    rw [polyPow_succ]
    have hlin : HasExactDeg ([-α, (1 : Rat)]) 1 := by
      refine ⟨show (1 : Rat) ≠ 0 by decide, ?_⟩
      intro k hk
      exact polyCoeff_eq_zero_of_length_le [-α, 1] (by simp; omega)
    have hih := hasExactDeg_linear_pow α T
    have hmul := hasExactDeg_mul hlin hih
    have hadd : 1 + T = T + 1 := Nat.add_comm 1 T
    rw [hadd] at hmul
    exact hmul

/-- Non-zero quotient degree extraction: if `P ≈ U · R` with `HasExactDeg P d` and `HasExactDeg U t`,
then `t ≤ d` and `HasExactDeg R (d - t)`. -/
theorem hasExactDeg_of_mul_left {P U R : List Rat} {d t : Nat}
    (hfac : PolyEq P (polyMul U R))
    (hP : HasExactDeg P d)
    (hU : HasExactDeg U t) :
    t ≤ d ∧ HasExactDeg R (d - t) := by
  have hR_bd : PolyBoundedDeg R R.length := fun k hk =>
    polyCoeff_eq_zero_of_length_le R (by omega)
  have hR_nz : ∃ k ≤ R.length, polyCoeff R k ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have hR0 : PolyEq R [] := by
      intro k
      by_cases hk : k ≤ R.length
      · apply Classical.byContradiction
        intro hne
        exact hall ⟨k, hk, hne⟩
      · rw [polyCoeff_nil]
        exact hR_bd k (by omega)
    have hmul0 := polyMul_congr (polyEq_refl U) hR0
    have hPd : polyCoeff P d = 0 := by
      rw [hfac d, hmul0 d, polyCoeff_mul]
      have hc : finSum (d + 1) (fun i => polyCoeff U i * polyCoeff [] (d - i)) =
          finSum (d + 1) (fun _ => 0) :=
        finSum_congr (d + 1) (fun _ _ => by simp only [polyCoeff_nil]; grind)
      rw [hc, finSum_const_zero]
    exact hP.1 hPd
  rcases exists_hasExactDeg_of_bounded R.length R hR_bd hR_nz with ⟨r, _, hRdeg⟩
  have hUR_deg : HasExactDeg (polyMul U R) (t + r) := hasExactDeg_mul hU hRdeg
  have hP_tr : HasExactDeg P (t + r) := hasExactDeg_congr (polyEq_symm hfac) hUR_deg
  have hd_eq : d = t + r := by
    by_cases hlt : d < t + r
    · exact absurd (hP.2 (t + r) hlt) hP_tr.1
    · by_cases hgt : t + r < d
      · exact absurd (hP_tr.2 d hgt) hP.1
      · omega
  have htle : t ≤ d := by omega
  have hr_eq : r = d - t := by omega
  subst hr_eq
  exact ⟨htle, hRdeg⟩

/-! ### 2. Characteristic-Free Horner–Hasse Taylor Shift & Hasse–Leibniz Rule -/

/-- Horner–Hasse Taylor shift `P(α + Y)` as a polynomial in `Y`. -/
def taylorShift : List Rat → Rat → List Rat
  | [], _ => []
  | c :: cs, α => polyAdd [c] (polyMul [α, 1] (taylorShift cs α))

/-- Equation lemma for `taylorShift []`. -/
@[simp] theorem taylorShift_nil (α : Rat) : taylorShift [] α = [] := rfl

/-- Equation lemma for `taylorShift (c :: cs)`. -/
@[simp] theorem taylorShift_cons (c : Rat) (cs : List Rat) (α : Rat) :
    taylorShift (c :: cs) α = polyAdd [c] (polyMul [α, 1] (taylorShift cs α)) := rfl

/-- `k`-th Hasse–Schmidt derivative evaluated at `α`: `D^{(k)} P(α)`. -/
def hasseEval (P : List Rat) (α : Rat) (k : Nat) : Rat :=
  polyCoeff (taylorShift P α) k

/-- **Exact Taylor Shift Evaluation Identity**: `polyEval (taylorShift P α) t = polyEval P (α + t)`. -/
theorem polyEval_taylorShift :
    ∀ (P : List Rat) (α t : Rat),
      polyEval (taylorShift P α) t = polyEval P (α + t)
  | [], _, _ => rfl
  | c :: cs, α, t => by
    rw [taylorShift_cons, polyEval_add, polyEval_mul, polyEval_taylorShift cs α t]
    simp only [polyEval_cons, polyEval_nil]
    grind

/-- `0`-th Hasse evaluation equals ordinary polynomial evaluation `P(α)`. -/
theorem hasseEval_zero (P : List Rat) (α : Rat) :
    hasseEval P α 0 = polyEval P α := by
  have hev := polyEval_taylorShift P α 0
  have hadd0 : α + 0 = α := by grind
  rw [hadd0] at hev
  rw [← hev]
  unfold hasseEval
  cases taylorShift P α with
  | nil => rfl
  | cons d ds =>
    simp only [polyEval_cons, polyCoeff_cons_zero]
    grind

/-- `0`-th coefficient recurrence for multiplying by `[α, 1]`. -/
theorem polyCoeff_mul_linear_zero (α : Rat) (S : List Rat) :
    polyCoeff (polyMul [α, 1] S) 0 = α * polyCoeff S 0 := by
  rw [polyCoeff_mul]
  simp only [finSum_succ, finSum_zero, Nat.sub_zero, polyCoeff_cons_zero]
  grind

/-- `(k + 1)`-th coefficient recurrence for multiplying by `[α, 1]`. -/
theorem polyCoeff_mul_linear_succ (α : Rat) (S : List Rat) (k : Nat) :
    polyCoeff (polyMul [α, 1] S) (k + 1) =
      α * polyCoeff S (k + 1) + polyCoeff S k := by
  rw [polyCoeff_mul]
  rw [finSum_succ_left (k + 1)]
  rw [finSum_succ_left k]
  have hrest0 :
      finSum k (fun i => polyCoeff [α, 1] (i + 1 + 1) * polyCoeff S (k + 1 - (i + 1 + 1))) = 0 := by
    have hc : finSum k (fun i => polyCoeff [α, 1] (i + 1 + 1) * polyCoeff S (k + 1 - (i + 1 + 1))) =
        finSum k (fun _ => 0) := by
      refine finSum_congr k ?_
      intro i _
      have hz : polyCoeff [α, (1 : Rat)] (i + 1 + 1) = 0 :=
        polyCoeff_eq_zero_of_length_le [α, 1] (by simp)
      rw [hz]
      grind
    rw [hc, finSum_const_zero]
  change polyCoeff [α, 1] 0 * polyCoeff S (k + 1 - 0) +
      (polyCoeff [α, 1] 1 * polyCoeff S (k + 1 - 1) +
        finSum k (fun i => polyCoeff [α, 1] (i + 1 + 1) * polyCoeff S (k + 1 - (i + 1 + 1)))) = _
  rw [hrest0]
  have hsub1 : k + 1 - 0 = k + 1 := rfl
  have hsub2 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub1, hsub2]
  change α * polyCoeff S (k + 1) + (1 * polyCoeff S k + 0) = _
  grind

/-- Multiplying `[α, 1]` by `[]` yields all-zero coefficients. -/
theorem polyCoeff_mul_linear_nil (α : Rat) (k : Nat) :
    polyCoeff (polyMul [α, 1] []) k = 0 := by
  cases k with
  | zero =>
    rw [polyCoeff_mul_linear_zero, polyCoeff_nil]
    grind
  | succ m =>
    rw [polyCoeff_mul_linear_succ, polyCoeff_nil, polyCoeff_nil]
    grind

/-- Taylor shift of a constant `[c]` is extensionally `[c]`. -/
theorem taylorShift_const (c α : Rat) : PolyEq (taylorShift [c] α) [c] := by
  intro k
  rw [taylorShift_cons, taylorShift_nil, polyCoeff_add, polyCoeff_mul_linear_nil]
  grind

/-- Taylor shift of a monic linear polynomial `[a, 1]` by `β` is extensionally `[a + β, 1]`. -/
theorem taylorShift_linear (a β : Rat) : PolyEq (taylorShift [a, 1] β) [a + β, 1] := by
  intro k
  rw [taylorShift_cons, polyCoeff_add]
  have hc1 := taylorShift_const 1 β
  have hmul1 := polyMul_congr (polyEq_refl [β, 1]) hc1
  rw [hmul1 k]
  cases k with
  | zero =>
    rw [polyCoeff_mul_linear_zero]
    simp only [polyCoeff_cons_zero]
    grind
  | succ m =>
    rw [polyCoeff_mul_linear_succ]
    cases m with
    | zero =>
      simp only [polyCoeff_cons_succ, polyCoeff_cons_zero, polyCoeff_nil]
      grind
    | succ r =>
      simp only [polyCoeff_cons_succ, polyCoeff_nil]
      grind

/-- Shifting by `0` is extensionally the identity. -/
theorem taylorShift_zero :
    ∀ (P : List Rat), PolyEq (taylorShift P 0) P
  | [] => polyEq_refl []
  | c :: cs => by
    intro k
    rw [taylorShift_cons, polyCoeff_add]
    cases k with
    | zero =>
      rw [polyCoeff_mul_linear_zero]
      simp only [polyCoeff_cons_zero]
      grind
    | succ m =>
      rw [polyCoeff_mul_linear_succ]
      simp only [polyCoeff_cons_succ, polyCoeff_nil]
      have ih := taylorShift_zero cs m
      rw [ih]
      grind

/-- Linearity of `taylorShift` over `polyAdd`. -/
theorem taylorShift_add :
    ∀ (P Q : List Rat) (α : Rat),
      PolyEq (taylorShift (polyAdd P Q) α) (polyAdd (taylorShift P α) (taylorShift Q α))
  | [], Q, α => by
    intro k
    change polyCoeff (taylorShift Q α) k = polyCoeff (polyAdd [] (taylorShift Q α)) k
    rw [polyCoeff_add, polyCoeff_nil]
    grind
  | p :: ps, [], α => by
    intro k
    change polyCoeff (taylorShift (p :: ps) α) k =
      polyCoeff (polyAdd (taylorShift (p :: ps) α) []) k
    rw [polyCoeff_add, polyCoeff_nil]
    grind
  | p :: ps, q :: qs, α => by
    intro k
    change polyCoeff (taylorShift ((p + q) :: polyAdd ps qs) α) k =
      polyCoeff (polyAdd (taylorShift (p :: ps) α) (taylorShift (q :: qs) α)) k
    rw [taylorShift_cons, taylorShift_cons, taylorShift_cons]
    have ih := taylorShift_add ps qs α
    cases k with
    | zero =>
      rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add,
          polyCoeff_mul_linear_zero, polyCoeff_mul_linear_zero, polyCoeff_mul_linear_zero]
      rw [ih 0, polyCoeff_add]
      simp only [polyCoeff_cons_zero]
      grind
    | succ m =>
      rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add,
          polyCoeff_mul_linear_succ, polyCoeff_mul_linear_succ, polyCoeff_mul_linear_succ]
      rw [ih (m + 1), ih m, polyCoeff_add, polyCoeff_add]
      simp only [polyCoeff_cons_succ, polyCoeff_nil]
      grind

/-- Linearity of `taylorShift` over `polyScale`. -/
theorem taylorShift_scale :
    ∀ (c : Rat) (P : List Rat) (α : Rat),
      PolyEq (taylorShift (polyScale c P) α) (polyScale c (taylorShift P α))
  | c, [], α => by
    intro k
    rw [polyScale_nil, taylorShift_nil, polyScale_nil]
  | c, p :: ps, α => by
    intro k
    rw [polyScale_cons, taylorShift_cons, taylorShift_cons, polyCoeff_scale,
        polyCoeff_add, polyCoeff_add]
    have ih := taylorShift_scale c ps α
    cases k with
    | zero =>
      rw [polyCoeff_mul_linear_zero, polyCoeff_mul_linear_zero, ih 0, polyCoeff_scale]
      simp only [polyCoeff_cons_zero]
      grind
    | succ m =>
      rw [polyCoeff_mul_linear_succ, polyCoeff_mul_linear_succ, ih (m + 1), ih m,
          polyCoeff_scale, polyCoeff_scale]
      simp only [polyCoeff_cons_succ, polyCoeff_nil]
      grind

/-- Associativity helper `[α, 1] * (A * B) ≈ ([α, 1] * A) * B`. -/
theorem polyMul_linear_assoc (α : Rat) (A B : List Rat) :
    PolyEq (polyMul [α, 1] (polyMul A B)) (polyMul (polyMul [α, 1] A) B) := by
  intro m
  cases m with
  | zero =>
    rw [polyCoeff_mul_linear_zero, polyCoeff_mul, polyCoeff_mul]
    simp only [finSum_succ, finSum_zero, Nat.sub_zero, polyCoeff_mul_linear_zero]
    grind
  | succ r =>
    rw [polyCoeff_mul_linear_succ, polyCoeff_mul, polyCoeff_mul, polyCoeff_mul]
    rw [finSum_succ_left (r + 1), finSum_succ_left (r + 1)]
    simp only [Nat.sub_zero, polyCoeff_mul_linear_zero]
    have hsum_eq :
        α * finSum (r + 1) (fun i => polyCoeff A (i + 1) * polyCoeff B (r + 1 - (i + 1))) +
          finSum (r + 1) (fun i => polyCoeff A i * polyCoeff B (r - i)) =
        finSum (r + 1) (fun i =>
          polyCoeff (polyMul [α, 1] A) (i + 1) * polyCoeff B (r + 1 - (i + 1))) := by
      rw [← finSum_const_mul, ← finSum_add]
      refine finSum_congr (r + 1) ?_
      intro i _
      have hsub : r + 1 - (i + 1) = r - i := Nat.succ_sub_succ r i
      rw [hsub, polyCoeff_mul_linear_succ]
      grind
    rw [← hsum_eq]
    grind

/-- **Hasse–Leibniz Multiplicativity of `taylorShift`**:
`taylorShift (P * Q) α ≈ taylorShift P α * taylorShift Q α`. -/
theorem taylorShift_mul :
    ∀ (P Q : List Rat) (α : Rat),
      PolyEq (taylorShift (polyMul P Q) α) (polyMul (taylorShift P α) (taylorShift Q α))
  | [], _, _ => fun _ => rfl
  | c :: cs, Q, α => by
    rw [polyMul_cons, taylorShift_cons]
    have h1 := taylorShift_add (polyScale c Q) (0 :: polyMul cs Q) α
    have h2 := taylorShift_scale c Q α
    have h3 : PolyEq (taylorShift (0 :: polyMul cs Q) α)
        (polyMul [α, 1] (taylorShift (polyMul cs Q) α)) := by
      intro k
      rw [taylorShift_cons, polyCoeff_add]
      cases k with
      | zero =>
        simp only [polyCoeff_cons_zero]
        grind
      | succ m =>
        simp only [polyCoeff_cons_succ, polyCoeff_nil]
        grind
    have ih := taylorShift_mul cs Q α
    intro k
    rw [h1 k, polyCoeff_add, h2 k, h3 k]
    have hmul_ih := polyMul_congr (polyEq_refl [α, 1]) ih
    rw [hmul_ih k]
    let S := taylorShift cs α
    let T := taylorShift Q α
    rw [polyMul_linear_assoc α S T k, polyCoeff_scale, polyCoeff_mul, polyCoeff_mul]
    rw [finSum_succ_left k, finSum_succ_left k]
    simp only [Nat.sub_zero, polyCoeff_add, polyCoeff_cons_zero]
    have htail_eq :
        finSum k (fun i => polyCoeff (polyMul [α, 1] S) (i + 1) * polyCoeff T (k - (i + 1))) =
        finSum k (fun i =>
          (polyCoeff [c] (i + 1) + polyCoeff (polyMul [α, 1] S) (i + 1)) *
            polyCoeff T (k - (i + 1))) := by
      refine finSum_congr k ?_
      intro i _
      simp only [polyCoeff_cons_succ, polyCoeff_nil]
      grind
    rw [htail_eq]
    grind

/-- **Exact Hasse–Leibniz Product Formula**:
`D^{(k)}(P · Q)(α) = ∑_{i=0}^k D^{(i)} P(α) · D^{(k - i)} Q(α)`. -/
theorem hasseEval_mul (P Q : List Rat) (α : Rat) (k : Nat) :
    hasseEval (polyMul P Q) α k =
      finSum (k + 1) (fun i => hasseEval P α i * hasseEval Q α (k - i)) := by
  unfold hasseEval
  rw [taylorShift_mul P Q α k, polyCoeff_mul]

/-- Taylor shift of a zero polynomial is a zero polynomial. -/
theorem taylorShift_of_isZero :
    ∀ (P : List Rat) (α : Rat), PolyIsZero P → PolyIsZero (taylorShift P α)
  | [], _, _ => fun _ => rfl
  | c :: cs, α, hz => by
    have hc0 : c = 0 := hz 0
    have hcs : PolyIsZero cs := fun k => hz (k + 1)
    have ih := taylorShift_of_isZero cs α hcs
    intro k
    rw [taylorShift_cons, hc0, polyCoeff_add]
    have hmul0 : PolyEq (polyMul [α, 1] (taylorShift cs α)) (polyMul [α, 1] []) :=
      polyMul_congr (polyEq_refl [α, 1]) ih
    rw [hmul0 k, polyCoeff_mul_linear_nil]
    cases k <;> simp only [polyCoeff_cons_zero, polyCoeff_cons_succ, polyCoeff_nil] <;> grind

/-- `PolyEq` invariance of `taylorShift` (pure structural recursion on `P`). -/
theorem taylorShift_congr :
    ∀ (P Q : List Rat) (α : Rat),
      PolyEq P Q → PolyEq (taylorShift P α) (taylorShift Q α)
  | [], Q, α, hPQ => by
    have hQz : PolyIsZero Q := fun k => (hPQ k).symm
    have hSz := taylorShift_of_isZero Q α hQz
    intro k
    rw [taylorShift_nil, polyCoeff_nil, hSz k]
  | p :: ps, [], α, hPQ => by
    have hPz : PolyIsZero (p :: ps) := hPQ
    exact taylorShift_of_isZero (p :: ps) α hPz
  | p :: ps, q :: qs, α, hPQ => by
    have h0 : p = q := hPQ 0
    have htail : PolyEq ps qs := fun k => hPQ (k + 1)
    have ih := taylorShift_congr ps qs α htail
    rw [taylorShift_cons, taylorShift_cons, h0]
    exact polyAdd_congr (polyEq_refl [q]) (polyMul_congr (polyEq_refl [α, 1]) ih)

/-- **Taylor Shift Group Composition Law**:
`taylorShift (taylorShift P α) β ≈ taylorShift P (α + β)`. -/
theorem taylorShift_comp :
    ∀ (P : List Rat) (α β : Rat),
      PolyEq (taylorShift (taylorShift P α) β) (taylorShift P (α + β))
  | [], _, _ => polyEq_refl []
  | c :: cs, α, β => by
    rw [taylorShift_cons, taylorShift_cons]
    have hadd := taylorShift_add [c] (polyMul [α, 1] (taylorShift cs α)) β
    have hc_const := taylorShift_const c β
    have hmul := taylorShift_mul [α, 1] (taylorShift cs α) β
    have hlin := taylorShift_linear α β
    have ih := taylorShift_comp cs α β
    have hprod := polyMul_congr hlin ih
    exact polyEq_trans hadd (polyAdd_congr hc_const (polyEq_trans hmul hprod))

/-- **Taylor Shift Inversion**: `taylorShift (taylorShift P α) (-α) ≈ P`. -/
theorem taylorShift_inv (P : List Rat) (α : Rat) :
    PolyEq (taylorShift (taylorShift P α) (-α)) P := by
  have hc := taylorShift_comp P α (-α)
  have h0 : α + (-α) = 0 := by grind
  rw [h0] at hc
  exact polyEq_trans hc (taylorShift_zero P)

/-! ### 3. Jet-Vanishing Factorization & 1D Multiplicity Zero Estimate -/

/-- Multiplying by `1 = [1]` is extensionally the identity. -/
theorem polyMul_one_left (S : List Rat) : PolyEq (polyMul [1] S) S := by
  intro k
  rw [polyMul_cons, polyMul_nil, polyCoeff_add, polyCoeff_scale]
  have hz : polyCoeff ([0] : List Rat) k = 0 := by cases k <;> rfl
  rw [hz]
  grind

/-- Prepending `T` leading zeros equals multiplying by `Y^T = polyPow [0, 1] T`. -/
theorem leading_zeros_eq_mul_pow :
    ∀ (T : Nat) (S : List Rat),
      (∀ k < T, polyCoeff S k = 0) →
      PolyEq S (polyMul (polyPow [0, 1] T) (S.drop T))
  | 0, S, _ => by
    rw [polyPow_zero, List.drop_zero]
    exact polyEq_symm (polyMul_one_left S)
  | T + 1, S, hzero => by
    cases S with
    | nil =>
      intro k
      simp only [List.drop_nil, polyCoeff_nil]
      rw [polyCoeff_mul]
      have hc : finSum (k + 1) (fun i => polyCoeff (polyPow [0, 1] (T + 1)) i * polyCoeff [] (k - i)) =
          finSum (k + 1) (fun _ => 0) :=
        finSum_congr (k + 1) (fun _ _ => by simp only [polyCoeff_nil]; grind)
      rw [hc, finSum_const_zero]
    | cons s₀ ss =>
      have hs₀ : s₀ = 0 := hzero 0 (Nat.succ_pos T)
      subst hs₀
      have hss : ∀ k < T, polyCoeff ss k = 0 :=
        fun k hk => hzero (k + 1) (Nat.succ_lt_succ hk)
      have ih := leading_zeros_eq_mul_pow T ss hss
      simp only [List.drop_succ_cons]
      intro k
      rw [polyPow_succ]
      have hmul_x : ∀ A : List Rat, PolyEq (polyMul [0, 1] A) (0 :: A) := by
        intro A m
        cases m with
        | zero =>
          rw [polyCoeff_mul_linear_zero]
          simp only [polyCoeff_cons_zero]
          grind
        | succ r =>
          rw [polyCoeff_mul_linear_succ]
          simp only [polyCoeff_cons_succ]
          grind
      cases k with
      | zero =>
        simp only [polyCoeff_cons_zero]
        rw [polyCoeff_mul]
        simp only [finSum_succ, finSum_zero, Nat.sub_zero]
        rw [hmul_x (polyPow [0, 1] T) 0]
        simp only [polyCoeff_cons_zero]
        grind
      | succ r =>
        simp only [polyCoeff_cons_succ]
        rw [ih r, polyCoeff_mul, polyCoeff_mul]
        rw [finSum_succ_left (r + 1)]
        have h00 : polyCoeff (polyMul [0, 1] (polyPow [0, 1] T)) 0 = 0 := by
          rw [hmul_x (polyPow [0, 1] T) 0]; rfl
        rw [h00]
        have htail :
            finSum (r + 1) (fun i =>
              polyCoeff (polyMul [0, 1] (polyPow [0, 1] T)) (i + 1) *
                polyCoeff (ss.drop T) (r + 1 - (i + 1))) =
            finSum (r + 1) (fun i =>
              polyCoeff (polyPow [0, 1] T) i * polyCoeff (ss.drop T) (r - i)) := by
          refine finSum_congr (r + 1) ?_
          intro i _
          rw [hmul_x (polyPow [0, 1] T) (i + 1), polyCoeff_cons_succ, Nat.succ_sub_succ r i]
        rw [htail]
        grind

/-- Shifting `Y^T` by `-α` gives `(X - α)^T = polyPow [-α, 1] T`. -/
theorem taylorShift_monomialPow :
    ∀ (T : Nat) (α : Rat),
      PolyEq (taylorShift (polyPow [0, 1] T) (-α)) (polyPow [-α, 1] T)
  | 0, α => by
    rw [polyPow_zero, polyPow_zero]
    exact taylorShift_const 1 (-α)
  | T + 1, α => by
    rw [polyPow_succ, polyPow_succ]
    have hmul := taylorShift_mul [0, 1] (polyPow [0, 1] T) (-α)
    have hlin : PolyEq (taylorShift [0, 1] (-α)) [-α, 1] := by
      have hl := taylorShift_linear 0 (-α)
      have h0 : (0 : Rat) + (-α) = -α := by grind
      rw [h0] at hl
      exact hl
    exact polyEq_trans hmul (polyMul_congr hlin (taylorShift_monomialPow T α))

/-- **Jet-Vanishing Factorization Theorem**:
If `D^{(k)} P(α) = 0` for all `k < T`, then `P(X) ≈ (X - α)^T · R(X)` in `ℚ[X]`. -/
theorem jet_vanishing_factorization (P : List Rat) (α : Rat) (T : Nat)
    (hjet : ∀ k < T, hasseEval P α k = 0) :
    ∃ R : List Rat, PolyEq P (polyMul (polyPow [-α, 1] T) R) := by
  let S := taylorShift P α
  have hS : PolyEq S (polyMul (polyPow [0, 1] T) (S.drop T)) :=
    leading_zeros_eq_mul_pow T S hjet
  have hshift := taylorShift_congr S (polyMul (polyPow [0, 1] T) (S.drop T)) (-α) hS
  let R := taylorShift (S.drop T) (-α)
  refine ⟨R, ?_⟩
  have hinv := polyEq_symm (taylorShift_inv P α)
  have hmul := taylorShift_mul (polyPow [0, 1] T) (S.drop T) (-α)
  have hpow := polyMul_congr (taylorShift_monomialPow T α) (polyEq_refl R)
  exact polyEq_trans hinv (polyEq_trans hshift (polyEq_trans hmul hpow))

/-- Evaluation of `(X - α)^T` at `β` equals `ratPow (β + (-α)) T`. -/
theorem polyEval_linear_pow (α β : Rat) :
    ∀ T : Nat, polyEval (polyPow [-α, 1] T) β = ratPow (β + (-α)) T
  | 0 => by
    rw [polyPow_zero, polyEval_cons, polyEval_nil, ratPow_zero]
    grind
  | T + 1 => by
    rw [polyPow_succ, polyEval_mul, polyEval_linear_pow α β T, ratPow_succ]
    simp only [polyEval_cons, polyEval_nil]
    grind

/-- **Jet Persistence Across Factor Division at Distinct Nodes**:
If `P ≈ U · R` with `U(β) ≠ 0`, and `D^{(k)} P(β) = 0` for all `k < T`, then
`D^{(k)} R(β) = 0` for all `k < T`. -/
theorem jet_persists_on_quotient {P U R : List Rat} {β : Rat} {T : Nat}
    (hfac : PolyEq P (polyMul U R))
    (hU : polyEval U β ≠ 0)
    (hP_jet : ∀ k < T, hasseEval P β k = 0) :
    ∀ k < T, hasseEval R β k = 0 := by
  have hshift := taylorShift_congr P (polyMul U R) β hfac
  have hU0 : hasseEval U β 0 ≠ 0 := by
    rw [hasseEval_zero]
    exact hU
  have hstrong : ∀ n : Nat, n ≤ T → ∀ k < n, hasseEval R β k = 0 := by
    intro n hn
    induction n with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro k hk
      by_cases hkm : k < m
      · exact ih (by omega) k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        have hPm : hasseEval P β k = 0 := hP_jet k (by omega)
        have hm1 : hasseEval P β k = hasseEval (polyMul U R) β k := hshift k
        rw [hm1, hasseEval_mul U R β k, finSum_succ_left k] at hPm
        simp only [Nat.sub_zero] at hPm
        have hrest0 :
            finSum k (fun i => hasseEval U β (i + 1) * hasseEval R β (k - (i + 1))) = 0 := by
          have hc :
              finSum k (fun i => hasseEval U β (i + 1) * hasseEval R β (k - (i + 1))) =
              finSum k (fun _ => 0) := by
            refine finSum_congr k ?_
            intro i _
            have hr0 : hasseEval R β (k - (i + 1)) = 0 := ih (by omega) _ (by omega)
            rw [hr0]
            grind
          rw [hc, finSum_const_zero]
        rw [hrest0] at hPm
        have hprod0 : hasseEval U β 0 * hasseEval R β k = 0 := by grind
        apply Classical.byContradiction
        intro hRne
        have hp1 : (0 : Rat) < ratAbs (hasseEval U β 0) := ratAbs_pos_of_ne_zero hU0
        have hp2 : (0 : Rat) < ratAbs (hasseEval R β k) := ratAbs_pos_of_ne_zero hRne
        have hp := rat_mul_pos hp1 hp2
        rw [← ratAbs_mul, hprod0] at hp
        have hr0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [hr0] at hp
        grind
  exact hstrong T (Nat.le_refl T)

/-- Natural-number sum over a list. -/
def natListSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natListSum xs

/-- **Global 1D Multiplicity Zero Estimate (`∑_{α ∈ nodes} mult(α) ≤ deg(P)`)**:
For any duplicate-free list `nodes : List Rat`, multiplicity map `mult : Rat → Nat`, and
non-zero polynomial `P` of exact degree `d` (`HasExactDeg P d`), if `D^{(k)} P(α) = 0` for all
`α ∈ nodes` and `k < mult α`, then `natListSum (nodes.map mult) ≤ d`. -/
theorem total_jet_multiplicity_le_deg :
    ∀ (nodes : List Rat),
      nodes.Nodup →
      ∀ (mult : Rat → Nat) (P : List Rat) (d : Nat),
        HasExactDeg P d →
        (∀ α ∈ nodes, ∀ k < mult α, hasseEval P α k = 0) →
        natListSum (nodes.map mult) ≤ d
  | [], _, _, _, _, _, _ => Nat.zero_le _
  | α :: rest, hnd, mult, P, d, hPdeg, hjet => by
    rcases List.nodup_cons.mp hnd with ⟨hα_not_mem, hrest_nd⟩
    have hjet_α : ∀ k < mult α, hasseEval P α k = 0 :=
      fun k hk => hjet α List.mem_cons_self k hk
    rcases jet_vanishing_factorization P α (mult α) hjet_α with ⟨R, hfac⟩
    have hUdeg : HasExactDeg (polyPow [-α, 1] (mult α)) (mult α) :=
      hasExactDeg_linear_pow α (mult α)
    rcases hasExactDeg_of_mul_left hfac hPdeg hUdeg with ⟨htle, hRdeg⟩
    have hjet_rest : ∀ β ∈ rest, ∀ k < mult β, hasseEval R β k = 0 := by
      intro β hβ
      have hβα : β ≠ α := fun heq => hα_not_mem (heq ▸ hβ)
      have hdiff_ne : β + (-α) ≠ 0 := by grind
      have hU_ne : polyEval (polyPow [-α, 1] (mult α)) β ≠ 0 := by
        rw [polyEval_linear_pow]
        have hpos : (0 : Rat) < ratPow (ratAbs (β + (-α))) (mult α) :=
          ratPow_pos (ratAbs_pos_of_ne_zero hdiff_ne) (mult α)
        intro h0
        have habs_pow : ∀ m : Nat, ratAbs (ratPow (β + (-α)) m) = ratPow (ratAbs (β + (-α))) m := by
          intro m
          induction m with
          | zero =>
            simp only [ratPow_zero]
            unfold ratAbs
            split <;> grind
          | succ r ihr =>
            rw [ratPow_succ, ratAbs_mul, ihr, ratPow_succ]
        rw [← habs_pow, h0] at hpos
        have hr0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [hr0] at hpos
        grind
      exact jet_persists_on_quotient hfac hU_ne (fun k hk => hjet β (List.mem_cons_of_mem α hβ) k hk)
    have ih := total_jet_multiplicity_le_deg rest hrest_nd mult R (d - mult α) hRdeg hjet_rest
    simp only [List.map_cons, natListSum]
    omega

/-- **Contrapositive 1D Zero Estimate (`d < ∑ mult(α) → P ≡ 0`)**:
If `PolyBoundedDeg P d`, `nodes.Nodup`, `D^{(k)} P(α) = 0` for all `α ∈ nodes, k < mult α`,
and `d < natListSum (nodes.map mult)`, then `PolyIsZero P` (`∀ k, polyCoeff P k = 0`). -/
theorem zero_of_jet_multiplicity_gt_deg (nodes : List Rat) (hnd : nodes.Nodup)
    (mult : Rat → Nat) (P : List Rat) (d : Nat)
    (hbd : PolyBoundedDeg P d)
    (hjet : ∀ α ∈ nodes, ∀ k < mult α, hasseEval P α k = 0)
    (hgt : d < natListSum (nodes.map mult)) :
    PolyIsZero P := by
  intro k
  by_cases hkd : d < k
  · exact hbd k hkd
  · apply Classical.byContradiction
    intro hne
    rcases exists_hasExactDeg_of_bounded d P hbd ⟨k, by omega, hne⟩ with ⟨d₀, _, hdeg₀⟩
    have hsum_le := total_jet_multiplicity_le_deg nodes hnd mult P d₀ hdeg₀ hjet
    omega

/-! ### 4. Baker–Gelfond Height-vs-Analytic Extrapolation Dilemma -/

/-- **Baker–Gelfond Single-Value Extrapolation Step on Arbitrary `PlaceSystem K`**:
Let `P_sys` be any `PlaceSystem K` (`(1 : K) ≠ 0`). If `Δ : K` satisfies an arithmetic Weil height
upper bound `weilHeight P_sys Δ ≤ B` (`0 < B`) AND at *some* place `v : P_sys.Place` satisfies
strict analytic smallness `‖Δ‖_v^{d_v} < 1 / B`, then `Δ = 0`. -/
theorem baker_gelfond_extrapolation_zero {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P_sys : PlaceSystem K) (hone : (1 : K) ≠ 0) {Δ : K} {B : Rat}
    (hH : weilHeight P_sys Δ ≤ B)
    (v : P_sys.Place)
    (hsmall : ratPow (P_sys.normAt v Δ) (P_sys.localDegree v) < (1 : Rat) / B) :
    Δ = 0 := by
  apply Classical.byContradiction
  intro hne
  have hH_ge1 : (1 : Rat) ≤ weilHeight P_sys Δ := weilHeight_ge_one P_sys hone Δ
  have hH_pos : (0 : Rat) < weilHeight P_sys Δ := by grind
  have hB_pos : (0 : Rat) < B := by grind
  have hliouv : (1 : Rat) / weilHeight P_sys Δ ≤
      ratPow (P_sys.normAt v Δ) (P_sys.localDegree v) :=
    (liouville_place_bounds P_sys hone hne v).1
  have hinv_mono : (1 : Rat) / B ≤ (1 : Rat) / weilHeight P_sys Δ := by
    apply rat_div_le_of_le_mul hB_pos
    have hmul := Rat.mul_le_mul_of_nonneg_left hH
      (show (0 : Rat) ≤ (1 : Rat) / weilHeight P_sys Δ by
        rw [Rat.div_def]
        have hp := rat_inv_pos hH_pos
        grind)
    have hlhs : ((1 : Rat) / weilHeight P_sys Δ) * weilHeight P_sys Δ = 1 := by
      rw [Rat.div_def]
      have hneH : weilHeight P_sys Δ ≠ 0 := by grind
      have hinv := Rat.inv_mul_cancel (weilHeight P_sys Δ) hneH
      grind
    rw [hlhs] at hmul
    exact hmul
  grind

/-- **Global Baker–Gelfond Jet Collapse Theorem (Archimedean & `p`-Adic Unified)**:
Suppose `P : List Rat` has degree `≤ d`, `nodes : List Rat` is duplicate-free with total
multiplicity `d < ∑_{α ∈ nodes} mult α`, and at every `α ∈ nodes, k < mult α`, the Hasse
evaluation `Δ = hasseEval P α k` satisfies `weilHeight ratPlaceSystem Δ ≤ B α k` and
`‖Δ‖_{v(α,k)} < 1 / B α k` at some place `v(α, k)` of `ℚ`. Then `P ≡ 0` (`PolyIsZero P`). -/
theorem baker_gelfond_global_jet_collapse
    (nodes : List Rat) (hnd : nodes.Nodup)
    (mult : Rat → Nat) (P : List Rat) (d : Nat)
    (hbd : PolyBoundedDeg P d)
    (hgt : d < natListSum (nodes.map mult))
    (B : Rat → Nat → Rat)
    (placeOf : Rat → Nat → ratPlaceSystem.Place)
    (hheight : ∀ α ∈ nodes, ∀ k < mult α,
      weilHeight ratPlaceSystem (hasseEval P α k) ≤ B α k)
    (hanalytic : ∀ α ∈ nodes, ∀ k < mult α,
      ratPow (ratPlaceSystem.normAt (placeOf α k) (hasseEval P α k))
        (ratPlaceSystem.localDegree (placeOf α k)) < (1 : Rat) / B α k) :
    PolyIsZero P := by
  refine zero_of_jet_multiplicity_gt_deg nodes hnd mult P d hbd ?_ hgt
  intro α hα k hk
  exact baker_gelfond_extrapolation_zero ratPlaceSystem (by decide)
    (hheight α hα k hk) (placeOf α k) (hanalytic α hα k hk)

/-! ### 5. Paranoid Negative & Boundary Sharpness Controls -/

/-- **Negative Control 1 (`user:math-conjecture-audit` Witness — Colliding Nodes)**:
Dropping `nodes.Nodup` falsifies the 1D Zero Estimate: `P(X) = X - 1` (`[-1, 1]`, degree `1`)
vanishes to order `1` at every entry of the duplicate list `[1, 1]` (`natListSum = 2 > 1`),
yet `polyCoeff [-1, 1] 1 = 1 ≠ 0`. -/
theorem control_zero_estimate_needs_distinct_nodes :
    PolyBoundedDeg [-1, (1 : Rat)] 1 ∧
    (∀ α ∈ ([(1 : Rat), 1] : List Rat), ∀ k < 1, hasseEval [-1, 1] α k = 0) ∧
    1 < natListSum (([(1 : Rat), 1] : List Rat).map (fun _ => 1)) ∧
    ¬ PolyIsZero [-1, (1 : Rat)] := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro k hk
    exact polyCoeff_eq_zero_of_length_le [-1, 1] (by simp; omega)
  · intro α hα k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hα1 : α = 1 := by
      cases List.mem_cons.mp hα with
      | inl h => exact h
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h2 => exact h2
        | inr h2 => cases h2
    subst hα1
    rw [hasseEval_zero]
    simp only [polyEval_cons, polyEval_nil]
    grind
  · intro hz
    have h1 := hz 1
    simp only [polyCoeff_cons_succ, polyCoeff_cons_zero] at h1
    grind

/-- **Negative Control 2 (`user:math-conjecture-audit` Witness — Strict `<` Sharpness)**:
Replacing strict `< 1 / B` by non-strict `≤ 1 / B` in `baker_gelfond_extrapolation_zero` fails:
`Δ = -1 / 2` (`ratMinusHalf`) satisfies `weilHeight ratPlaceSystem Δ = 2` and
`|Δ|_∞ = 1 / 2 ≤ 1 / 2`, yet `Δ ≠ 0`. -/
theorem control_extrapolation_strict_lt_sharp :
    weilHeight ratPlaceSystem ratMinusHalf ≤ 2 ∧
    ratPow (ratPlaceSystem.normAt RatPlace.inf ratMinusHalf)
      (ratPlaceSystem.localDegree RatPlace.inf) ≤ (1 : Rat) / 2 ∧
    ratMinusHalf ≠ 0 := by
  have hH : weilHeight ratPlaceSystem ratMinusHalf = 2 := by
    rw [rat_weilHeight_eq_max]
    rfl
  have hne : ratMinusHalf ≠ 0 := by
    intro h0
    have hn : ratMinusHalf.num = 0 := by rw [h0]; rfl
    have hn1 : ratMinusHalf.num = -1 := rfl
    omega
  refine ⟨by rw [hH]; exact Rat.le_refl, ?_, hne⟩
  change ratAbs ratMinusHalf * 1 ≤ (1 : Rat) / 2
  rw [ratAbs_eq_natAbs_div_den ratMinusHalf]
  have ha : ratMinusHalf.num.natAbs = 1 := rfl
  have hd : ratMinusHalf.den = 2 := rfl
  rw [ha, hd]
  change ((1 : Rat) / 2) * 1 ≤ (1 : Rat) / 2
  grind

end DiophantineParanoid.Transcendental
