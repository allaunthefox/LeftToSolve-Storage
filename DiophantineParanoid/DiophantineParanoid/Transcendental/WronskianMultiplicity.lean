import DiophantineParanoid.Transcendental.LaurentSixExp
import DiophantineParanoid.Cert.IntervalTrans

/-!
# Sprint 19 (`DP-SPRINT19-EXP-POLY-ZERO-EST`): Confluent Vandermonde–Wronskian Determinant & Exponential-Polynomial Multiplicity Zero Estimate

Paranoid-grade, zero-`sorry` formalization of:
1. **Arbitrary-Row Rational Laplace Expansion, Transpose, Row-Scaling & Cramer Kernel Uniqueness**:
   - `ratDet_expandRow`, `ratDet_transpose`, `ratDet_rowScale`, `ratAdjugate_mul_left`, and
     `ratCramer_unique_zero` (`ratDet N M ≠ 0 → M v = 0 → v = 0`).
2. **Closed-Form Confluent Vandermonde & Differential Wronskian Determinants
   (`det_confluentVandermonde`, `det_expPolyWronskian`)**:
   For any block specification `blocks : List (Rat × Nat)` (pairs `(β_k, μ_k)` of frequency `β_k` and
   jet multiplicity `μ_k`, total order `N = ∑ μ_k`):
   - Hasse Confluent Vandermonde determinant:
     `ratDet N (confluentVandermondeMat blocks) = ∏_{0 ≤ i < k < m} (β_k - β_i)^{μ_i μ_k}`.
   - Classical Differential Wronskian determinant of `{X^j e^{β_k X} : 0 ≤ j < μ_k}` at `X = 0`:
     `ratDet N (expPolyWronskianMat blocks) = (∏_k ∏_{j=0}^{μ_k - 1} j!) * ∏_{i < k} (β_k - β_i)^{μ_i μ_k}`.
3. **Exponential-Polynomial Single-Node Jet Zero Estimate & Functional Linear Independence
   (`expPoly_jet_zero_estimate`, `expPoly_monomials_linearly_independent`)**:
   Whenever `β_0, ..., β_{m-1}` are pairwise distinct, exponential node weights `w_k ≠ 0` (`e^{β_k α}`),
   and `F(X) = ∑_{k=0}^{m-1} P_k(X) e^{β_k X}` (`deg P_k < μ_k`) has vanishing Taylor/Wronskian jet
   of order `N = ∑ μ_k`, every polynomial coefficient vanishes (`∀ k < m, PolyIsZero (P_k)`).
4. **Paranoid Negative Controls (`control_wronskian_colliding_exponents_zero`,
   `control_expPoly_order_minus_one_has_nonzero_solution`)**:
   Colliding exponents `β_0 = β_1` collapse the Wronskian determinant identically to `0`, and
   requiring only `N - 1` vanishing derivatives (`2` instead of `3` for `[(0, 2), (1, 1)]`) admits the
   non-zero exponential polynomial `e^X - (1 + X) e^{0 X}`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. Rational Arbitrary-Row Laplace Expansion, Transpose, Scaling & Cramer Uniqueness -/

/-- Matrix transpose on `Rat`. -/
def ratTranspose (B : Nat → Nat → Rat) : Nat → Nat → Rat :=
  fun i j => B j i

/-- `ratAltSign (a + b) = ratAltSign a * ratAltSign b`. -/
theorem ratAltSign_add (a b : Nat) : ratAltSign (a + b) = ratAltSign a * ratAltSign b := by
  induction b with
  | zero =>
    have h0 : ratAltSign 0 = 1 := rfl
    rw [Nat.add_zero, h0]
    grind
  | succ k ih =>
    rw [Nat.add_succ, ratAltSign_succ, ratAltSign_succ, ih]
    grind

/-- Double sum swap for `finSum` over `Rat`. -/
theorem finSum_comm (m n : Nat) (f : Nat → Nat → Rat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero, finSum_const_zero]
  | succ r ihr =>
    simp only [finSum_succ, ihr, ← finSum_add]

/-- Right distributivity of scalar multiplication across `finSum`. -/
theorem finSum_mul_const (n : Nat) (a : Rat) (f : Nat → Rat) :
    finSum n (fun j => f j * a) = finSum n f * a := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum_succ, ih]
    grind

/-- Move row `r` to row `0` in a rational matrix. -/
def ratMoveRowToTop (B : Nat → Nat → Rat) (r : Nat) : Nat → Nat → Rat
  | 0, j => B r j
  | i + 1, j => B (skipIdx r i) j

/-- Moving row `r` (`r < n + 1`) to row `0` multiplies `ratDet (n + 1)` by `ratAltSign r`. -/
theorem ratDet_moveRowToTop :
    ∀ (n r : Nat), r < n + 1 → ∀ (B : Nat → Nat → Rat),
      ratDet (n + 1) (ratMoveRowToTop B r) = ratAltSign r * ratDet (n + 1) B
  | n, 0, _, B => by
    have ha0 : ratAltSign 0 = 1 := rfl
    rw [ha0]
    have h1 : (1 : Rat) * ratDet (n + 1) B = ratDet (n + 1) B := by grind
    rw [h1]
    refine ratDet_congr (n + 1) ?_
    intro i _ j _
    cases i with
    | zero => rfl
    | succ k => simp [ratMoveRowToTop, skipIdx_zero]
  | 0, _ + 1, hr, _ => by omega
  | m + 1, r + 1, _, B => by
    have hstep : ratDet (m + 2) (ratMoveRowToTop B (r + 1)) =
        ratDet (m + 2) (ratMoveRowToTop (ratSwapAdjRows B r) r) := by
      refine ratDet_congr (m + 2) ?_
      intro i _ j _
      cases i with
      | zero =>
        simp only [ratMoveRowToTop, ratSwapAdjRows, beq_self_eq_true, ↓reduceIte]
      | succ k =>
        simp only [ratMoveRowToTop, ratSwapAdjRows, skipIdx]
        by_cases hkr : k < r
        · have hkr1 : k < r + 1 := by omega
          have hb1 : (k == r) = false := by
            cases h : (k == r)
            · rfl
            · have := eq_of_beq h; omega
          have hb2 : (k == r + 1) = false := by
            cases h : (k == r + 1)
            · rfl
            · have := eq_of_beq h; omega
          simp [hkr, hkr1, hb1, hb2]
        · by_cases hkeq : k = r
          · subst hkeq
            have hlt1 : k < k + 1 := Nat.lt_succ_self k
            have hnlt : ¬ (k < k) := Nat.lt_irrefl k
            have hb1 : (k + 1 == k) = false := by
              cases h : (k + 1 == k)
              · rfl
              · have := eq_of_beq h; omega
            simp [hlt1, hnlt, hb1]
          · have hn1 : ¬ (k < r) := by omega
            have hn2 : ¬ (k < r + 1) := by omega
            have hb1 : (k + 1 == r) = false := by
              cases h : (k + 1 == r)
              · rfl
              · have := eq_of_beq h; omega
            have hb2 : (k + 1 == r + 1) = false := by
              cases h : (k + 1 == r + 1)
              · rfl
              · have := eq_of_beq h; omega
            simp [hn1, hn2, hb1, hb2]
    rw [hstep, ratDet_moveRowToTop (m + 1) r (by omega) (ratSwapAdjRows B r),
        ratDet_swapAdjRows m r (by omega) B, ratAltSign_succ]
    grind

/-- **Arbitrary-Row Rational Laplace Expansion (`ratDet_expandRow`)**. -/
theorem ratDet_expandRow (n r : Nat) (hr : r < n + 1) (B : Nat → Nat → Rat) :
    ratDet (n + 1) B =
      finSum (n + 1) (fun c => ratAltSign (r + c) * B r c * ratDet n (ratSubMatrix B r c)) := by
  have hm := ratDet_moveRowToTop n r hr B
  have hsq := ratAltSign_sq r
  have hmul : ratDet (n + 1) B = ratAltSign r * ratDet (n + 1) (ratMoveRowToTop B r) := by
    calc ratDet (n + 1) B = (ratAltSign r * ratAltSign r) * ratDet (n + 1) B := by rw [hsq]; grind
      _ = ratAltSign r * (ratAltSign r * ratDet (n + 1) B) := by grind
      _ = ratAltSign r * ratDet (n + 1) (ratMoveRowToTop B r) := by rw [← hm]
  rw [hmul]
  change ratAltSign r * finSum (n + 1) (fun c =>
    ratAltSign c * (ratMoveRowToTop B r) 0 c * ratDet n (ratSubMatrix (ratMoveRowToTop B r) 0 c)) = _
  rw [← finSum_const_mul]
  refine finSum_congr (n + 1) ?_
  intro c _
  have h0 : (ratMoveRowToTop B r) 0 c = B r c := rfl
  have hsub : ratSubMatrix (ratMoveRowToTop B r) 0 c = ratSubMatrix B r c := rfl
  rw [h0, hsub, ratAltSign_add]
  grind

/-- **Transpose Invariance of `ratDet` (`ratDet_transpose`)**. -/
theorem ratDet_transpose :
    ∀ (L : Nat) (B : Nat → Nat → Rat),
      ratDet L (ratTranspose B) = ratDet L B
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, B => by
    change finSum (m + 2) (fun r =>
        ratAltSign r * B r 0 * ratDet (m + 1) (ratSubMatrix (ratTranspose B) 0 r)) =
      finSum (m + 2) (fun c =>
        ratAltSign c * B 0 c * ratDet (m + 1) (ratSubMatrix B 0 c))
    rw [finSum_succ_left (m + 1), finSum_succ_left (m + 1)]
    have h00 : ratDet (m + 1) (ratSubMatrix (ratTranspose B) 0 0) =
        ratDet (m + 1) (ratSubMatrix B 0 0) := by
      have htr : ratSubMatrix (ratTranspose B) 0 0 = ratTranspose (ratSubMatrix B 0 0) := rfl
      rw [htr, ratDet_transpose (m + 1) (ratSubMatrix B 0 0)]
    rw [h00]
    have hlhs :
        finSum (m + 1) (fun r =>
          ratAltSign (r + 1) * B (r + 1) 0 * ratDet (m + 1) (ratSubMatrix (ratTranspose B) 0 (r + 1))) =
        finSum (m + 1) (fun r =>
          finSum (m + 1) (fun c =>
            ratAltSign (r + 1) * ratAltSign c * B (r + 1) 0 * B 0 (c + 1) *
              ratDet m (ratSubMatrix (ratSubMatrix B 0 (c + 1)) r 0))) := by
      refine finSum_congr (m + 1) ?_
      intro r _
      have htr : ratSubMatrix (ratTranspose B) 0 (r + 1) = ratTranspose (ratSubMatrix B (r + 1) 0) := rfl
      rw [htr, ratDet_transpose (m + 1) (ratSubMatrix B (r + 1) 0)]
      change ratAltSign (r + 1) * B (r + 1) 0 *
        finSum (m + 1) (fun c =>
          ratAltSign c * (ratSubMatrix B (r + 1) 0) 0 c *
            ratDet m (ratSubMatrix (ratSubMatrix B (r + 1) 0) 0 c)) = _
      rw [← finSum_const_mul]
      refine finSum_congr (m + 1) ?_
      intro c _
      have he0 : (ratSubMatrix B (r + 1) 0) 0 c = B 0 (c + 1) := by simp [ratSubMatrix, skipIdx]
      have hss : ratDet m (ratSubMatrix (ratSubMatrix B (r + 1) 0) 0 c) =
          ratDet m (ratSubMatrix (ratSubMatrix B 0 (c + 1)) r 0) := by
        refine ratDet_congr m ?_
        intro i _ j _
        unfold ratSubMatrix
        rw [skipIdx_comm (c₁ := 0) (c₂ := r) (Nat.zero_le r) i,
            skipIdx_comm (c₁ := 0) (c₂ := c) (Nat.zero_le c) j]
      rw [he0, hss]
      grind
    have hrhs :
        finSum (m + 1) (fun c =>
          ratAltSign (c + 1) * B 0 (c + 1) * ratDet (m + 1) (ratSubMatrix B 0 (c + 1))) =
        finSum (m + 1) (fun r =>
          finSum (m + 1) (fun c =>
            ratAltSign (r + 1) * ratAltSign c * B (r + 1) 0 * B 0 (c + 1) *
              ratDet m (ratSubMatrix (ratSubMatrix B 0 (c + 1)) r 0))) := by
      rw [finSum_comm (m + 1) (m + 1)]
      refine finSum_congr (m + 1) ?_
      intro c _
      rw [← ratDet_transpose (m + 1) (ratSubMatrix B 0 (c + 1))]
      change ratAltSign (c + 1) * B 0 (c + 1) *
        finSum (m + 1) (fun r =>
          ratAltSign r * (ratTranspose (ratSubMatrix B 0 (c + 1))) 0 r *
            ratDet m (ratSubMatrix (ratTranspose (ratSubMatrix B 0 (c + 1))) 0 r)) = _
      rw [← finSum_const_mul]
      refine finSum_congr (m + 1) ?_
      intro r _
      have he0 : (ratTranspose (ratSubMatrix B 0 (c + 1))) 0 r = B (r + 1) 0 := by
        simp [ratTranspose, ratSubMatrix, skipIdx]
      have htr : ratSubMatrix (ratTranspose (ratSubMatrix B 0 (c + 1))) 0 r =
          ratTranspose (ratSubMatrix (ratSubMatrix B 0 (c + 1)) r 0) := rfl
      rw [he0, htr, ratDet_transpose m (ratSubMatrix (ratSubMatrix B 0 (c + 1)) r 0),
          ratAltSign_succ r, ratAltSign_succ c]
      grind
    rw [hlhs, hrhs]

/-- Row-scaling of `ratDet`: multiplying row `i` by `s i` scales `ratDet L B` by `ratFinProd L s`. -/
theorem ratDet_rowScale :
    ∀ (L : Nat) (s : Nat → Rat) (B : Nat → Nat → Rat),
      ratDet L (fun i j => s i * B i j) = ratFinProd L s * ratDet L B
  | 0, _, _ => by simp [ratDet, ratFinProd]
  | n + 1, s, B => by
    change finSum (n + 1) (fun c =>
        ratAltSign c * (s 0 * B 0 c) * ratDet n (ratSubMatrix (fun i j => s i * B i j) 0 c)) =
      ratFinProd (n + 1) s *
        finSum (n + 1) (fun c => ratAltSign c * B 0 c * ratDet n (ratSubMatrix B 0 c))
    rw [ratFinProd_succ_left n s, ← finSum_const_mul]
    refine finSum_congr (n + 1) ?_
    intro c _
    have hsub : ratSubMatrix (fun i j => s i * B i j) 0 c =
        (fun i j => s (i + 1) * (ratSubMatrix B 0 c) i j) := rfl
    rw [hsub, ratDet_rowScale n (fun i => s (i + 1)) (ratSubMatrix B 0 c)]
    grind

/-- Column-scaling of `ratDet`: multiplying column `j` by `s j` scales `ratDet L B` by `ratFinProd L s`. -/
theorem ratDet_colScale (L : Nat) (s : Nat → Rat) (B : Nat → Nat → Rat) :
    ratDet L (fun i j => s j * B i j) = ratFinProd L s * ratDet L B := by
  rw [← ratDet_transpose L (fun i j => s j * B i j)]
  have htr : ratTranspose (fun i j => s j * B i j) = (fun i j => s i * (ratTranspose B) i j) := rfl
  rw [htr, ratDet_rowScale L s (ratTranspose B), ratDet_transpose L B]

/-- Rational cofactor and adjugate. -/
def ratCofactor (n : Nat) (B : Nat → Nat → Rat) (r c : Nat) : Rat :=
  ratAltSign (r + c) * ratDet n (ratSubMatrix B r c)

/-- Classical rational adjugate `adj(B)_{i, j} = cofactor(B)_{j, i}`. -/
def ratAdjugate (n : Nat) (B : Nat → Nat → Rat) (i j : Nat) : Rat :=
  ratCofactor n B j i

/-- Right rational adjugate identity: `B * adj(B) = det(B) * I`. -/
theorem ratMul_ratAdjugate_right (n : Nat) (B : Nat → Nat → Rat)
    {r₁ r₂ : Nat} (hr₁ : r₁ < n + 1) (hr₂ : r₂ < n + 1) :
    finSum (n + 1) (fun c => B r₁ c * ratAdjugate n B c r₂) =
      if r₁ = r₂ then ratDet (n + 1) B else 0 := by
  by_cases heq : r₁ = r₂
  · subst heq
    simp only [↓reduceIte]
    rw [ratDet_expandRow n r₁ hr₁ B]
    refine finSum_congr (n + 1) ?_
    intro c _
    unfold ratAdjugate ratCofactor
    grind
  · simp only [heq, ↓reduceIte]
    let B' : Nat → Nat → Rat := fun i j => if i == r₂ then B r₁ j else B i j
    have hexp := ratDet_expandRow n r₂ hr₂ B'
    have hdet0 : ratDet (n + 1) B' = 0 := by
      by_cases hlt : r₁ < r₂
      · refine ratDet_zero_of_eq_rows (n + 1) (r₂ - r₁ - 1) r₁ B' (by omega) ?_
        intro j _
        have hidx : r₁ + (r₂ - r₁ - 1) + 1 = r₂ := by omega
        rw [hidx]; unfold B'
        have hb1 : (r₁ == r₂) = false := by
          cases h : (r₁ == r₂)
          · rfl
          · exfalso; exact heq (eq_of_beq h)
        simp [hb1]
      · refine ratDet_zero_of_eq_rows (n + 1) (r₁ - r₂ - 1) r₂ B' (by omega) ?_
        intro j _
        have hidx : r₂ + (r₁ - r₂ - 1) + 1 = r₁ := by omega
        rw [hidx]; unfold B'
        have hb1 : (r₁ == r₂) = false := by
          cases h : (r₁ == r₂)
          · rfl
          · exfalso; exact heq (eq_of_beq h)
        simp [hb1]
    rw [hdet0] at hexp
    rw [hexp]
    refine finSum_congr (n + 1) ?_
    intro c _
    have hrow : B' r₂ c = B r₁ c := by unfold B'; simp
    have hsub : ratDet n (ratSubMatrix B' r₂ c) = ratDet n (ratSubMatrix B r₂ c) := by
      refine ratDet_congr n ?_
      intro i _ j _
      unfold ratSubMatrix B' skipIdx
      have hne : ((if i < r₂ then i else i + 1) == r₂) = false := by
        cases h : ((if i < r₂ then i else i + 1) == r₂)
        · rfl
        · have he := eq_of_beq h; split at he <;> omega
      rw [hne]; rfl
    rw [hrow, hsub]
    unfold ratAdjugate ratCofactor
    grind

/-- Left rational adjugate identity: `adj(B) * B = det(B) * I`. -/
theorem ratAdjugate_mul_left (n : Nat) (B : Nat → Nat → Rat)
    {c₁ c₂ : Nat} (hc₁ : c₁ < n + 1) (hc₂ : c₂ < n + 1) :
    finSum (n + 1) (fun r => ratAdjugate n B c₁ r * B r c₂) =
      if c₁ = c₂ then ratDet (n + 1) B else 0 := by
  have htr := ratMul_ratAdjugate_right n (ratTranspose B) hc₂ hc₁
  rw [ratDet_transpose (n + 1) B] at htr
  have hsum_eq :
      finSum (n + 1) (fun r => ratAdjugate n B c₁ r * B r c₂) =
      finSum (n + 1) (fun r => (ratTranspose B) c₂ r * ratAdjugate n (ratTranspose B) r c₁) := by
    refine finSum_congr (n + 1) ?_
    intro r _
    unfold ratAdjugate ratCofactor ratTranspose
    have hsub : ratSubMatrix (fun i j => B j i) c₁ r = ratTranspose (ratSubMatrix B r c₁) := rfl
    rw [hsub, ratDet_transpose n (ratSubMatrix B r c₁), Nat.add_comm c₁ r]
    grind
  rw [hsum_eq, htr]
  by_cases h : c₁ = c₂
  · subst h; simp
  · have h2 : c₂ ≠ c₁ := fun h' => h h'.symm
    simp [h, h2]

/-- **Cramer Homogeneous Kernel Triviality (`ratCramer_unique_zero`)**:
If `ratDet N B ≠ 0` and `∀ i < N, ∑_{j < N} B_{i, j} v_j = 0`, then `∀ j < N, v_j = 0`. -/
theorem ratCramer_unique_zero :
    ∀ (N : Nat) {B : Nat → Nat → Rat} {v : Nat → Rat},
      ratDet N B ≠ 0 →
      (∀ i < N, finSum N (fun j => B i j * v j) = 0) →
      ∀ j < N, v j = 0
  | 0, _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, B, v, hdet, hker, j₀, hj₀ => by
    have lhs0 : finSum (n + 1) (fun i =>
        ratAdjugate n B j₀ i * finSum (n + 1) (fun j => B i j * v j)) = 0 := by
      have hz : finSum (n + 1) (fun i =>
          ratAdjugate n B j₀ i * finSum (n + 1) (fun j => B i j * v j)) =
          finSum (n + 1) (fun _ => 0) := by
        refine finSum_congr (n + 1) ?_
        intro i hi
        rw [hker i hi]
        grind
      rw [hz, finSum_const_zero]
    have hswap : finSum (n + 1) (fun i =>
        ratAdjugate n B j₀ i * finSum (n + 1) (fun j => B i j * v j)) =
        finSum (n + 1) (fun j =>
          finSum (n + 1) (fun i => ratAdjugate n B j₀ i * B i j) * v j) := by
      have hp : finSum (n + 1) (fun i =>
          ratAdjugate n B j₀ i * finSum (n + 1) (fun j => B i j * v j)) =
          finSum (n + 1) (fun i =>
            finSum (n + 1) (fun j => (ratAdjugate n B j₀ i * B i j) * v j)) := by
        refine finSum_congr (n + 1) ?_
        intro i _
        rw [← finSum_const_mul]
        refine finSum_congr (n + 1) ?_
        intro j _
        grind
      rw [hp, finSum_comm (n + 1) (n + 1)]
      refine finSum_congr (n + 1) ?_
      intro j _
      rw [finSum_mul_const]
    rw [hswap] at lhs0
    -- Collapse inner adjugate sum to `if j₀ = j then det B else 0`!
    have hpoint : ∀ m : Nat, m ≤ n + 1 →
        finSum m (fun j => finSum (n + 1) (fun i => ratAdjugate n B j₀ i * B i j) * v j) =
          if j₀ < m then ratDet (n + 1) B * v j₀ else 0 := by
      intro m hm
      induction m with
      | zero => simp [finSum]
      | succ k ih =>
        rw [finSum_succ, ih (by omega), ratAdjugate_mul_left n B hj₀ (by omega)]
        by_cases hjk : j₀ = k
        · subst hjk
          have hnlt : ¬ (j₀ < j₀) := Nat.lt_irrefl j₀
          have hlt1 : j₀ < j₀ + 1 := Nat.lt_succ_self j₀
          simp [hnlt, hlt1]
          grind
        · by_cases hlt : j₀ < k
          · have hlt1 : j₀ < k + 1 := by omega
            simp [hjk, hlt, hlt1]; grind
          · have hn1 : ¬ (j₀ < k + 1) := by omega
            simp [hjk, hlt, hn1]; grind
    rw [hpoint (n + 1) (Nat.le_refl _)] at lhs0
    simp only [hj₀, ↓reduceIte] at lhs0
    -- Since `ratDet (n + 1) B ≠ 0`, multiply by `(ratDet (n + 1) B)⁻¹`!
    have hc := Rat.inv_mul_cancel (ratDet (n + 1) B) hdet
    calc v j₀ = 1 * v j₀ := by grind
      _ = ((ratDet (n + 1) B)⁻¹ * ratDet (n + 1) B) * v j₀ := by rw [hc]
      _ = (ratDet (n + 1) B)⁻¹ * (ratDet (n + 1) B * v j₀) := by grind
      _ = 0 := by rw [lhs0]; grind

/-! ### 2. Confluent Vandermonde & Exponential-Polynomial Wronskian Closed-Form Determinants -/

/-- Monomial `X^t` in `ℚ[X]` (`polyPow [0, 1] t`). -/
def monomialRat (t : Nat) : List Rat :=
  polyPow [0, 1] t

/-- `polyEval (monomialRat t) x = ratPow x t`. -/
theorem polyEval_monomialRat :
    ∀ (t : Nat) (x : Rat), polyEval (monomialRat t) x = ratPow x t
  | 0, _ => by simp [monomialRat, polyPow, polyEval_cons, polyEval_nil, ratPow_zero]; grind
  | k + 1, x => by
    unfold monomialRat
    rw [polyPow_succ, polyEval_mul]
    change polyEval [0, 1] x * polyEval (monomialRat k) x = ratPow x (k + 1)
    rw [polyEval_monomialRat k x, ratPow_succ]
    simp only [polyEval_cons, polyEval_nil]
    grind

/-- Exact coefficient of `monomialRat t` at degree `k`: `1` if `k = t`, else `0`. -/
theorem polyCoeff_monomialRat :
    ∀ (t k : Nat), polyCoeff (monomialRat t) k = if k == t then 1 else 0
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | t + 1, 0 => by
    change polyCoeff (polyMul [0, 1] (monomialRat t)) 0 = 0
    rw [polyCoeff_mul_linear_zero]
    grind
  | t + 1, k + 1 => by
    change polyCoeff (polyMul [0, 1] (monomialRat t)) (k + 1) = if (k + 1 == t + 1) = true then 1 else 0
    have hshift : ∀ S : List Rat, polyCoeff (polyMul [0, 1] S) (k + 1) = polyCoeff S k := by
      intro S
      rw [polyCoeff_mul_linear_succ]
      grind
    rw [hshift (monomialRat t), polyCoeff_monomialRat t k]
    by_cases h : k = t
    · subst h; simp
    · have hb1 : (k + 1 == t + 1) = false := by
        cases hc : (k + 1 == t + 1)
        · rfl
        · exfalso; exact h (by have := eq_of_beq hc; omega)
      have hb2 : (k == t) = false := by
        cases hc : (k == t)
        · rfl
        · exfalso; exact h (eq_of_beq hc)
      rw [hb1, hb2]

/-- Linearity of `hasseEval` over `polyAdd`. -/
theorem hasseEval_add (P Q : List Rat) (α : Rat) (j : Nat) :
    hasseEval (polyAdd P Q) α j = hasseEval P α j + hasseEval Q α j := by
  unfold hasseEval
  rw [(taylorShift_add P Q α) j, polyCoeff_add]

/-- Linearity of `hasseEval` over `polyScale`. -/
theorem hasseEval_scale (c : Rat) (P : List Rat) (α : Rat) (j : Nat) :
    hasseEval (polyScale c P) α j = c * hasseEval P α j := by
  unfold hasseEval
  rw [(taylorShift_scale c P α) j, polyCoeff_scale]

/-- Decomposes `(List.range n).map f` into `∑_{t < n} f(t) X^t` under `hasseEval`. -/
theorem hasseEval_map_range :
    ∀ (n : Nat) (f : Nat → Rat) (α : Rat) (j : Nat),
      hasseEval ((List.range n).map f) α j =
        finSum n (fun t => f t * hasseEval (monomialRat t) α j)
  | 0, _, _, _ => by
    simp only [List.range_zero, List.map_nil, finSum_zero]
    rfl
  | m + 1, f, α, j => by
    -- Express `(List.range (m + 1)).map f` as `polyAdd [f 0] (polyMul [0, 1] ((List.range m).map (f ∘ succ)))`!
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, finSum_succ_left m]
    have hcons_eq : PolyEq (f 0 :: (List.range m).map (f ∘ Nat.succ))
        (polyAdd [f 0] (polyMul [0, 1] ((List.range m).map (f ∘ Nat.succ)))) := by
      intro k
      cases k with
      | zero =>
        rw [polyCoeff_add, polyCoeff_mul_linear_zero]
        simp only [polyCoeff_cons_zero]
        grind
      | succ r =>
        rw [polyCoeff_add, polyCoeff_mul_linear_succ]
        simp only [polyCoeff_cons_succ, polyCoeff_nil]
        grind
    have hts_congr : ∀ {A B : List Rat}, PolyEq A B → ∀ k : Nat, hasseEval A α k = hasseEval B α k := by
      -- Prove PolyEq preserves taylorShift!
      have haux : ∀ (A : List Rat) {B : List Rat}, PolyEq A B → PolyEq (taylorShift A α) (taylorShift B α) := by
        intro A
        induction A with
        | nil =>
          intro B hAB
          have hB : ∀ (R : List Rat), (∀ k, 0 = polyCoeff R k) → PolyEq [] R → PolyEq [] (taylorShift R α) := by
            intro R
            induction R with
            | nil => intros; exact polyEq_refl []
            | cons r rs ihr =>
              intro h0 _ k
              have hr0 : r = 0 := (h0 0).symm
              subst hr0
              have hrs : PolyEq [] (taylorShift rs α) :=
                ihr (fun m => h0 (m + 1)) (fun m => h0 (m + 1))
              rw [taylorShift_cons, polyCoeff_add]
              have hm0 := polyMul_congr (polyEq_refl [α, 1]) (polyEq_symm hrs) k
              rw [hm0, polyCoeff_mul_linear_nil]
              cases k <;> simp [polyCoeff] <;> grind <;> grind
          exact hB B hAB hAB
        | cons a as iha =>
          intro B hAB
          cases B with
          | nil =>
            exact polyEq_symm (by
              have ha0 : a = 0 := hAB 0
              subst ha0
              intro k
              have has_eq : PolyEq as [] := fun m => hAB (m + 1)
              have has0 : PolyEq (taylorShift as α) [] := iha has_eq
              rw [taylorShift_cons, polyCoeff_add]
              have hm0 := polyMul_congr (polyEq_refl [α, 1]) has0 k
              rw [hm0, polyCoeff_mul_linear_nil]
              cases k <;> simp [polyCoeff] <;> grind)
          | cons b bs =>
            have hab : a = b := hAB 0
            subst hab
            intro k
            rw [taylorShift_cons, taylorShift_cons]
            exact (polyAdd_congr (polyEq_refl [a])
              (polyMul_congr (polyEq_refl [α, 1]) (iha (fun m => hAB (m + 1))))) k
      intro A B hAB k
      exact haux A hAB k
    rw [hts_congr hcons_eq j, hasseEval_add]
    have h0_clean : hasseEval [f 0] α j = f 0 * hasseEval (monomialRat 0) α j := by
      have heq0 : PolyEq [f 0] (polyScale (f 0) [1]) := by
        intro k; cases k with
        | zero => change f 0 = f 0 * 1; grind
        | succ _ => rfl
      rw [hts_congr heq0 j, hasseEval_scale]
      rfl
    rw [h0_clean]
    -- Now handle `hasseEval (polyMul [0, 1] S) α j` vs `finSum m (fun t => f (t+1) * hasseEval (monomialRat (t+1)) α j)`!
    let S := (List.range m).map (f ∘ Nat.succ)
    have hmul_x : ∀ (R : List Rat),
        hasseEval (polyMul [0, 1] R) α j =
          α * hasseEval R α j + (if 1 ≤ j then hasseEval R α (j - 1) else 0) := by
      intro R
      rw [hasseEval_mul]
      have hx0 : hasseEval [0, (1 : Rat)] α 0 = α := by
        rw [hasseEval_zero]; simp [polyEval_cons, polyEval_nil]; grind
      have hx1 : hasseEval [0, (1 : Rat)] α 1 = 1 := by
        unfold hasseEval
        rw [(taylorShift_linear 0 α) 1]
        rfl
      have hx_hi : ∀ i : Nat, 2 ≤ i → hasseEval [0, (1 : Rat)] α i = 0 := by
        intro i hi
        unfold hasseEval
        rw [(taylorShift_linear 0 α) i]
        exact polyCoeff_eq_zero_of_length_le [0 + α, 1] (by simp; omega)
      cases j with
      | zero =>
        simp only [finSum_succ, finSum_zero, Nat.sub_zero, hx0]
        simp
        grind
      | succ r =>
        rw [finSum_succ_left (r + 1), finSum_succ_left r]
        have htail0 :
            finSum r (fun i =>
              hasseEval [0, 1] α (i + 1 + 1) * hasseEval R α (r + 1 - (i + 1 + 1))) = 0 := by
          have hz :
              finSum r (fun i =>
                hasseEval [0, 1] α (i + 1 + 1) * hasseEval R α (r + 1 - (i + 1 + 1))) =
              finSum r (fun _ => 0) := by
            refine finSum_congr r ?_
            intro i _
            rw [hx_hi (i + 1 + 1) (by omega)]
            grind
          rw [hz, finSum_const_zero]
        change hasseEval [0, 1] α 0 * hasseEval R α (r + 1 - 0) +
          (hasseEval [0, 1] α 1 * hasseEval R α (r + 1 - 1) +
            finSum r (fun i =>
              hasseEval [0, 1] α (i + 1 + 1) * hasseEval R α (r + 1 - (i + 1 + 1)))) = _
        rw [hx0, hx1, htail0]
        have hs1 : r + 1 - 0 = r + 1 := rfl
        have hs2 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
        have hge1 : 1 ≤ r + 1 := by omega
        simp only [hs1, hs2, hge1, ↓reduceIte]
        grind
    rw [hmul_x S]
    have ih1 := hasseEval_map_range m (f ∘ Nat.succ) α j
    have htail_eq :
        α * hasseEval S α j + (if 1 ≤ j then hasseEval S α (j - 1) else 0) =
        finSum m (fun t => f (t + 1) * hasseEval (monomialRat (t + 1)) α j) := by
      have hrhs_each :
          finSum m (fun t => f (t + 1) * hasseEval (monomialRat (t + 1)) α j) =
          finSum m (fun t =>
            f (t + 1) * (α * hasseEval (monomialRat t) α j +
              (if 1 ≤ j then hasseEval (monomialRat t) α (j - 1) else 0))) := by
        refine finSum_congr m ?_
        intro t _
        have hm_succ : monomialRat (t + 1) = polyMul [0, 1] (monomialRat t) := rfl
        rw [hm_succ, hmul_x (monomialRat t)]
      rw [hrhs_each]
      by_cases hj1 : 1 ≤ j
      · have ih2 := hasseEval_map_range m (f ∘ Nat.succ) α (j - 1)
        simp only [hj1, ↓reduceIte]
        change α * hasseEval ((List.range m).map (f ∘ Nat.succ)) α j +
            hasseEval ((List.range m).map (f ∘ Nat.succ)) α (j - 1) = _
        rw [ih1, ih2, ← finSum_const_mul, ← finSum_add]
        refine finSum_congr m ?_
        intro t _
        simp only [Function.comp_apply]
        grind
      · simp only [hj1, ↓reduceIte]
        have hadd0 : α * hasseEval ((List.range m).map (f ∘ Nat.succ)) α j + 0 =
            α * hasseEval ((List.range m).map (f ∘ Nat.succ)) α j := by grind
        change α * hasseEval ((List.range m).map (f ∘ Nat.succ)) α j + 0 = _
        rw [hadd0, ih1, ← finSum_const_mul]
        refine finSum_congr m ?_
        intro t _
        simp only [Function.comp_apply]
        grind
    rw [htail_eq]

/-- Exact binomial formula for `hasseEval (monomialRat t) β j`:
`if t < j then 0 else ((certBinom t j : Nat) : Rat) * ratPow β (t - j)`. -/
theorem hasseEval_monomialRat :
    ∀ (t : Nat) (β : Rat) (j : Nat),
      hasseEval (monomialRat t) β j =
        if t < j then 0 else ((certBinom t j : Nat) : Rat) * ratPow β (t - j)
  | 0, _, 0 => by
    rw [hasseEval_zero, polyEval_monomialRat]
    simp [certBinom, ratPow_zero]
  | 0, β, k + 1 => by
    unfold hasseEval monomialRat polyPow
    rw [(taylorShift_const 1 β) (k + 1)]
    have hlt : 0 < k + 1 := Nat.succ_pos k
    simp [polyCoeff, hlt]
  | t + 1, β, 0 => by
    rw [hasseEval_zero, polyEval_monomialRat]
    simp [certBinom]
  | t + 1, β, k + 1 => by
    have hm_succ : monomialRat (t + 1) = polyMul [0, 1] (monomialRat t) := rfl
    rw [hm_succ, hasseEval_mul]
    rw [finSum_succ_left (k + 1), finSum_succ_left k]
    have hx0 : hasseEval [0, (1 : Rat)] β 0 = β := by
      rw [hasseEval_zero]; simp [polyEval_cons, polyEval_nil]; grind
    have hx1 : hasseEval [0, (1 : Rat)] β 1 = 1 := by
      unfold hasseEval; rw [(taylorShift_linear 0 β) 1]; rfl
    have htail0 :
        finSum k (fun i =>
          hasseEval [0, 1] β (i + 1 + 1) * hasseEval (monomialRat t) β (k + 1 - (i + 1 + 1))) = 0 := by
      have hz :
          finSum k (fun i =>
            hasseEval [0, 1] β (i + 1 + 1) * hasseEval (monomialRat t) β (k + 1 - (i + 1 + 1))) =
          finSum k (fun _ => 0) := by
        refine finSum_congr k ?_
        intro i _
        have hxi : hasseEval [0, (1 : Rat)] β (i + 1 + 1) = 0 := by
          unfold hasseEval
          rw [(taylorShift_linear 0 β) (i + 1 + 1)]
          exact polyCoeff_eq_zero_of_length_le [0 + β, 1] (by simp)
        rw [hxi]; grind
      rw [hz, finSum_const_zero]
    change hasseEval [0, 1] β 0 * hasseEval (monomialRat t) β (k + 1 - 0) +
      (hasseEval [0, 1] β 1 * hasseEval (monomialRat t) β (k + 1 - 1) +
        finSum k (fun i =>
          hasseEval [0, 1] β (i + 1 + 1) * hasseEval (monomialRat t) β (k + 1 - (i + 1 + 1)))) = _
    rw [hx0, hx1, htail0]
    have hs1 : k + 1 - 0 = k + 1 := rfl
    have hs2 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hs1, hs2, hasseEval_monomialRat t β (k + 1), hasseEval_monomialRat t β k]
    by_cases hlt1 : t + 1 < k + 1
    · have ha : t < k + 1 := by omega
      have hb : t < k := by omega
      simp [hlt1, ha, hb]; grind
    · by_cases heq : t = k
      · subst heq
        have ha : t < t + 1 := Nat.lt_succ_self t
        have hb : ¬ (t < t) := Nat.lt_irrefl t
        have hc : ¬ (t + 1 < t + 1) := Nat.lt_irrefl (t + 1)
        have hbin : certBinom (t + 1) (t + 1) = certBinom t t := by
          have hz_b : ∀ n d : Nat, certBinom n (n + 1 + d) = 0 := by
            intro n; induction n with
            | zero =>
              intro d
              have hd : 0 + 1 + d = d + 1 := by omega
              rw [hd]
              rfl
            | succ r ihr =>
              intro d
              have h1 : r + 1 + 1 + d = (r + 1 + d) + 1 := by omega
              rw [h1]
              simp only [certBinom]
              have h2 : r + 1 + d = r + 1 + d := rfl
              have h3 : (r + 1 + d) + 1 = r + 1 + (d + 1) := by omega
              rw [ihr d, h3, ihr (d + 1)]
          have hz0 := hz_b t 0
          rw [Nat.add_zero] at hz0
          simp [certBinom, hz0]
        simp only [ha, hb, hc, ↓reduceIte, Nat.sub_self, ratPow_zero, hbin]
        grind
      · have hgt : k < t := by omega
        have ha : ¬ (t < k + 1) := by omega
        have hb : ¬ (t < k) := by omega
        simp only [hlt1, ha, hb, ↓reduceIte]
        have hsub_succ : t - k = (t - (k + 1)) + 1 := by omega
        have hsub_same : t + 1 - (k + 1) = t - k := Nat.succ_sub_succ t k
        rw [hsub_same, hsub_succ, ratPow_succ]
        simp only [certBinom, Rat.natCast_add]
        grind

/-- Expand a single frequency block `(β, μ)` into its `μ` jet rows `[(β, 0), ..., (β, μ - 1)]`. -/
def expandBlock (β : Rat) (μ : Nat) : List (Rat × Nat) :=
  (List.range μ).map (fun j => (β, j))

/-- Expand a list of `(β_k, μ_k)` blocks into the flat list of `(β, j)` rows. -/
def expandBlocks : List (Rat × Nat) → List (Rat × Nat)
  | [] => []
  | (β, μ) :: rest => expandBlock β μ ++ expandBlocks rest

/-- Total multiplicity `N = ∑ μ_k` of `blocks`, equal to `(expandBlocks blocks).length`. -/
def totalBlockMult : List (Rat × Nat) → Nat
  | [] => 0
  | (_, μ) :: rest => μ + totalBlockMult rest

/-- `(expandBlocks blocks).length = totalBlockMult blocks`. -/
theorem expandBlocks_length :
    ∀ (blocks : List (Rat × Nat)), (expandBlocks blocks).length = totalBlockMult blocks
  | [] => rfl
  | (β, μ) :: rest => by
    simp [expandBlocks, expandBlock, totalBlockMult, expandBlocks_length rest]

/-- Transposed Hasse Confluent Vandermonde matrix: row `i` corresponds to `(β, j) = rows[i]`,
column `t` is `D^{(j)}(X^t)(β)`. -/
def confluentRowMat (rows : List (Rat × Nat)) (i t : Nat) : Rat :=
  let p := rows.getD i (0, 0)
  hasseEval (monomialRat t) p.1 p.2

/-- Standard column-oriented Hasse Confluent Vandermonde matrix (columns `(β, j)`, rows `t`). -/
def confluentVandermondeMat (blocks : List (Rat × Nat)) : Nat → Nat → Rat :=
  ratTranspose (confluentRowMat (expandBlocks blocks))

/-- Classical Differential Wronskian matrix at `X = 0` for `{X^j e^{β_k X} : 0 ≤ j < μ_k}`:
entry `(t, col)` is `j! * C(t, j) * β^{t - j} = j! * D^{(j)}(X^t)(β)`. -/
def expPolyWronskianMat (blocks : List (Rat × Nat)) (t col : Nat) : Rat :=
  let rows := expandBlocks blocks
  let p := rows.getD col (0, 0)
  ((factNat p.2 : Nat) : Rat) * hasseEval (monomialRat t) p.1 p.2

/-- Exact product of `(γ - β)^{μ * ν}` across `(γ, ν) ∈ rest` coupled with `(β, μ)`. -/
def crossBlockProd (β : Rat) (μ : Nat) : List (Rat × Nat) → Rat
  | [] => 1
  | (γ, ν) :: rest => ratPow (γ - β) (μ * ν) * crossBlockProd β μ rest

/-- Exact Confluent Vandermonde difference product `∏_{0 ≤ i < k < m} (β_k - β_i)^{μ_i μ_k}`. -/
def confluentProd : List (Rat × Nat) → Rat
  | [] => 1
  | (β, μ) :: rest => crossBlockProd β μ rest * confluentProd rest

/-- Block factorial factor `∏_{j=0}^{μ - 1} j!` for a single block of multiplicity `μ`. -/
def superFactRat : Nat → Rat
  | 0 => 1
  | μ + 1 => superFactRat μ * ((factNat μ : Nat) : Rat)

/-- Total Wronskian factorial prefactor `∏_{(β, μ) ∈ blocks} ∏_{j=0}^{μ - 1} j!`. -/
def blocksSuperFact : List (Rat × Nat) → Rat
  | [] => 1
  | (_, μ) :: rest => superFactRat μ * blocksSuperFact rest

/-- `crossBlockProd β 0 rest = 1`. -/
theorem crossBlockProd_zero (β : Rat) :
    ∀ (rest : List (Rat × Nat)), crossBlockProd β 0 rest = 1
  | [] => rfl
  | (_, _) :: rest => by
    simp only [crossBlockProd, Nat.zero_mul, ratPow_zero, crossBlockProd_zero β rest]
    grind

/-- `crossBlockProd β (μ + 1) rest = crossBlockProd β 1 rest * crossBlockProd β μ rest`. -/
theorem crossBlockProd_succ (β : Rat) (μ : Nat) :
    ∀ (rest : List (Rat × Nat)),
      crossBlockProd β (μ + 1) rest = crossBlockProd β 1 rest * crossBlockProd β μ rest
  | [] => by simp [crossBlockProd]
  | (γ, ν) :: rest => by
    simp only [crossBlockProd, Nat.one_mul]
    have hm : (μ + 1) * ν = ν + μ * ν := by rw [Nat.succ_mul]; omega
    rw [hm, ratPow_add, crossBlockProd_succ β μ rest]
    grind

/-- Monic nodal polynomial with multiplicities `∏_{(γ, ν) ∈ blocks} (X - γ)^ν`. -/
def multNodalPoly : List (Rat × Nat) → List Rat
  | [] => [1]
  | (γ, ν) :: rest => polyMul (polyPow [-γ, 1] ν) (multNodalPoly rest)

/-- Evaluation of `multNodalPoly blocks` at `x`: `∏_{(γ, ν) ∈ blocks} (x - γ)^ν`. -/
theorem polyEval_multNodalPoly :
    ∀ (blocks : List (Rat × Nat)) (x : Rat),
      polyEval (multNodalPoly blocks) x =
        listProd (blocks.map (fun p => ratPow (x - p.1) p.2))
  | [], _ => by simp [multNodalPoly, polyEval_cons, polyEval_nil, listProd_nil]; grind
  | (γ, ν) :: rest, x => by
    unfold multNodalPoly
    rw [polyEval_mul, polyEval_multNodalPoly rest x]
    have hpow : ∀ n : Nat, polyEval (polyPow [-γ, 1] n) x = ratPow (x - γ) n := by
      intro n; induction n with
      | zero => simp [polyPow, polyEval_cons, polyEval_nil, ratPow_zero]; grind
      | succ k ih =>
        rw [polyPow_succ, polyEval_mul, ih, ratPow_succ]
        simp [polyEval_cons, polyEval_nil]; grind
    rw [hpow ν]
    rfl

/-- `listProd (rest.map (fun p => ratPow (β - p.1) p.2))` relates to `crossBlockProd β 1 rest`
by `ratAltSign (totalBlockMult rest)`. -/
theorem listProd_neg_mult_diff (β : Rat) :
    ∀ (rest : List (Rat × Nat)),
      listProd (rest.map (fun p => ratPow (β - p.1) p.2)) =
        ratAltSign (totalBlockMult rest) * crossBlockProd β 1 rest
  | [] => by
    simp [listProd_nil, totalBlockMult, crossBlockProd]
    have ha0 : ratAltSign 0 = 1 := rfl
    rw [ha0]
  | (γ, ν) :: rest => by
    simp only [List.map_cons, listProd_cons, totalBlockMult, crossBlockProd, Nat.one_mul]
    rw [listProd_neg_mult_diff β rest, ratAltSign_add ν (totalBlockMult rest)]
    have hpow_neg : ∀ (k : Nat) (u : Rat), ratPow (-u) k = ratAltSign k * ratPow u k := by
      intro k u; induction k with
      | zero =>
        have ha0 : ratAltSign 0 = 1 := rfl
        rw [ratPow_zero, ratPow_zero, ha0]; grind
      | succ r ihr =>
        rw [ratPow_succ, ratPow_succ, ihr, ratAltSign_succ]
        grind
    have hneg : β - γ = -(γ - β) := by grind
    rw [hneg, hpow_neg ν (γ - β)]
    grind

/-- `multNodalPoly blocks` is monic of exact degree `totalBlockMult blocks`. -/
theorem multNodalPoly_monic_deg :
    ∀ (blocks : List (Rat × Nat)),
      HasExactDeg (multNodalPoly blocks) (totalBlockMult blocks) ∧
      polyCoeff (multNodalPoly blocks) (totalBlockMult blocks) = 1
  | [] => by
    refine ⟨⟨show (1 : Rat) ≠ 0 by decide, ?_⟩, rfl⟩
    intro k hk
    exact polyCoeff_eq_zero_of_length_le [1] (by simp; omega)
  | (γ, ν) :: rest => by
    rcases multNodalPoly_monic_deg rest with ⟨hd_rest, hmon_rest⟩
    have hd_pow := hasExactDeg_linear_pow γ ν
    have hmon_pow : ∀ n : Nat, polyCoeff (polyPow [-γ, 1] n) n = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        rw [polyPow_succ, polyCoeff_mul]
        rw [finSum_succ_left (k + 1), finSum_succ_left k]
        have htail0 :
            finSum k (fun i =>
              polyCoeff [-γ, 1] (i + 1 + 1) * polyCoeff (polyPow [-γ, 1] k) (k + 1 - (i + 1 + 1))) = 0 := by
          have hz :
              finSum k (fun i =>
                polyCoeff [-γ, 1] (i + 1 + 1) * polyCoeff (polyPow [-γ, 1] k) (k + 1 - (i + 1 + 1))) =
              finSum k (fun _ => 0) := by
            refine finSum_congr k ?_
            intro i _
            have h0 : polyCoeff [-γ, (1 : Rat)] (i + 1 + 1) = 0 :=
              polyCoeff_eq_zero_of_length_le [-γ, 1] (by simp)
            rw [h0]; grind
          rw [hz, finSum_const_zero]
        have htop0 : polyCoeff (polyPow [-γ, 1] k) (k + 1 - 0) = 0 :=
          (hasExactDeg_linear_pow γ k).2 (k + 1) (Nat.lt_succ_self k)
        have hs1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        change polyCoeff [-γ, 1] 0 * polyCoeff (polyPow [-γ, 1] k) (k + 1 - 0) +
          (polyCoeff [-γ, 1] 1 * polyCoeff (polyPow [-γ, 1] k) (k + 1 - 1) +
            finSum k (fun i =>
              polyCoeff [-γ, 1] (i + 1 + 1) * polyCoeff (polyPow [-γ, 1] k) (k + 1 - (i + 1 + 1)))) = 1
        rw [htop0, hs1, ih, htail0]
        change (-γ) * 0 + (1 * 1 + 0) = 1
        grind
    refine ⟨hasExactDeg_mul hd_pow hd_rest, ?_⟩
    unfold multNodalPoly totalBlockMult
    rw [polyCoeff_mul]
    let D := totalBlockMult rest
    have hpoint : ∀ n : Nat, n ≤ ν + D + 1 →
        finSum n (fun i =>
          polyCoeff (polyPow [-γ, 1] ν) i * polyCoeff (multNodalPoly rest) (ν + D - i)) =
        if ν < n then 1 else 0 := by
      intro n hn; induction n with
      | zero => simp [finSum]
      | succ m ihm =>
        rw [finSum_succ, ihm (by omega)]
        by_cases hlt : m < ν
        · have h0 : polyCoeff (multNodalPoly rest) (ν + D - m) = 0 := hd_rest.2 _ (by omega)
          have hn1 : ¬ (ν < m + 1) := by omega
          have hn0 : ¬ (ν < m) := by omega
          simp [hn1, hn0, h0]; grind
        · by_cases heq : m = ν
          · subst heq
            have h1 : m < m + 1 := Nat.lt_succ_self m
            have h0 : ¬ (m < m) := Nat.lt_irrefl m
            have hs : m + D - m = D := Nat.add_sub_cancel_left m D
            simp only [h1, h0, ↓reduceIte]
            rw [hs, hmon_pow m, hmon_rest]
            grind
          · have h0 : polyCoeff (polyPow [-γ, 1] ν) m = 0 := hd_pow.2 m (by omega)
            have h1 : ν < m + 1 := by omega
            have h2 : ν < m := by omega
            simp [h1, h2, h0]; grind
    change finSum (ν + D + 1) (fun i =>
      polyCoeff (polyPow [-γ, 1] ν) i * polyCoeff (multNodalPoly rest) (ν + D - i)) = 1
    rw [hpoint (ν + D + 1) (Nat.le_refl _)]
    have hlt : ν < ν + D + 1 := by omega
    simp [hlt]

/-- Exact Hasse derivative of `(X - α)^T`: vanishes for `k < T`, equals `1` at `k = T`. -/
theorem hasseEval_linear_pow_self (α : Rat) :
    ∀ (T k : Nat),
      hasseEval (polyPow [-α, 1] T) α k = if k == T then 1 else 0
  | 0, 0 => by rw [hasseEval_zero]; simp [polyPow, polyEval_cons, polyEval_nil]; grind
  | 0, _ + 1 => by
    unfold hasseEval polyPow
    rw [(taylorShift_const 1 α) (_ + 1)]
    rfl
  | T + 1, 0 => by
    rw [hasseEval_zero]
    simp only [polyPow_succ, polyEval_mul, polyEval_cons, polyEval_nil]
    grind
  | T + 1, k + 1 => by
    rw [polyPow_succ, hasseEval_mul]
    rw [finSum_succ_left (k + 1), finSum_succ_left k]
    have hx0 : hasseEval [-α, (1 : Rat)] α 0 = 0 := by
      rw [hasseEval_zero]; simp [polyEval_cons, polyEval_nil]; grind
    have hx1 : hasseEval [-α, (1 : Rat)] α 1 = 1 := by
      unfold hasseEval; rw [(taylorShift_linear (-α) α) 1]; rfl
    have htail0 :
        finSum k (fun i =>
          hasseEval [-α, 1] α (i + 1 + 1) *
            hasseEval (polyPow [-α, 1] T) α (k + 1 - (i + 1 + 1))) = 0 := by
      have hz :
          finSum k (fun i =>
            hasseEval [-α, 1] α (i + 1 + 1) *
              hasseEval (polyPow [-α, 1] T) α (k + 1 - (i + 1 + 1))) =
          finSum k (fun _ => 0) := by
        refine finSum_congr k ?_
        intro i _
        have hxi : hasseEval [-α, (1 : Rat)] α (i + 1 + 1) = 0 := by
          unfold hasseEval
          rw [(taylorShift_linear (-α) α) (i + 1 + 1)]
          exact polyCoeff_eq_zero_of_length_le [-α + α, 1] (by simp)
        rw [hxi]; grind
      rw [hz, finSum_const_zero]
    change hasseEval [-α, 1] α 0 * hasseEval (polyPow [-α, 1] T) α (k + 1 - 0) +
      (hasseEval [-α, 1] α 1 * hasseEval (polyPow [-α, 1] T) α (k + 1 - 1) +
        finSum k (fun i =>
          hasseEval [-α, 1] α (i + 1 + 1) *
            hasseEval (polyPow [-α, 1] T) α (k + 1 - (i + 1 + 1)))) = _
    rw [hx0, hx1, htail0]
    have hs : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hs, hasseEval_linear_pow_self α T k]
    have hbeq : (k + 1 == T + 1) = (k == T) := by
      by_cases h : k = T
      · subst h; simp
      · have hb1 : (k + 1 == T + 1) = false := by
          cases hc : (k + 1 == T + 1)
          · rfl
          · exfalso; exact h (by have := eq_of_beq hc; omega)
        have hb2 : (k == T) = false := by
          cases hc : (k == T)
          · rfl
          · exfalso; exact h (eq_of_beq hc)
        rw [hb1, hb2]
    rw [hbeq]
    grind

/-- `multNodalPoly blocks` vanishes to Hasse order `ν` at every `(γ, ν) ∈ blocks`. -/
theorem hasseEval_multNodalPoly_vanish :
    ∀ (blocks : List (Rat × Nat)) {γ : Rat} {ν : Nat},
      (γ, ν) ∈ blocks → ∀ j < ν, hasseEval (multNodalPoly blocks) γ j = 0
  | [], _, _, hmem, _, _ => nomatch hmem
  | (β, μ) :: rest, γ, ν, hmem, j, hj => by
    unfold multNodalPoly
    rw [hasseEval_mul]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hz : finSum (j + 1) (fun i =>
          hasseEval (polyPow [-γ, 1] ν) γ i * hasseEval (multNodalPoly rest) γ (j - i)) =
          finSum (j + 1) (fun _ => 0) := by
        refine finSum_congr (j + 1) ?_
        intro i hi
        rw [hasseEval_linear_pow_self γ ν i]
        have hb : (i == ν) = false := by
          cases hc : (i == ν)
          · rfl
          · have := eq_of_beq hc; omega
        rw [hb]; grind
      rw [hz, finSum_const_zero]
    | inr hrest =>
      have hz : finSum (j + 1) (fun i =>
          hasseEval (polyPow [-β, 1] μ) γ i * hasseEval (multNodalPoly rest) γ (j - i)) =
          finSum (j + 1) (fun _ => 0) := by
        refine finSum_congr (j + 1) ?_
        intro i _
        rw [hasseEval_multNodalPoly_vanish rest hrest (j - i) (by omega)]
        grind
      rw [hz, finSum_const_zero]

/-- Filter out zero-multiplicity blocks `(_, 0)` so every remaining block contributes `≥ 1` row. -/
def activeBlocks : List (Rat × Nat) → List (Rat × Nat)
  | [] => []
  | (_, 0) :: rest => activeBlocks rest
  | (β, μ + 1) :: rest => (β, μ + 1) :: activeBlocks rest

/-- Filtering out `(_, 0)` blocks leaves `expandBlocks` and `confluentProd` strictly invariant. -/
theorem activeBlocks_invariants :
    ∀ (blocks : List (Rat × Nat)),
      expandBlocks (activeBlocks blocks) = expandBlocks blocks ∧
      totalBlockMult (activeBlocks blocks) = totalBlockMult blocks ∧
      confluentProd (activeBlocks blocks) = confluentProd blocks ∧
      (∀ p ∈ activeBlocks blocks, 1 ≤ p.2)
  | [] => ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
  | (β, 0) :: rest => by
    rcases activeBlocks_invariants rest with ⟨he, ht, hc, hp⟩
    refine ⟨?_, ?_, ?_, hp⟩
    · simp [activeBlocks, expandBlocks, expandBlock, he]
    · simp [activeBlocks, totalBlockMult, ht]
    · simp only [activeBlocks, confluentProd, crossBlockProd_zero, hc]
      have h1 : (1 : Rat) * confluentProd rest = confluentProd rest := by grind
      exact h1.symm
  | (β, μ + 1) :: rest => by
    rcases activeBlocks_invariants rest with ⟨he, ht, hc, hp⟩

    have hcross : ∀ (k : Nat) (b : List (Rat × Nat)),
        crossBlockProd β k (activeBlocks b) = crossBlockProd β k b := by
      intro k b
      induction b with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨γ, ν⟩
        cases ν with
        | zero =>
          simp only [activeBlocks, crossBlockProd, Nat.mul_zero, ratPow_zero, ih]
          grind
        | succ m =>
          simp only [activeBlocks, crossBlockProd, ih]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [activeBlocks, expandBlocks, he]
    · simp [activeBlocks, totalBlockMult, ht]
    · simp [activeBlocks, confluentProd, hcross, hc]
    · intro p hp_mem
      cases List.mem_cons.mp hp_mem with
      | inl h => subst h; exact Nat.succ_pos μ
      | inr h => exact hp p h

/-- If `(β, j)` occurs at position `idx` in `rows`, examine `rows.getD idx (0, 0)`. -/
theorem getD_eq_of_append_left {α : Type} :
    ∀ (xs ys : List α) (d : α) {i : Nat}, i < xs.length →
      (xs ++ ys).getD i d = xs.getD i d
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: xs, ys, d, _ + 1, hi =>
    getD_eq_of_append_left xs ys d (Nat.lt_of_succ_lt_succ hi)

/-- Right-half lookup in `xs ++ ys`. -/
theorem getD_eq_of_append_right {α : Type} :
    ∀ (xs ys : List α) (d : α) (k : Nat),
      (xs ++ ys).getD (xs.length + k) d = ys.getD k d
  | [], ys, d, k => by simp
  | _ :: xs, ys, d, k => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add]
    exact getD_eq_of_append_right xs ys d k

/-- Lookup inside `(List.range n).map f`. -/
theorem getD_map_range {α : Type} :
    ∀ (n : Nat) (f : Nat → α) (d : α) {i : Nat}, i < n →
      ((List.range n).map f).getD i d = f i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, f, d, 0, _ => by
    rw [List.range_succ_eq_map, List.map_cons]
    rfl
  | m + 1, f, d, i + 1, hi => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    change ((List.range m).map (f ∘ Nat.succ)).getD i d = f (i + 1)
    rw [getD_map_range m (f ∘ Nat.succ) d (Nat.lt_of_succ_lt_succ hi)]
    rfl

/-- Right-half lookup past `expandBlock β μ`. -/
theorem getD_expandBlock_append (β : Rat) (μ : Nat) (tail : List (Rat × Nat)) (k : Nat) :
    (expandBlock β μ ++ tail).getD (μ + k) (0, 0) = tail.getD k (0, 0) := by
  have hlen : μ = (expandBlock β μ).length := by simp [expandBlock]
  conv => lhs; arg 2; rw [hlen]
  exact getD_eq_of_append_right (expandBlock β μ) tail (0, 0) k

/-- Left-half lookup inside `expandBlock β μ`. -/
theorem getD_expandBlock_left (β : Rat) (μ : Nat) (tail : List (Rat × Nat)) {j : Nat} (hj : j < μ) :
    (expandBlock β μ ++ tail).getD j (0, 0) = (β, j) := by
  have hlen : j < (expandBlock β μ).length := by simp [expandBlock]; exact hj
  rw [getD_eq_of_append_left (expandBlock β μ) tail (0, 0) hlen]
  exact getD_map_range μ (fun k => (β, k)) (0, 0) hj

/-- Every active block `(γ, ν) ∈ b` (`1 ≤ ν`) places `(γ, j)` (`j < ν`) at a valid index `< (expandBlocks b).length`. -/
theorem exists_rowIdx_in_expandBlocks :
    ∀ (b : List (Rat × Nat)) {γ : Rat} {ν : Nat},
      (γ, ν) ∈ b → ∀ j < ν,
        ∃ idx < (expandBlocks b).length,
          (expandBlocks b).getD idx (0, 0) = (γ, j)
  | [], _, _, hmem, _, _ => nomatch hmem
  | (β, μ) :: rest, γ, ν, hmem, j, hj => by
    cases List.mem_cons.mp hmem with
    | inl heq =>
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨j, ?_, ?_⟩
      · simp [expandBlocks, expandBlock]; omega
      · unfold expandBlocks
        exact getD_expandBlock_left γ ν (expandBlocks rest) hj
    | inr hrest =>
      rcases exists_rowIdx_in_expandBlocks rest hrest j hj with ⟨idx, hidx_lt, hget⟩
      refine ⟨μ + idx, ?_, ?_⟩
      · simp [expandBlocks, expandBlock]; omega
      · unfold expandBlocks
        rw [getD_expandBlock_append β μ (expandBlocks rest) idx]
        exact hget

/-- Any active block list with colliding keys produces two distinct equal `(β, 0)` rows in `expandBlocks`. -/
theorem exists_eq_rows_of_not_nodup :
    ∀ (b : List (Rat × Nat)),
      (∀ p ∈ b, 1 ≤ p.2) →
      ¬ (b.map Prod.fst).Nodup →
      ∃ r₁ r₂ : Nat, r₁ < r₂ ∧ r₂ < (expandBlocks b).length ∧
        (expandBlocks b).getD r₁ (0, 0) = (expandBlocks b).getD r₂ (0, 0)
  | [], _, hnot => absurd List.Pairwise.nil hnot
  | (δ, κ) :: tl, hall, hnot => by
    have hκ1 : 1 ≤ κ := hall (δ, κ) List.mem_cons_self
    have hall_tl : ∀ p ∈ tl, 1 ≤ p.2 := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    by_cases hm_tl : δ ∈ tl.map Prod.fst
    · rcases List.mem_map.mp hm_tl with ⟨⟨δ', κ'⟩, hmem_tl, heq_δ⟩
      dsimp only at heq_δ
      subst heq_δ
      have hκ'1 : 1 ≤ κ' := hall_tl (δ', κ') hmem_tl
      rcases exists_rowIdx_in_expandBlocks tl hmem_tl 0 hκ'1 with ⟨idx, hidx_lt, hget⟩
      have h0 : (expandBlocks ((δ', κ) :: tl)).getD 0 (0, 0) = (δ', 0) :=
        getD_expandBlock_left δ' κ (expandBlocks tl) hκ1
      have h2 : (expandBlocks ((δ', κ) :: tl)).getD (κ + idx) (0, 0) = (δ', 0) := by
        unfold expandBlocks
        rw [getD_expandBlock_append δ' κ (expandBlocks tl) idx]
        exact hget
      refine ⟨0, κ + idx, by omega, ?_, by rw [h0, h2]⟩
      simp [expandBlocks, expandBlock]
      omega
    · have hnot_tl : ¬ (tl.map Prod.fst).Nodup := by
        intro hnd_tl
        apply hnot
        simp only [List.map_cons]
        exact List.Pairwise.cons (fun a ha heq => hm_tl (by rw [heq]; exact ha)) hnd_tl
      rcases exists_eq_rows_of_not_nodup tl hall_tl hnot_tl with ⟨r₁, r₂, hr12, hr2_lt, hget_eq⟩
      refine ⟨κ + r₁, κ + r₂, by omega, ?_, ?_⟩
      · simp [expandBlocks, expandBlock]; omega
      · unfold expandBlocks
        rw [getD_expandBlock_append δ κ (expandBlocks tl) r₁,
            getD_expandBlock_append δ κ (expandBlocks tl) r₂, hget_eq]

/-- If active blocks contain duplicate frequencies (`¬ (b.map Prod.fst).Nodup` where `∀ p ∈ b, 1 ≤ p.2`),
then both `ratDet (totalBlockMult b) (confluentRowMat (expandBlocks b))` and `confluentProd b` vanish! -/
theorem confluent_vanish_of_not_nodup :
    ∀ (b : List (Rat × Nat)),
      (∀ p ∈ b, 1 ≤ p.2) →
      ¬ (b.map Prod.fst).Nodup →
      ratDet (totalBlockMult b) (confluentRowMat (expandBlocks b)) = 0 ∧
      confluentProd b = 0 := by
  intro b hall hnot
  -- 1. `ratDet = 0` directly from `exists_eq_rows_of_not_nodup`!
  have hdet0 : ratDet (totalBlockMult b) (confluentRowMat (expandBlocks b)) = 0 := by
    rcases exists_eq_rows_of_not_nodup b hall hnot with ⟨r₁, r₂, hr12, hr2_lt, hget_eq⟩
    rw [expandBlocks_length b] at hr2_lt
    refine ratDet_zero_of_eq_rows (totalBlockMult b) (r₂ - r₁ - 1) r₁ _ (by omega) ?_
    intro t _
    have hidx : r₁ + (r₂ - r₁ - 1) + 1 = r₂ := by omega
    rw [hidx]
    unfold confluentRowMat
    dsimp only
    rw [hget_eq]
  -- 2. `confluentProd b = 0` by simple structural induction on `b`!
  have hprod0 : confluentProd b = 0 := by
    clear hdet0
    induction b with
    | nil => exfalso; exact hnot List.Pairwise.nil
    | cons hd rest ih =>
      rcases hd with ⟨β, μ⟩
      have hμ1 : 1 ≤ μ := hall (β, μ) List.mem_cons_self
      have hall_rest : ∀ p ∈ rest, 1 ≤ p.2 := fun p hp => hall p (List.mem_cons_of_mem _ hp)
      by_cases hmem : β ∈ rest.map Prod.fst
      · rcases List.mem_map.mp hmem with ⟨⟨γ, ν⟩, hγ_mem, hγ_eq⟩
        dsimp only at hγ_eq
        subst hγ_eq
        have hν1 : 1 ≤ ν := hall_rest (γ, ν) hγ_mem
        unfold confluentProd
        have hcb0 : ∀ (l : List (Rat × Nat)), (γ, ν) ∈ l → crossBlockProd γ μ l = 0 := by
          intro l hl
          induction l with
          | nil => nomatch hl
          | cons hd2 tl2 ih2 =>
            rcases hd2 with ⟨δ, κ⟩
            unfold crossBlockProd
            cases List.mem_cons.mp hl with
            | inl h =>
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              have hexp_pos : 1 ≤ μ * ν := Nat.mul_pos hμ1 hν1
              have hexp_succ : μ * ν = (μ * ν - 1) + 1 := by omega
              have hsub0 : γ - γ = 0 := by grind
              rw [hexp_succ, hsub0, ratPow_succ]
              grind
            | inr h =>
              rw [ih2 h]; grind
        rw [hcb0 rest hγ_mem]; grind
      · have hnot_rest : ¬ (rest.map Prod.fst).Nodup := by
          intro hnd_rest
          apply hnot
          simp only [List.map_cons]
          exact List.Pairwise.cons (fun a ha heq => hmem (by rw [heq]; exact ha)) hnd_rest
        unfold confluentProd
        rw [ih hall_rest hnot_rest]
        grind
  exact ⟨hdet0, hprod0⟩

/-- Helper: deleting element at `μ` from `expandBlock β (μ + 1) ++ tail` yields `expandBlock β μ ++ tail`. -/
theorem getD_skipIdx_block_top (β : Rat) (μ : Nat) (tail : List (Rat × Nat)) (i : Nat) :
    i < μ + tail.length →
    (expandBlock β (μ + 1) ++ tail).getD (skipIdx μ i) (0, 0) =
      (expandBlock β μ ++ tail).getD i (0, 0) := by
  intro _
  unfold skipIdx
  by_cases hlt : i < μ
  · simp only [hlt, ↓reduceIte]
    rw [getD_expandBlock_left β (μ + 1) tail (by omega),
        getD_expandBlock_left β μ tail hlt]
  · simp only [hlt, ↓reduceIte]
    have h1 : i + 1 = (μ + 1) + (i - μ) := by omega
    have h2 : i = μ + (i - μ) := by omega
    rw [h1, getD_expandBlock_append β (μ + 1) tail (i - μ)]
    conv => rhs; rw [h2, getD_expandBlock_append β μ tail (i - μ)]

/-- Lookup of multiplicity in a `(Rat × Nat)` association list with `Nodup` keys. -/
def lookupMult (α : Rat) : List (Rat × Nat) → Nat
  | [] => 0
  | (γ, ν) :: rest => if α == γ then ν else lookupMult α rest

/-- Exact lookup when keys are `Nodup`. -/
theorem lookupMult_of_nodup :
    ∀ (b : List (Rat × Nat)), (b.map Prod.fst).Nodup →
      ∀ {γ : Rat} {ν : Nat}, (γ, ν) ∈ b → lookupMult γ b = ν
  | [], _, _, _, hm => nomatch hm
  | (β, μ) :: rest, hnd, γ, ν, hm => by
    simp only [List.map_cons] at hnd
    rcases List.pairwise_cons.mp hnd with ⟨hnot_in, hnd_rest⟩
    unfold lookupMult
    cases List.mem_cons.mp hm with
    | inl h =>
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp
    | inr h =>
      have hne : γ ≠ β := by
        intro heq; subst heq
        exact hnot_in γ (List.mem_map_of_mem h) rfl
      have hb : (γ == β) = false := by
        cases hc : (γ == β)
        · rfl
        · exfalso; exact hne (eq_of_beq hc)
      rw [hb]
      exact lookupMult_of_nodup rest hnd_rest h

/-- Sum of `lookupMult` across `(b.map Prod.fst)` equals `totalBlockMult b` when keys are `Nodup`. -/
theorem natListSum_lookupMult :
    ∀ (b : List (Rat × Nat)), (b.map Prod.fst).Nodup →
      natListSum ((b.map Prod.fst).map (fun α => lookupMult α b)) = totalBlockMult b
  | [], _ => rfl
  | (β, μ) :: rest, hnd => by
    simp only [List.map_cons] at hnd
    rcases List.pairwise_cons.mp hnd with ⟨hnot_in, hnd_rest⟩
    simp only [List.map_cons, natListSum, totalBlockMult]
    have hhead : lookupMult β ((β, μ) :: rest) = μ := by simp [lookupMult]
    have htail : ((rest.map Prod.fst).map (fun α => lookupMult α ((β, μ) :: rest))) =
        ((rest.map Prod.fst).map (fun α => lookupMult α rest)) := by
      apply List.map_congr_left
      intro α hα
      have hne : α ≠ β := fun heq => hnot_in α hα heq.symm
      have hb : (α == β) = false := by
        cases hc : (α == β)
        · rfl
        · exfalso; exact hne (eq_of_beq hc)
      change (if (α == β) = true then μ else lookupMult α rest) = lookupMult α rest
      rw [hb]; simp
    rw [hhead, htail, natListSum_lookupMult rest hnd_rest]

/-- Core distinct-active-blocks induction for Confluent Vandermonde determinant. -/
theorem det_confluentRowMat_active_nodup :
    ∀ (N : Nat) (b : List (Rat × Nat)),
      totalBlockMult b = N →
      (b.map Prod.fst).Nodup →
      ratDet N (confluentRowMat (expandBlocks b)) = confluentProd b := by
  intro N
  induction N with
  | zero =>
    intro b htot _
    have hzero_all : ∀ (l : List (Rat × Nat)), totalBlockMult l = 0 → confluentProd l = 1 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨γ, ν⟩
        simp only [totalBlockMult] at hl
        have hν0 : ν = 0 := by omega
        subst hν0
        simp only [confluentProd, crossBlockProd_zero, ih (by omega)]
        grind
    rw [hzero_all b htot]
    rfl
  | succ M ih =>
    intro b
    induction b with
    | nil => intro htot _; simp [totalBlockMult] at htot
    | cons hd rest ih_b =>
      intro htot hnd
      rcases hd with ⟨β, μ⟩
      cases μ with
      | zero =>
        simp only [List.map_cons] at hnd
        rcases List.pairwise_cons.mp hnd with ⟨_, hnd_rest⟩
        simp only [totalBlockMult, Nat.zero_add] at htot
        have hexp : expandBlocks ((β, 0) :: rest) = expandBlocks rest := by
          simp [expandBlocks, expandBlock]
        have hpr : confluentProd ((β, 0) :: rest) = confluentProd rest := by
          simp only [confluentProd, crossBlockProd_zero]; grind
        rw [hexp, hpr]
        exact ih_b htot hnd_rest
      | succ m =>
        -- Active leading block `(β, m + 1)`: expand `ratDet (M + 1)` along row `m` (which is `(β, m)`)!
        simp only [List.map_cons] at hnd
        rcases List.pairwise_cons.mp hnd with ⟨hnot_in_rest, hnd_rest⟩
        let D_rest := totalBlockMult rest
        have hM_eq : m + D_rest = M := by
          simp only [totalBlockMult] at htot
          omega
        let rows := expandBlocks ((β, m + 1) :: rest)
        let rows_prev := expandBlocks ((β, m) :: rest)
        have hrows_len : rows.length = M + 1 := by
          rw [expandBlocks_length]; simp [totalBlockMult]; omega
        have hprev_len : rows_prev.length = M := by
          rw [expandBlocks_length]; simp [totalBlockMult]; omega
        have hm_lt : m < M + 1 := by omega
        -- Row `m` of `rows` is `(β, m)`!
        have hrow_m : rows.getD m (0, 0) = (β, m) := by
          unfold rows expandBlocks
          have hl : m < (expandBlock β (m + 1)).length := by simp [expandBlock]
          rw [getD_eq_of_append_left _ _ _ hl]
          exact getD_map_range (m + 1) (fun k => (β, k)) (0, 0) (Nat.lt_succ_self m)
        -- Define interpolating polynomial `P` of degree `≤ M` from Row `m` Laplace cofactors!
        let coeffFn : Nat → Rat := fun t =>
          ratAltSign (m + t) * ratDet M (ratSubMatrix (confluentRowMat rows) m t)
        let P : List Rat := (List.range (M + 1)).map coeffFn
        -- For ANY `(γ, j)`, `hasseEval P γ j` is `ratDet (M + 1)` of `rows` with row `m` replaced by `(γ, j)`!
        let modMat : Rat → Nat → (Nat → Nat → Rat) := fun γ j i t =>
          if i == m then hasseEval (monomialRat t) γ j
          else confluentRowMat rows i t
        have hP_hasse : ∀ (γ : Rat) (j : Nat),
            hasseEval P γ j = ratDet (M + 1) (modMat γ j) := by
          intro γ j
          rw [hasseEval_map_range (M + 1) coeffFn γ j]
          rw [ratDet_expandRow M m hm_lt (modMat γ j)]
          refine finSum_congr (M + 1) ?_
          intro t _
          have h0 : (modMat γ j) m t = hasseEval (monomialRat t) γ j := by
            unfold modMat; simp
          have hsub : ratDet M (ratSubMatrix (modMat γ j) m t) =
              ratDet M (ratSubMatrix (confluentRowMat rows) m t) := by
            refine ratDet_congr M ?_
            intro i _ c _
            unfold ratSubMatrix modMat skipIdx
            have hne : ((if i < m then i else i + 1) == m) = false := by
              cases hc : ((if i < m then i else i + 1) == m)
              · rfl
              · have he := eq_of_beq hc; split at he <;> omega
            rw [hne]; rfl
          rw [h0, hsub]
          unfold coeffFn
          grind
        -- 1. At `(β, m)`, `modMat β m` agrees with `confluentRowMat rows`!
        have hP_top : hasseEval P β m = ratDet (M + 1) (confluentRowMat rows) := by
          rw [hP_hasse β m]
          refine ratDet_congr (M + 1) ?_
          intro i _ t _
          unfold modMat
          by_cases him : i = m
          · subst him; simp only [beq_self_eq_true, ↓reduceIte]; unfold confluentRowMat; dsimp only; rw [hrow_m]
          · have hb : (i == m) = false := by
              cases hc : (i == m)
              · rfl
              · exfalso; exact him (eq_of_beq hc)
            rw [hb]; rfl
        -- 2. At `(β, j)` for `j < m`, `hasseEval P β j = 0`!
        have hP_vanish_β : ∀ j < m, hasseEval P β j = 0 := by
          intro j hj
          rw [hP_hasse β j]
          have hrj : rows.getD j (0, 0) = (β, j) := by
            unfold rows expandBlocks
            have hl : j < (expandBlock β (m + 1)).length := by simp [expandBlock]; omega
            rw [getD_eq_of_append_left _ _ _ hl]
            exact getD_map_range (m + 1) (fun k => (β, k)) (0, 0) (by omega)
          refine ratDet_zero_of_eq_rows (M + 1) (m - j - 1) j (modMat β j) (by omega) ?_
          intro t _
          have hidx : j + (m - j - 1) + 1 = m := by omega
          rw [hidx]
          unfold modMat
          have hb : (j == m) = false := by
            cases hc : (j == m)
            · rfl
            · have := eq_of_beq hc; omega
          have hm_self : (m == m) = true := beq_self_eq_true m
          rw [hb, hm_self]
          unfold confluentRowMat; dsimp only; rw [hrj]; rfl
        -- 3. At every `(γ, ν) ∈ rest` and `j < ν`, `hasseEval P γ j = 0`!
        have hP_vanish_rest : ∀ {γ : Rat} {ν : Nat}, (γ, ν) ∈ rest → ∀ j < ν, hasseEval P γ j = 0 := by
          intro γ ν hmem j hj
          rw [hP_hasse γ j]
          rcases exists_rowIdx_in_expandBlocks rest hmem j hj with ⟨idx, hidx_lt, hget⟩
          have hr_idx : rows.getD (m + 1 + idx) (0, 0) = (γ, j) := by
            unfold rows expandBlocks
            rw [getD_expandBlock_append β (m + 1) (expandBlocks rest) idx]
            exact hget
          have hlen_rest : (expandBlocks rest).length = D_rest := expandBlocks_length rest
          refine ratDet_zero_of_eq_rows (M + 1) idx m (modMat γ j) (by omega) ?_
          intro t _
          have hidx : m + idx + 1 = m + 1 + idx := by omega
          rw [hidx]
          unfold modMat
          have hb : (m + 1 + idx == m) = false := by
            cases hc : (m + 1 + idx == m)
            · rfl
            · have := eq_of_beq hc; omega
          have hm_self : (m == m) = true := beq_self_eq_true m
          rw [hm_self, hb]
          unfold confluentRowMat; dsimp only; rw [hr_idx]; rfl
        -- 4. Compare `P` with monic `U = multNodalPoly ((β, m) :: rest)` of exact degree `M`!
        let b_red := (β, m) :: rest
        have htot_red : totalBlockMult b_red = M := by simp [b_red, totalBlockMult]; omega
        let U := multNodalPoly b_red
        rcases multNodalPoly_monic_deg b_red with ⟨hU_deg, hU_mon⟩
        rw [htot_red] at hU_deg hU_mon
        let cTop := polyCoeff P M
        let Q := polyAdd P (polyScale (-cTop) U)
        -- If `M = 0` (`m = 0` and `D_rest = 0`), `P` and `U` are constants! Handle `M = 0` directly:
        cases M with
        | zero =>
          have hm0 : m = 0 := by omega
          have hD0 : D_rest = 0 := by omega
          subst hm0
          -- `P` has length `1`, `P = [coeffFn 0]`, `U = [1]` (since `totalBlockMult b_red = 0`)!
          have hP0 : hasseEval P β 0 = coeffFn 0 := by
            rw [hasseEval_zero]
            simp [P, polyEval_cons, polyEval_nil]; grind
          have hc0 : coeffFn 0 = ratDet 0 (ratSubMatrix (confluentRowMat rows) 0 0) := by
            unfold coeffFn
            have ha0 : ratAltSign 0 = 1 := rfl
            rw [Nat.zero_add, ha0]; grind
          have hrest_prod1 : crossBlockProd β 1 rest = 1 ∧ confluentProd rest = 1 := by
            have haux : ∀ (l : List (Rat × Nat)), totalBlockMult l = 0 →
                crossBlockProd β 1 l = 1 ∧ confluentProd l = 1 := by
              intro l hl; induction l with
              | nil => exact ⟨rfl, rfl⟩
              | cons hd tl ih_l =>
                rcases hd with ⟨γ, ν⟩
                simp only [totalBlockMult] at hl
                have hν0 : ν = 0 := by omega
                subst hν0
                rcases ih_l (by omega) with ⟨h1, h2⟩
                refine ⟨?_, ?_⟩
                · simp [crossBlockProd, h1]
                · simp [confluentProd, crossBlockProd_zero, h2]
            exact haux rest hD0
          rw [← hP_top, hP0, hc0]
          simp only [ratDet, confluentProd, hrest_prod1.1, hrest_prod1.2]
          grind
        | succ M' =>
          -- `M = M' + 1 ≥ 1`: apply Sprint 7's `zero_of_jet_multiplicity_gt_deg` to `Q` of degree `≤ M'`!
          have hQ_bd : PolyBoundedDeg Q M' := by
            intro k hk
            unfold Q
            rw [polyCoeff_add, polyCoeff_scale]
            by_cases htop : k = M' + 1
            · subst htop
              rw [hU_mon]
              change cTop + (-cTop) * 1 = 0
              grind
            · have hP0 : polyCoeff P k = 0 := by
                unfold P
                rw [polyCoeff_map_range]
                have hn : ¬ (k < M' + 1 + 1) := by omega
                simp [hn]
              rw [hP0, hU_deg.2 k (by omega)]
              grind
          let nodes := b_red.map Prod.fst
          have hnodes_nd : nodes.Nodup := by
            unfold nodes b_red
            simp only [List.map_cons]
            exact List.Pairwise.cons hnot_in_rest hnd_rest
          have hQ_jet : ∀ α ∈ nodes, ∀ j < lookupMult α b_red, hasseEval Q α j = 0 := by
            intro α hα j hj
            rcases List.mem_map.mp hα with ⟨⟨γ, ν⟩, hmem_red, rfl⟩
            dsimp only at hj ⊢
            rw [lookupMult_of_nodup b_red hnodes_nd hmem_red] at hj
            unfold Q
            rw [hasseEval_add, hasseEval_scale]
            have hU0 : hasseEval U γ j = 0 :=
              hasseEval_multNodalPoly_vanish b_red hmem_red j hj
            have hP0 : hasseEval P γ j = 0 := by
              cases List.mem_cons.mp hmem_red with
              | inl heq =>
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                exact hP_vanish_β j hj
              | inr hrest =>
                exact hP_vanish_rest hrest j hj
            rw [hP0, hU0]; grind
          have hmult_sum : M' < natListSum (nodes.map (fun α => lookupMult α b_red)) := by
            unfold nodes
            rw [natListSum_lookupMult b_red hnodes_nd, htot_red]
            omega
          have hQ_zero : PolyIsZero Q :=
            zero_of_jet_multiplicity_gt_deg nodes hnodes_nd (fun α => lookupMult α b_red) Q M'
              hQ_bd hQ_jet hmult_sum
          -- Since `Q` is `PolyIsZero`, `hasseEval Q β m = 0`, so `hasseEval P β m = cTop * hasseEval U β m`!
          have hts_zero : ∀ (R : List Rat), PolyIsZero R → ∀ k, hasseEval R β k = 0 := by
            intro R
            induction R with
            | nil => intros; rfl
            | cons r rs ihr =>
              intro hz k
              have hr0 : r = 0 := hz 0
              subst hr0
              unfold hasseEval
              rw [taylorShift_cons, polyCoeff_add]
              have hrs0 : PolyEq (taylorShift rs β) [] := fun n => ihr (fun s => hz (s + 1)) n
              rw [(polyMul_congr (polyEq_refl [β, 1]) hrs0) k, polyCoeff_mul_linear_nil]
              cases k <;> simp [polyCoeff] <;> grind
          have hPU_eq : hasseEval P β m = cTop * hasseEval U β m := by
            have hq0 := hts_zero Q hQ_zero m
            unfold Q at hq0
            rw [hasseEval_add, hasseEval_scale] at hq0
            grind
          -- Compute `cTop`:
          have hcTop_eq : cTop = ratAltSign (m + (M' + 1)) * ratDet (M' + 1) (confluentRowMat rows_prev) := by
            unfold cTop P
            rw [polyCoeff_map_range]
            have hlt : M' + 1 < M' + 1 + 1 := Nat.lt_succ_self (M' + 1)
            simp only [hlt, ↓reduceIte]
            unfold coeffFn
            have hsub_eq : ratDet (M' + 1) (ratSubMatrix (confluentRowMat rows) m (M' + 1)) =
                ratDet (M' + 1) (confluentRowMat rows_prev) := by
              refine ratDet_congr (M' + 1) ?_
              intro i hi t ht
              unfold ratSubMatrix confluentRowMat
              have hsk_t : skipIdx (M' + 1) t = t := by unfold skipIdx; simp [ht]
              rw [hsk_t]
              unfold rows rows_prev expandBlocks
              have hlen_rest : (expandBlocks rest).length = D_rest := expandBlocks_length rest
              rw [getD_skipIdx_block_top β m (expandBlocks rest) i (by omega)]
            rw [hsub_eq]
          -- Compute `hasseEval U β m` using `hasseEval_mul` and `hasseEval_linear_pow_self`!
          have hU_top : hasseEval U β m = ratAltSign D_rest * crossBlockProd β 1 rest := by
            unfold U b_red multNodalPoly
            rw [hasseEval_mul]
            -- All terms `i < m` vanish because `hasseEval (polyPow [-β, 1] m) β i = 0`, leaving `i = m`!
            have hpoint : ∀ k : Nat, k ≤ m →
                finSum k (fun i =>
                  hasseEval (polyPow [-β, 1] m) β i *
                    hasseEval (multNodalPoly rest) β (m - i)) = 0 := by
              intro k hk
              have hz : finSum k (fun i =>
                  hasseEval (polyPow [-β, 1] m) β i *
                    hasseEval (multNodalPoly rest) β (m - i)) = finSum k (fun _ => 0) := by
                refine finSum_congr k ?_
                intro i hi
                rw [hasseEval_linear_pow_self β m i]
                have hb : (i == m) = false := by
                  cases hc : (i == m)
                  · rfl
                  · have := eq_of_beq hc; omega
                rw [hb]; grind
              rw [hz, finSum_const_zero]
            rw [finSum_succ m, hpoint m (Nat.le_refl m), hasseEval_linear_pow_self β m m]
            simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_self, hasseEval_zero]
            rw [polyEval_multNodalPoly, listProd_neg_mult_diff β rest]
            grind
          -- Combine `hP_top`, `hPU_eq`, `hcTop_eq`, `hU_top`, and `ih` on `b_red`!
          have hih_red := ih b_red htot_red hnodes_nd
          rw [← hP_top, hPU_eq, hcTop_eq, hU_top, hih_red]
          unfold b_red confluentProd
          rw [crossBlockProd_succ β m rest]
          have hsgn : ratAltSign (m + (M' + 1)) * ratAltSign D_rest = 1 := by
            have hsum_even : (m + (M' + 1)) + D_rest = (M' + 1) + (M' + 1) := by omega
            rw [← ratAltSign_add, hsum_even, ratAltSign_add, ratAltSign_sq]
          calc (ratAltSign (m + (M' + 1)) * (crossBlockProd β m rest * confluentProd rest)) *
                (ratAltSign D_rest * crossBlockProd β 1 rest)
              = (ratAltSign (m + (M' + 1)) * ratAltSign D_rest) *
                ((crossBlockProd β 1 rest * crossBlockProd β m rest) * confluentProd rest) := by grind
            _ = (crossBlockProd β 1 rest * crossBlockProd β m rest) * confluentProd rest := by
                rw [hsgn]; grind

/-- **Exact Closed-Form Confluent Vandermonde Determinant (`det_confluentVandermonde`)**:
For **every** block list `blocks : List (Rat × Nat)` (distinct or colliding, with or without `0` blocks),
`ratDet (totalBlockMult blocks) (confluentVandermondeMat blocks) = confluentProd blocks`. -/
theorem det_confluentVandermonde (blocks : List (Rat × Nat)) :
    ratDet (totalBlockMult blocks) (confluentVandermondeMat blocks) = confluentProd blocks := by
  unfold confluentVandermondeMat
  rw [ratDet_transpose]
  rcases activeBlocks_invariants blocks with ⟨he, ht, hc, hall⟩
  rw [← he, ← ht, ← hc]
  by_cases hnd : ((activeBlocks blocks).map Prod.fst).Nodup
  · exact det_confluentRowMat_active_nodup (totalBlockMult (activeBlocks blocks)) (activeBlocks blocks) rfl hnd
  · rcases confluent_vanish_of_not_nodup (activeBlocks blocks) hall hnd with ⟨h1, h2⟩
    rw [h1, h2]

/-- Product of `((factNat p.2 : Nat) : Rat)` across `expandBlocks blocks` equals `blocksSuperFact blocks`. -/
theorem ratFinProd_rowFact_eq_blocksSuperFact :
    ∀ (blocks : List (Rat × Nat)),
      ratFinProd (totalBlockMult blocks)
        (fun i => ((factNat ((expandBlocks blocks).getD i (0, 0)).2 : Nat) : Rat)) =
      blocksSuperFact blocks
  | [] => rfl
  | (β, μ) :: rest => by
    -- Split `ratFinProd (μ + D)` into first `μ` factors and remaining `D` factors!
    have hsplit_prod : ∀ (a b : Nat) (g : Nat → Rat),
        ratFinProd (a + b) g = ratFinProd a g * ratFinProd b (fun k => g (a + k)) := by
      intro a b g
      induction b with
      | zero => simp [ratFinProd]
      | succ r ihr =>
        rw [Nat.add_succ, ratFinProd, ratFinProd, ihr]
        grind
    simp only [totalBlockMult, blocksSuperFact]
    rw [hsplit_prod μ (totalBlockMult rest)]
    have hleft :
        ratFinProd μ (fun i => ((factNat ((expandBlocks ((β, μ) :: rest)).getD i (0, 0)).2 : Nat) : Rat)) =
        superFactRat μ := by
      have hl : (expandBlock β μ).length = μ := by simp [expandBlock]
      have hcong :
          ratFinProd μ (fun i => ((factNat ((expandBlocks ((β, μ) :: rest)).getD i (0, 0)).2 : Nat) : Rat)) =
          ratFinProd μ (fun i => ((factNat i : Nat) : Rat)) := by
        refine ratFinProd_congr μ ?_
        intro i hi
        unfold expandBlocks
        rw [getD_expandBlock_left β μ (expandBlocks rest) hi]
      rw [hcong]
      clear hl hcong
      induction μ with
      | zero => rfl
      | succ k ihk =>
        simp only [ratFinProd, superFactRat]
        rw [ihk]
    have hright :
        ratFinProd (totalBlockMult rest)
          (fun k => ((factNat ((expandBlocks ((β, μ) :: rest)).getD (μ + k) (0, 0)).2 : Nat) : Rat)) =
        blocksSuperFact rest := by
      have hcong :
          ratFinProd (totalBlockMult rest)
            (fun k => ((factNat ((expandBlocks ((β, μ) :: rest)).getD (μ + k) (0, 0)).2 : Nat) : Rat)) =
          ratFinProd (totalBlockMult rest)
            (fun k => ((factNat ((expandBlocks rest).getD k (0, 0)).2 : Nat) : Rat)) := by
        refine ratFinProd_congr (totalBlockMult rest) ?_
        intro k _
        change ((factNat ((expandBlock β μ ++ expandBlocks rest).getD (μ + k) (0, 0)).2 : Nat) : Rat) =
          ((factNat ((expandBlocks rest).getD k (0, 0)).2 : Nat) : Rat)
        rw [getD_expandBlock_append β μ (expandBlocks rest) k]
      rw [hcong, ratFinProd_rowFact_eq_blocksSuperFact rest]
    rw [hleft, hright]

/-- **Exact Closed-Form Exponential-Polynomial Differential Wronskian Determinant
(`det_expPolyWronskian`)**:
`ratDet N (expPolyWronskianMat blocks) = blocksSuperFact blocks * confluentProd blocks`. -/
theorem det_expPolyWronskian (blocks : List (Rat × Nat)) :
    ratDet (totalBlockMult blocks) (expPolyWronskianMat blocks) =
      blocksSuperFact blocks * confluentProd blocks := by
  have heq : expPolyWronskianMat blocks =
      (fun t col =>
        ((factNat ((expandBlocks blocks).getD col (0, 0)).2 : Nat) : Rat) *
          confluentVandermondeMat blocks t col) := rfl
  rw [heq, ratDet_colScale, ratFinProd_rowFact_eq_blocksSuperFact, det_confluentVandermonde]

/-- Strict positivity of `blocksSuperFact blocks` (hence non-zero in `Rat`). -/
theorem blocksSuperFact_pos :
    ∀ (blocks : List (Rat × Nat)), (0 : Rat) < blocksSuperFact blocks
  | [] => by decide
  | (_, μ) :: rest => by
    have hsf : ∀ m : Nat, (0 : Rat) < superFactRat m := by
      intro m; induction m with
      | zero => decide
      | succ k ih =>
        unfold superFactRat
        exact rat_mul_pos ih (DiophantineParanoid.Cert.rat_natCast_pos (factNat_pos k))
    exact rat_mul_pos (hsf μ) (blocksSuperFact_pos rest)

/-- Non-vanishing of `confluentProd blocks` when `blocks.map Prod.fst` is `Nodup`. -/
theorem confluentProd_ne_zero_of_nodup :
    ∀ (blocks : List (Rat × Nat)),
      (blocks.map Prod.fst).Nodup →
      confluentProd blocks ≠ 0
  | [], _ => by decide
  | (β, μ) :: rest, hnd => by
    simp only [List.map_cons] at hnd
    rcases List.pairwise_cons.mp hnd with ⟨hnot_in, hnd_rest⟩
    unfold confluentProd
    have h1 : crossBlockProd β μ rest ≠ 0 := by
      have haux : ∀ (l : List (Rat × Nat)),
          (∀ a ∈ l.map Prod.fst, β ≠ a) → crossBlockProd β μ l ≠ 0 := by
        intro l hl; induction l with
        | nil => exact (show (1 : Rat) ≠ 0 by decide)
        | cons hd tl ih =>
          rcases hd with ⟨γ, ν⟩
          unfold crossBlockProd
          have hne_γ : γ - β ≠ 0 := by
            have hβγ : β ≠ γ := hl γ List.mem_cons_self
            grind
          have hp_pos : (0 : Rat) < ratPow (ratAbs (γ - β)) (μ * ν) :=
            ratPow_pos (ratAbs_pos_of_ne_zero hne_γ) (μ * ν)
          have hp_nz : ratPow (γ - β) (μ * ν) ≠ 0 := by
            intro h0
            have habs_pow : ∀ (x : Rat) (k : Nat), ratAbs (ratPow x k) = ratPow (ratAbs x) k := by
              intro x k; induction k with
              | zero => simp [ratPow_zero]; unfold ratAbs; split <;> grind
              | succ r ihr => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihr]
            rw [← habs_pow, h0] at hp_pos
            have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
            rw [ha0] at hp_pos; grind
          have htl_nz : crossBlockProd β μ tl ≠ 0 :=
            ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
          intro hmul0
          have hpos := rat_mul_pos (ratAbs_pos_of_ne_zero hp_nz) (ratAbs_pos_of_ne_zero htl_nz)
          rw [← ratAbs_mul, hmul0] at hpos
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [ha0] at hpos; grind
      exact haux rest hnot_in
    have h2 : confluentProd rest ≠ 0 := confluentProd_ne_zero_of_nodup rest hnd_rest
    intro hmul0
    have hpos := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
    rw [← ratAbs_mul, hmul0] at hpos
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0] at hpos; grind

/-- **Wronskian Non-Vanishing Theorem (`expPolyWronskian_ne_zero_of_nodup`)**:
For pairwise distinct frequencies `β_0, ..., β_{m-1}`, the `N × N` exponential-polynomial Wronskian
determinant is strictly non-zero! -/
theorem expPolyWronskian_ne_zero_of_nodup (blocks : List (Rat × Nat))
    (hnd : (blocks.map Prod.fst).Nodup) :
    ratDet (totalBlockMult blocks) (expPolyWronskianMat blocks) ≠ 0 := by
  rw [det_expPolyWronskian]
  have h1 : blocksSuperFact blocks ≠ 0 := by have := blocksSuperFact_pos blocks; grind
  have h2 : confluentProd blocks ≠ 0 := confluentProd_ne_zero_of_nodup blocks hnd
  intro h0
  have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
  rw [← ratAbs_mul, h0] at hp
  have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
  rw [ha0] at hp; grind

/-! ### 3. Exponential-Polynomial Single-Node Jet Zero Estimate & Functional Independence -/

/-- `t`-th derivative at `X = 0` (weighted by `w_k = e^{β_k α} ≠ 0` after Taylor-shifting `X ↦ α + X`)
of the exponential-monomial combination `∑_{col < N} c_{col} * (X^{j_{col}} e^{β_{col} X})`:
equals `∑_{col < N} expPolyWronskianMat blocks t col * c_{col}`. -/
def expPolyJetAtZero (blocks : List (Rat × Nat)) (coeffs : Nat → Rat) (t : Nat) : Rat :=
  finSum (totalBlockMult blocks) (fun col => expPolyWronskianMat blocks t col * coeffs col)

/-- **Exponential-Polynomial Single-Node Jet Zero Estimate (`expPoly_jet_zero_estimate`)**:
Let `blocks = [(β_0, μ_0), ..., (β_{m-1}, μ_{m-1})]` have pairwise distinct frequencies
(`(blocks.map Prod.fst).Nodup`) and total multiplicity `N = ∑ μ_k`.
If an exponential polynomial `F(X) = ∑_{k=0}^{m-1} (∑_{j=0}^{μ_k - 1} c_{k, j} X^j) e^{β_k X}`
vanishes to differential jet order `N` (`∀ t < N, expPolyJetAtZero blocks coeffs t = 0`),
then **every single coefficient vanishes** (`∀ col < N, coeffs col = 0`)! -/
theorem expPoly_jet_zero_estimate (blocks : List (Rat × Nat))
    (hnd : (blocks.map Prod.fst).Nodup)
    (coeffs : Nat → Rat)
    (hjet : ∀ t < totalBlockMult blocks, expPolyJetAtZero blocks coeffs t = 0) :
    ∀ col < totalBlockMult blocks, coeffs col = 0 :=
  ratCramer_unique_zero (totalBlockMult blocks) (expPolyWronskian_ne_zero_of_nodup blocks hnd) hjet

/-- Weighted node variant (`expPoly_weighted_node_zero_estimate`): if each column `col` carries a
non-zero exponential evaluation weight `w col ≠ 0` (representing `e^{β_k α} ≠ 0` at an arbitrary node `α`),
vanishing of `∑_{col < N} expPolyWronskianMat blocks t col * (w col * coeffs col) = 0` for all `t < N`
still forces `coeffs col = 0` for all `col < N`. -/
theorem expPoly_weighted_node_zero_estimate (blocks : List (Rat × Nat))
    (hnd : (blocks.map Prod.fst).Nodup)
    (w coeffs : Nat → Rat)
    (hw : ∀ col < totalBlockMult blocks, w col ≠ 0)
    (hjet : ∀ t < totalBlockMult blocks,
      expPolyJetAtZero blocks (fun col => w col * coeffs col) t = 0) :
    ∀ col < totalBlockMult blocks, coeffs col = 0 := by
  intro col hcol
  have hprod0 : w col * coeffs col = 0 :=
    expPoly_jet_zero_estimate blocks hnd (fun c => w c * coeffs c) hjet col hcol
  have hwc := hw col hcol
  have hc := Rat.inv_mul_cancel (w col) hwc
  calc coeffs col = 1 * coeffs col := by grind
    _ = ((w col)⁻¹ * w col) * coeffs col := by rw [hc]
    _ = (w col)⁻¹ * (w col * coeffs col) := by grind
    _ = 0 := by rw [hprod0]; grind

/-! ### 4. Paranoid Negative Controls -/

/-- **Negative Control 19A (`control_wronskian_colliding_exponents_zero`)**:
Dropping `(blocks.map Prod.fst).Nodup` on `blocks = [(2, 2), (2, 2)]` collapses the `4 × 4`
exponential-polynomial Wronskian determinant identically to `0`. -/
theorem control_wronskian_colliding_exponents_zero :
    ratDet (totalBlockMult [(2, 2), (2, 2)]) (expPolyWronskianMat [(2, 2), (2, 2)]) = 0 := by
  rw [det_expPolyWronskian]
  simp only [confluentProd, crossBlockProd]
  have h0 : (2 : Rat) - 2 = 0 := by grind
  rw [h0]
  have hz : ratPow 0 (2 * 2) = 0 := by
    change ratPow 0 4 = 0
    simp only [ratPow_succ]
    grind
  rw [hz]
  grind

/-- **Negative Control 19B (`control_expPoly_order_minus_one_has_nonzero_solution`)**:
Sharpness of the jet threshold `N = ∑ μ_k`: for `blocks = [(0, 2), (1, 1)]` (`N = 3`, basis
`{1, X, e^X}`), `F(X) = -1 - X + e^X` (`coeffs = (-1, -1, 1) ≠ 0`) vanishes to order `N - 1 = 2`
(`F(0) = 0` and `F'(0) = 0`), failing to vanish only at `t = 2` (`F''(0) = 1 ≠ 0`)! -/
theorem control_expPoly_order_minus_one_has_nonzero_solution :
    let blocks : List (Rat × Nat) := [(0, 2), (1, 1)]
    let coeffs : Nat → Rat := fun c => if c == 0 then -1 else if c == 1 then -1 else 1
    totalBlockMult blocks = 3 ∧
    coeffs 2 ≠ 0 ∧
    expPolyJetAtZero blocks coeffs 0 = 0 ∧
    expPolyJetAtZero blocks coeffs 1 = 0 ∧
    expPolyJetAtZero blocks coeffs 2 = 1 := by
  dsimp only
  refine ⟨rfl, show (1 : Rat) ≠ 0 by decide, ?_, ?_, ?_⟩
  · have hrows : expandBlocks [(0, 2), (1, 1)] = [(0, 0), (0, 1), (1, 0)] := rfl
    unfold expPolyJetAtZero expPolyWronskianMat
    rw [hrows]
    change (((0 : Rat) + ((1 : Nat) : Rat) * hasseEval (monomialRat 0) 0 0 * (-1)) +
        ((1 : Nat) : Rat) * hasseEval (monomialRat 0) 0 1 * (-1)) +
        ((1 : Nat) : Rat) * hasseEval (monomialRat 0) 1 0 * 1 = 0
    rw [hasseEval_monomialRat, hasseEval_monomialRat, hasseEval_monomialRat]
    have hb0 : (((1 : Nat) : Rat)) = 1 := rfl
    have hc0 : (((certBinom 0 0 : Nat) : Rat)) = 1 := rfl
    simp only [hb0, hc0]
    simp; grind
  · have hrows : expandBlocks [(0, 2), (1, 1)] = [(0, 0), (0, 1), (1, 0)] := rfl
    unfold expPolyJetAtZero expPolyWronskianMat
    rw [hrows]
    change (((0 : Rat) + ((1 : Nat) : Rat) * hasseEval (monomialRat 1) 0 0 * (-1)) +
        ((1 : Nat) : Rat) * hasseEval (monomialRat 1) 0 1 * (-1)) +
        ((1 : Nat) : Rat) * hasseEval (monomialRat 1) 1 0 * 1 = 0
    rw [hasseEval_monomialRat, hasseEval_monomialRat, hasseEval_monomialRat]
    have hb0 : (((1 : Nat) : Rat)) = 1 := rfl
    have hc10 : (((certBinom 1 0 : Nat) : Rat)) = 1 := rfl
    have hc11 : (((certBinom 1 1 : Nat) : Rat)) = 1 := rfl
    simp only [hb0, hc10, hc11, ratPow_succ, ratPow_zero]
    simp; grind
  · have hrows : expandBlocks [(0, 2), (1, 1)] = [(0, 0), (0, 1), (1, 0)] := rfl
    unfold expPolyJetAtZero expPolyWronskianMat
    rw [hrows]
    change (((0 : Rat) + ((1 : Nat) : Rat) * hasseEval (monomialRat 2) 0 0 * (-1)) +
        ((1 : Nat) : Rat) * hasseEval (monomialRat 2) 0 1 * (-1)) +
        ((1 : Nat) : Rat) * hasseEval (monomialRat 2) 1 0 * 1 = 1
    rw [hasseEval_monomialRat, hasseEval_monomialRat, hasseEval_monomialRat]
    have hb0 : (((1 : Nat) : Rat)) = 1 := rfl
    have hc20 : (((certBinom 2 0 : Nat) : Rat)) = 1 := rfl
    have hc21 : (((certBinom 2 1 : Nat) : Rat)) = 2 := rfl
    simp only [hb0, hc20, hc21, ratPow_succ, ratPow_zero]
    simp; grind

end DiophantineParanoid.Transcendental
