import DiophantineParanoid.Transcendental.BombieriVaaler

/-!
# Sprint 16 (`DP-SPRINT16-EXTERIOR-CAUCHY-BINET`): Arbitrary-Dimension Adjugate, Matrix Determinant Lemma & General `M × N` Cauchy–Binet Theorem

Paranoid-grade, zero-`sorry` formalization of:
1. **Arbitrary-Row Laplace Expansion, Transpose Invariance & Exact Integer Adjugate Algebra**:
   - `intDet_moveRowToTop` & `intDet_expandRow`: Expansion of `intDet (n + 1) B` along any row `r < n + 1`.
   - `intDet_transpose`: `intDet L (transposeInt B) = intDet L B` for all dimensions `L : Nat`.
   - `intMul_intAdjugate_right` & `intAdjugate_mul_left`: Full two-sided integer adjugate identity
     `B * adj(B) = adj(B) * B = det(B) * I_{n+1}` over `ℤ` (valid for singular and non-singular matrices).
2. **Matrix Determinant Lemma (`intDet_add_rank1`)**:
   For every `(n + 1) × (n + 1)` integer matrix `G` and vectors `u, w : Nat → Int`,
   `det(G + u w^T) = det(G) + u^T adj(G)^T w = det(G) + ∑_{r, c} (-1)^{r+c} u_r w_c det(G^{\setminus r, \setminus c})`.
3. **General Arbitrary-Rank `M × N` Bilinear & Gram Cauchy–Binet Theorems
   (`cauchy_binet_bilinear`, `cauchy_binet_general`, `gram_det_nonneg`)**:
   For **every** `M, N : Nat` (including `M > N` and arbitrary codimension `N - M ≥ 2`) and **every**
   pair of `M × N` integer matrices `A, B`,
   `intDet M (A B^T) = ∑_{I ∈ strictSubsets M N} Δ_I(A) Δ_I(B)`,
   and `intDet M (A A^T) = ∑_{I ∈ strictSubsets M N} Δ_I(A)^2 ≥ 0`.
4. **Codimension-2 (`2 × 4`) Exterior Witness & Paranoid Negative Control
   (`cauchy_binet_2x4_witness`, `control_cauchy_binet_missing_minor_falsified`)**:
   Certifies all `binom(4, 2) = 6` compound `2 × 2` minors on `A = [[1, 2, -1, 3], [2, -1, 3, 1]]`
   (`det(A A^T) = 225`) and proves that dropping even a single `2 × 2` minor breaks the Gram determinant
   identity (`125 < 225`).
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core

/-! ### 1. Arbitrary-Row & Arbitrary-Column Laplace Expansion, Transpose & Integer Adjugate -/

/-- Matrix transpose `(i, j) ↦ B j i`. -/
def transposeInt (B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => B j i

/-- `altSign k * altSign k = 1`. -/
theorem altSign_sq (k : Nat) : altSign k * altSign k = 1 := by
  unfold altSign
  by_cases hk : k % 2 = 0
  · simp [hk]
  · have hk1 : k % 2 = 1 := by omega
    simp [hk1]

/-- `altSign (a + b) = altSign a * altSign b`. -/
theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  induction b with
  | zero =>
    have h0 : altSign 0 = 1 := rfl
    rw [Nat.add_zero, h0, Int.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, altSign_succ, altSign_succ, ih]
    grind

/-- Double sum swap for `intFinSum`. -/
theorem intFinSum_comm (m n : Nat) (f : Nat → Nat → Int) :
    intFinSum m (fun i => intFinSum n (fun j => f i j)) =
    intFinSum n (fun j => intFinSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [intFinSum_zero]
    have hz : ∀ k : Nat, intFinSum k (fun _ => (0 : Int)) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ r ihr => simp [intFinSum_succ, ihr]
    exact (hz n).symm
  | succ r ihr =>
    simp only [intFinSum_succ, ihr, ← intFinSum_add]

/-- Right distributivity of scalar multiplication across `intFinSum`. -/
theorem intFinSum_mul_const (n : Nat) (a : Int) (f : Nat → Int) :
    intFinSum n (fun j => f j * a) = intFinSum n f * a := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [intFinSum_succ, ih, Int.add_mul]

/-- Sum of `n` zeros in `Int` is `0`. -/
theorem intFinSum_const_zero (n : Nat) : intFinSum n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [intFinSum_succ, ih]

/-- Left-peeled `intFinSum`: `intFinSum (n + 1) f = f 0 + intFinSum n (fun j => f (j + 1))`. -/
theorem intFinSum_succ_left :
    ∀ (n : Nat) (f : Nat → Int),
      intFinSum (n + 1) f = f 0 + intFinSum n (fun j => f (j + 1))
  | 0, f => by simp [intFinSum]
  | m + 1, f => by
    rw [intFinSum_succ (m + 1), intFinSum_succ_left m f, intFinSum_succ m]
    omega

/-- Moves row `r` to row `0`, shifting rows `0 .. r - 1` down by `1`. -/
def moveRowToTop (B : Nat → Nat → Int) (r : Nat) : Nat → Nat → Int
  | 0, j => B r j
  | i + 1, j => B (skipIdx r i) j

/-- Moving row `r` (`r < n + 1`) to row `0` multiplies `intDet (n + 1)` by `altSign r`. -/
theorem intDet_moveRowToTop :
    ∀ (n r : Nat), r < n + 1 → ∀ (B : Nat → Nat → Int),
      intDet (n + 1) (moveRowToTop B r) = altSign r * intDet (n + 1) B
  | n, 0, _, B => by
    have ha0 : altSign 0 = 1 := rfl
    rw [ha0, Int.one_mul]
    refine intDet_congr (n + 1) ?_
    intro i _ j _
    cases i with
    | zero => rfl
    | succ k => simp [moveRowToTop, skipIdx_zero]
  | 0, _ + 1, hr, _ => by omega
  | m + 1, r + 1, hr, B => by
    have hstep : intDet (m + 2) (moveRowToTop B (r + 1)) =
        intDet (m + 2) (moveRowToTop (swapAdjRows B r) r) := by
      refine intDet_congr (m + 2) ?_
      intro i _ j _
      cases i with
      | zero =>
        simp only [moveRowToTop, swapAdjRows, beq_self_eq_true, ↓reduceIte]
      | succ k =>
        simp only [moveRowToTop, swapAdjRows, skipIdx]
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
          · have hgt : r < k := by omega
            have hn1 : ¬ (k < r) := by omega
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
    rw [hstep, intDet_moveRowToTop (m + 1) r (by omega) (swapAdjRows B r),
        intDet_swapAdjRows m r (by omega) B, altSign_succ]
    grind

/-- **Arbitrary-Row Laplace Expansion (`intDet_expandRow`)**:
For any `r < n + 1`, `intDet (n + 1) B = ∑_{c < n + 1} (-1)^{r + c} B_{r, c} det(subMatrix B r c)`. -/
theorem intDet_expandRow (n r : Nat) (hr : r < n + 1) (B : Nat → Nat → Int) :
    intDet (n + 1) B =
      intFinSum (n + 1) (fun c => altSign (r + c) * B r c * intDet n (subMatrix B r c)) := by
  have hm := intDet_moveRowToTop n r hr B
  have hsq := altSign_sq r
  have hmul : intDet (n + 1) B = altSign r * intDet (n + 1) (moveRowToTop B r) := by
    calc intDet (n + 1) B = (altSign r * altSign r) * intDet (n + 1) B := by rw [hsq]; omega
      _ = altSign r * (altSign r * intDet (n + 1) B) := by grind
      _ = altSign r * intDet (n + 1) (moveRowToTop B r) := by rw [← hm]
  rw [hmul]
  change altSign r * intFinSum (n + 1) (fun c =>
    altSign c * (moveRowToTop B r) 0 c * intDet n (subMatrix (moveRowToTop B r) 0 c)) = _
  rw [← intFinSum_const_mul]
  refine intFinSum_congr (n + 1) ?_
  intro c _
  have h0 : (moveRowToTop B r) 0 c = B r c := rfl
  have hsub : subMatrix (moveRowToTop B r) 0 c = subMatrix B r c := rfl
  rw [h0, hsub, altSign_add]
  grind

/-- **Transpose Invariance of `intDet` (`intDet_transpose`)**:
`intDet L (transposeInt B) = intDet L B` for every dimension `L : Nat`. -/
theorem intDet_transpose :
    ∀ (L : Nat) (B : Nat → Nat → Int),
      intDet L (transposeInt B) = intDet L B
  | 0, _ => rfl
  | 1, B => rfl
  | m + 2, B => by
    change intFinSum (m + 2) (fun r =>
        altSign r * B r 0 * intDet (m + 1) (subMatrix (transposeInt B) 0 r)) =
      intFinSum (m + 2) (fun c =>
        altSign c * B 0 c * intDet (m + 1) (subMatrix B 0 c))
    rw [intFinSum_succ_left (m + 1), intFinSum_succ_left (m + 1)]
    have h00 : intDet (m + 1) (subMatrix (transposeInt B) 0 0) = intDet (m + 1) (subMatrix B 0 0) := by
      have htr : subMatrix (transposeInt B) 0 0 = transposeInt (subMatrix B 0 0) := rfl
      rw [htr, intDet_transpose (m + 1) (subMatrix B 0 0)]
    rw [h00]
    have hlhs_tail :
        intFinSum (m + 1) (fun r =>
          altSign (r + 1) * B (r + 1) 0 * intDet (m + 1) (subMatrix (transposeInt B) 0 (r + 1))) =
        intFinSum (m + 1) (fun r =>
          intFinSum (m + 1) (fun c =>
            altSign (r + 1) * altSign c * B (r + 1) 0 * B 0 (c + 1) *
              intDet m (subMatrix (subMatrix B 0 (c + 1)) r 0))) := by
      refine intFinSum_congr (m + 1) ?_
      intro r _
      have htr : subMatrix (transposeInt B) 0 (r + 1) = transposeInt (subMatrix B (r + 1) 0) := rfl
      rw [htr, intDet_transpose (m + 1) (subMatrix B (r + 1) 0)]
      change altSign (r + 1) * B (r + 1) 0 *
        intFinSum (m + 1) (fun c =>
          altSign c * (subMatrix B (r + 1) 0) 0 c * intDet m (subMatrix (subMatrix B (r + 1) 0) 0 c)) = _
      rw [← intFinSum_const_mul]
      refine intFinSum_congr (m + 1) ?_
      intro c _
      have he0 : (subMatrix B (r + 1) 0) 0 c = B 0 (c + 1) := by
        simp [subMatrix, skipIdx]
      have hss : intDet m (subMatrix (subMatrix B (r + 1) 0) 0 c) =
          intDet m (subMatrix (subMatrix B 0 (c + 1)) r 0) := by
        refine intDet_congr m ?_
        intro i _ j _
        unfold subMatrix
        have hr_comm := skipIdx_comm (c₁ := 0) (c₂ := r) (Nat.zero_le r) i
        have hc_comm := skipIdx_comm (c₁ := 0) (c₂ := c) (Nat.zero_le c) j
        rw [hr_comm, hc_comm]
      rw [he0, hss]
      grind
    have hrhs_tail :
        intFinSum (m + 1) (fun c =>
          altSign (c + 1) * B 0 (c + 1) * intDet (m + 1) (subMatrix B 0 (c + 1))) =
        intFinSum (m + 1) (fun r =>
          intFinSum (m + 1) (fun c =>
            altSign (r + 1) * altSign c * B (r + 1) 0 * B 0 (c + 1) *
              intDet m (subMatrix (subMatrix B 0 (c + 1)) r 0))) := by
      rw [intFinSum_comm (m + 1) (m + 1)]
      refine intFinSum_congr (m + 1) ?_
      intro c _
      have hcol0 : intDet (m + 1) (subMatrix B 0 (c + 1)) =
          intDet (m + 1) (transposeInt (subMatrix B 0 (c + 1))) :=
        (intDet_transpose (m + 1) (subMatrix B 0 (c + 1))).symm
      rw [hcol0]
      change altSign (c + 1) * B 0 (c + 1) *
        intFinSum (m + 1) (fun r =>
          altSign r * (transposeInt (subMatrix B 0 (c + 1))) 0 r *
            intDet m (subMatrix (transposeInt (subMatrix B 0 (c + 1))) 0 r)) = _
      rw [← intFinSum_const_mul]
      refine intFinSum_congr (m + 1) ?_
      intro r _
      have he0 : (transposeInt (subMatrix B 0 (c + 1))) 0 r = B (r + 1) 0 := by
        simp [transposeInt, subMatrix, skipIdx]
      have htr : subMatrix (transposeInt (subMatrix B 0 (c + 1))) 0 r =
          transposeInt (subMatrix (subMatrix B 0 (c + 1)) r 0) := rfl
      rw [he0, htr, intDet_transpose m (subMatrix (subMatrix B 0 (c + 1)) r 0)]
      rw [altSign_succ r, altSign_succ c]
      grind
    rw [hlhs_tail, hrhs_tail]

/-- Arbitrary-column Laplace expansion (`intDet_expandCol`): derived immediately from
`intDet_transpose` and `intDet_expandRow`. -/
theorem intDet_expandCol (n c : Nat) (hc : c < n + 1) (B : Nat → Nat → Int) :
    intDet (n + 1) B =
      intFinSum (n + 1) (fun r => altSign (r + c) * B r c * intDet n (subMatrix B r c)) := by
  rw [← intDet_transpose (n + 1) B, intDet_expandRow n c hc (transposeInt B)]
  refine intFinSum_congr (n + 1) ?_
  intro r _
  have htr : subMatrix (transposeInt B) c r = transposeInt (subMatrix B r c) := rfl
  rw [htr, intDet_transpose n (subMatrix B r c), Nat.add_comm c r]
  rfl

/-- `(r, c)` cofactor `(-1)^{r + c} det(B^{\setminus r, \setminus c})` of an `(n + 1) × (n + 1)` matrix. -/
def intCofactor (n : Nat) (B : Nat → Nat → Int) (r c : Nat) : Int :=
  altSign (r + c) * intDet n (subMatrix B r c)

/-- Classical `(n + 1) × (n + 1)` integer adjugate matrix `adj(B)_{i, j} = cofactor(B)_{j, i}`. -/
def intAdjugate (n : Nat) (B : Nat → Nat → Int) (i j : Nat) : Int :=
  intCofactor n B j i

/-- **Right Integer Adjugate Identity (`intMul_intAdjugate_right`)**:
For every `(n + 1) × (n + 1)` integer matrix `B` and `r₁, r₂ < n + 1`,
`∑_{c=0}^n B_{r₁, c} * adj(B)_{c, r₂} = if r₁ = r₂ then det(B) else 0`. -/
theorem intMul_intAdjugate_right (n : Nat) (B : Nat → Nat → Int)
    {r₁ r₂ : Nat} (hr₁ : r₁ < n + 1) (hr₂ : r₂ < n + 1) :
    intFinSum (n + 1) (fun c => B r₁ c * intAdjugate n B c r₂) =
      if r₁ = r₂ then intDet (n + 1) B else 0 := by
  by_cases heq : r₁ = r₂
  · subst heq
    simp only [↓reduceIte]
    rw [intDet_expandRow n r₁ hr₁ B]
    refine intFinSum_congr (n + 1) ?_
    intro c _
    unfold intAdjugate intCofactor
    grind
  · simp only [heq, ↓reduceIte]
    let B' : Nat → Nat → Int := fun i j => if i == r₂ then B r₁ j else B i j
    have hexp := intDet_expandRow n r₂ hr₂ B'
    have hdet0 : intDet (n + 1) B' = 0 := by
      by_cases hlt : r₁ < r₂
      · refine intDet_zero_of_eq_rows (n + 1) (r₂ - r₁ - 1) r₁ B' (by omega) ?_
        intro j _
        have hidx : r₁ + (r₂ - r₁ - 1) + 1 = r₂ := by omega
        rw [hidx]
        unfold B'
        have hb1 : (r₁ == r₂) = false := by
          cases h : (r₁ == r₂)
          · rfl
          · exfalso; exact heq (eq_of_beq h)
        simp [hb1]
      · have hgt : r₂ < r₁ := by omega
        refine intDet_zero_of_eq_rows (n + 1) (r₁ - r₂ - 1) r₂ B' (by omega) ?_
        intro j _
        have hidx : r₂ + (r₁ - r₂ - 1) + 1 = r₁ := by omega
        rw [hidx]
        unfold B'
        have hb1 : (r₁ == r₂) = false := by
          cases h : (r₁ == r₂)
          · rfl
          · exfalso; exact heq (eq_of_beq h)
        simp [hb1]
    rw [hdet0] at hexp
    rw [hexp]
    refine intFinSum_congr (n + 1) ?_
    intro c _
    have hrow : B' r₂ c = B r₁ c := by unfold B'; simp
    have hsub : intDet n (subMatrix B' r₂ c) = intDet n (subMatrix B r₂ c) := by
      refine intDet_congr n ?_
      intro i _ j _
      unfold subMatrix B' skipIdx
      have hne : ((if i < r₂ then i else i + 1) == r₂) = false := by
        cases h : ((if i < r₂ then i else i + 1) == r₂)
        · rfl
        · have he := eq_of_beq h
          split at he <;> omega
      rw [hne]
      rfl
    rw [hrow, hsub]
    unfold intAdjugate intCofactor
    grind

/-- **Left Integer Adjugate Identity (`intAdjugate_mul_left`)**:
For every `(n + 1) × (n + 1)` integer matrix `B` and `c₁, c₂ < n + 1`,
`∑_{r=0}^n adj(B)_{c₁, r} * B_{r, c₂} = if c₁ = c₂ then det(B) else 0`. -/
theorem intAdjugate_mul_left (n : Nat) (B : Nat → Nat → Int)
    {c₁ c₂ : Nat} (hc₁ : c₁ < n + 1) (hc₂ : c₂ < n + 1) :
    intFinSum (n + 1) (fun r => intAdjugate n B c₁ r * B r c₂) =
      if c₁ = c₂ then intDet (n + 1) B else 0 := by
  have htr := intMul_intAdjugate_right n (transposeInt B) hc₂ hc₁
  rw [intDet_transpose (n + 1) B] at htr
  have hsum_eq :
      intFinSum (n + 1) (fun r => intAdjugate n B c₁ r * B r c₂) =
      intFinSum (n + 1) (fun r => (transposeInt B) c₂ r * intAdjugate n (transposeInt B) r c₁) := by
    refine intFinSum_congr (n + 1) ?_
    intro r _
    unfold intAdjugate intCofactor transposeInt
    have hsub : subMatrix (fun i j => B j i) c₁ r = transposeInt (subMatrix B r c₁) := rfl
    rw [hsub, intDet_transpose n (subMatrix B r c₁), Nat.add_comm c₁ r]
    grind
  rw [hsum_eq, htr]
  by_cases h : c₁ = c₂
  · subst h; simp
  · have h2 : c₂ ≠ c₁ := fun h' => h h'.symm
    simp [h, h2]

/-! ### 2. The Matrix Determinant Lemma (`intDet_add_rank1`) -/

/-- Symmetric off-diagonal alternating cancellation:
if `W j₁ j₂ = W j₂ j₁` for `j₁ ≤ j₂ < K + 2`, then
`∑_{c₁ < K + 2} ∑_{c₂ < K + 1} (-1)^{c₁ + c₂} W(c₁, skipIdx c₁ c₂) = 0`. -/
theorem altSign_offDiag_pair_cancel :
    ∀ (K : Nat) (W : Nat → Nat → Int),
      (∀ j₁ < K + 2, ∀ j₂ < K + 2, j₁ ≤ j₂ → W j₁ j₂ = W j₂ j₁) →
      intFinSum (K + 2) (fun c₁ =>
        intFinSum (K + 1) (fun c₂ =>
          altSign c₁ * altSign c₂ * W c₁ (skipIdx c₁ c₂))) = 0
  | 0, W, hW => by
    simp only [intFinSum]
    have hs00 : skipIdx 0 0 = 1 := rfl
    have hs10 : skipIdx 1 0 = 0 := rfl
    have ha0 : altSign 0 = 1 := rfl
    have ha1 : altSign 1 = -1 := rfl
    rw [hs00, hs10, ha0, ha1, hW 0 (by decide) 1 (by decide) (by decide)]
    omega
  | r + 1, W, hW => by
    rw [intFinSum_succ (r + 2)]
    have hsplit :
        intFinSum (r + 2) (fun c₁ =>
          intFinSum (r + 2) (fun c₂ => altSign c₁ * altSign c₂ * W c₁ (skipIdx c₁ c₂))) =
        intFinSum (r + 2) (fun c₁ =>
          intFinSum (r + 1) (fun c₂ => altSign c₁ * altSign c₂ * W c₁ (skipIdx c₁ c₂))) +
        intFinSum (r + 2) (fun c₁ =>
          altSign c₁ * altSign (r + 1) * W c₁ (r + 2)) := by
      rw [← intFinSum_add]
      refine intFinSum_congr (r + 2) ?_
      intro c₁ hc₁
      rw [intFinSum_succ (r + 1)]
      have hsk : skipIdx c₁ (r + 1) = r + 2 := by
        unfold skipIdx
        have hnot : ¬ (r + 1 < c₁) := by omega
        simp [hnot]
      rw [hsk]
    rw [hsplit,
        altSign_offDiag_pair_cancel r W (fun j₁ hj₁ j₂ hj₂ hle => hW j₁ (by omega) j₂ (by omega) hle)]
    have hrem :
        intFinSum (r + 2) (fun c₂ =>
          altSign (r + 2) * altSign c₂ * W (r + 2) (skipIdx (r + 2) c₂)) =
        intFinSum (r + 2) (fun c => -(altSign c * altSign (r + 1) * W c (r + 2))) := by
      refine intFinSum_congr (r + 2) ?_
      intro c hc
      have hsk : skipIdx (r + 2) c = c := by unfold skipIdx; simp [hc]
      rw [hsk, hW c (by omega) (r + 2) (by omega) (by omega), altSign_succ (r + 1)]
      grind
    rw [hrem, intFinSum_neg]
    omega

/-- **Matrix Determinant Lemma (`intDet_add_rank1`)**:
For every `n : Nat`, `(n + 1) × (n + 1)` integer matrix `G`, and vectors `u, w : Nat → Int`,
`det(G + u w^T) = det(G) + ∑_{r < n + 1} ∑_{c < n + 1} u_r w_c cofactor(G)_{r, c}`. -/
theorem intDet_add_rank1 :
    ∀ (n : Nat) (G : Nat → Nat → Int) (u w : Nat → Int),
      intDet (n + 1) (fun i j => G i j + u i * w j) =
        intDet (n + 1) G +
        intFinSum (n + 1) (fun r =>
          intFinSum (n + 1) (fun c => u r * w c * intCofactor n G r c))
  | 0, G, u, w => by
    simp only [intDet, intFinSum, intCofactor]
    have ha0 : altSign 0 = 1 := rfl
    rw [ha0]
    grind
  | m + 1, G, u, w => by
    change intFinSum (m + 2) (fun c =>
        altSign c * (G 0 c + u 0 * w c) *
          intDet (m + 1) (subMatrix (fun i j => G i j + u i * w j) 0 c)) = _
    have hsub_ih : ∀ c : Nat,
        intDet (m + 1) (subMatrix (fun i j => G i j + u i * w j) 0 c) =
          intDet (m + 1) (subMatrix G 0 c) +
          intFinSum (m + 1) (fun r' =>
            intFinSum (m + 1) (fun c' =>
              u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c')) := by
      intro c
      have heq_mat : subMatrix (fun i j => G i j + u i * w j) 0 c =
          (fun i j => (subMatrix G 0 c) i j + u (i + 1) * w (skipIdx c j)) := rfl
      rw [heq_mat]
      exact intDet_add_rank1 m (subMatrix G 0 c) (fun i => u (i + 1)) (fun j => w (skipIdx c j))
    -- Split into 4 sums: S_det + S_r0 + S_quad + S_tail
    have hsplit4 :
        intFinSum (m + 2) (fun c =>
          altSign c * (G 0 c + u 0 * w c) *
            intDet (m + 1) (subMatrix (fun i j => G i j + u i * w j) 0 c)) =
        intFinSum (m + 2) (fun c => altSign c * G 0 c * intDet (m + 1) (subMatrix G 0 c)) +
        intFinSum (m + 2) (fun c => u 0 * w c * intCofactor (m + 1) G 0 c) +
        intFinSum (m + 2) (fun c =>
          altSign c * (u 0 * w c) *
            intFinSum (m + 1) (fun r' =>
              intFinSum (m + 1) (fun c' =>
                u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) +
        intFinSum (m + 2) (fun c =>
          altSign c * G 0 c *
            intFinSum (m + 1) (fun r' =>
              intFinSum (m + 1) (fun c' =>
                u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) := by
      rw [← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
      refine intFinSum_congr (m + 2) ?_
      intro c _
      rw [hsub_ih c]
      unfold intCofactor
      rw [Nat.zero_add]
      grind
    rw [hsplit4]
    -- 1. Show quadratic u_0 * u_{r'+1} term vanishes by altSign_offDiag_pair_cancel!
    have hquad0 :
        intFinSum (m + 2) (fun c =>
          altSign c * (u 0 * w c) *
            intFinSum (m + 1) (fun r' =>
              intFinSum (m + 1) (fun c' =>
                u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) = 0 := by
      have hpull :
          intFinSum (m + 2) (fun c =>
            altSign c * (u 0 * w c) *
              intFinSum (m + 1) (fun r' =>
                intFinSum (m + 1) (fun c' =>
                  u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) =
          intFinSum (m + 1) (fun r' =>
            u 0 * u (r' + 1) * altSign r' *
              intFinSum (m + 2) (fun c =>
                intFinSum (m + 1) (fun c' =>
                  altSign c * altSign c' *
                    (w c * w (skipIdx c c') *
                      intDet m (subMatrix (subMatrix G 0 c) r' c'))))) := by
        have hpush_rhs :
            intFinSum (m + 1) (fun r' =>
              u 0 * u (r' + 1) * altSign r' *
                intFinSum (m + 2) (fun c =>
                  intFinSum (m + 1) (fun c' =>
                    altSign c * altSign c' *
                      (w c * w (skipIdx c c') *
                        intDet m (subMatrix (subMatrix G 0 c) r' c'))))) =
            intFinSum (m + 1) (fun r' =>
              intFinSum (m + 2) (fun c =>
                intFinSum (m + 1) (fun c' =>
                  (u 0 * u (r' + 1) * altSign r') *
                    (altSign c * altSign c' *
                      (w c * w (skipIdx c c') *
                        intDet m (subMatrix (subMatrix G 0 c) r' c')))))) := by
          refine intFinSum_congr (m + 1) ?_
          intro r' _
          rw [← intFinSum_const_mul]
          refine intFinSum_congr (m + 2) ?_
          intro c _
          rw [← intFinSum_const_mul]
        rw [hpush_rhs, ← intFinSum_comm (m + 2) (m + 1)]
        refine intFinSum_congr (m + 2) ?_
        intro c _
        rw [← intFinSum_const_mul]
        refine intFinSum_congr (m + 1) ?_
        intro r' _
        rw [← intFinSum_const_mul]
        refine intFinSum_congr (m + 1) ?_
        intro c' _
        unfold intCofactor
        rw [altSign_add r' c']
        grind
      rw [hpull]
      have hinner0 : ∀ r' : Nat,
          intFinSum (m + 2) (fun c =>
            intFinSum (m + 1) (fun c' =>
              altSign c * altSign c' *
                (w c * w (skipIdx c c') *
                  intDet m (subMatrix (subMatrix G 0 c) r' c')))) = 0 := by
        intro r'
        let minor2 : Nat → Nat → Int := fun j₁ j₂ =>
          if j₁ ≤ j₂ then
            intDet m (subMatrix (subMatrix G 0 j₁) r' (j₂ - 1))
          else
            intDet m (subMatrix (subMatrix G 0 j₂) r' (j₁ - 1))
        have hmeq : ∀ c₁ c₂ : Nat,
            intDet m (subMatrix (subMatrix G 0 c₁) r' c₂) = minor2 c₁ (skipIdx c₁ c₂) := by
          intro c₁ c₂
          unfold minor2
          by_cases hlt : c₂ < c₁
          · have hsk : skipIdx c₁ c₂ = c₂ := by unfold skipIdx; simp [hlt]
            rw [hsk]
            have hnot : ¬ (c₁ ≤ c₂) := by omega
            simp only [hnot, ↓reduceIte]
            refine intDet_congr m ?_
            intro i _ j _
            unfold subMatrix
            have hcol := skipIdx_comm (c₁ := c₂) (c₂ := c₁ - 1) (by omega) j
            have hc1 : c₁ - 1 + 1 = c₁ := by omega
            rw [hc1] at hcol
            rw [hcol]
          · have hsk : skipIdx c₁ c₂ = c₂ + 1 := by unfold skipIdx; simp [hlt]
            rw [hsk]
            have hle : c₁ ≤ c₂ + 1 := by omega
            simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
        let W : Nat → Nat → Int := fun j₁ j₂ => w j₁ * w j₂ * minor2 j₁ j₂
        have hrw :
            intFinSum (m + 2) (fun c =>
              intFinSum (m + 1) (fun c' =>
                altSign c * altSign c' *
                  (w c * w (skipIdx c c') *
                    intDet m (subMatrix (subMatrix G 0 c) r' c')))) =
            intFinSum (m + 2) (fun c =>
              intFinSum (m + 1) (fun c' =>
                altSign c * altSign c' * W c (skipIdx c c'))) := by
          refine intFinSum_congr (m + 2) ?_
          intro c _
          refine intFinSum_congr (m + 1) ?_
          intro c' _
          rw [hmeq c c']
        rw [hrw]
        refine altSign_offDiag_pair_cancel m W ?_
        intro j₁ _ j₂ _ hle
        by_cases heq : j₁ = j₂
        · subst heq; rfl
        · unfold W minor2
          have hnot : ¬ (j₂ ≤ j₁) := by omega
          simp only [hle, hnot, ↓reduceIte]
          grind
      have hzero_sum :
          intFinSum (m + 1) (fun r' =>
            u 0 * u (r' + 1) * altSign r' *
              intFinSum (m + 2) (fun c =>
                intFinSum (m + 1) (fun c' =>
                  altSign c * altSign c' *
                    (w c * w (skipIdx c c') *
                      intDet m (subMatrix (subMatrix G 0 c) r' c'))))) =
          intFinSum (m + 1) (fun _ => 0) := by
        refine intFinSum_congr (m + 1) ?_
        intro r' _
        rw [hinner0 r']
        omega
      rw [hzero_sum, intFinSum_const_zero]
    rw [hquad0]
    -- 2. Show S_tail equals ∑_{r' < m + 1} ∑_{k < m + 2} u (r' + 1) * w k * intCofactor (m + 1) G (r' + 1) k!
    -- Notice: for fixed r' and unordered pair of distinct columns (c, k = skipIdx c c'),
    -- re-indexing by (k < m + 2, c_idx < m + 1 with c = skipIdx k c_idx) matches Row-0 Laplace of subMatrix G (r' + 1) k!
    have hbij_sum : ∀ (F : Nat → Nat → Int),
        intFinSum (m + 2) (fun c =>
          intFinSum (m + 1) (fun c' => F c (skipIdx c c'))) =
        intFinSum (m + 2) (fun k =>
          intFinSum (m + 1) (fun c_idx => F (skipIdx k c_idx) k)) := by
      -- Prove for general K : Nat!
      have hgen : ∀ (K : Nat) (F : Nat → Nat → Int),
          intFinSum (K + 1) (fun c => intFinSum K (fun c' => F c (skipIdx c c'))) =
          intFinSum (K + 1) (fun k => intFinSum K (fun c_idx => F (skipIdx k c_idx) k)) := by
        intro K
        induction K with
        | zero => intros; rfl
        | succ r ihr =>
          intro F
          rw [intFinSum_succ (r + 1), intFinSum_succ (r + 1)]
          have hL :
              intFinSum (r + 1) (fun c => intFinSum (r + 1) (fun c' => F c (skipIdx c c'))) =
              intFinSum (r + 1) (fun c => intFinSum r (fun c' => F c (skipIdx c c'))) +
              intFinSum (r + 1) (fun c => F c (r + 1)) := by
            rw [← intFinSum_add]
            refine intFinSum_congr (r + 1) ?_
            intro c hc
            rw [intFinSum_succ r]
            have hsk : skipIdx c r = r + 1 := by unfold skipIdx; split <;> omega
            rw [hsk]
          have hR :
              intFinSum (r + 1) (fun k => intFinSum (r + 1) (fun ci => F (skipIdx k ci) k)) =
              intFinSum (r + 1) (fun k => intFinSum r (fun ci => F (skipIdx k ci) k)) +
              intFinSum (r + 1) (fun k => F (r + 1) k) := by
            rw [← intFinSum_add]
            refine intFinSum_congr (r + 1) ?_
            intro k hk
            rw [intFinSum_succ r]
            have hsk : skipIdx k r = r + 1 := by unfold skipIdx; split <;> omega
            rw [hsk]
          have hlastL : intFinSum (r + 1) (fun c' => F (r + 1) (skipIdx (r + 1) c')) =
              intFinSum (r + 1) (fun k => F (r + 1) k) := by
            refine intFinSum_congr (r + 1) ?_
            intro k hk
            have hsk : skipIdx (r + 1) k = k := by unfold skipIdx; simp [hk]
            rw [hsk]
          have hlastR : intFinSum (r + 1) (fun ci => F (skipIdx (r + 1) ci) (r + 1)) =
              intFinSum (r + 1) (fun c => F c (r + 1)) := by
            refine intFinSum_congr (r + 1) ?_
            intro c hc
            have hsk : skipIdx (r + 1) c = c := by unfold skipIdx; simp [hc]
            rw [hsk]
          rw [hL, hR, hlastL, hlastR, ihr F]
          omega
      exact hgen (m + 1)
    have htail_eq :
        intFinSum (m + 2) (fun c =>
          altSign c * G 0 c *
            intFinSum (m + 1) (fun r' =>
              intFinSum (m + 1) (fun c' =>
                u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) =
        intFinSum (m + 1) (fun r' =>
          intFinSum (m + 2) (fun k =>
            u (r' + 1) * w k * intCofactor (m + 1) G (r' + 1) k)) := by
      have hp1 :
          intFinSum (m + 2) (fun c =>
            altSign c * G 0 c *
              intFinSum (m + 1) (fun r' =>
                intFinSum (m + 1) (fun c' =>
                  u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) =
          intFinSum (m + 1) (fun r' =>
            intFinSum (m + 2) (fun c =>
              intFinSum (m + 1) (fun c' =>
                altSign c * G 0 c *
                  (u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c')))) := by
        rw [← intFinSum_comm (m + 2) (m + 1)]
        refine intFinSum_congr (m + 2) ?_
        intro c _
        rw [← intFinSum_const_mul]
        refine intFinSum_congr (m + 1) ?_
        intro r' _
        rw [← intFinSum_const_mul]
      rw [hp1]
      refine intFinSum_congr (m + 1) ?_
      intro r' _
      -- Express inner term purely as F c (skipIdx c c')!
      let F : Nat → Nat → Int := fun c k =>
        let c' := if k < c then k else k - 1
        altSign c * G 0 c * (u (r' + 1) * w k * intCofactor m (subMatrix G 0 c) r' c')
      have hF_apply : ∀ c c' : Nat,
          F c (skipIdx c c') =
            altSign c * G 0 c *
              (u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c') := by
        intro c c'
        unfold F skipIdx
        by_cases hlt : c' < c
        · simp [hlt]
        · have hn : ¬ (c' + 1 < c) := by omega
          simp [hlt, hn]
      have hl1 :
          intFinSum (m + 2) (fun c =>
            intFinSum (m + 1) (fun c' =>
              altSign c * G 0 c *
                (u (r' + 1) * w (skipIdx c c') * intCofactor m (subMatrix G 0 c) r' c'))) =
          intFinSum (m + 2) (fun c =>
            intFinSum (m + 1) (fun c' => F c (skipIdx c c'))) := by
        refine intFinSum_congr (m + 2) ?_
        intro c _
        refine intFinSum_congr (m + 1) ?_
        intro c' _
        exact (hF_apply c c').symm
      rw [hl1, hbij_sum F]
      refine intFinSum_congr (m + 2) ?_
      intro k _
      unfold intCofactor
      change intFinSum (m + 1) (fun ci => F (skipIdx k ci) k) =
        u (r' + 1) * w k *
          (altSign (r' + 1 + k) *
            intFinSum (m + 1) (fun ci =>
              altSign ci * (subMatrix G (r' + 1) k) 0 ci *
                intDet m (subMatrix (subMatrix G (r' + 1) k) 0 ci)))
      rw [← intFinSum_const_mul, ← intFinSum_const_mul]
      refine intFinSum_congr (m + 1) ?_
      intro ci _
      unfold F intCofactor
      have h0row : (subMatrix G (r' + 1) k) 0 ci = G 0 (skipIdx k ci) := by
        simp [subMatrix, skipIdx]
      rw [h0row]
      by_cases hlt : ci < k
      · have hsk : skipIdx k ci = ci := by unfold skipIdx; simp [hlt]
        rw [hsk]
        have hn : ¬ (k < ci) := by omega
        simp only [hn, ↓reduceIte]
        have hsub_eq : intDet m (subMatrix (subMatrix G 0 ci) r' (k - 1)) =
            intDet m (subMatrix (subMatrix G (r' + 1) k) 0 ci) := by
          refine intDet_congr m ?_
          intro i _ j _
          unfold subMatrix
          have hr_c := skipIdx_comm (c₁ := 0) (c₂ := r') (Nat.zero_le r') i
          have hc_c := skipIdx_comm (c₁ := ci) (c₂ := k - 1) (by omega) j
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1] at hc_c
          rw [hr_c, hc_c]
        rw [hsub_eq]
        have hsgn : altSign ci * altSign (r' + (k - 1)) =
            altSign (r' + 1 + k) * altSign ci := by
          have hk_eq : r' + 1 + k = (r' + (k - 1)) + 2 := by omega
          rw [hk_eq, altSign_succ, altSign_succ]
          grind
        grind
      · have hsk : skipIdx k ci = ci + 1 := by unfold skipIdx; simp [hlt]
        rw [hsk]
        have hlt2 : k < ci + 1 := by omega
        simp only [hlt2, ↓reduceIte]
        have hsub_eq : intDet m (subMatrix (subMatrix G 0 (ci + 1)) r' k) =
            intDet m (subMatrix (subMatrix G (r' + 1) k) 0 ci) := by
          refine intDet_congr m ?_
          intro i _ j _
          unfold subMatrix
          have hr_c := skipIdx_comm (c₁ := 0) (c₂ := r') (Nat.zero_le r') i
          have hc_c := skipIdx_comm (c₁ := k) (c₂ := ci) (by omega) j
          rw [hr_c, hc_c]
        rw [hsub_eq]
        rw [altSign_succ ci, altSign_add r' k, altSign_add (r' + 1) k, altSign_succ r']
        grind
    rw [htail_eq, intFinSum_succ_left (m + 1) (fun r => intFinSum (m + 2) (fun c => u r * w c * intCofactor (m + 1) G r c))]
    have hdet_def : intFinSum (m + 2) (fun c => altSign c * G 0 c * intDet (m + 1) (subMatrix G 0 c)) =
        intDet (m + 2) G := rfl
    rw [hdet_def]
    grind

/-! ### 3. General Arbitrary-Rank `M × N` Bilinear & Gram Cauchy–Binet Theorem -/

/-- Enumerates all `binom(N, M)` strictly increasing `M`-element column index tuples in `{0, ..., N - 1}`
(ordered right-Appended: `I` does not use `N`, or `J ++ [N]`). -/
def strictSubsets : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | m + 1, n + 1 =>
    strictSubsets (m + 1) n ++ (strictSubsets m n).map (fun J => J ++ [n])

/-- Sum of an integer list. -/
def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

/-- `intListSum` distributes over `++`. -/
theorem intListSum_append :
    ∀ (xs ys : List Int), intListSum (xs ++ ys) = intListSum xs + intListSum ys
  | [], ys => by simp [intListSum]
  | x :: xs, ys => by simp only [List.cons_append, intListSum, intListSum_append xs ys]; omega

/-- `intListSum` congruence on `List.map`. -/
theorem intListSum_map_congr {α : Type} :
    ∀ (l : List α) {f g : α → Int}, (∀ x ∈ l, f x = g x) →
      intListSum (l.map f) = intListSum (l.map g)
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.map_cons, intListSum]
    rw [h x List.mem_cons_self, intListSum_map_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Pointwise addition inside `intListSum (l.map ...)`. -/
theorem intListSum_map_add {α : Type} :
    ∀ (l : List α) (f g : α → Int),
      intListSum (l.map (fun x => f x + g x)) = intListSum (l.map f) + intListSum (l.map g)
  | [], _, _ => rfl
  | x :: xs, f, g => by
    simp only [List.map_cons, intListSum, intListSum_map_add xs f g]
    omega

/-- Constant scalar multiplication pulls out of `intListSum (l.map ...)`. -/
theorem intListSum_map_const_mul {α : Type} :
    ∀ (l : List α) (c : Int) (f : α → Int),
      intListSum (l.map (fun x => c * f x)) = c * intListSum (l.map f)
  | [], _, _ => by simp [intListSum]
  | x :: xs, c, f => by
    simp only [List.map_cons, intListSum, intListSum_map_const_mul xs c f, Int.mul_add]

/-- Commutes `intFinSum K` with `intListSum (l.map ...)`. -/
theorem intListSum_comm_finSum {α : Type} (l : List α) (K : Nat) (F : α → Nat → Int) :
    intListSum (l.map (fun x => intFinSum K (fun k => F x k))) =
    intFinSum K (fun k => intListSum (l.map (fun x => F x k))) := by
  induction K with
  | zero =>
    simp only [intFinSum_zero]
    induction l with
    | nil => rfl
    | cons _ xs ih => simp [intListSum, ih]
  | succ r ihr =>
    simp only [intFinSum_succ]
    rw [intListSum_map_add, ihr]

/-- Every index list `J ∈ strictSubsets M N` has exact length `M`. -/
theorem strictSubsets_length :
    ∀ (M N : Nat) {I : List Nat}, I ∈ strictSubsets M N → I.length = M
  | 0, _, _, h => by
    simp only [strictSubsets, List.mem_singleton] at h
    subst h; rfl
  | _ + 1, 0, _, h => by simp [strictSubsets] at h
  | m + 1, n + 1, I, h => by
    simp only [strictSubsets, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 => exact strictSubsets_length (m + 1) n h1
    | inr h2 =>
      rcases h2 with ⟨J, hJ, rfl⟩
      simp [strictSubsets_length m n hJ]

/-- Lookup column `I[j]` (`0` out of bounds). -/
def colIdxAt (I : List Nat) (j : Nat) : Nat :=
  I.getD j 0

/-- Submatrix of `A` restricted to column tuple `I`. -/
def selectCols (A : Nat → Nat → Int) (I : List Nat) : Nat → Nat → Int :=
  fun i j => A i (colIdxAt I j)

/-- Compound `M × M` minor `Δ_I(A) = det_M(A_{*, I})`. -/
def compoundMinor (M : Nat) (A : Nat → Nat → Int) (I : List Nat) : Int :=
  intDet M (selectCols A I)

/-- Integer `M × M` inner-product matrix `(A B^T)_{i, j} = ∑_{k < N} A_{i, k} B_{j, k}`. -/
def gramPair (N : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => intFinSum N (fun k => A i k * B j k)

/-- Determinant of an `(m + 1) × (m + 1)` all-zero matrix vanishes. -/
theorem intDet_zero_mat (m : Nat) : intDet (m + 1) (fun _ _ => (0 : Int)) = 0 := by
  change intFinSum (m + 1) (fun c => altSign c * 0 * intDet m (subMatrix (fun _ _ => 0) 0 c)) = 0
  have hz : intFinSum (m + 1) (fun c => altSign c * 0 * intDet m (subMatrix (fun _ _ => 0) 0 c)) =
      intFinSum (m + 1) (fun _ => 0) := by
    refine intFinSum_congr (m + 1) ?_
    intro _ _; omega
  rw [hz, intFinSum_const_zero]

/-- `colIdxAt (J ++ [n]) j` equals `colIdxAt J j` for `j < J.length`, and `n` at `j = J.length`. -/
theorem colIdxAt_append_singleton :
    ∀ (J : List Nat) (n j : Nat),
      colIdxAt (J ++ [n]) j =
        if j < J.length then colIdxAt J j
        else if j == J.length then n
        else 0
  | [], n, 0 => rfl
  | [], _, _ + 1 => rfl
  | x :: xs, n, 0 => by simp [colIdxAt]
  | x :: xs, n, j + 1 => by
    change colIdxAt (xs ++ [n]) j = _
    rw [colIdxAt_append_singleton xs n j]
    simp only [List.length_cons]
    by_cases hlt : j < xs.length
    · have hlt1 : j + 1 < xs.length + 1 := Nat.succ_lt_succ hlt
      simp [hlt, hlt1, colIdxAt]
    · have hn1 : ¬ (j + 1 < xs.length + 1) := by omega
      have hbeq : ((j + 1 == xs.length + 1) = (j == xs.length)) := by
        by_cases he : j = xs.length
        · subst he; simp
        · have hb1 : (j + 1 == xs.length + 1) = false := by
            cases h : (j + 1 == xs.length + 1)
            · rfl
            · exfalso; exact he (by have := eq_of_beq h; omega)
          have hb2 : (j == xs.length) = false := by
            cases h : (j == xs.length)
            · rfl
            · exfalso; exact he (eq_of_beq h)
          rw [hb1, hb2]
      simp [hlt, hn1, hbeq]

/-- Expanding `compoundMinor (m + 1) A (J ++ [n])` (where `J.length = m`) along its last column `m`. -/
theorem compoundMinor_append_last (m n : Nat) (A : Nat → Nat → Int)
    {J : List Nat} (hJ : J.length = m) :
    compoundMinor (m + 1) A (J ++ [n]) =
      intFinSum (m + 1) (fun r =>
        altSign (r + m) * A r n * compoundMinor m (fun i k => A (skipIdx r i) k) J) := by
  unfold compoundMinor
  rw [intDet_expandCol m m (Nat.lt_succ_self m) (selectCols A (J ++ [n]))]
  refine intFinSum_congr (m + 1) ?_
  intro r _
  have hlast : (selectCols A (J ++ [n])) r m = A r n := by
    unfold selectCols
    rw [colIdxAt_append_singleton, hJ]
    simp
  have hsub : intDet m (subMatrix (selectCols A (J ++ [n])) r m) =
      intDet m (selectCols (fun i k => A (skipIdx r i) k) J) := by
    refine intDet_congr m ?_
    intro i _ j hj
    unfold subMatrix selectCols
    have hsk : skipIdx m j = j := by unfold skipIdx; simp [hj]
    rw [hsk, colIdxAt_append_singleton, hJ]
    simp [hj]
  rw [hlast, hsub]

/-- **General Arbitrary-Rank `M × N` Polarized Bilinear Cauchy–Binet Theorem (`cauchy_binet_bilinear`)**:
For **all** dimensions `M, N : Nat` and **all** `M × N` integer matrices `A, B`,
`intDet M (A B^T) = ∑_{I ∈ strictSubsets M N} Δ_I(A) * Δ_I(B)`. -/
theorem cauchy_binet_bilinear :
    ∀ (M N : Nat) (A B : Nat → Nat → Int),
      intDet M (gramPair N A B) =
        intListSum ((strictSubsets M N).map (fun I => compoundMinor M A I * compoundMinor M B I))
  | 0, _, _, _ => by simp [intDet, strictSubsets, intListSum, compoundMinor]
  | m + 1, 0, A, B => by
    simp only [strictSubsets, List.map_nil, intListSum]
    have hzero : gramPair 0 A B = (fun _ _ => (0 : Int)) := rfl
    rw [hzero]
    exact intDet_zero_mat m
  | m + 1, n + 1, A, B => by
    -- Notice gramPair (n + 1) A B is a rank-1 update of gramPair n A B by u_i = A i n, w_j = B j n!
    have hgram_step : gramPair (n + 1) A B =
        (fun i j => gramPair n A B i j + A i n * B j n) := rfl
    rw [hgram_step, intDet_add_rank1 m (gramPair n A B) (fun i => A i n) (fun j => B j n)]
    rw [cauchy_binet_bilinear (m + 1) n A B]
    simp only [strictSubsets, List.map_append, intListSum_append, List.map_map]
    -- Show the rank-1 cofactor sum matches the `J ++ [n]` compound-minor sum!
    have hnew_minors :
        intFinSum (m + 1) (fun r =>
          intFinSum (m + 1) (fun c =>
            A r n * B c n * intCofactor m (gramPair n A B) r c)) =
        intListSum ((strictSubsets m n).map
          ((fun I => compoundMinor (m + 1) A I * compoundMinor (m + 1) B I) ∘
            fun J => J ++ [n])) := by
      -- First rewrite each cofactor via outer IH `cauchy_binet_bilinear m n`!
      have hcof_ih : ∀ r c : Nat,
          intCofactor m (gramPair n A B) r c =
            altSign (r + c) *
              intListSum ((strictSubsets m n).map (fun J =>
                compoundMinor m (fun i k => A (skipIdx r i) k) J *
                compoundMinor m (fun j k => B (skipIdx c j) k) J)) := by
        intro r c
        unfold intCofactor
        have hsub_gram : subMatrix (gramPair n A B) r c =
            gramPair n (fun i k => A (skipIdx r i) k) (fun j k => B (skipIdx c j) k) := rfl
        rw [hsub_gram, cauchy_binet_bilinear m n]
      -- Expand RHS compoundMinor (J ++ [n]) via compoundMinor_append_last!
      have hrhs_expand :
          intListSum ((strictSubsets m n).map
            ((fun I => compoundMinor (m + 1) A I * compoundMinor (m + 1) B I) ∘
              fun J => J ++ [n])) =
          intListSum ((strictSubsets m n).map (fun J =>
            intFinSum (m + 1) (fun r =>
              intFinSum (m + 1) (fun c =>
                A r n * B c n * altSign (r + c) *
                  (compoundMinor m (fun i k => A (skipIdx r i) k) J *
                   compoundMinor m (fun j k => B (skipIdx c j) k) J))))) := by
        refine intListSum_map_congr (strictSubsets m n) ?_
        intro J hJ
        have hlen : J.length = m := strictSubsets_length m n hJ
        simp only [Function.comp_apply]
        rw [compoundMinor_append_last m n A hlen, compoundMinor_append_last m n B hlen]
        rw [← intFinSum_mul_const]
        refine intFinSum_congr (m + 1) ?_
        intro r _
        rw [← intFinSum_const_mul]
        refine intFinSum_congr (m + 1) ?_
        intro c _
        have hsgn : altSign (r + m) * altSign (c + m) = altSign (r + c) := by
          rw [altSign_add r m, altSign_add c m, altSign_add r c]
          have hsq := altSign_sq m
          calc (altSign r * altSign m) * (altSign c * altSign m)
              = (altSign r * altSign c) * (altSign m * altSign m) := by grind
            _ = altSign r * altSign c := by rw [hsq]; omega
        grind
      rw [hrhs_expand, intListSum_comm_finSum (strictSubsets m n) (m + 1)]
      refine intFinSum_congr (m + 1) ?_
      intro r _
      rw [intListSum_comm_finSum (strictSubsets m n) (m + 1)]
      refine intFinSum_congr (m + 1) ?_
      intro c _
      rw [hcof_ih r c]
      have hpull :
          intListSum ((strictSubsets m n).map (fun J =>
            A r n * B c n * altSign (r + c) *
              (compoundMinor m (fun i k => A (skipIdx r i) k) J *
               compoundMinor m (fun j k => B (skipIdx c j) k) J))) =
          (A r n * B c n * altSign (r + c)) *
            intListSum ((strictSubsets m n).map (fun J =>
              compoundMinor m (fun i k => A (skipIdx r i) k) J *
              compoundMinor m (fun j k => B (skipIdx c j) k) J)) :=
        intListSum_map_const_mul _ _ _
      rw [hpull]
      grind
    rw [hnew_minors]

/-- **General Arbitrary-Rank `M × N` Gram Cauchy–Binet Theorem (`cauchy_binet_general`)**:
For **every** `M, N : Nat` and **every** `M × N` integer matrix `A`,
`intDet M (A A^T) = ∑_{I ∈ strictSubsets M N} Δ_I(A)^2`. -/
theorem cauchy_binet_general (M N : Nat) (A : Nat → Nat → Int) :
    intDet M (gramPair N A A) =
      intListSum ((strictSubsets M N).map (fun I => compoundMinor M A I * compoundMinor M A I)) :=
  cauchy_binet_bilinear M N A A

/-- Non-negativity of a sum of integer squares. -/
theorem intListSum_sq_nonneg {α : Type} :
    ∀ (l : List α) (f : α → Int), 0 ≤ intListSum (l.map (fun x => f x * f x))
  | [], _ => Int.le_refl 0
  | x :: xs, f => by
    simp only [List.map_cons, intListSum]
    have hsq : 0 ≤ f x * f x := by
      by_cases h : 0 ≤ f x
      · exact Int.mul_nonneg h h
      · have hn : 0 ≤ - f x := by omega
        have hp : (- f x) * (- f x) = f x * f x := by grind
        rw [← hp]
        exact Int.mul_nonneg hn hn
    have hrest := intListSum_sq_nonneg xs f
    omega

/-- **Universal Gram Determinant Non-Negativity (`gram_det_nonneg`)**:
For every `M, N : Nat` and every `M × N` integer matrix `A`, `0 ≤ intDet M (A A^T)`. -/
theorem gram_det_nonneg (M N : Nat) (A : Nat → Nat → Int) :
    0 ≤ intDet M (gramPair N A A) := by
  rw [cauchy_binet_general M N A]
  exact intListSum_sq_nonneg (strictSubsets M N) (compoundMinor M A)

/-- **Rank Deficiency Vanishing (`gram_det_eq_zero_of_gt`)**:
Whenever `N < M`, `intDet M (A A^T) = 0` for every `M × N` matrix `A` (since `strictSubsets M N = []`). -/
theorem gram_det_eq_zero_of_gt :
    ∀ (M N : Nat), N < M → ∀ (A : Nat → Nat → Int), intDet M (gramPair N A A) = 0 := by
  intro M N hlt A
  rw [cauchy_binet_general M N A]

  have hempty' : ∀ (b a : Nat), b < a → strictSubsets a b = [] := by
    intro b
    induction b with
    | zero =>
      intro a ha
      cases a with
      | zero => omega
      | succ _ => rfl
    | succ b' ih =>
      intro a ha
      cases a with
      | zero => omega
      | succ a' =>
        simp only [strictSubsets]
        rw [ih (a' + 1) (by omega), ih a' (by omega)]
        rfl
  rw [hempty' N M hlt]
  rfl

/-! ### 4. Codimension-2 (`2 × 4`) Exterior Witness & Paranoid Negative Control -/

/-- Codimension-2 (`2 × 4`) test matrix `[[1, 2, -1, 3], [2, -1, 3, 1]]`. -/
def testMat2x4 : Nat → Nat → Int
  | 0, 0 => 1  | 0, 1 => 2  | 0, 2 => -1 | 0, 3 => 3
  | 1, 0 => 2  | 1, 1 => -1 | 1, 2 => 3  | 1, 3 => 1
  | _, _ => 0

/-- **Codimension-2 (`2 × 4`) Positive Witness (`cauchy_binet_2x4_witness`)**:
On `testMat2x4`, `strictSubsets 2 4` enumerates all `6` exterior `2 × 2` minors
`(-5, 5, 5, -5, 5, -10)` whose squares sum to `25 * 5 + 100 = 225 = 15 * 15 = det(A A^T)`. -/
theorem cauchy_binet_2x4_witness :
    (strictSubsets 2 4).length = 6 ∧
    intDet 2 (gramPair 4 testMat2x4 testMat2x4) = 225 ∧
    intListSum ((strictSubsets 2 4).map (fun I => compoundMinor 2 testMat2x4 I * compoundMinor 2 testMat2x4 I)) = 225 := by
  exact ⟨rfl, by decide, by decide⟩

/-- **Negative Control (`user:math-conjecture-audit` Witness — Omitting One Exterior Minor Breaks Cauchy–Binet)**:
Dropping even a single `2 × 2` Plücker minor (`(strictSubsets 2 4).take 5`, `5` of `6` minors)
undercounts `det(A A^T)` on `testMat2x4` (`125 < 225`). -/
theorem control_cauchy_binet_missing_minor_falsified :
    intListSum (((strictSubsets 2 4).take 5).map
      (fun I => compoundMinor 2 testMat2x4 I * compoundMinor 2 testMat2x4 I)) <
    intDet 2 (gramPair 4 testMat2x4 testMat2x4) := by
  decide

end DiophantineParanoid.Transcendental
