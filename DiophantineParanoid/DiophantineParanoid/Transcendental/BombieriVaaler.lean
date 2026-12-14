import DiophantineParanoid.Transcendental.SiegelLemma

/-!
# Sprint 11 (`DP-SPRINT11-BOMBIERI-VAALER`): Cramer–Grassmann Minors, Cauchy–Binet & Bombieri–Vaaler Bounds

Paranoid-grade, zero-`sorry` formalization of:
1. **Arbitrary-Dimension Exact Integer Laplace Determinant (`intDet`)**:
   - Row-0 / Row-1 swap anti-symmetry (`intDet_swapRow01`), general adjacent row-swap anti-symmetry
     (`intDet_swapAdjRows`), and arbitrary equal-row vanishing (`intDet_zero_of_eq_rows`) proved
     inductively for all `M × M` integer matrices.
2. **Cramer–Grassmann Signed Minor Kernel Theorem (`cramer_grassmann_minors_in_kernel`)**:
   For every `M ≥ 1` and every `M × (M + 1)` integer matrix `A`, the vector of alternating `M × M`
   minors `Δ_k = (-1)^k det(A_{\hat{k}})` satisfies `∑_{k=0}^M A_{i, k} Δ_k = 0` for all `i < M`.
3. **Cauchy–Binet Gram Identity & Primitive GCD-Divided Bombieri–Vaaler Theorem
   (`cauchy_binet_1x2_gram`, `cauchy_binet_2x3_gram`, `bombieri_vaaler_codim1_general`,
   `bombieri_vaaler_2x3_gram_bound`)**:
   Dividing `(Δ_0, ..., Δ_M)` by the minor GCD `D = gcd(|Δ_0|, ..., |Δ_M|) ≥ 1` produces a
   **primitive** (`gcd(|x_0|, ..., |x_M|) = 1`) non-zero integer kernel vector `x` satisfying
   `D^2 * ∑ |x_k|^2 = ∑ Δ_k^2` (equal to `det(A A^T)` by Cauchy–Binet),
   `|x_k| ≤ isqrtNat (∑ Δ_j^2 / D^2)`, and `weilHeight ratPlaceSystem (x_k : Rat) ≤ max(1, B_BV)`.
4. **Strict Improvement over Classic `L¹` Siegel (`bombieri_vaaler_strictly_beats_siegel_l1`) &
   Negative Control (`control_unsigned_minors_not_in_kernel`)**:
   On `A = [[3, 3, 3], [3, -3, 0]]`, Bombieri–Vaaler achieves exact bound `2` (`D = 9`,
   `det(A A^T) = 486`, `isqrtNat (486 / 81) = 2`), whereas Sprint 6's `L¹` product-box condition
   `(9 B + 1)(6 B + 1) < (B + 1)^3` fails for every `B ≤ 51` (requiring `B ≥ 52`, `L^M = 81`).
   Omitting the alternating `(-1)^k` sign breaks kernel membership (`-54 ≠ 0`).
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core

/-! ### 1. Exact Integer Laplace Determinant & Alternating Row Algebra -/

/-- Index deletion map `skipIdx k j`: skips `k` as `j` ranges over `0, 1, ...`. -/
def skipIdx (k j : Nat) : Nat :=
  if j < k then j else j + 1

/-- Deleting index `0` shifts every index by `+ 1`. -/
@[simp] theorem skipIdx_zero (i : Nat) : skipIdx 0 i = i + 1 := by
  unfold skipIdx
  simp

/-- Double index deletion commutation: for `c₁ ≤ c₂`, deleting `c₁` then `c₂` equals deleting
`c₂ + 1` then `c₁`. -/
theorem skipIdx_comm {c₁ c₂ : Nat} (hle : c₁ ≤ c₂) (j : Nat) :
    skipIdx c₁ (skipIdx c₂ j) = skipIdx (c₂ + 1) (skipIdx c₁ j) := by
  by_cases h1 : j < c₂ <;> by_cases h2 : j < c₁
  · have h3 : j < c₂ + 1 := by omega
    simp [skipIdx, h1, h2, h3]
  · have h3 : j + 1 < c₂ + 1 := by omega
    simp [skipIdx, h1, h2, h3]
  · exfalso; omega
  · have h3 : ¬ (j + 1 < c₁) := by omega
    have h4 : ¬ (j + 1 < c₂ + 1) := by omega
    simp [skipIdx, h1, h2, h3, h4]

/-- Alternating sign `(-1)^k` on `Int`. -/
def altSign (k : Nat) : Int :=
  if k % 2 == 0 then 1 else -1

/-- `altSign (k + 1) = - altSign k`. -/
theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    have hk0 : k % 2 = 1 := by omega
    simp [hk0, hk1]

/-- Minor submatrix obtained by deleting row `r` and column `c`. -/
def subMatrix (B : Nat → Nat → Int) (r c : Nat) : Nat → Nat → Int :=
  fun i j => B (skipIdx r i) (skipIdx c j)

/-- Exact integer determinant via Row-0 Laplace expansion. -/
def intDet : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, B => intFinSum (n + 1) (fun c => altSign c * B 0 c * intDet n (subMatrix B 0 c))

/-- Congruence of `intDet` when matrices agree on `i < M, j < M`. -/
theorem intDet_congr :
    ∀ (M : Nat) {B₁ B₂ : Nat → Nat → Int},
      (∀ i < M, ∀ j < M, B₁ i j = B₂ i j) →
      intDet M B₁ = intDet M B₂
  | 0, _, _, _ => rfl
  | n + 1, B₁, B₂, h => by
    unfold intDet
    refine intFinSum_congr (n + 1) ?_
    intro c hc
    have h0 : B₁ 0 c = B₂ 0 c := h 0 (Nat.succ_pos n) c hc
    have hsub : intDet n (subMatrix B₁ 0 c) = intDet n (subMatrix B₂ 0 c) := by
      refine intDet_congr n ?_
      intro i hi j hj
      unfold subMatrix
      rw [skipIdx_zero]
      unfold skipIdx
      have hi1 : i + 1 < n + 1 := Nat.succ_lt_succ hi
      have hj1 : (if j < c then j else j + 1) < n + 1 := by split <;> omega
      exact h (i + 1) hi1 _ hj1
    rw [h0, hsub]

/-- Left distributivity of scalar multiplication across `intFinSum`. -/
theorem intFinSum_const_mul (n : Nat) (a : Int) (f : Nat → Int) :
    intFinSum n (fun j => a * f j) = a * intFinSum n f := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [intFinSum_succ, ih, Int.mul_add]

/-- Pointwise addition across `intFinSum`. -/
theorem intFinSum_add (n : Nat) (f g : Nat → Int) :
    intFinSum n (fun j => f j + g j) = intFinSum n f + intFinSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intFinSum_succ, ih]
    omega

/-- Negation of `intFinSum`. -/
theorem intFinSum_neg (n : Nat) (f : Nat → Int) :
    intFinSum n (fun j => -(f j)) = - intFinSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intFinSum_succ, ih]
    omega

/-- Swapping two adjacent rows `r` and `r + 1` of an integer matrix `B`. -/
def swapAdjRows (B : Nat → Nat → Int) (r : Nat) : Nat → Nat → Int :=
  fun i j =>
    if i == r then B (r + 1) j
    else if i == r + 1 then B r j
    else B i j

/-- **Row-0 / Row-1 Swap Anti-Symmetry (`intDet (n + 2) (swapAdjRows B 0) = - intDet (n + 2) B`)**:
Proved directly by double Laplace expansion along rows `0` and `1` and symmetric pair cancellation. -/
theorem intDet_swapRow01 (n : Nat) (B : Nat → Nat → Int) :
    intDet (n + 2) (swapAdjRows B 0) = - intDet (n + 2) B := by
  cases n with
  | zero =>
    simp only [intDet, intFinSum, subMatrix, skipIdx, swapAdjRows, altSign]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    have h0 : (0 % 2 == 0) = true := rfl
    have h1 : (1 % 2 == 0) = false := rfl
    have hb11 : ((0 + 1 : Nat) == 0 + 1) = true := rfl
    simp only [h0, h1, hb11, ↓reduceIte]
    grind
  | succ m =>
    have hexpand : ∀ M : Nat → Nat → Int,
        intDet (m + 3) M =
          intFinSum (m + 3) (fun c₁ =>
            intFinSum (m + 2) (fun c₂ =>
              altSign c₁ * altSign c₂ * M 0 c₁ * M 1 (skipIdx c₁ c₂) *
                intDet (m + 1) (subMatrix (subMatrix M 0 c₁) 0 c₂))) := by
      intro M
      change intFinSum (m + 3) (fun c₁ => altSign c₁ * M 0 c₁ * intDet (m + 2) (subMatrix M 0 c₁)) = _
      refine intFinSum_congr (m + 3) ?_
      intro c₁ _
      change altSign c₁ * M 0 c₁ *
        intFinSum (m + 2) (fun c₂ =>
          altSign c₂ * (subMatrix M 0 c₁) 0 c₂ *
            intDet (m + 1) (subMatrix (subMatrix M 0 c₁) 0 c₂)) = _
      rw [← intFinSum_const_mul]
      refine intFinSum_congr (m + 2) ?_
      intro c₂ _
      have hsub0 : (subMatrix M 0 c₁) 0 c₂ = M 1 (skipIdx c₁ c₂) := rfl
      rw [hsub0]
      grind
    rw [hexpand (swapAdjRows B 0), hexpand B]
    have hpair_cancel :
        ∀ (K : Nat) (W : Nat → Nat → Int),
          (∀ j₁ < K + 2, ∀ j₂ < K + 2, j₁ ≤ j₂ → W j₁ j₂ = W j₂ j₁) →
          intFinSum (K + 2) (fun c₁ =>
            intFinSum (K + 1) (fun c₂ =>
              altSign c₁ * altSign c₂ * W c₁ (skipIdx c₁ c₂))) = 0 := by
      intro K
      induction K with
      | zero =>
        intro W hW
        simp only [intFinSum]
        have hs00 : skipIdx 0 0 = 1 := rfl
        have hs10 : skipIdx 1 0 = 0 := rfl
        have ha0 : altSign 0 = 1 := rfl
        have ha1 : altSign 1 = -1 := rfl
        rw [hs00, hs10, ha0, ha1]
        have h01 := hW 0 (by decide) 1 (by decide) (by decide)
        omega
      | succ r ihr =>
        intro W hW
        rw [intFinSum_succ (r + 2)]
        have hsplit_inner :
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
        rw [hsplit_inner]
        have hrec := ihr W (fun j₁ hj₁ j₂ hj₂ hle => hW j₁ (by omega) j₂ (by omega) hle)
        rw [hrec, Int.zero_add]
        have hrem_neg :
            intFinSum (r + 2) (fun c₂ =>
              altSign (r + 2) * altSign c₂ * W (r + 2) (skipIdx (r + 2) c₂)) =
            intFinSum (r + 2) (fun c =>
              -(altSign c * altSign (r + 1) * W c (r + 2))) := by
          refine intFinSum_congr (r + 2) ?_
          intro c hc
          have hsk : skipIdx (r + 2) c = c := by
            unfold skipIdx
            simp [hc]
          rw [hsk, hW c (by omega) (r + 2) (by omega) (by omega)]
          rw [altSign_succ (r + 1)]
          grind
        rw [hrem_neg, intFinSum_neg]
        omega
    let minor2 : Nat → Nat → Int := fun j₁ j₂ =>
      if j₁ ≤ j₂ then
        intDet (m + 1) (subMatrix (subMatrix B 0 j₁) 0 (j₂ - 1))
      else
        intDet (m + 1) (subMatrix (subMatrix B 0 j₂) 0 (j₁ - 1))
    have hminor_eq : ∀ c₁ c₂ : Nat,
        intDet (m + 1) (subMatrix (subMatrix B 0 c₁) 0 c₂) = minor2 c₁ (skipIdx c₁ c₂) := by
      intro c₁ c₂
      unfold minor2
      by_cases hlt : c₂ < c₁
      · have hsk : skipIdx c₁ c₂ = c₂ := by unfold skipIdx; simp [hlt]
        rw [hsk]
        have hnot : ¬ (c₁ ≤ c₂) := by omega
        simp only [hnot, ↓reduceIte]
        refine intDet_congr (m + 1) ?_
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
    have hminor_swap : ∀ c₁ c₂ : Nat,
        intDet (m + 1) (subMatrix (subMatrix (swapAdjRows B 0) 0 c₁) 0 c₂) =
        minor2 c₁ (skipIdx c₁ c₂) := by
      intro c₁ c₂
      rw [← hminor_eq c₁ c₂]
      refine intDet_congr (m + 1) ?_
      intro i _ j _
      simp only [subMatrix, skipIdx_zero, swapAdjRows]
      have h0 : (i + 1 + 1 == 0) = false := rfl
      have h1 : (i + 1 + 1 == 0 + 1) = false := rfl
      rw [h0, h1]
      rfl
    let W : Nat → Nat → Int := fun j₁ j₂ =>
      (B 1 j₁ * B 0 j₂ + B 0 j₁ * B 1 j₂) * minor2 j₁ j₂
    have hW_sym : ∀ j₁ < m + 3, ∀ j₂ < m + 3, j₁ ≤ j₂ → W j₁ j₂ = W j₂ j₁ := by
      intro j₁ _ j₂ _ hle
      by_cases heq : j₁ = j₂
      · subst heq; rfl
      · unfold W minor2
        have hnot : ¬ (j₂ ≤ j₁) := by omega
        simp only [hle, hnot, ↓reduceIte]
        grind
    have hsum_zero :
        intFinSum (m + 3) (fun c₁ =>
          intFinSum (m + 2) (fun c₂ =>
            altSign c₁ * altSign c₂ * (swapAdjRows B 0) 0 c₁ *
              (swapAdjRows B 0) 1 (skipIdx c₁ c₂) *
              intDet (m + 1) (subMatrix (subMatrix (swapAdjRows B 0) 0 c₁) 0 c₂))) +
        intFinSum (m + 3) (fun c₁ =>
          intFinSum (m + 2) (fun c₂ =>
            altSign c₁ * altSign c₂ * B 0 c₁ * B 1 (skipIdx c₁ c₂) *
              intDet (m + 1) (subMatrix (subMatrix B 0 c₁) 0 c₂))) = 0 := by
      rw [← intFinSum_add]
      have houter :
          intFinSum (m + 3) (fun c₁ =>
            intFinSum (m + 2) (fun c₂ =>
              altSign c₁ * altSign c₂ * (swapAdjRows B 0) 0 c₁ *
                (swapAdjRows B 0) 1 (skipIdx c₁ c₂) *
                intDet (m + 1) (subMatrix (subMatrix (swapAdjRows B 0) 0 c₁) 0 c₂)) +
            intFinSum (m + 2) (fun c₂ =>
              altSign c₁ * altSign c₂ * B 0 c₁ * B 1 (skipIdx c₁ c₂) *
                intDet (m + 1) (subMatrix (subMatrix B 0 c₁) 0 c₂))) =
          intFinSum (m + 3) (fun c₁ =>
            intFinSum (m + 2) (fun c₂ =>
              altSign c₁ * altSign c₂ * W c₁ (skipIdx c₁ c₂))) := by
        refine intFinSum_congr (m + 3) ?_
        intro c₁ _
        rw [← intFinSum_add]
        refine intFinSum_congr (m + 2) ?_
        intro c₂ _
        rw [hminor_swap c₁ c₂, hminor_eq c₁ c₂]
        have hs0 : (swapAdjRows B 0) 0 c₁ = B 1 c₁ := rfl
        have hs1 : (swapAdjRows B 0) 1 (skipIdx c₁ c₂) = B 0 (skipIdx c₁ c₂) := rfl
        rw [hs0, hs1]
        unfold W
        grind
      rw [houter]
      exact hpair_cancel (m + 1) W hW_sym
    omega

/-- **General Adjacent Row-Swap Anti-Symmetry**:
Swapping adjacent rows `r` and `r + 1` (`r + 1 < M`) negates `intDet M B`. -/
theorem intDet_swapAdjRows :
    ∀ (n r : Nat), r + 1 < n + 2 → ∀ (B : Nat → Nat → Int),
      intDet (n + 2) (swapAdjRows B r) = - intDet (n + 2) B
  | n, 0, _, B => intDet_swapRow01 n B
  | 0, _ + 1, hr, _ => by omega
  | m + 1, s + 1, _, B => by
    change intFinSum (m + 3) (fun c =>
        altSign c * (swapAdjRows B (s + 1)) 0 c *
          intDet (m + 2) (subMatrix (swapAdjRows B (s + 1)) 0 c)) =
      - intFinSum (m + 3) (fun c =>
          altSign c * B 0 c * intDet (m + 2) (subMatrix B 0 c))
    rw [← intFinSum_neg]
    refine intFinSum_congr (m + 3) ?_
    intro c _
    have hrow0 : (swapAdjRows B (s + 1)) 0 c = B 0 c := by
      unfold swapAdjRows
      have h1 : (0 == s + 1) = false := rfl
      have h2 : (0 == s + 1 + 1) = false := rfl
      rw [h1, h2]
      rfl
    have hsub : intDet (m + 2) (subMatrix (swapAdjRows B (s + 1)) 0 c) =
        intDet (m + 2) (swapAdjRows (subMatrix B 0 c) s) := by
      refine intDet_congr (m + 2) ?_
      intro i _ j _
      simp only [subMatrix, skipIdx_zero, swapAdjRows]
      by_cases his : i = s
      · subst his
        simp
      · by_cases his1 : i = s + 1
        · subst his1
          simp
        · have h1 : (i + 1 == s + 1) = false := by
            cases hb : (i + 1 == s + 1)
            · rfl
            · exfalso; exact his (by have := eq_of_beq hb; omega)
          have h2 : (i + 1 == s + 1 + 1) = false := by
            cases hb : (i + 1 == s + 1 + 1)
            · rfl
            · exfalso; exact his1 (by have := eq_of_beq hb; omega)
          have h3 : (i == s) = false := by
            cases hb : (i == s)
            · rfl
            · exfalso; exact his (eq_of_beq hb)
          have h4 : (i == s + 1) = false := by
            cases hb : (i == s + 1)
            · rfl
            · exfalso; exact his1 (eq_of_beq hb)
          rw [h1, h2, h3, h4]
    rw [hrow0, hsub, intDet_swapAdjRows m s (by omega) (subMatrix B 0 c)]
    rw [Int.mul_neg]

/-- **Equal-Row Vanishing of `intDet`**:
If two distinct rows `r₁ < r₂ < M` of an `M × M` integer matrix `B` agree across columns `0 .. M - 1`,
then `intDet M B = 0`. -/
theorem intDet_zero_of_eq_rows (M : Nat) :
    ∀ (gap r₁ : Nat) (B : Nat → Nat → Int),
      r₁ + gap + 1 < M →
      (∀ j < M, B r₁ j = B (r₁ + gap + 1) j) →
      intDet M B = 0 := by
  intro gap
  induction gap with
  | zero =>
    intro r₁ B hlt heq
    cases M with
    | zero => omega
    | succ M₁ =>
      cases M₁ with
      | zero => omega
      | succ n =>
        change intDet (n + 2) B = 0
        have hswap := intDet_swapAdjRows n r₁ (by omega) B
        have hsame : intDet (n + 2) (swapAdjRows B r₁) = intDet (n + 2) B := by
          refine intDet_congr (n + 2) ?_
          intro i _ j hj
          unfold swapAdjRows
          by_cases hir : i = r₁
          · subst hir
            simp [heq j hj]
          · by_cases hir1 : i = r₁ + 1
            · subst hir1
              have h1 : (r₁ + 1 == r₁) = false := by
                cases hb : (r₁ + 1 == r₁)
                · rfl
                · have := eq_of_beq hb; omega
              rw [h1]
              simp [(heq j hj).symm]
            · have h1 : (i == r₁) = false := by
                cases hb : (i == r₁)
                · rfl
                · exfalso; exact hir (eq_of_beq hb)
              have h2 : (i == r₁ + 1) = false := by
                cases hb : (i == r₁ + 1)
                · rfl
                · exfalso; exact hir1 (eq_of_beq hb)
              rw [h1, h2]
              rfl
        rw [hsame] at hswap
        omega
  | succ g ih =>
    intro r₁ B hlt heq
    cases M with
    | zero => omega
    | succ M₁ =>
      cases M₁ with
      | zero => omega
      | succ n =>
        change intDet (n + 2) B = 0
        let B' := swapAdjRows B (r₁ + g + 1)
        have hswap := intDet_swapAdjRows n (r₁ + g + 1) (by omega) B
        have hB'_zero : intDet (n + 2) B' = 0 := by
          have hz := ih r₁ B' (by omega) ?_
          · exact hz
          · intro j hj
            unfold B' swapAdjRows
            have h1 : (r₁ == r₁ + g + 1) = false := by
              cases hb : (r₁ == r₁ + g + 1)
              · rfl
              · have := eq_of_beq hb; omega
            have h2 : (r₁ == r₁ + g + 1 + 1) = false := by
              cases hb : (r₁ == r₁ + g + 1 + 1)
              · rfl
              · have := eq_of_beq hb; omega
            rw [h1, h2]
            simp only [↓reduceIte, beq_self_eq_true]
            exact heq j hj
        change intDet (n + 2) B' = - intDet (n + 2) B at hswap
        omega

/-! ### 2. Cramer–Grassmann Signed Minor Kernel Theorem (`M × (M + 1)`) -/

/-- Delete column `k` from matrix `A`. -/
def deleteCol (A : Nat → Nat → Int) (k : Nat) : Nat → Nat → Int :=
  fun i j => A i (skipIdx k j)

/-- `k`-th alternating `M × M` minor `Δ_k = (-1)^k det(A_{\hat{k}})` of an `M × (M + 1)` matrix `A`. -/
def signedMinor (A : Nat → Nat → Int) (M k : Nat) : Int :=
  altSign k * intDet M (deleteCol A k)

/-- `(M + 1) × (M + 1)` matrix obtained by prepending row `i₀` of `A` above rows `0 .. M - 1` of `A`. -/
def prependRow (A : Nat → Nat → Int) (i₀ : Nat) : Nat → Nat → Int
  | 0, j => A i₀ j
  | r + 1, j => A r j

/-- **Cramer–Grassmann Signed Minor Kernel Theorem (`cramer_grassmann_minors_in_kernel`)**:
For any `M ≥ 1` and any `M × (M + 1)` integer matrix `A`, the `(M + 1)`-vector of signed `M × M`
minors `signedMinor A M` lies in the exact integer right kernel of `A`:
`∀ i < M, ∑_{k=0}^M A_{i, k} Δ_k = 0`. -/
theorem cramer_grassmann_minors_in_kernel (A : Nat → Nat → Int) {M : Nat} (_hM : 1 ≤ M) :
    ∀ i < M, intFinSum (M + 1) (fun k => A i k * signedMinor A M k) = 0 := by
  intro i₀ hi₀
  have hdet0 : intDet (M + 1) (prependRow A i₀) = 0 := by
    refine intDet_zero_of_eq_rows (M + 1) i₀ 0 (prependRow A i₀) (by omega) ?_
    intro j _
    have h0 : (0 + i₀ + 1) = i₀ + 1 := by omega
    rw [h0]
    rfl
  have hexp : intDet (M + 1) (prependRow A i₀) =
      intFinSum (M + 1) (fun k => A i₀ k * signedMinor A M k) := by
    change intFinSum (M + 1) (fun k =>
        altSign k * (prependRow A i₀) 0 k *
          intDet M (subMatrix (prependRow A i₀) 0 k)) = _
    refine intFinSum_congr (M + 1) ?_
    intro k _
    have hsub_eq : subMatrix (prependRow A i₀) 0 k = deleteCol A k := rfl
    rw [hsub_eq]
    unfold prependRow signedMinor
    grind
  rw [← hexp]
  exact hdet0

/-! ### 3. Cauchy–Binet Gram Identities & Primitive GCD-Divided Bombieri–Vaaler Bound -/

/-- `(i, j)`-th entry `(A A^T)_{i, j} = ∑_{k < N} A_{i, k} A_{j, k}` of the integer Gram matrix. -/
def gramEntry (A : Nat → Nat → Int) (N i j : Nat) : Int :=
  intFinSum N (fun k => A i k * A j k)

/-- Sum of squared minor magnitudes `∑_{k < M + 1} |Δ_k|^2` as a `Nat`. -/
def minorNormSq (A : Nat → Nat → Int) (M : Nat) : Nat :=
  natFinSum (M + 1) (fun k => (signedMinor A M k).natAbs * (signedMinor A M k).natAbs)

/-- `((a.natAbs * a.natAbs : Nat) : Int) = a * a` for every `a : Int`. -/
theorem natCast_natAbs_sq (a : Int) : (((a.natAbs * a.natAbs : Nat) : Int)) = a * a := by
  cases a with
  | ofNat m =>
    change (((m * m : Nat) : Int)) = (Int.ofNat m) * (Int.ofNat m)
    rfl
  | negSucc m =>
    change ((((m + 1) * (m + 1) : Nat) : Int)) = (Int.negSucc m) * (Int.negSucc m)
    have hneg : Int.negSucc m = -(((m + 1 : Nat) : Int)) := rfl
    rw [hneg, Int.neg_mul_neg, ← Int.natCast_mul]

/-- Cast of `minorNormSq A M` into `Int` equals `∑_{k < M + 1} Δ_k^2`. -/
theorem minorNormSq_intCast (A : Nat → Nat → Int) (M : Nat) :
    ((minorNormSq A M : Nat) : Int) =
      intFinSum (M + 1) (fun k => signedMinor A M k * signedMinor A M k) := by
  unfold minorNormSq
  induction (M + 1) with
  | zero => rfl
  | succ r ihr =>
    rw [natFinSum_succ, Int.natCast_add, ihr, intFinSum_succ, natCast_natAbs_sq]

/-- **Cauchy–Binet Codimension-1 Gram Identity (`1 × 2`)**:
`det(A A^T) = Δ_0^2 + Δ_1^2` for every `1 × 2` integer matrix `A`. -/
theorem cauchy_binet_1x2_gram (A : Nat → Nat → Int) :
    intDet 1 (gramEntry A 2) =
      intFinSum 2 (fun k => signedMinor A 1 k * signedMinor A 1 k) := by
  simp only [intDet, gramEntry, signedMinor, deleteCol, intFinSum]
  have ha0 : altSign 0 = 1 := rfl
  have ha1 : altSign 1 = -1 := rfl
  have hs00 : skipIdx 0 0 = 1 := rfl
  have hs10 : skipIdx 1 0 = 0 := rfl
  rw [ha0, ha1, hs00, hs10]
  grind

/-- **Cauchy–Binet Codimension-1 Gram Identity (`2 × 3`, `cauchy_binet_2x3_gram`)**:
For every `2 × 3` integer matrix `A`, the `2 × 2` Gram determinant `det(A A^T)` equals the sum of
squares of its three `2 × 2` signed minors:
`intDet 2 (gramEntry A 3) = Δ_0^2 + Δ_1^2 + Δ_2^2`. -/
theorem cauchy_binet_2x3_gram (A : Nat → Nat → Int) :
    intDet 2 (gramEntry A 3) =
      intFinSum 3 (fun k => signedMinor A 2 k * signedMinor A 2 k) := by
  simp only [intDet, gramEntry, signedMinor, deleteCol, subMatrix, skipIdx_zero, intFinSum]
  have ha0 : altSign 0 = 1 := rfl
  have ha1 : altSign 1 = -1 := rfl
  have ha2 : altSign 2 = 1 := rfl
  have hs10 : skipIdx 1 0 = 0 := rfl
  have hs11 : skipIdx 1 1 = 2 := rfl
  have hs20 : skipIdx 2 0 = 0 := rfl
  have hs21 : skipIdx 2 1 = 1 := rfl
  simp only [ha0, ha1, ha2, hs10, hs11, hs20, hs21]
  grind

/-- Constructive downward integer square-root search `max {j ≤ k : j * j ≤ m}`. -/
def isqrtSearch (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ m then k + 1 else isqrtSearch m k

/-- Constructive exact floor integer square root `⌊√m⌋`. -/
def isqrtNat (m : Nat) : Nat :=
  isqrtSearch m m

/-- `(isqrtNat m)^2 ≤ m`. -/
theorem isqrtNat_sq_le (m : Nat) : isqrtNat m * isqrtNat m ≤ m := by
  have haux : ∀ k : Nat, isqrtSearch m k * isqrtSearch m k ≤ m := by
    intro k
    induction k with
    | zero => simp [isqrtSearch]
    | succ r ihr =>
      unfold isqrtSearch
      by_cases h : (r + 1) * (r + 1) ≤ m
      · simp [h]
      · simp [h, ihr]
  exact haux m

/-- Monotonicity lower bound: `n * n ≤ m → n ≤ isqrtNat m`. -/
theorem le_isqrtNat_of_sq_le {n m : Nat} (hsq : n * n ≤ m) : n ≤ isqrtNat m := by
  have hn_le_m : n ≤ m := by
    cases n with
    | zero => exact Nat.zero_le m
    | succ r =>
      have h1 : 1 * (r + 1) ≤ (r + 1) * (r + 1) :=
        Nat.mul_le_mul_right (r + 1) (Nat.succ_pos r)
      omega
  have haux : ∀ k : Nat, n ≤ k → n ≤ isqrtSearch m k := by
    intro k
    induction k with
    | zero =>
      intro hn0
      have : n = 0 := by omega
      subst this
      exact Nat.zero_le _
    | succ r ihr =>
      intro hle
      unfold isqrtSearch
      by_cases h : (r + 1) * (r + 1) ≤ m
      · simp [h, hle]
      · simp only [h, ↓reduceIte]
        have hnot_eq : n ≠ r + 1 := by
          intro heq
          subst heq
          exact h hsq
        exact ihr (by omega)
  exact haux m hn_le_m

/-- Strict upper square bound: `m < (isqrtNat m + 1)^2`. -/
theorem lt_succ_isqrtNat_sq (m : Nat) : m < (isqrtNat m + 1) * (isqrtNat m + 1) := by
  apply Classical.byContradiction
  intro hnot
  have hle : (isqrtNat m + 1) * (isqrtNat m + 1) ≤ m := by omega
  have hbad := le_isqrtNat_of_sq_le hle
  omega

/-- Iterated `Nat.gcd` across `f 0, ..., f (n - 1)`. -/
def natFinGcd : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => Nat.gcd (natFinGcd n f) (f n)

/-- `natFinGcd n f` divides every `f k` (`k < n`). -/
theorem natFinGcd_dvd (n : Nat) (f : Nat → Nat) :
    ∀ (k : Nat), k < n → natFinGcd n f ∣ f k := by
  induction n with
  | zero =>
    intro _ hk
    omega
  | succ r ihr =>
    intro k hk
    unfold natFinGcd
    by_cases htop : k = r
    · subst htop
      exact Nat.gcd_dvd_right (natFinGcd k f) (f k)
    · exact Nat.dvd_trans (Nat.gcd_dvd_left (natFinGcd r f) (f r))
        (ihr k (by omega))

/-- Any common divisor `d` of `f 0, ..., f (n - 1)` divides `natFinGcd n f`. -/
theorem dvd_natFinGcd :
    ∀ (n : Nat) (f : Nat → Nat) (d : Nat),
      (∀ k < n, d ∣ f k) → d ∣ natFinGcd n f
  | 0, _, d, _ => Nat.dvd_zero d
  | m + 1, f, d, hall => by
    unfold natFinGcd
    exact Nat.dvd_gcd
      (dvd_natFinGcd m f d (fun k hk => hall k (Nat.lt_succ_of_lt hk)))
      (hall m (Nat.lt_succ_self m))

/-- Sign-preserving exact division of `z : Int` by `d : Nat` when `d ∣ z.natAbs`. -/
def intExactDivNat (z : Int) (d : Nat) : Int :=
  match z with
  | Int.ofNat m => Int.ofNat (m / d)
  | Int.negSucc m => - Int.ofNat ((m + 1) / d)

/-- `natAbs` of `intExactDivNat z d` is `z.natAbs / d`. -/
theorem natAbs_intExactDivNat (z : Int) (d : Nat) :
    (intExactDivNat z d).natAbs = z.natAbs / d := by
  cases z with
  | ofNat _ => rfl
  | negSucc _ =>
    unfold intExactDivNat
    rw [Int.natAbs_neg]
    rfl

/-- Exact reconstruction `(d : Int) * intExactDivNat z d = z` whenever `d ∣ z.natAbs`. -/
theorem mul_intExactDivNat {z : Int} {d : Nat} (hd : d ∣ z.natAbs) :
    (d : Int) * intExactDivNat z d = z := by
  cases z with
  | ofNat m =>
    have hm : d * (m / d) = m := Nat.mul_div_cancel' hd
    change (((d * (m / d) : Nat) : Int)) = Int.ofNat m
    rw [hm]
    rfl
  | negSucc m =>
    have hm : d * ((m + 1) / d) = m + 1 := Nat.mul_div_cancel' hd
    unfold intExactDivNat
    rw [Int.mul_neg]
    change -(((d * ((m + 1) / d) : Nat) : Int)) = -(((m + 1 : Nat) : Int))
    rw [hm]

/-- GCD of minor magnitudes `D = gcd(|Δ_0|, ..., |Δ_M|)`. -/
def minorGcd (A : Nat → Nat → Int) (M : Nat) : Nat :=
  natFinGcd (M + 1) (fun k => (signedMinor A M k).natAbs)

/-- Primitive GCD-reduced Bombieri–Vaaler kernel vector `x_k = Δ_k / D`. -/
def bvKernelVec (A : Nat → Nat → Int) (M k : Nat) : Int :=
  if k < M + 1 then intExactDivNat (signedMinor A M k) (minorGcd A M) else 0

/-- Termwise bound `f k ≤ natFinSum n f` for `k < n`. -/
theorem le_natFinSum :
    ∀ (n : Nat) (f : Nat → Nat) (k : Nat), k < n → f k ≤ natFinSum n f
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, f, k, hk => by
    rw [natFinSum_succ]
    by_cases htop : k = m
    · subst htop; omega
    · have ih := le_natFinSum m f k (by omega)
      omega

/-- Scalar factor `c * natFinSum n f = natFinSum n (fun k => c * f k)`. -/
theorem natFinSum_const_mul (n c : Nat) (f : Nat → Nat) :
    natFinSum n (fun k => c * f k) = c * natFinSum n f := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [natFinSum_succ, natFinSum_succ, ihm, Nat.mul_add]

/-- **Bombieri–Vaaler Codimension-1 Primitive Kernel & Euclidean Height Theorem
(`bombieri_vaaler_codim1_general`)**:
For any `M ≥ 1` and any full-row-rank `M × (M + 1)` integer matrix `A`
(`∃ k₀ < M + 1, signedMinor A M k₀ ≠ 0`), let `D = minorGcd A M` and
`B_BV = isqrtNat (minorNormSq A M / (D * D))`. Then `x := bvKernelVec A M` satisfies:
1. `0 < D` and `∃ k < M + 1, x k ≠ 0` (non-trivial),
2. `natFinGcd (M + 1) (fun k => (x k).natAbs) = 1` (**primitive** integer solution),
3. `∀ i < M, ∑_{k=0}^M A_{i, k} x_k = 0` (exact homogeneous kernel membership),
4. `(D * D) * ∑_{k=0}^M |x_k|^2 = minorNormSq A M` (exact GCD-divided `ℓ²` identity),
5. `∀ k < M + 1, |x_k| ≤ B_BV` and `weilHeight ratPlaceSystem (x_k : Rat) ≤ max(1, B_BV)`. -/
theorem bombieri_vaaler_codim1_general (A : Nat → Nat → Int) {M : Nat} (hM : 1 ≤ M)
    (hrank : ∃ k₀, k₀ < M + 1 ∧ signedMinor A M k₀ ≠ 0) :
    let D := minorGcd A M
    let B_BV := isqrtNat (minorNormSq A M / (D * D))
    let x := bvKernelVec A M
    0 < D ∧
    (∃ k, k < M + 1 ∧ x k ≠ 0) ∧
    natFinGcd (M + 1) (fun k => (x k).natAbs) = 1 ∧
    (∀ i, i < M → intFinSum (M + 1) (fun k => A i k * x k) = 0) ∧
    (D * D) * natFinSum (M + 1) (fun k => (x k).natAbs * (x k).natAbs) = minorNormSq A M ∧
    (∀ k, k < M + 1 → (x k).natAbs ≤ B_BV) ∧
    (∀ k, k < M + 1 →
      weilHeight ratPlaceSystem (x k : Rat) ≤ ((Nat.max 1 B_BV : Nat) : Rat)) := by
  intro D B_BV x
  rcases hrank with ⟨k₀, hk₀_lt, hk₀_ne⟩
  have hk₀_pos : 0 < (signedMinor A M k₀).natAbs := Int.natAbs_pos.mpr hk₀_ne
  have hD_dvd_all : ∀ k < M + 1, D ∣ (signedMinor A M k).natAbs :=
    fun k hk => natFinGcd_dvd (M + 1) _ k hk
  have hD_pos : 0 < D := by
    have hd0 := hD_dvd_all k₀ hk₀_lt
    by_cases hD0 : D = 0
    · rw [hD0] at hd0
      have hz : (signedMinor A M k₀).natAbs = 0 := Nat.eq_zero_of_zero_dvd hd0
      omega
    · omega
  have hx_mul : ∀ k < M + 1, (D : Int) * x k = signedMinor A M k := by
    intro k hk
    unfold x bvKernelVec
    simp only [hk, ↓reduceIte]
    exact mul_intExactDivNat (hD_dvd_all k hk)
  have hx_abs_mul : ∀ k < M + 1, D * (x k).natAbs = (signedMinor A M k).natAbs := by
    intro k hk
    unfold x bvKernelVec
    simp only [hk, ↓reduceIte, natAbs_intExactDivNat]
    exact Nat.mul_div_cancel' (hD_dvd_all k hk)
  have hnz : ∃ k, k < M + 1 ∧ x k ≠ 0 := by
    refine ⟨k₀, hk₀_lt, ?_⟩
    intro hx0
    have hm := hx_mul k₀ hk₀_lt
    rw [hx0, Int.mul_zero] at hm
    exact hk₀_ne hm.symm
  have hprim : natFinGcd (M + 1) (fun k => (x k).natAbs) = 1 := by
    let g := natFinGcd (M + 1) (fun k => (x k).natAbs)
    have hDg_dvd_D : D * g ∣ D := by
      refine dvd_natFinGcd (M + 1) (fun k => (signedMinor A M k).natAbs) (D * g) ?_
      intro k hk
      rw [← hx_abs_mul k hk]
      exact Nat.mul_dvd_mul_left D (natFinGcd_dvd (M + 1) (fun j => (x j).natAbs) k hk)
    have hDg_le_D : D * g ≤ D := Nat.le_of_dvd hD_pos hDg_dvd_D
    have hg_pos : 0 < g := by
      have hg_dvd_k0 : g ∣ (x k₀).natAbs := natFinGcd_dvd (M + 1) _ k₀ hk₀_lt
      have hxk0_pos : 0 < (x k₀).natAbs := by
        have hm := hx_abs_mul k₀ hk₀_lt
        by_cases h0 : (x k₀).natAbs = 0
        · rw [h0, Nat.mul_zero] at hm; omega
        · omega
      by_cases hg0 : g = 0
      · rw [hg0] at hg_dvd_k0
        have := Nat.eq_zero_of_zero_dvd hg_dvd_k0
        omega
      · omega
    have hg_le1 : g ≤ 1 := by
      by_cases hg2 : 2 ≤ g
      · have hm : D * 2 ≤ D * g := Nat.mul_le_mul_left D hg2
        omega
      · omega
    omega
  have hker : ∀ i, i < M → intFinSum (M + 1) (fun k => A i k * x k) = 0 := by
    intro i hi
    have hcg := cramer_grassmann_minors_in_kernel A hM i hi
    have hscaled : (D : Int) * intFinSum (M + 1) (fun k => A i k * x k) = 0 := by
      rw [← intFinSum_const_mul]
      have hc : intFinSum (M + 1) (fun k => (D : Int) * (A i k * x k)) =
          intFinSum (M + 1) (fun k => A i k * signedMinor A M k) := by
        refine intFinSum_congr (M + 1) ?_
        intro k hk
        calc (D : Int) * (A i k * x k)
            = A i k * ((D : Int) * x k) := by grind
          _ = A i k * signedMinor A M k := by rw [hx_mul k hk]
      rw [hc]
      exact hcg
    have hD_int_ne : (D : Int) ≠ 0 := by omega
    cases Int.mul_eq_zero.mp hscaled with
    | inl hbad => exact absurd hbad hD_int_ne
    | inr hok => exact hok
  have hl2_eq : (D * D) * natFinSum (M + 1) (fun k => (x k).natAbs * (x k).natAbs) =
      minorNormSq A M := by
    rw [← natFinSum_const_mul]
    unfold minorNormSq
    have hcongr : ∀ n : Nat, n ≤ M + 1 →
        natFinSum n (fun k => (D * D) * ((x k).natAbs * (x k).natAbs)) =
        natFinSum n (fun k => (signedMinor A M k).natAbs * (signedMinor A M k).natAbs) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ r ihr =>
        rw [natFinSum_succ, natFinSum_succ, ihr (by omega)]
        have hr_eq := hx_abs_mul r (by omega)
        have hsq : (D * D) * ((x r).natAbs * (x r).natAbs) =
            (D * (x r).natAbs) * (D * (x r).natAbs) := by
          calc (D * D) * ((x r).natAbs * (x r).natAbs)
              = D * (D * ((x r).natAbs * (x r).natAbs)) := Nat.mul_assoc D D _
            _ = D * ((D * (x r).natAbs) * (x r).natAbs) := by rw [Nat.mul_assoc D (x r).natAbs]
            _ = D * ((x r).natAbs * (D * (x r).natAbs)) := by rw [Nat.mul_comm (D * (x r).natAbs)]
            _ = (D * (x r).natAbs) * (D * (x r).natAbs) := (Nat.mul_assoc D _ _).symm
        rw [hsq, hr_eq]
    exact hcongr (M + 1) (Nat.le_refl _)
  have habs_le : ∀ k, k < M + 1 → (x k).natAbs ≤ B_BV := by
    intro k hk
    have hterm_le : (x k).natAbs * (x k).natAbs ≤
        natFinSum (M + 1) (fun j => (x j).natAbs * (x j).natAbs) :=
      le_natFinSum (M + 1) (fun j => (x j).natAbs * (x j).natAbs) k hk
    have hDD_pos : 0 < D * D := Nat.mul_pos hD_pos hD_pos
    have hdiv_eq : minorNormSq A M / (D * D) =
        natFinSum (M + 1) (fun j => (x j).natAbs * (x j).natAbs) := by
      rw [← hl2_eq, Nat.mul_div_cancel_left _ hDD_pos]
    have hsq_le : (x k).natAbs * (x k).natAbs ≤ minorNormSq A M / (D * D) := by
      rw [hdiv_eq]
      exact hterm_le
    exact le_isqrtNat_of_sq_le hsq_le
  have hH_le : ∀ k, k < M + 1 →
      weilHeight ratPlaceSystem (x k : Rat) ≤ ((Nat.max 1 B_BV : Nat) : Rat) := by
    intro k hk
    rw [rat_weilHeight_eq_max (x k : Rat)]
    have hnum : ((x k : Rat).num) = x k := rfl
    have hden : ((x k : Rat).den) = 1 := rfl
    rw [hnum, hden]
    apply Rat.natCast_le_natCast.mpr
    have hk_le := habs_le k hk
    have hdef1 : Nat.max (x k).natAbs 1 = if (x k).natAbs ≤ 1 then 1 else (x k).natAbs := rfl
    have hdef2 : Nat.max 1 B_BV = if 1 ≤ B_BV then B_BV else 1 := rfl
    rw [hdef1, hdef2]
    split <;> split <;> omega
  exact ⟨hD_pos, hnz, hprim, hker, hl2_eq, habs_le, hH_le⟩

/-- **Bombieri–Vaaler `2 × 3` Gram-Determinant Corollary (`bombieri_vaaler_2x3_gram_bound`)**:
For any `2 × 3` integer matrix `A` with `intDet 2 (gramEntry A 3) > 0`, let `D = minorGcd A 2`
and `G = (intDet 2 (gramEntry A 3)).toNat`. Then `bvKernelVec A 2` is a primitive non-zero
integer kernel vector of `A` with `|x_k| ≤ isqrtNat (G / (D * D))`. -/
theorem bombieri_vaaler_2x3_gram_bound (A : Nat → Nat → Int)
    (hG : 0 < intDet 2 (gramEntry A 3)) :
    let D := minorGcd A 2
    let G := (intDet 2 (gramEntry A 3)).toNat
    let x := bvKernelVec A 2
    0 < D ∧
    (∃ k < 3, x k ≠ 0) ∧
    natFinGcd 3 (fun k => (x k).natAbs) = 1 ∧
    (∀ i < 2, intFinSum 3 (fun k => A i k * x k) = 0) ∧
    (∀ k < 3, (x k).natAbs ≤ isqrtNat (G / (D * D))) := by
  intro D G x
  have hcb := cauchy_binet_2x3_gram A
  have hnorm_cast := minorNormSq_intCast A 2
  have hG_eq : G = minorNormSq A 2 := by
    unfold G
    rw [hcb, ← hnorm_cast]
    rfl
  have hrank : ∃ k₀, k₀ < 3 ∧ signedMinor A 2 k₀ ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have h0 : ∀ k < 3, signedMinor A 2 k = 0 := by
      intro k hk
      apply Classical.byContradiction
      intro hne
      exact hall ⟨k, hk, hne⟩
    have hsum0 : intFinSum 3 (fun k => signedMinor A 2 k * signedMinor A 2 k) = 0 := by
      simp only [intFinSum]
      rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide)]
      rfl
    rw [hcb, hsum0] at hG
    omega
  rcases bombieri_vaaler_codim1_general A (M := 2) (by decide) hrank with
    ⟨hD, hnz, hprim, hker, _, habs, _⟩
  rw [hG_eq]
  exact ⟨hD, hnz, hprim, hker, habs⟩

/-! ### 4. Strict Improvement over Classic `L¹` Siegel & Paranoid Negative Control -/

/-- Benchmark `2 × 3` matrix `A = [[3, 3, 3], [3, -3, 0]]`. -/
def bvWitnessMatrix (i j : Nat) : Int :=
  if i == 0 then
    if j < 3 then 3 else 0
  else if i == 1 then
    if j == 0 then 3 else if j == 1 then -3 else 0
  else 0

/-- **Strict Dominance of Bombieri–Vaaler over Classic `L¹` Siegel (`bombieri_vaaler_strictly_beats_siegel_l1`)**:
On `bvWitnessMatrix = [[3, 3, 3], [3, -3, 0]]`:
1. `intDet 2 (gramEntry bvWitnessMatrix 3) = 486` and `minorGcd bvWitnessMatrix 2 = 9`.
2. Bombieri–Vaaler (`bvKernelVec bvWitnessMatrix 2`) constructs `(1, 1, -2)` of height **`2`**
   (`isqrtNat (486 / 81) = isqrtNat 6 = 2`).
3. Sprint 6's sharp asymmetric `L¹` box hypothesis `∏_{i < 2} (B * rowL1 A 3 i + 1) < (B + 1)^3`
   **fails for every `B ≤ 51`** (requiring `B ≥ 52`, while `L^M = 9^2 = 81`). -/
theorem bombieri_vaaler_strictly_beats_siegel_l1 :
    intDet 2 (gramEntry bvWitnessMatrix 3) = 486 ∧
    minorGcd bvWitnessMatrix 2 = 9 ∧
    (∀ i < 2, intFinSum 3 (fun k => bvWitnessMatrix i k * bvKernelVec bvWitnessMatrix 2 k) = 0) ∧
    (∀ k < 3, (bvKernelVec bvWitnessMatrix 2 k).natAbs ≤ 2) ∧
    (∀ B : Nat, B ≤ 51 →
      ¬ (natFinProd 2 (fun i => B * rowL1 bvWitnessMatrix 3 i + 1) < (B + 1) ^ 3)) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have hc : i = 0 ∨ i = 1 := by omega
    cases hc with
    | inl h => subst h; decide
    | inr h => subst h; decide
  · intro k hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · intro B hB
    have hr0 : rowL1 bvWitnessMatrix 3 0 = 9 := by decide
    have hr1 : rowL1 bvWitnessMatrix 3 1 = 6 := by decide
    simp only [natFinProd, hr0, hr1, Nat.one_mul]
    have hpoly : (B + 1) ^ 3 ≤ (B * 9 + 1) * (B * 6 + 1) := by
      have hB2 : B * B ≤ 51 * B := Nat.mul_le_mul_right B hB
      have hB3 : B * (B * B) ≤ B * (51 * B) := Nat.mul_le_mul_left B hB2
      have hcube : (B + 1) ^ 3 = B * (B * B) + 3 * (B * B) + 3 * B + 1 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have hassoc : (B * B) * B = B * (B * B) := Nat.mul_assoc B B B
        rw [hassoc]
        omega
      have hquad : (B * 9 + 1) * (B * 6 + 1) = 54 * (B * B) + 15 * B + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have h96 : (B * 9) * (B * 6) = 54 * (B * B) := by
          calc (B * 9) * (B * 6) = B * (9 * (B * 6)) := Nat.mul_assoc B 9 (B * 6)
            _ = B * ((9 * B) * 6) := by rw [← Nat.mul_assoc 9 B 6]
            _ = B * ((B * 9) * 6) := by rw [Nat.mul_comm 9 B]
            _ = B * (B * (9 * 6)) := by rw [Nat.mul_assoc B 9 6]
            _ = (B * B) * 54 := (Nat.mul_assoc B B 54).symm
            _ = 54 * (B * B) := Nat.mul_comm _ 54
        rw [h96]
        omega
      have h51 : B * (51 * B) = 51 * (B * B) := by
        rw [← Nat.mul_assoc, Nat.mul_comm B 51, Nat.mul_assoc]
      rw [hcube, hquad]
      omega
    omega

/-- **Negative Control (`user:math-conjecture-audit` Witness — Omitting Alternating `(-1)^k` Sign)**:
Replacing `signedMinor` (`Δ_k = (-1)^k det A_{\hat{k}}`) by **unsigned** minors `det A_{\hat{k}}`
falsifies Cramer–Grassmann kernel membership on `bvWitnessMatrix`:
`det A_{\hat{0}} = 9`, `det A_{\hat{1}} = -9`, `det A_{\hat{2}} = -18`, giving row-0 dot product
`3 * 9 + 3 * (-9) + 3 * (-18) = -54 ≠ 0`. -/
theorem control_unsigned_minors_not_in_kernel :
    intFinSum 3 (fun k =>
      bvWitnessMatrix 0 k * intDet 2 (deleteCol bvWitnessMatrix k)) = -54 ∧
    intFinSum 3 (fun k =>
      bvWitnessMatrix 0 k * intDet 2 (deleteCol bvWitnessMatrix k)) ≠ 0 := by
  exact ⟨by decide, by decide⟩

end DiophantineParanoid.Transcendental
