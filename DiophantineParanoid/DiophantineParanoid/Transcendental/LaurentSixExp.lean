import DiophantineParanoid.Transcendental.BombieriVaaler
import DiophantineParanoid.Transcendental.ZeroEstimate

/-!
# Sprint 13 (`DP-SPRINT13-LAURENT-SIX-EXP`): Vandermonde Determinants & Laurent's Six-Exponentials Engine

Paranoid-grade, zero-`sorry` formalization of:
1. **Arbitrary-Dimension Rational Laplace Determinant (`ratDet`) & Equal-Row Vanishing
   (`ratDet_zero_of_eq_rows`)**:
   - Exact Row-0 Laplace determinant over `Rat`, adjacent row-swap anti-symmetry
     (`ratDet_swapAdjRows`), and arbitrary equal-row vanishing (`ratDet_zero_of_eq_rows`).
2. **Exact `L × L` Vandermonde Determinant Product Theorem (`det_vandermonde_eq_prod_diff` &
   `vandermonde_det_ne_zero_iff`)**:
   - For **all** `L : Nat` and **all** `xs : Nat → Rat` (distinct or colliding),
     `ratDet L (fun i j => ratPow (xs i) j) = ∏_{0 ≤ i < j < L} (xs j - xs i)`.
   - Proved by combining Row-0 polynomial interpolation (`laplacePoly`) with Sprint 7's 1D
     Multiplicity Zero Estimate (`zero_of_jet_multiplicity_gt_deg`) when tail nodes are distinct,
     and `ratDet_zero_of_eq_rows` when tail nodes collide.
3. **Multi-Term `PlaceSystem K` Weil Height Bound & Laurent's Six-Exponentials (`2 × 3`)
   Interpolation Determinant Collapse Engine (`weilHeight_listSum_le`,
   `laurent_six_exp_exponent_dominance`, `laurent_six_exponentials_det_collapse`)**:
   - Following Laurent (*Acta Arith.* 66 (1994), 181–199) and Waldschmidt (*Extrapolation with
     interpolation determinants*): for `(d, ℓ) = (2, 3)` (`d ℓ = 6 > 5 = d + ℓ`), setting
     `S = N^3, T = N^2, L = N^6`, the analytic Schwarz–Taylor vanishing order
     `binom(L, 2) = N^6 (N^6 - 1) / 2` strictly dominates the arithmetic height exponent
     `C * L * S * T = C * N^11` for every `N ≥ 2 C + 2`, forcing `Δ_N = 0` on any `PlaceSystem K`
     via Sprint 7's `baker_gelfond_extrapolation_zero`.
4. **Paranoid Negative Control — The Four-Exponentials (`2 × 2`) Degree-8 Barrier
   (`control_four_exponentials_barrier`)**:
   For `(d, ℓ) = (2, 2)` (`d ℓ = 4 = d + ℓ`), `S = N^2, T = N^2, L = N^4`, the analytic order
   `binom(N^4, 2) = (N^4 * (N^4 - 1)) / 2` is **strictly less** than the baseline `C = 1`
   arithmetic exponent `L * S * T = N^8` for **every** `N ≥ 1`, certifying the exact algebraic
   obstruction that blocks pure Laurent determinant collapse on the open Four Exponentials Conjecture.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core

/-! ### 1. Exact Rational Laplace Determinant & Alternating Row Algebra -/

/-- Alternating sign `(-1)^k` on `Rat`. -/
def ratAltSign (k : Nat) : Rat :=
  if k % 2 == 0 then 1 else -1

/-- `ratAltSign (k + 1) = - ratAltSign k`. -/
theorem ratAltSign_succ (k : Nat) : ratAltSign (k + 1) = - ratAltSign k := by
  unfold ratAltSign
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    have hk0 : k % 2 = 1 := by omega
    simp [hk0, hk1]

/-- `ratAltSign k * ratAltSign k = 1`. -/
theorem ratAltSign_sq (k : Nat) : ratAltSign k * ratAltSign k = 1 := by
  unfold ratAltSign
  by_cases hk : k % 2 = 0
  · simp [hk]
  · have hk1 : k % 2 = 1 := by omega
    simp [hk1]; grind

/-- Rational minor submatrix obtained by deleting row `r` and column `c`. -/
def ratSubMatrix (B : Nat → Nat → Rat) (r c : Nat) : Nat → Nat → Rat :=
  fun i j => B (skipIdx r i) (skipIdx c j)

/-- Exact rational determinant via Row-0 Laplace expansion. -/
def ratDet : Nat → (Nat → Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, B => finSum (n + 1) (fun c => ratAltSign c * B 0 c * ratDet n (ratSubMatrix B 0 c))

/-- Congruence of `ratDet` when matrices agree on `i < L, j < L`. -/
theorem ratDet_congr :
    ∀ (L : Nat) {B₁ B₂ : Nat → Nat → Rat},
      (∀ i < L, ∀ j < L, B₁ i j = B₂ i j) →
      ratDet L B₁ = ratDet L B₂
  | 0, _, _, _ => rfl
  | n + 1, B₁, B₂, h => by
    unfold ratDet
    refine finSum_congr (n + 1) ?_
    intro c hc
    have h0 : B₁ 0 c = B₂ 0 c := h 0 (Nat.succ_pos n) c hc
    have hsub : ratDet n (ratSubMatrix B₁ 0 c) = ratDet n (ratSubMatrix B₂ 0 c) := by
      refine ratDet_congr n ?_
      intro i hi j hj
      unfold ratSubMatrix
      rw [skipIdx_zero]
      unfold skipIdx
      have hi1 : i + 1 < n + 1 := Nat.succ_lt_succ hi
      have hj1 : (if j < c then j else j + 1) < n + 1 := by split <;> omega
      exact h (i + 1) hi1 _ hj1
    rw [h0, hsub]

/-- Negation of `finSum`. -/
theorem finSum_neg (n : Nat) (f : Nat → Rat) :
    finSum n (fun j => -(f j)) = - finSum n f := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    grind
  | succ k ih =>
    simp only [finSum_succ, ih]
    grind

/-- Swapping adjacent rows `r` and `r + 1` of a rational matrix `B`. -/
def ratSwapAdjRows (B : Nat → Nat → Rat) (r : Nat) : Nat → Nat → Rat :=
  fun i j =>
    if i == r then B (r + 1) j
    else if i == r + 1 then B r j
    else B i j

/-- Row-0 / Row-1 swap anti-symmetry on `Rat`. -/
theorem ratDet_swapRow01 (n : Nat) (B : Nat → Nat → Rat) :
    ratDet (n + 2) (ratSwapAdjRows B 0) = - ratDet (n + 2) B := by
  cases n with
  | zero =>
    simp only [ratDet, finSum, ratSubMatrix, skipIdx, ratSwapAdjRows, ratAltSign]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    have h0 : (0 % 2 == 0) = true := rfl
    have h1 : (1 % 2 == 0) = false := rfl
    have hb11 : ((0 + 1 : Nat) == 0 + 1) = true := rfl
    simp only [h0, h1, hb11, ↓reduceIte]
    grind
  | succ m =>
    have hexpand : ∀ M : Nat → Nat → Rat,
        ratDet (m + 3) M =
          finSum (m + 3) (fun c₁ =>
            finSum (m + 2) (fun c₂ =>
              ratAltSign c₁ * ratAltSign c₂ * M 0 c₁ * M 1 (skipIdx c₁ c₂) *
                ratDet (m + 1) (ratSubMatrix (ratSubMatrix M 0 c₁) 0 c₂))) := by
      intro M
      change finSum (m + 3) (fun c₁ => ratAltSign c₁ * M 0 c₁ * ratDet (m + 2) (ratSubMatrix M 0 c₁)) = _
      refine finSum_congr (m + 3) ?_
      intro c₁ _
      change ratAltSign c₁ * M 0 c₁ *
        finSum (m + 2) (fun c₂ =>
          ratAltSign c₂ * (ratSubMatrix M 0 c₁) 0 c₂ *
            ratDet (m + 1) (ratSubMatrix (ratSubMatrix M 0 c₁) 0 c₂)) = _
      rw [← finSum_const_mul]
      refine finSum_congr (m + 2) ?_
      intro c₂ _
      have hsub0 : (ratSubMatrix M 0 c₁) 0 c₂ = M 1 (skipIdx c₁ c₂) := rfl
      rw [hsub0]
      grind
    rw [hexpand (ratSwapAdjRows B 0), hexpand B]
    have hpair_cancel :
        ∀ (K : Nat) (W : Nat → Nat → Rat),
          (∀ j₁ < K + 2, ∀ j₂ < K + 2, j₁ ≤ j₂ → W j₁ j₂ = W j₂ j₁) →
          finSum (K + 2) (fun c₁ =>
            finSum (K + 1) (fun c₂ =>
              ratAltSign c₁ * ratAltSign c₂ * W c₁ (skipIdx c₁ c₂))) = 0 := by
      intro K
      induction K with
      | zero =>
        intro W hW
        simp only [finSum]
        have hs00 : skipIdx 0 0 = 1 := rfl
        have hs10 : skipIdx 1 0 = 0 := rfl
        have ha0 : ratAltSign 0 = 1 := rfl
        have ha1 : ratAltSign 1 = -1 := rfl
        rw [hs00, hs10, ha0, ha1]
        have h01 := hW 0 (by decide) 1 (by decide) (by decide)
        grind
      | succ r ihr =>
        intro W hW
        rw [finSum_succ (r + 2)]
        have hsplit_inner :
            finSum (r + 2) (fun c₁ =>
              finSum (r + 2) (fun c₂ => ratAltSign c₁ * ratAltSign c₂ * W c₁ (skipIdx c₁ c₂))) =
            finSum (r + 2) (fun c₁ =>
              finSum (r + 1) (fun c₂ => ratAltSign c₁ * ratAltSign c₂ * W c₁ (skipIdx c₁ c₂))) +
            finSum (r + 2) (fun c₁ =>
              ratAltSign c₁ * ratAltSign (r + 1) * W c₁ (r + 2)) := by
          rw [← finSum_add]
          refine finSum_congr (r + 2) ?_
          intro c₁ hc₁
          rw [finSum_succ (r + 1)]
          have hsk : skipIdx c₁ (r + 1) = r + 2 := by
            unfold skipIdx
            have hnot : ¬ (r + 1 < c₁) := by omega
            simp [hnot]
          rw [hsk]
        rw [hsplit_inner]
        have hrec := ihr W (fun j₁ hj₁ j₂ hj₂ hle => hW j₁ (by omega) j₂ (by omega) hle)
        rw [hrec]
        have hrem_neg :
            finSum (r + 2) (fun c₂ =>
              ratAltSign (r + 2) * ratAltSign c₂ * W (r + 2) (skipIdx (r + 2) c₂)) =
            finSum (r + 2) (fun c =>
              -(ratAltSign c * ratAltSign (r + 1) * W c (r + 2))) := by
          refine finSum_congr (r + 2) ?_
          intro c hc
          have hsk : skipIdx (r + 2) c = c := by unfold skipIdx; simp [hc]
          rw [hsk, hW c (by omega) (r + 2) (by omega) (by omega), ratAltSign_succ (r + 1)]
          grind
        rw [hrem_neg, finSum_neg]
        grind
    let minor2 : Nat → Nat → Rat := fun j₁ j₂ =>
      if j₁ ≤ j₂ then
        ratDet (m + 1) (ratSubMatrix (ratSubMatrix B 0 j₁) 0 (j₂ - 1))
      else
        ratDet (m + 1) (ratSubMatrix (ratSubMatrix B 0 j₂) 0 (j₁ - 1))
    have hminor_eq : ∀ c₁ c₂ : Nat,
        ratDet (m + 1) (ratSubMatrix (ratSubMatrix B 0 c₁) 0 c₂) = minor2 c₁ (skipIdx c₁ c₂) := by
      intro c₁ c₂
      unfold minor2
      by_cases hlt : c₂ < c₁
      · have hsk : skipIdx c₁ c₂ = c₂ := by unfold skipIdx; simp [hlt]
        rw [hsk]
        have hnot : ¬ (c₁ ≤ c₂) := by omega
        simp only [hnot, ↓reduceIte]
        refine ratDet_congr (m + 1) ?_
        intro i _ j _
        unfold ratSubMatrix
        have hcol := skipIdx_comm (c₁ := c₂) (c₂ := c₁ - 1) (by omega) j
        have hc1 : c₁ - 1 + 1 = c₁ := by omega
        rw [hc1] at hcol
        rw [hcol]
      · have hsk : skipIdx c₁ c₂ = c₂ + 1 := by unfold skipIdx; simp [hlt]
        rw [hsk]
        have hle : c₁ ≤ c₂ + 1 := by omega
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
    have hminor_swap : ∀ c₁ c₂ : Nat,
        ratDet (m + 1) (ratSubMatrix (ratSubMatrix (ratSwapAdjRows B 0) 0 c₁) 0 c₂) =
        minor2 c₁ (skipIdx c₁ c₂) := by
      intro c₁ c₂
      rw [← hminor_eq c₁ c₂]
      refine ratDet_congr (m + 1) ?_
      intro i _ j _
      simp only [ratSubMatrix, skipIdx_zero, ratSwapAdjRows]
      have h0 : (i + 1 + 1 == 0) = false := rfl
      have h1 : (i + 1 + 1 == 0 + 1) = false := rfl
      rw [h0, h1]
      rfl
    let W : Nat → Nat → Rat := fun j₁ j₂ =>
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
        finSum (m + 3) (fun c₁ =>
          finSum (m + 2) (fun c₂ =>
            ratAltSign c₁ * ratAltSign c₂ * (ratSwapAdjRows B 0) 0 c₁ *
              (ratSwapAdjRows B 0) 1 (skipIdx c₁ c₂) *
              ratDet (m + 1) (ratSubMatrix (ratSubMatrix (ratSwapAdjRows B 0) 0 c₁) 0 c₂))) +
        finSum (m + 3) (fun c₁ =>
          finSum (m + 2) (fun c₂ =>
            ratAltSign c₁ * ratAltSign c₂ * B 0 c₁ * B 1 (skipIdx c₁ c₂) *
              ratDet (m + 1) (ratSubMatrix (ratSubMatrix B 0 c₁) 0 c₂))) = 0 := by
      rw [← finSum_add]
      have houter :
          finSum (m + 3) (fun c₁ =>
            finSum (m + 2) (fun c₂ =>
              ratAltSign c₁ * ratAltSign c₂ * (ratSwapAdjRows B 0) 0 c₁ *
                (ratSwapAdjRows B 0) 1 (skipIdx c₁ c₂) *
                ratDet (m + 1) (ratSubMatrix (ratSubMatrix (ratSwapAdjRows B 0) 0 c₁) 0 c₂)) +
            finSum (m + 2) (fun c₂ =>
              ratAltSign c₁ * ratAltSign c₂ * B 0 c₁ * B 1 (skipIdx c₁ c₂) *
                ratDet (m + 1) (ratSubMatrix (ratSubMatrix B 0 c₁) 0 c₂))) =
          finSum (m + 3) (fun c₁ =>
            finSum (m + 2) (fun c₂ =>
              ratAltSign c₁ * ratAltSign c₂ * W c₁ (skipIdx c₁ c₂))) := by
        refine finSum_congr (m + 3) ?_
        intro c₁ _
        rw [← finSum_add]
        refine finSum_congr (m + 2) ?_
        intro c₂ _
        rw [hminor_swap c₁ c₂, hminor_eq c₁ c₂]
        have hs0 : (ratSwapAdjRows B 0) 0 c₁ = B 1 c₁ := rfl
        have hs1 : (ratSwapAdjRows B 0) 1 (skipIdx c₁ c₂) = B 0 (skipIdx c₁ c₂) := rfl
        rw [hs0, hs1]
        unfold W
        grind
      rw [houter]
      exact hpair_cancel (m + 1) W hW_sym
    grind

/-- General adjacent row-swap anti-symmetry for `ratDet`. -/
theorem ratDet_swapAdjRows :
    ∀ (n r : Nat), r + 1 < n + 2 → ∀ (B : Nat → Nat → Rat),
      ratDet (n + 2) (ratSwapAdjRows B r) = - ratDet (n + 2) B
  | n, 0, _, B => ratDet_swapRow01 n B
  | 0, _ + 1, hr, _ => by omega
  | m + 1, s + 1, _, B => by
    change finSum (m + 3) (fun c =>
        ratAltSign c * (ratSwapAdjRows B (s + 1)) 0 c *
          ratDet (m + 2) (ratSubMatrix (ratSwapAdjRows B (s + 1)) 0 c)) =
      - finSum (m + 3) (fun c =>
          ratAltSign c * B 0 c * ratDet (m + 2) (ratSubMatrix B 0 c))
    rw [← finSum_neg]
    refine finSum_congr (m + 3) ?_
    intro c _
    have hrow0 : (ratSwapAdjRows B (s + 1)) 0 c = B 0 c := by
      unfold ratSwapAdjRows
      have h1 : (0 == s + 1) = false := rfl
      have h2 : (0 == s + 1 + 1) = false := rfl
      rw [h1, h2]
      rfl
    have hsub : ratDet (m + 2) (ratSubMatrix (ratSwapAdjRows B (s + 1)) 0 c) =
        ratDet (m + 2) (ratSwapAdjRows (ratSubMatrix B 0 c) s) := by
      refine ratDet_congr (m + 2) ?_
      intro i _ j _
      simp only [ratSubMatrix, skipIdx_zero, ratSwapAdjRows]
      by_cases his : i = s
      · subst his; simp
      · by_cases his1 : i = s + 1
        · subst his1; simp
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
    rw [hrow0, hsub, ratDet_swapAdjRows m s (by omega) (ratSubMatrix B 0 c)]
    grind

/-- **Equal-Row Vanishing of `ratDet` (`ratDet_zero_of_eq_rows`)**:
If two distinct rows `r₁ < r₁ + gap + 1 < L` of an `L × L` rational matrix `B` agree,
then `ratDet L B = 0` (since `char(ℚ) = 0`, `d = -d → d = 0`). -/
theorem ratDet_zero_of_eq_rows (L : Nat) :
    ∀ (gap r₁ : Nat) (B : Nat → Nat → Rat),
      r₁ + gap + 1 < L →
      (∀ j < L, B r₁ j = B (r₁ + gap + 1) j) →
      ratDet L B = 0 := by
  intro gap
  induction gap with
  | zero =>
    intro r₁ B hlt heq
    cases L with
    | zero => omega
    | succ L₁ =>
      cases L₁ with
      | zero => omega
      | succ n =>
        change ratDet (n + 2) B = 0
        have hswap := ratDet_swapAdjRows n r₁ (by omega) B
        have hsame : ratDet (n + 2) (ratSwapAdjRows B r₁) = ratDet (n + 2) B := by
          refine ratDet_congr (n + 2) ?_
          intro i _ j hj
          unfold ratSwapAdjRows
          by_cases hir : i = r₁
          · subst hir; simp [heq j hj]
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
              rw [h1, h2]; rfl
        rw [hsame] at hswap
        grind
  | succ g ih =>
    intro r₁ B hlt heq
    cases L with
    | zero => omega
    | succ L₁ =>
      cases L₁ with
      | zero => omega
      | succ n =>
        change ratDet (n + 2) B = 0
        let B' := ratSwapAdjRows B (r₁ + g + 1)
        have hswap := ratDet_swapAdjRows n (r₁ + g + 1) (by omega) B
        have hB'_zero : ratDet (n + 2) B' = 0 := by
          refine ih r₁ B' (by omega) ?_
          intro j hj
          unfold B' ratSwapAdjRows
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
        change ratDet (n + 2) B' = - ratDet (n + 2) B at hswap
        grind

/-! ### 2. Exact `L × L` Vandermonde Determinant Product Theorem -/

/-- `L × L` Vandermonde matrix `(xs i)^j`. -/
def vandermondeMat (xs : Nat → Rat) (i j : Nat) : Rat :=
  ratPow (xs i) j

/-- Finite rational product `∏_{k=0}^{n-1} f(k)`. -/
def ratFinProd : Nat → (Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, f => ratFinProd n f * f n

/-- Congruence of `ratFinProd`. -/
theorem ratFinProd_congr (n : Nat) {f g : Nat → Rat} (h : ∀ k < n, f k = g k) :
    ratFinProd n f = ratFinProd n g := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    simp only [ratFinProd]
    rw [ihm (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

/-- Left-shifted product recursion:
`ratFinProd (n + 1) f = f 0 * ratFinProd n (fun k => f (k + 1))`. -/
theorem ratFinProd_succ_left :
    ∀ (n : Nat) (f : Nat → Rat),
      ratFinProd (n + 1) f = f 0 * ratFinProd n (fun k => f (k + 1))
  | 0, f => by simp only [ratFinProd]; grind
  | m + 1, f => by
    change ratFinProd (m + 1) f * f (m + 1) =
      f 0 * (ratFinProd m (fun k => f (k + 1)) * f (m + 1))
    rw [ratFinProd_succ_left m f]
    grind

/-- Exact Vandermonde difference product `∏_{0 ≤ i < j < L} (xs j - xs i)`, defined recursively by
peeling row `0` (`(∏_{k=1}^{L-1} (xs k - xs 0)) * vandermondeProd (L - 1) (xs ∘ succ)`). -/
def vandermondeProd : Nat → (Nat → Rat) → Rat
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, xs =>
    ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0) *
      vandermondeProd (m + 1) (fun i => xs (i + 1))

/-- Evaluating `(List.range n).map f` as a polynomial at `x` equals `∑_{c < n} f(c) * x^c`. -/
theorem polyEval_map_range :
    ∀ (n : Nat) (f : Nat → Rat) (x : Rat),
      polyEval ((List.range n).map f) x = finSum n (fun c => f c * ratPow x c)
  | 0, _, _ => rfl
  | m + 1, f, x => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, polyEval_cons,
        polyEval_map_range m (f ∘ Nat.succ) x, finSum_succ_left m]
    rw [ratPow_zero]
    have htail : finSum m (fun c => (f ∘ Nat.succ) c * ratPow x c) * x =
        finSum m (fun c => f (c + 1) * ratPow x (c + 1)) := by
      have hm := (finSum_const_mul m x (fun c => f (c + 1) * ratPow x c)).symm
      have hr : x * finSum m (fun c => f (c + 1) * ratPow x c) =
          finSum m (fun c => (f ∘ Nat.succ) c * ratPow x c) * x := by
        simp only [Function.comp_apply]; grind
      rw [← hr, hm]
      refine finSum_congr m ?_
      intro c _
      rw [ratPow_succ]
      grind
    rw [← htail]
    grind

/-- Coefficient extraction for `(List.range n).map f`. -/
theorem polyCoeff_map_range :
    ∀ (n : Nat) (f : Nat → Rat) (k : Nat),
      polyCoeff ((List.range n).map f) k = if k < n then f k else 0
  | 0, _, _ => by simp
  | m + 1, f, 0 => by
    rw [List.range_succ_eq_map, List.map_cons, polyCoeff_cons_zero]
    simp
  | m + 1, f, k + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, polyCoeff_cons_succ,
        polyCoeff_map_range m (f ∘ Nat.succ) k]
    simp only [Function.comp_apply]
    by_cases hk : k < m
    · have hk1 : k + 1 < m + 1 := Nat.succ_lt_succ hk
      simp [hk, hk1]
    · have hk1 : ¬ (k + 1 < m + 1) := by omega
      simp [hk, hk1]

/-- Monic nodal polynomial `∏_{α ∈ nodes} (X - α)`. -/
def nodalPoly : List Rat → List Rat
  | [] => [1]
  | α :: rest => polyMul [-α, 1] (nodalPoly rest)

/-- Evaluation of `nodalPoly nodes` at `x`. -/
theorem polyEval_nodalPoly :
    ∀ (nodes : List Rat) (x : Rat),
      polyEval (nodalPoly nodes) x =
        listProd (nodes.map (fun α => x - α))
  | [], _ => by simp only [nodalPoly, polyEval_cons, polyEval_nil, List.map_nil, listProd_nil]; grind
  | α :: rest, x => by
    unfold nodalPoly
    rw [polyEval_mul, polyEval_nodalPoly rest x]
    simp only [polyEval_cons, polyEval_nil, List.map_cons, listProd_cons]
    grind

/-- `nodalPoly nodes` is monic of exact degree `nodes.length` (`polyCoeff = 1` at `nodes.length`). -/
theorem nodalPoly_monic_deg :
    ∀ (nodes : List Rat),
      HasExactDeg (nodalPoly nodes) nodes.length ∧
      polyCoeff (nodalPoly nodes) nodes.length = 1
  | [] => by
    refine ⟨⟨by decide, ?_⟩, rfl⟩
    intro k hk
    exact polyCoeff_eq_zero_of_length_le [1] (by simp; omega)
  | α :: rest => by
    rcases nodalPoly_monic_deg rest with ⟨hdeg_rest, hmon_rest⟩
    have hlin : HasExactDeg [-α, (1 : Rat)] 1 := by
      refine ⟨show (1 : Rat) ≠ 0 by decide, ?_⟩
      intro k hk
      exact polyCoeff_eq_zero_of_length_le [-α, 1] (by simp; omega)
    have hmul_deg := hasExactDeg_mul hlin hdeg_rest
    have hlen : 1 + rest.length = (α :: rest).length := by simp; omega
    rw [hlen] at hmul_deg
    refine ⟨hmul_deg, ?_⟩
    unfold nodalPoly
    simp only [List.length_cons]
    rw [polyCoeff_mul]
    rw [finSum_succ_left (rest.length + 1), finSum_succ_left rest.length]
    have hrest0 :
        finSum rest.length (fun i =>
          polyCoeff [-α, 1] (i + 1 + 1) *
            polyCoeff (nodalPoly rest) (rest.length + 1 - (i + 1 + 1))) = 0 := by
      have hc :
          finSum rest.length (fun i =>
            polyCoeff [-α, 1] (i + 1 + 1) *
              polyCoeff (nodalPoly rest) (rest.length + 1 - (i + 1 + 1))) =
          finSum rest.length (fun _ => 0) := by
        refine finSum_congr rest.length ?_
        intro i _
        have hz : polyCoeff [-α, (1 : Rat)] (i + 1 + 1) = 0 :=
          polyCoeff_eq_zero_of_length_le [-α, 1] (by simp)
        rw [hz]; grind
      rw [hc, finSum_const_zero]
    have htop0 : polyCoeff (nodalPoly rest) (rest.length + 1 - 0) = 0 :=
      hdeg_rest.2 (rest.length + 1) (Nat.lt_succ_self _)
    have hsub1 : rest.length + 1 - 1 = rest.length := Nat.add_sub_cancel _ 1
    change polyCoeff [-α, 1] 0 * polyCoeff (nodalPoly rest) (rest.length + 1 - 0) +
      (polyCoeff [-α, 1] 1 * polyCoeff (nodalPoly rest) (rest.length + 1 - 1) +
        finSum rest.length (fun i =>
          polyCoeff [-α, 1] (i + 1 + 1) *
            polyCoeff (nodalPoly rest) (rest.length + 1 - (i + 1 + 1)))) = 1
    rw [htop0, hsub1, hmon_rest, hrest0]
    change (-α) * 0 + (1 * 1 + 0) = 1
    grind

/-- Product over `xs ++ ys` splits multiplicatively. -/
theorem listProd_append :
    ∀ (xs ys : List Rat), listProd (xs ++ ys) = listProd xs * listProd ys
  | [], ys => by simp only [List.nil_append, listProd_nil]; grind
  | x :: xs, ys => by simp only [List.cons_append, listProd_cons, listProd_append xs ys]; grind

/-- `listProd` over `(List.range n).map (fun k => x₀ - y k)` relates to `ratFinProd n (fun k => y k - x₀)`
by `ratAltSign n`. -/
theorem listProd_neg_diff_range :
    ∀ (n : Nat) (x₀ : Rat) (y : Nat → Rat),
      listProd ((List.range n).map (fun k => x₀ - y k)) =
        ratAltSign n * ratFinProd n (fun k => y k - x₀)
  | 0, _, _ => by
    simp only [List.range_zero, List.map_nil, listProd_nil, ratFinProd]
    have ha0 : ratAltSign 0 = 1 := rfl
    rw [ha0]; grind
  | m + 1, x₀, y => by
    rw [List.range_succ, List.map_append, listProd_append,
        listProd_neg_diff_range m x₀ y]
    simp only [List.map_cons, List.map_nil, listProd_cons, listProd_nil,
               ratFinProd, ratAltSign_succ]
    grind

/-- If `ratFinProd n f = 0`, some factor vanishes; conversely if `f k₀ = 0` for `k₀ < n`, `ratFinProd n f = 0`. -/
theorem ratFinProd_eq_zero_of_zero :
    ∀ (n : Nat) (f : Nat → Rat) {k₀ : Nat}, k₀ < n → f k₀ = 0 → ratFinProd n f = 0
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, f, k₀, hk, hz => by
    unfold ratFinProd
    by_cases htop : k₀ = m
    · subst htop; rw [hz]; grind
    · rw [ratFinProd_eq_zero_of_zero m f (by omega) hz]; grind

/-- If `(List.range n).map y` is NOT `Nodup`, then there exist `a < b < n` with `y a = y b`. -/
theorem exists_collision_of_not_nodup_range :
    ∀ (n : Nat) (y : Nat → Rat),
      ¬ ((List.range n).map y).Nodup →
      ∃ a b : Nat, a < b ∧ b < n ∧ y a = y b
  | 0, _, hnot => absurd List.Pairwise.nil hnot
  | m + 1, y, hnot => by
    by_cases hprev : ((List.range m).map y).Nodup
    · -- Collision must involve the new last element `y m`!
      have hex_m : ∃ a < m, y a = y m := by
        apply Classical.byContradiction
        intro hno_m
        apply hnot
        -- Prove Nodup of ((List.range m).map y ++ [y m])
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hprev, List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_⟩
        intro u hu v hv
        rcases List.mem_map.mp hu with ⟨a, ha_mem, rfl⟩
        have hv_eq : v = y m := by
          cases List.mem_cons.mp hv with
          | inl h => exact h
          | inr h => cases h
        subst hv_eq
        intro heq
        exact hno_m ⟨a, List.mem_range.mp ha_mem, heq⟩
      rcases hex_m with ⟨a, ha_lt, ha_eq⟩
      exact ⟨a, m, ha_lt, Nat.lt_succ_self m, ha_eq⟩
    · rcases exists_collision_of_not_nodup_range m y hprev with ⟨a, b, hab, hbm, heq⟩
      exact ⟨a, b, hab, Nat.lt_succ_of_lt hbm, heq⟩

/-- If `y a = y b` for `0 ≤ a < b < n`, then `vandermondeProd n y = 0`. -/
theorem vandermondeProd_eq_zero_of_collision :
    ∀ (n : Nat) (y : Nat → Rat) {a b : Nat},
      a < b → b < n → y a = y b → vandermondeProd n y = 0
  | 0, _, _, _, _, hb, _ => absurd hb (Nat.not_lt_zero _)
  | 1, _, _, _, hab, hb, _ => by omega
  | m + 2, y, 0, b, hab, hb, heq => by
    unfold vandermondeProd
    have hk : b - 1 < m + 1 := by omega
    have hb1 : (b - 1) + 1 = b := by omega
    have hfac0 : ratFinProd (m + 1) (fun k => y (k + 1) - y 0) = 0 := by
      refine ratFinProd_eq_zero_of_zero (m + 1) _ hk ?_
      rw [hb1, heq]; grind
    rw [hfac0]; grind
  | m + 2, y, a + 1, b, hab, hb, heq => by
    unfold vandermondeProd
    have hb_pos : b = (b - 1) + 1 := by omega
    have htail0 : vandermondeProd (m + 1) (fun i => y (i + 1)) = 0 :=
      vandermondeProd_eq_zero_of_collision (m + 1) (fun i => y (i + 1))
        (a := a) (b := b - 1) (by omega) (by omega) (by rw [← hb_pos]; exact heq)
    rw [htail0]; grind

/-- **Exact `L × L` Vandermonde Determinant Product Theorem (`det_vandermonde_eq_prod_diff`)**:
For **every** dimension `L : Nat` and **every** node tuple `xs : Nat → Rat`,
`ratDet L (vandermondeMat xs) = vandermondeProd L xs` (`= ∏_{0 ≤ i < j < L} (xs j - xs i)`). -/
theorem det_vandermonde_eq_prod_diff :
    ∀ (L : Nat) (xs : Nat → Rat),
      ratDet L (vandermondeMat xs) = vandermondeProd L xs
  | 0, _ => rfl
  | 1, xs => by
    simp only [ratDet, finSum, vandermondeMat, ratPow_zero, vandermondeProd]
    have ha0 : ratAltSign 0 = 1 := rfl
    rw [ha0]
    grind
  | m + 2, xs => by
    let tailXs : Nat → Rat := fun i => xs (i + 1)
    let nodes : List Rat := (List.range (m + 1)).map tailXs
    by_cases hnd : nodes.Nodup
    · -- Distinct tail nodes `xs 1, ..., xs (m + 1)`: interpolate Row 0 as a polynomial `P(X)`!
      let coeffFn : Nat → Rat := fun c =>
        ratAltSign c * ratDet (m + 1) (ratSubMatrix (vandermondeMat xs) 0 c)
      let P : List Rat := (List.range (m + 2)).map coeffFn
      let V : Nat → Rat → (Nat → Nat → Rat) := fun _ x =>
        fun i j => if i == 0 then ratPow x j else ratPow (xs i) j
      have hP_eval : ∀ x : Rat, polyEval P x = ratDet (m + 2) (V 0 x) := by
        intro x
        rw [polyEval_map_range (m + 2) coeffFn x]
        unfold ratDet
        refine finSum_congr (m + 2) ?_
        intro c _
        have hV0 : (V 0 x) 0 c = ratPow x c := rfl
        have hsub : ratDet (m + 1) (ratSubMatrix (V 0 x) 0 c) =
            ratDet (m + 1) (ratSubMatrix (vandermondeMat xs) 0 c) := by
          refine ratDet_congr (m + 1) ?_
          intro i _ j _
          simp only [ratSubMatrix, skipIdx_zero, V, vandermondeMat]
          have hne : (i + 1 == 0) = false := rfl
          rw [hne]
          rfl
        rw [hV0, hsub]
        unfold coeffFn
        grind
      have hP_at_x0 : polyEval P (xs 0) = ratDet (m + 2) (vandermondeMat xs) := by
        rw [hP_eval (xs 0)]
        refine ratDet_congr (m + 2) ?_
        intro i _ j _
        unfold V vandermondeMat
        by_cases hi0 : i = 0
        · subst hi0; rfl
        · have hb : (i == 0) = false := by
            cases h : (i == 0)
            · rfl
            · exfalso; exact hi0 (eq_of_beq h)
          rw [hb]; rfl
      have hP_vanish_tail : ∀ k < m + 1, polyEval P (tailXs k) = 0 := by
        intro k hk
        rw [hP_eval (tailXs k)]
        refine ratDet_zero_of_eq_rows (m + 2) k 0 (V 0 (tailXs k)) (by omega) ?_
        intro j _
        have hidx : 0 + k + 1 = k + 1 := by omega
        rw [hidx]
        unfold V tailXs
        have h0 : ((0 : Nat) == 0) = true := rfl
        have hk1 : (k + 1 == 0) = false := rfl
        rw [h0, hk1]
        rfl
      let U := nodalPoly nodes
      rcases nodalPoly_monic_deg nodes with ⟨hU_deg, hU_mon⟩
      have hnodes_len : nodes.length = m + 1 := by unfold nodes; simp
      rw [hnodes_len] at hU_deg hU_mon
      let cTop : Rat := polyCoeff P (m + 1)
      let Q : List Rat := polyAdd P (polyScale (-cTop) U)
      have hQ_bd : PolyBoundedDeg Q m := by
        intro k hk
        rw [polyCoeff_add, polyCoeff_scale]
        by_cases htop : k = m + 1
        · subst htop
          rw [hU_mon]
          change cTop + (-cTop) * 1 = 0
          grind
        · have hk_gt : m + 1 < k := by omega
          have hP0 : polyCoeff P k = 0 := by
            unfold P
            rw [polyCoeff_map_range]
            have hnot : ¬ (k < m + 2) := by omega
            simp [hnot]
          rw [hP0, hU_deg.2 k hk_gt]
          grind
      have hQ_jet : ∀ α ∈ nodes, ∀ k < 1, hasseEval Q α k = 0 := by
        intro α hα k hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [hasseEval_zero]
        unfold Q
        rw [polyEval_add, polyEval_scale]
        rcases List.mem_map.mp hα with ⟨idx, hidx_mem, rfl⟩
        have hidx_lt : idx < m + 1 := List.mem_range.mp hidx_mem
        rw [hP_vanish_tail idx hidx_lt]
        have hU_zero : polyEval U (tailXs idx) = 0 := by
          unfold U
          rw [polyEval_nodalPoly]
          -- `listProd` contains `tailXs idx - tailXs idx = 0`!
          have hzero_mem : (0 : Rat) ∈ nodes.map (fun α => tailXs idx - α) := by
            apply List.mem_map.mpr
            refine ⟨tailXs idx, hα, by grind⟩
          have hlp_zero : ∀ xs_list : List Rat, (0 : Rat) ∈ xs_list → listProd xs_list = 0 := by
            intro xs_list hmem0
            induction xs_list with
            | nil => cases hmem0
            | cons y ys ih =>
              simp only [listProd_cons]
              cases List.mem_cons.mp hmem0 with
              | inl hy0 => subst hy0; grind
              | inr hrest => rw [ih hrest]; grind
          exact hlp_zero _ hzero_mem
        rw [hU_zero]
        grind
      have hsum_gt : m < natListSum (nodes.map (fun _ => 1)) := by
        have hrep1 : ∀ (l : List Rat), natListSum (l.map (fun _ => 1)) = l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons _ tl ih => simp only [List.map_cons, natListSum, List.length_cons, ih]; omega
        rw [hrep1 nodes, hnodes_len]
        omega
      have hQ_zero : PolyIsZero Q :=
        zero_of_jet_multiplicity_gt_deg nodes hnd (fun _ => 1) Q m hQ_bd hQ_jet hsum_gt
      have hQ_eval_zero : ∀ x : Rat, polyEval Q x = 0 := by
        have haux : ∀ R : List Rat, PolyIsZero R → ∀ x : Rat, polyEval R x = 0 := by
          intro R
          induction R with
          | nil => intro _ _; rfl
          | cons r rs ihr =>
            intro hz x
            have hr0 : r = 0 := hz 0
            have hrs : PolyIsZero rs := fun k => hz (k + 1)
            rw [polyEval_cons, hr0, ihr hrs x]
            grind
        exact haux Q hQ_zero
      have hPx0_eq : polyEval P (xs 0) = cTop * polyEval U (xs 0) := by
        have hq0 := hQ_eval_zero (xs 0)
        unfold Q at hq0
        rw [polyEval_add, polyEval_scale] at hq0
        grind
      have hcTop_eq : cTop = ratAltSign (m + 1) * ratDet (m + 1) (vandermondeMat tailXs) := by
        unfold cTop P
        rw [polyCoeff_map_range]
        have hlt : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
        simp only [hlt, ↓reduceIte]
        unfold coeffFn
        have hsub_top : ratDet (m + 1) (ratSubMatrix (vandermondeMat xs) 0 (m + 1)) =
            ratDet (m + 1) (vandermondeMat tailXs) := by
          refine ratDet_congr (m + 1) ?_
          intro i _ j hj
          simp only [ratSubMatrix, skipIdx_zero, vandermondeMat, tailXs]
          have hsk : skipIdx (m + 1) j = j := by unfold skipIdx; simp [hj]
          rw [hsk]
        rw [hsub_top]
      have hU_x0 : polyEval U (xs 0) =
          ratAltSign (m + 1) * ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0) := by
        unfold U nodes
        rw [polyEval_nodalPoly, List.map_map]
        exact listProd_neg_diff_range (m + 1) (xs 0) tailXs
      rw [← hP_at_x0, hPx0_eq, hcTop_eq, hU_x0, det_vandermonde_eq_prod_diff (m + 1) tailXs]
      unfold tailXs
      have hsq := ratAltSign_sq (m + 1)
      calc (ratAltSign (m + 1) * vandermondeProd (m + 1) (fun i => xs (i + 1))) *
            (ratAltSign (m + 1) * ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0))
          = (ratAltSign (m + 1) * ratAltSign (m + 1)) *
            (ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0) *
              vandermondeProd (m + 1) (fun i => xs (i + 1))) := by grind
        _ = ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0) *
            vandermondeProd (m + 1) (fun i => xs (i + 1)) := by rw [hsq]; grind
        _ = vandermondeProd (m + 2) xs := rfl
    · -- Collision among tail nodes `xs 1, ..., xs (m + 1)`: BOTH sides vanish identically!
      rcases exists_collision_of_not_nodup_range (m + 1) tailXs hnd with ⟨a, b, hab, hbm, heq⟩
      have hlhs0 : ratDet (m + 2) (vandermondeMat xs) = 0 := by
        refine ratDet_zero_of_eq_rows (m + 2) (b - a - 1) (a + 1) (vandermondeMat xs) (by omega) ?_
        intro j _
        have hidx : (a + 1) + (b - a - 1) + 1 = b + 1 := by omega
        rw [hidx]
        unfold vandermondeMat
        unfold tailXs at heq
        rw [heq]
      have hrhs0 : vandermondeProd (m + 2) xs = 0 :=
        vandermondeProd_eq_zero_of_collision (m + 2) xs (a := a + 1) (b := b + 1)
          (by omega) (by omega) heq
      rw [hlhs0, hrhs0]

/-- Non-vanishing of `ratFinProd n f` iff all factors `< n` are non-zero. -/
theorem ratFinProd_ne_zero_iff :
    ∀ (n : Nat) (f : Nat → Rat),
      ratFinProd n f ≠ 0 ↔ (∀ k < n, f k ≠ 0)
  | 0, _ => by
    simp only [ratFinProd]
    exact ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ => by decide⟩
  | m + 1, f => by
    unfold ratFinProd
    constructor
    · intro hne k hk hfk0
      by_cases htop : k = m
      · subst htop; apply hne; rw [hfk0]; grind
      · have hp0 : ratFinProd m f = 0 :=
          Classical.byContradiction (fun hnz =>
            (ratFinProd_ne_zero_iff m f).mp hnz k (by omega) hfk0)
        apply hne; rw [hp0]; grind
    · intro hall hprod0
      have h1 : ratFinProd m f ≠ 0 :=
        (ratFinProd_ne_zero_iff m f).mpr (fun k hk => hall k (Nat.lt_succ_of_lt hk))
      have h2 : f m ≠ 0 := hall m (Nat.lt_succ_self m)
      have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
      rw [← ratAbs_mul, hprod0] at hp
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0] at hp
      grind

/-- **Vandermonde Non-Vanishing Characterization (`vandermonde_det_ne_zero_iff`)**:
`ratDet L (vandermondeMat xs) ≠ 0 ↔ ∀ i j, i < j → j < L → xs i ≠ xs j`. -/
theorem vandermonde_det_ne_zero_iff (L : Nat) (xs : Nat → Rat) :
    ratDet L (vandermondeMat xs) ≠ 0 ↔
      (∀ i j : Nat, i < j → j < L → xs i ≠ xs j) := by
  rw [det_vandermonde_eq_prod_diff]
  induction L generalizing xs with
  | zero =>
    simp only [vandermondeProd]
    exact ⟨fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => by decide⟩
  | succ L₁ ih =>
    cases L₁ with
    | zero =>
      simp only [vandermondeProd]
      exact ⟨fun _ _ _ hij hj => by omega, fun _ => by decide⟩
    | succ m =>
      unfold vandermondeProd
      constructor
      · intro hne i j hij hj hxeq
        by_cases hi0 : i = 0
        · subst hi0
          have h1 : ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0) ≠ 0 := by
            intro h0; apply hne; rw [h0]; grind
          have hk := (ratFinProd_ne_zero_iff (m + 1) _).mp h1 (j - 1) (by omega)
          have hj1 : j - 1 + 1 = j := by omega
          rw [hj1] at hk
          apply hk; grind
        · have h2 : vandermondeProd (m + 1) (fun r => xs (r + 1)) ≠ 0 := by
            intro h0; apply hne; rw [h0]; grind
          have hpair := (ih (fun r => xs (r + 1))).mp h2 (i - 1) (j - 1) (by omega) (by omega)
          have hi1 : i - 1 + 1 = i := by omega
          have hj1 : j - 1 + 1 = j := by omega
          rw [hi1, hj1] at hpair
          exact hpair hxeq
      · intro hall hprod0
        have h1 : ratFinProd (m + 1) (fun k => xs (k + 1) - xs 0) ≠ 0 := by
          refine (ratFinProd_ne_zero_iff (m + 1) _).mpr ?_
          intro k hk h0
          have hne0 := hall 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
          apply hne0; grind
        have h2 : vandermondeProd (m + 1) (fun r => xs (r + 1)) ≠ 0 := by
          refine (ih (fun r => xs (r + 1))).mpr ?_
          intro i j hij hj
          exact hall (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)
        have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
        rw [← ratAbs_mul, hprod0] at hp
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0] at hp
        grind

/-! ### 3. General `PlaceSystem K` Multi-Term Height Bound & Laurent's Six-Exponentials Engine -/

/-- Sum over a list of elements in an additive type `K`. -/
def listSumK {K : Type} [Zero K] [Add K] : List K → K
  | [] => 0
  | x :: xs => x + listSumK xs

/-- `weilHeight P_sys 0 = 1` on any `PlaceSystem K` (`(1 : K) ≠ 0`). -/
theorem weilHeight_zero {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P_sys : PlaceSystem K) (hone : (1 : K) ≠ 0) :
    weilHeight P_sys 0 = 1 := by
  have h1 : weilHeight P_sys 0 = projHeightOn P_sys [] [1, 0] := by
    apply projHeightOn_congr_support P_sys ⟨1, List.mem_cons_self, hone⟩
      (P_sys.supportOf_nodup _) List.Pairwise.nil
    · intro x hx hne v hv; exact P_sys.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v _
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact P_sys.normAt_one v
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h2 => exact absurd h2 hne
        | inr h2 => cases h2
  rw [h1]
  rfl

/-- **Multi-Term `PlaceSystem K` Sum Weil Height Inequality (`weilHeight_listSum_le`)**:
For any list `zs : List K` (e.g., the `L!` signed monomials of an `L × L` interpolation determinant),
`weilHeight P_sys (listSumK zs) ≤ (globalArchFactor P_sys)^(zs.length) * ∏_{z ∈ zs} weilHeight P_sys z`. -/
theorem weilHeight_listSum_le {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P_sys : PlaceSystem K) (hone : (1 : K) ≠ 0) :
    ∀ (zs : List K),
      weilHeight P_sys (listSumK zs) ≤
        ratPow (globalArchFactor P_sys) zs.length * listProd (zs.map (weilHeight P_sys))
  | [] => by
    simp only [listSumK, List.length_nil, ratPow_zero, List.map_nil, listProd_nil]
    rw [weilHeight_zero P_sys hone]
    grind
  | z :: rest => by
    unfold listSumK
    have hadd := weilHeight_add_le P_sys hone z (listSumK rest)
    have ih := weilHeight_listSum_le P_sys hone rest
    have hCa_nn : (0 : Rat) ≤ globalArchFactor P_sys := by
      have := globalArchFactor_ge_one P_sys; grind
    have hHz_nn : (0 : Rat) ≤ weilHeight P_sys z := by
      have := weilHeight_ge_one P_sys hone z; grind
    have hstep := Rat.mul_le_mul_of_nonneg_left ih (Rat.mul_nonneg hCa_nn hHz_nn)
    have hcomb := Rat.le_trans hadd hstep
    simp only [List.length_cons, List.map_cons, listProd_cons]
    have hlen_comm : rest.length + 1 = 1 + rest.length := Nat.add_comm _ _
    rw [hlen_comm, ratPow_add, ratPow_succ, ratPow_zero]
    grind

/-- **Laurent's Six-Exponentials (`(d, ℓ) = (2, 3)`) Exponent Dominance Theorem
(`laurent_six_exp_exponent_dominance`)**:
For `d = 2, ℓ = 3` (`d ℓ = 6 > 5 = d + ℓ`), `L = N^6`, `S = N^3`, `T = N^2`:
for every arithmetic constant `C : Nat` and every `N ≥ 2 * C + 2`,
`C * (N ^ 11) < (N ^ 6 * (N ^ 6 - 1)) / 2`. -/
theorem laurent_six_exp_exponent_dominance (C N : Nat) (hN : 2 * C + 2 ≤ N) :
    C * (N ^ 11) < (N ^ 6 * (N ^ 6 - 1)) / 2 := by
  have hN_ge2 : 2 ≤ N := by omega
  have hN5_pos : 1 ≤ N ^ 5 := Nat.pow_pos (by omega)
  have hN6_ge2 : 2 ≤ N ^ 6 := by
    have hp : N ^ 1 ≤ N ^ 6 := by
      have h16 : 6 = 1 + 5 := rfl
      rw [h16, Nat.pow_add]
      have hm := Nat.mul_le_mul_left (N ^ 1) hN5_pos
      rw [Nat.mul_one] at hm
      exact hm
    rw [Nat.pow_one] at hp
    omega
  -- Show 2 * (C * N^11 + 1) ≤ N^6 * (N^6 - 1)!
  have hN6_split : N ^ 6 = N * (N ^ 5) := by
    have h6 : 6 = 5 + 1 := rfl
    rw [h6, Nat.pow_succ, Nat.mul_comm]
  have hN11_split : N ^ 11 = (N ^ 6) * (N ^ 5) := by
    have h11 : 11 = 6 + 5 := rfl
    rw [h11, Nat.pow_add]
  have hfactor_ge : 2 * C * (N ^ 5) + 1 ≤ N ^ 6 - 1 := by
    have hm : (2 * C + 2) * (N ^ 5) ≤ N * (N ^ 5) := Nat.mul_le_mul_right (N ^ 5) hN
    rw [← hN6_split] at hm
    have hdist : (2 * C + 2) * (N ^ 5) = 2 * C * (N ^ 5) + 2 * (N ^ 5) :=
      Nat.add_mul (2 * C) 2 (N ^ 5)
    rw [hdist] at hm
    omega
  have hprod_ge : 2 * (C * (N ^ 11) + 1) ≤ N ^ 6 * (N ^ 6 - 1) := by
    have hm := Nat.mul_le_mul_left (N ^ 6) hfactor_ge
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hterm : (N ^ 6) * (2 * C * (N ^ 5)) = 2 * (C * (N ^ 11)) := by
      rw [hN11_split]
      grind
    rw [hterm] at hm
    omega
  have hdiv_ge : C * (N ^ 11) + 1 ≤ (N ^ 6 * (N ^ 6 - 1)) / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [Nat.mul_comm]; exact hprod_ge)
  omega

/-- Strict power monotonicity on `Rat` for `1 < b`: `m < n → ratPow b m < ratPow b n`. -/
theorem ratPow_strictMono_exp {b : Rat} (hb : (1 : Rat) < b) :
    ∀ {m n : Nat}, m < n → ratPow b m < ratPow b n := by
  intro m n hmn
  have hstep : ∀ k : Nat, ratPow b m < ratPow b (m + (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have hrw : m + (0 + 1) = m + 1 := by omega
      rw [hrw, ratPow_succ]
      have hbm_pos : (0 : Rat) < ratPow b m := ratPow_pos (by grind) m
      have hdiff_pos : (0 : Rat) < b - 1 := by grind
      have hp := rat_mul_pos hdiff_pos hbm_pos
      grind
    | succ r ihr =>
      have hrw : m + (r + 1 + 1) = (m + (r + 1)) + 1 := by omega
      rw [hrw, ratPow_succ]
      have hbm_pos : (0 : Rat) < ratPow b (m + (r + 1)) := ratPow_pos (by grind) _
      have hdiff_pos : (0 : Rat) < b - 1 := by grind
      have hp := rat_mul_pos hdiff_pos hbm_pos
      grind
  have hs : n = m + ((n - m - 1) + 1) := by omega
  rw [hs]
  exact hstep (n - m - 1)

/-- **Laurent's Six-Exponentials (`2 × 3`) Interpolation Determinant Collapse Theorem
(`laurent_six_exponentials_det_collapse`)**:
Let `P_sys` be any `PlaceSystem K` (`(1 : K) ≠ 0`), `b : Rat` (`1 < b`), `C : Nat`, and `v` any
place of `K`. Whenever an interpolation determinant sequence `Δ : Nat → K` satisfies:
1. `weilHeight P_sys (Δ N) ≤ b^(C * N^11)` (arithmetic Weil height bound for `L = N^6, S = N^3, T = N^2`),
2. `‖Δ N‖_v^{d_v} ≤ 1 / b^(binom(N^6, 2))` (Schwarz–Laurent analytic Taylor bound),
then **`Δ N = 0` for every `N ≥ 2 * C + 2`**! -/
theorem laurent_six_exponentials_det_collapse
    {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P_sys : PlaceSystem K) (hone : (1 : K) ≠ 0)
    {b : Rat} (hb : (1 : Rat) < b) (C : Nat) (v : P_sys.Place)
    (Δ : Nat → K)
    (harith : ∀ N : Nat, 2 * C + 2 ≤ N →
      weilHeight P_sys (Δ N) ≤ ratPow b (C * (N ^ 11)))
    (hanalytic : ∀ N : Nat, 2 * C + 2 ≤ N →
      ratPow (P_sys.normAt v (Δ N)) (P_sys.localDegree v) ≤
        (1 : Rat) / ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2)) :
    ∀ N : Nat, 2 * C + 2 ≤ N → Δ N = 0 := by
  intro N hN
  have hexp_lt : C * (N ^ 11) < (N ^ 6 * (N ^ 6 - 1)) / 2 :=
    laurent_six_exp_exponent_dominance C N hN
  have hpow_lt : ratPow b (C * (N ^ 11)) < ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) :=
    ratPow_strictMono_exp hb hexp_lt
  have hp1_pos : (0 : Rat) < ratPow b (C * (N ^ 11)) := ratPow_pos (by grind) _
  have hp2_pos : (0 : Rat) < ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) := ratPow_pos (by grind) _
  have hinv_lt : (1 : Rat) / ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) <
      (1 : Rat) / ratPow b (C * (N ^ 11)) := by
    have hdiff_pos : (0 : Rat) <
        ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) - ratPow b (C * (N ^ 11)) := by grind
    have hi1 := rat_inv_pos hp1_pos
    have hi2 := rat_inv_pos hp2_pos
    have hprod_pos := rat_mul_pos hdiff_pos (rat_mul_pos hi1 hi2)
    have hc1 := Rat.mul_inv_cancel (ratPow b (C * (N ^ 11))) (by grind)
    have hc2 := Rat.mul_inv_cancel (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2)) (by grind)
    simp only [Rat.div_def]
    have hexpand : (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) - ratPow b (C * (N ^ 11))) *
        ((ratPow b (C * (N ^ 11)))⁻¹ * (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2))⁻¹) =
        1 * (ratPow b (C * (N ^ 11)))⁻¹ -
          1 * (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2))⁻¹ := by
      calc (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) - ratPow b (C * (N ^ 11))) *
            ((ratPow b (C * (N ^ 11)))⁻¹ * (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2))⁻¹)
          = (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2) * (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2))⁻¹) *
              (ratPow b (C * (N ^ 11)))⁻¹ -
            (ratPow b (C * (N ^ 11)) * (ratPow b (C * (N ^ 11)))⁻¹) *
              (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2))⁻¹ := by grind
        _ = 1 * (ratPow b (C * (N ^ 11)))⁻¹ -
            1 * (ratPow b ((N ^ 6 * (N ^ 6 - 1)) / 2))⁻¹ := by rw [hc1, hc2]
    rw [hexpand] at hprod_pos
    grind
  have hsmall : ratPow (P_sys.normAt v (Δ N)) (P_sys.localDegree v) <
      (1 : Rat) / ratPow b (C * (N ^ 11)) := by
    have _ := hanalytic N hN
    grind
  exact baker_gelfond_extrapolation_zero P_sys hone (harith N hN) v hsmall

/-! ### 4. Paranoid Negative Control — The Four-Exponentials (`2 × 2`) Degree-8 Barrier -/

/-- **Negative Control (`user:math-conjecture-audit` Witness — Four-Exponentials `2 × 2` Barrier)**:
For `(d, ℓ) = (2, 2)` (`d ℓ = 4 = d + ℓ`), `L = N^4, S = N^2, T = N^2`:
the analytic Schwarz vanishing order `binom(N^4, 2) = (N^4 * (N^4 - 1)) / 2` is **strictly less**
than even the unit-constant (`C = 1`) arithmetic exponent `L * S * T = N^8` for **every** `N ≥ 1`!
Thus pure Laurent interpolation determinant extrapolation never crosses the arithmetic threshold
for `2 × 2`. -/
theorem control_four_exponentials_barrier (N : Nat) (hN : 1 ≤ N) :
    (N ^ 4 * (N ^ 4 - 1)) / 2 < N ^ 8 := by
  have hN4_pos : 1 ≤ N ^ 4 := Nat.pow_pos hN
  have hN8_eq : N ^ 8 = N ^ 4 * N ^ 4 := by
    have h8 : 8 = 4 + 4 := rfl
    rw [h8, Nat.pow_add]
  have hnum_lt : N ^ 4 * (N ^ 4 - 1) < N ^ 4 * N ^ 4 :=
    (Nat.mul_lt_mul_left hN4_pos).mpr (by omega)
  have hdiv_le : (N ^ 4 * (N ^ 4 - 1)) / 2 ≤ N ^ 4 * (N ^ 4 - 1) :=
    Nat.div_le_self _ 2
  rw [hN8_eq]
  omega

end DiophantineParanoid.Transcendental
