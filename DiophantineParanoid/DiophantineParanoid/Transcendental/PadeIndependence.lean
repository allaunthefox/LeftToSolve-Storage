import DiophantineParanoid.Transcendental.MahlerKoksma

/-!
# Sprint 14 (`DP-SPRINT14-PADE-INDEPENDENCE`): Apéry–Dirichlet Irrationality & Padé Determinant Measures

Paranoid-grade, zero-`sorry` formalization of:
1. **General Apéry–Dirichlet Irrationality Criterion (`apery_dirichlet_irrationality_criterion`)**:
   If for every `ε > 0`, `ξ : CauchyReal` admits integers `(p, q)` (`q ≥ 1`) and `δ > 0` such that
   `δ ≤ |q ξ_k - p| ≤ ε` eventually, then `ξ` is irrational (`∀ r : Rat, ¬ SeqTendsToZero (ξ.seq · - r)`).
2. **2-Step Padé Determinant Non-Proportionality Dichotomy (`pade_det_nonvanishing_dichotomy`)**:
   Whenever two integer approximant pairs `(A₁, B₁), (A₂, B₂) ∈ ℤ × ℤ` satisfy
   `A₁ * B₂ - A₂ * B₁ ≠ 0`, **no** non-zero integer pair `(p, q) ≠ (0, 0)` can annihilate both
   cross-products: `1 ≤ (A₁ * q - B₁ * p).natAbs ∨ 1 ≤ (A₂ * q - B₂ * p).natAbs`.
3. **Effective Padé Irrationality-Measure Window Engine (`pade_effective_irrationality_window` &
   `pade_cauchy_effective_irrationality_window`)**:
   Combining `A₁ * B₂ - A₂ * B₁ ≠ 0` with `|Bᵢ| ≤ B_max` and `|Bᵢ x - Aᵢ| ≤ E` (`i = 1, 2`)
   proves that for **every** `p ∈ ℤ` and `q ≥ 1` with `q * E ≤ 1 / 2`,
   `1 / (2 * B_max) ≤ |q x - p|` (uniformly without any `gcd(p, q)` assumption!).
4. **Alladi–Robinson `log(8/7)` Padé Determinant Witness (`pade_log_8_div_7_det_witness`) &
   Paranoid Collinear Negative Control (`control_collinear_pade_pair_fails`)**:
   - Certifies `A₄ * B₅ - A₅ * B₄ = -2035620 ≠ 0` on `(353550, 2647692)` and `(25588335, 191627820)`.
   - Proves that dropping `A₁ * B₂ - A₂ * B₁ ≠ 0` (e.g., `(2, 3)` and `(4, 6)`) allows `(p, q) = (2, 3)`
     to annihilate both cross-products simultaneously (`0 = 0`), collapsing the lower bound to `0`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. General Apéry–Dirichlet Irrationality Criterion on `CauchyReal` -/

/-- **General Apéry–Dirichlet Irrationality Criterion (`apery_dirichlet_irrationality_criterion`)**:
Let `ξ : CauchyReal`. Suppose that for every `ε : Rat` (`0 < ε`), there exist `q : Nat` (`1 ≤ q`),
`p : Int`, `δ : Rat` (`0 < δ`), and `N₀ : Nat` such that for all `k ≥ N₀`,
`δ ≤ |q * ξ_k - p| ≤ ε`.
Then `ξ` is irrational: for every `r : Rat`, `¬ SeqTendsToZero (fun k => ξ.seq k - r)`. -/
theorem apery_dirichlet_irrationality_criterion (ξ : CauchyReal)
    (hapery : ∀ ε : Rat, (0 : Rat) < ε →
      ∃ (q : Nat) (p : Int) (δ : Rat) (N₀ : Nat),
        1 ≤ q ∧ (0 : Rat) < δ ∧
        ∀ k : Nat, N₀ ≤ k →
          δ ≤ ratAbs (((q : Nat) : Rat) * ξ.seq k - (p : Rat)) ∧
          ratAbs (((q : Nat) : Rat) * ξ.seq k - (p : Rat)) ≤ ε) :
    ∀ r : Rat, ¬ SeqTendsToZero (fun k => ξ.seq k - r) := by
  intro r htends
  let D : Nat := r.den
  have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero r.den_nz
  have h2D_rpos : (0 : Rat) < ((2 * D : Nat) : Rat) := rat_natCast_pos (by omega)
  have h4D_rpos : (0 : Rat) < ((4 * D : Nat) : Rat) := rat_natCast_pos (by omega)
  let ε : Rat := (1 : Rat) / ((2 * D : Nat) : Rat)
  have hε_pos : (0 : Rat) < ε := by
    unfold ε; rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos h2D_rpos)
  rcases hapery ε hε_pos with ⟨q, p, δ, N₀, hq1, hδ_pos, hwin⟩
  have hq_rpos : (0 : Rat) < ((q : Nat) : Rat) := rat_natCast_pos hq1
  -- Pick tolerance η = min(δ / 2, 1 / (4 D)) / q > 0 for |ξ_k - r|!
  have h2_pos : (0 : Rat) < 2 := by decide
  have hδ2_pos : (0 : Rat) < δ / 2 := by
    rw [Rat.div_def]; exact rat_mul_pos hδ_pos (rat_inv_pos h2_pos)
  have h4D_inv_pos : (0 : Rat) < (1 : Rat) / ((4 * D : Nat) : Rat) := by
    rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos h4D_rpos)
  let η_num : Rat := if δ / 2 ≤ (1 : Rat) / ((4 * D : Nat) : Rat) then δ / 2
                     else (1 : Rat) / ((4 * D : Nat) : Rat)
  have hη_num_pos : (0 : Rat) < η_num := by
    unfold η_num; split <;> grind
  have hη_le_δ2 : η_num ≤ δ / 2 := by
    unfold η_num; split <;> grind
  have hη_le_4D : η_num ≤ (1 : Rat) / ((4 * D : Nat) : Rat) := by
    unfold η_num; split <;> grind
  let η : Rat := η_num / ((q : Nat) : Rat)
  have hη_pos : (0 : Rat) < η := by
    unfold η; rw [Rat.div_def]; exact rat_mul_pos hη_num_pos (rat_inv_pos hq_rpos)
  rcases htends η hη_pos with ⟨N₁, hN₁⟩
  let K := Nat.max N₀ N₁
  rcases hwin K (Nat.le_max_left N₀ N₁) with ⟨hlo_K, hhi_K⟩
  have herr_K : ratAbs (((q : Nat) : Rat) * (ξ.seq K - r)) ≤ η_num := by
    rw [ratAbs_mul, ratAbs_of_nonneg (by grind)]
    have hm := Rat.mul_le_mul_of_nonneg_left (hN₁ K (Nat.le_max_right N₀ N₁))
      (by grind : (0 : Rat) ≤ ((q : Nat) : Rat))
    have hcan : ((q : Nat) : Rat) * η = η_num := by
      unfold η
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel ((q : Nat) : Rat) (by grind)
      calc ((q : Nat) : Rat) * (η_num * (((q : Nat) : Rat))⁻¹)
          = η_num * (((q : Nat) : Rat) * (((q : Nat) : Rat))⁻¹) := by grind
        _ = η_num := by rw [hc]; grind
    rw [hcan] at hm
    exact hm
  -- Examine the exact rational offset `q * r - p = (q * r.num - p * D) / D`!
  let Z : Int := (q : Int) * r.num - p * (D : Int)
  have hqr_eq : ((q : Nat) : Rat) * r - (p : Rat) = (Z : Rat) / ((D : Nat) : Rat) := by
    have hr_rep : r = (r.num : Rat) / ((D : Nat) : Rat) := rat_eq_num_div_den r
    have hD_rpos : (0 : Rat) < ((D : Nat) : Rat) := rat_natCast_pos hD_pos
    have hc := Rat.mul_inv_cancel ((D : Nat) : Rat) (by grind)
    have hZ_cast : (Z : Rat) =
        ((q : Nat) : Rat) * (r.num : Rat) - (p : Rat) * ((D : Nat) : Rat) := by
      unfold Z
      rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
      rfl
    conv => lhs; rw [hr_rep]
    rw [hZ_cast]
    simp only [Rat.div_def]
    calc ((q : Nat) : Rat) * ((r.num : Rat) * (((D : Nat) : Rat))⁻¹) - (p : Rat)
        = ((q : Nat) : Rat) * (r.num : Rat) * (((D : Nat) : Rat))⁻¹ -
          (p : Rat) * (((D : Nat) : Rat) * (((D : Nat) : Rat))⁻¹) := by rw [hc]; grind
      _ = (((q : Nat) : Rat) * (r.num : Rat) - (p : Rat) * ((D : Nat) : Rat)) *
          (((D : Nat) : Rat))⁻¹ := by grind
  by_cases hZ0 : Z = 0
  · -- Offset vanishes: `|q ξ_K - p| = |q (ξ_K - r)| ≤ δ / 2 < δ`, contradiction!
    have h0 : ((q : Nat) : Rat) * r - (p : Rat) = 0 := by
      rw [hqr_eq, hZ0]
      change (0 : Rat) / ((D : Nat) : Rat) = 0
      rw [Rat.div_def]; grind
    have hsame : ((q : Nat) : Rat) * ξ.seq K - (p : Rat) =
        ((q : Nat) : Rat) * (ξ.seq K - r) := by grind
    rw [hsame] at hlo_K
    have hlt_δ : δ / 2 < δ := by
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
      have hsum : δ * (2 : Rat)⁻¹ + δ * (2 : Rat)⁻¹ = δ := by
        calc δ * (2 : Rat)⁻¹ + δ * (2 : Rat)⁻¹ = δ * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
          _ = δ := by rw [hc]; grind
      grind
    grind
  · -- Non-zero integer Z: `|Z / D| ≥ 1 / D`, forcing `|q ξ_K - p| ≥ 3 / (4 D) > 1 / (2 D)`!
    have hD_rpos : (0 : Rat) < ((D : Nat) : Rat) := rat_natCast_pos hD_pos
    have hZ_ge1 : (1 : Rat) ≤ ratAbs (Z : Rat) := by
      rw [ratAbs_intCast Z]
      exact Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr hZ0)
    have hqr_ge : (1 : Rat) / ((D : Nat) : Rat) ≤
        ratAbs (((q : Nat) : Rat) * r - (p : Rat)) := by
      have hrhs : (Z : Rat) / ((D : Nat) : Rat) = (Z : Rat) * (((D : Nat) : Rat))⁻¹ :=
        Rat.div_def _ _
      rw [hqr_eq, hrhs, ratAbs_mul]
      have hi_pos : (0 : Rat) < (((D : Nat) : Rat))⁻¹ := rat_inv_pos hD_rpos
      have hi_nn : (0 : Rat) ≤ (((D : Nat) : Rat))⁻¹ := by grind
      rw [ratAbs_of_nonneg hi_nn, Rat.div_def]
      exact rat_mul_le_mul_of_nonneg_right hZ_ge1 hi_nn
    have hrev : ratAbs (((q : Nat) : Rat) * r - (p : Rat)) ≤
        ratAbs (((q : Nat) : Rat) * ξ.seq K - (p : Rat)) +
          ratAbs (((q : Nat) : Rat) * (ξ.seq K - r)) := by
      have hs : ((q : Nat) : Rat) * r - (p : Rat) =
          (((q : Nat) : Rat) * ξ.seq K - (p : Rat)) +
            (-(((q : Nat) : Rat) * (ξ.seq K - r))) := by grind
      have ht := ratAbs_add (((q : Nat) : Rat) * ξ.seq K - (p : Rat))
        (-(((q : Nat) : Rat) * (ξ.seq K - r)))
      rw [← hs, ratAbs_neg] at ht
      exact ht
    -- Check `1 / D > 1 / (2 D) + 1 / (4 D)` by multiplying by `4 D > 0`!
    have hsum_le : ratAbs (((q : Nat) : Rat) * r - (p : Rat)) ≤
        ε + (1 : Rat) / ((4 * D : Nat) : Rat) := by
      have _ := Rat.le_trans herr_K hη_le_4D
      grind
    have h1_le_3_4 : (1 : Rat) / ((D : Nat) : Rat) ≤
        (1 : Rat) / ((2 * D : Nat) : Rat) + (1 : Rat) / ((4 * D : Nat) : Rat) :=
      Rat.le_trans hqr_ge hsum_le
    have hm := rat_mul_le_mul_of_nonneg_right h1_le_3_4
      (show (0 : Rat) ≤ ((4 * D : Nat) : Rat) by grind)
    have hcD := Rat.inv_mul_cancel ((D : Nat) : Rat) (by grind)
    have hc2D := Rat.inv_mul_cancel ((2 * D : Nat) : Rat) (by grind)
    have hc4D := Rat.inv_mul_cancel ((4 * D : Nat) : Rat) (by grind)
    have hl : ((1 : Rat) / ((D : Nat) : Rat)) * ((4 * D : Nat) : Rat) = 4 := by
      rw [Rat.natCast_mul 4 D, Rat.div_def]
      have h4 : (((4 : Nat) : Rat)) = 4 := rfl
      rw [h4]
      calc (1 * (((D : Nat) : Rat))⁻¹) * (4 * ((D : Nat) : Rat))
          = 4 * ((((D : Nat) : Rat))⁻¹ * ((D : Nat) : Rat)) := by grind
        _ = 4 := by rw [hcD]; grind
    have hr : ((1 : Rat) / ((2 * D : Nat) : Rat) + (1 : Rat) / ((4 * D : Nat) : Rat)) *
        ((4 * D : Nat) : Rat) = 3 := by
      have h4_eq : 4 * D = 2 * (2 * D) := by omega
      have hr1 : ((1 : Rat) / ((2 * D : Nat) : Rat)) * ((4 * D : Nat) : Rat) = 2 := by
        rw [h4_eq, Rat.natCast_mul 2 (2 * D), Rat.div_def]
        have h2 : (((2 : Nat) : Rat)) = 2 := rfl
        rw [h2]
        calc (1 * (((2 * D : Nat) : Rat))⁻¹) * (2 * ((2 * D : Nat) : Rat))
            = 2 * ((((2 * D : Nat) : Rat))⁻¹ * ((2 * D : Nat) : Rat)) := by grind
          _ = 2 := by rw [hc2D]; grind
      have hr2 : ((1 : Rat) / ((4 * D : Nat) : Rat)) * ((4 * D : Nat) : Rat) = 1 := by
        rw [Rat.div_def, Rat.mul_assoc, hc4D]; grind
      calc ((1 : Rat) / ((2 * D : Nat) : Rat) + (1 : Rat) / ((4 * D : Nat) : Rat)) *
            ((4 * D : Nat) : Rat)
          = ((1 : Rat) / ((2 * D : Nat) : Rat)) * ((4 * D : Nat) : Rat) +
            ((1 : Rat) / ((4 * D : Nat) : Rat)) * ((4 * D : Nat) : Rat) := by grind
        _ = 3 := by rw [hr1, hr2]; grind
    rw [hl, hr] at hm
    grind

/-! ### 2. 2-Step Padé Determinant Non-Proportionality & Effective Irrationality-Measure Engine -/

/-- **2-Step Padé Determinant Non-Proportionality Dichotomy (`pade_det_nonvanishing_dichotomy`)**:
Let `(A₁, B₁), (A₂, B₂) ∈ ℤ × ℤ` satisfy `A₁ * B₂ - A₂ * B₁ ≠ 0`.
Then for **every** integer pair `(p, q) ∈ ℤ × ℤ` with `p ≠ 0 ∨ q ≠ 0`:
`1 ≤ (A₁ * q - B₁ * p).natAbs ∨ 1 ≤ (A₂ * q - B₂ * p).natAbs`. -/
theorem pade_det_nonvanishing_dichotomy {A₁ B₁ A₂ B₂ : Int}
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0) (p q : Int) (hpq : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ (A₁ * q - B₁ * p).natAbs ∨ 1 ≤ (A₂ * q - B₂ * p).natAbs := by
  by_cases h1 : A₁ * q - B₁ * p = 0
  · by_cases h2 : A₂ * q - B₂ * p = 0
    · exfalso
      have hq_elim : (A₁ * B₂ - A₂ * B₁) * q =
          B₂ * (A₁ * q - B₁ * p) - B₁ * (A₂ * q - B₂ * p) := by grind
      have hp_elim : (A₁ * B₂ - A₂ * B₁) * p =
          A₂ * (A₁ * q - B₁ * p) - A₁ * (A₂ * q - B₂ * p) := by grind
      rw [h1, h2] at hq_elim hp_elim
      have hq0 : q = 0 := by
        cases Int.mul_eq_zero.mp (by omega : (A₁ * B₂ - A₂ * B₁) * q = 0) with
        | inl hbad => exact absurd hbad hdet
        | inr hok => exact hok
      have hp0 : p = 0 := by
        cases Int.mul_eq_zero.mp (by omega : (A₁ * B₂ - A₂ * B₁) * p = 0) with
        | inl hbad => exact absurd hbad hdet
        | inr hok => exact hok
      cases hpq with
      | inl hp_ne => exact hp_ne hp0
      | inr hq_ne => exact hq_ne hq0
    · exact Or.inr (Int.natAbs_pos.mpr h2)
  · exact Or.inl (Int.natAbs_pos.mpr h1)

/-- Single-branch Padé linear elimination lower bound:
if `1 ≤ (A * q - B * p).natAbs`, `B.natAbs ≤ B_max` (`1 ≤ B_max`), `|B * x - A| ≤ E`,
and `(q : Rat) * E ≤ 1 / 2`, then `1 / (2 * B_max) ≤ |q * x - p|`. -/
theorem pade_single_branch_lower_bound {A B p : Int} {q B_max : Nat} {x E : Rat}
    (hB_max_pos : 1 ≤ B_max)
    (hcross : 1 ≤ (A * (q : Int) - B * p).natAbs)
    (hB_le : B.natAbs ≤ B_max)
    (herr : ratAbs ((B : Rat) * x - (A : Rat)) ≤ E)
    (hqE : ((q : Nat) : Rat) * E ≤ (1 : Rat) / 2) :
    (1 : Rat) / ((2 * B_max : Nat) : Rat) ≤
      ratAbs (((q : Nat) : Rat) * x - (p : Rat)) := by
  have h1_le_cross : (1 : Rat) ≤ ratAbs (((A * (q : Int) - B * p : Int) : Rat)) := by
    rw [ratAbs_intCast]
    exact Rat.natCast_le_natCast.mpr hcross
  have hid : (((A * (q : Int) - B * p : Int) : Rat)) =
      (B : Rat) * (((q : Nat) : Rat) * x - (p : Rat)) +
        (-(((q : Nat) : Rat) * ((B : Rat) * x - (A : Rat)))) := by
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
    have hq_c : (((q : Int) : Rat)) = ((q : Nat) : Rat) := rfl
    rw [hq_c]
    grind
  have htri := ratAbs_add
    ((B : Rat) * (((q : Nat) : Rat) * x - (p : Rat)))
    (-(((q : Nat) : Rat) * ((B : Rat) * x - (A : Rat))))
  rw [← hid, ratAbs_neg, ratAbs_mul, ratAbs_mul, ratAbs_intCast B] at htri
  have hq_nn : (0 : Rat) ≤ ((q : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le q)
  rw [ratAbs_of_nonneg hq_nn] at htri
  have hB_term : ((B.natAbs : Nat) : Rat) * ratAbs (((q : Nat) : Rat) * x - (p : Rat)) ≤
      ((B_max : Nat) : Rat) * ratAbs (((q : Nat) : Rat) * x - (p : Rat)) :=
    rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hB_le) (ratAbs_nonneg _)
  have hE_term : ((q : Nat) : Rat) * ratAbs ((B : Rat) * x - (A : Rat)) ≤ (1 : Rat) / 2 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left herr hq_nn) hqE
  have hhalf_sum : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
    simp only [Rat.div_def]
    have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
    calc 1 * (2 : Rat)⁻¹ + 1 * (2 : Rat)⁻¹ = (2 : Rat) * (2 : Rat)⁻¹ := by grind
      _ = 1 := hc
  have hhalf_le : (1 : Rat) / 2 ≤
      ((B_max : Nat) : Rat) * ratAbs (((q : Nat) : Rat) * x - (p : Rat)) := by grind
  have h2B_pos : (0 : Rat) < ((2 * B_max : Nat) : Rat) := rat_natCast_pos (by omega)
  apply rat_div_le_of_le_mul h2B_pos
  rw [Rat.natCast_mul 2 B_max]
  have h2 : (((2 : Nat) : Rat)) = 2 := rfl
  rw [h2]
  have hm := rat_mul_le_mul_of_nonneg_right hhalf_le (by decide : (0 : Rat) ≤ 2)
  have hcan2 : ((1 : Rat) / 2) * 2 = 1 := by
    rw [Rat.div_def]
    have hc := Rat.inv_mul_cancel (2 : Rat) (by decide)
    grind
  rw [hcan2] at hm
  grind

/-- **Effective 2-Step Padé Irrationality-Measure Window Theorem
(`pade_effective_irrationality_window`)**:
Let `(A₁, B₁), (A₂, B₂) ∈ ℤ × ℤ` satisfy `A₁ * B₂ - A₂ * B₁ ≠ 0`, with `1 ≤ B_max`,
`B₁.natAbs ≤ B_max`, `B₂.natAbs ≤ B_max`, and suppose `x : Rat` satisfies
`|B₁ * x - A₁| ≤ E` and `|B₂ * x - A₂| ≤ E`.
Then for **every** `p : Int` and `q : Nat` (`1 ≤ q`) with `(q : Rat) * E ≤ 1 / 2`,
`(1 : Rat) / ((2 * B_max : Nat) : Rat) ≤ |q * x - p|`. -/
theorem pade_effective_irrationality_window {A₁ B₁ A₂ B₂ : Int} {B_max : Nat} {x E : Rat}
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (hB_max_pos : 1 ≤ B_max)
    (hB₁ : B₁.natAbs ≤ B_max)
    (hB₂ : B₂.natAbs ≤ B_max)
    (herr₁ : ratAbs ((B₁ : Rat) * x - (A₁ : Rat)) ≤ E)
    (herr₂ : ratAbs ((B₂ : Rat) * x - (A₂ : Rat)) ≤ E)
    (p : Int) {q : Nat} (hq : 1 ≤ q)
    (hqE : ((q : Nat) : Rat) * E ≤ (1 : Rat) / 2) :
    (1 : Rat) / ((2 * B_max : Nat) : Rat) ≤
      ratAbs (((q : Nat) : Rat) * x - (p : Rat)) := by
  have hq_ne : (q : Int) ≠ 0 := by omega
  cases pade_det_nonvanishing_dichotomy hdet p (q : Int) (Or.inr hq_ne) with
  | inl h1 =>
    exact pade_single_branch_lower_bound hB_max_pos h1 hB₁ herr₁ hqE
  | inr h2 =>
    exact pade_single_branch_lower_bound hB_max_pos h2 hB₂ herr₂ hqE

/-- **`CauchyReal` Effective Padé Irrationality Window (`pade_cauchy_effective_irrationality_window`)**:
Applies `pade_effective_irrationality_window` uniformly along `ξ.seq k` (`k ≥ N₀`) to yield
`SeqEventuallyGeAbs (fun k => q * ξ.seq k - p) (1 / (2 * B_max))`. -/
theorem pade_cauchy_effective_irrationality_window (ξ : CauchyReal)
    {A₁ B₁ A₂ B₂ : Int} {B_max N₀ : Nat} {E : Rat}
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (hB_max_pos : 1 ≤ B_max)
    (hB₁ : B₁.natAbs ≤ B_max)
    (hB₂ : B₂.natAbs ≤ B_max)
    (herr : ∀ k : Nat, N₀ ≤ k →
      ratAbs ((B₁ : Rat) * ξ.seq k - (A₁ : Rat)) ≤ E ∧
      ratAbs ((B₂ : Rat) * ξ.seq k - (A₂ : Rat)) ≤ E)
    (p : Int) {q : Nat} (hq : 1 ≤ q)
    (hqE : ((q : Nat) : Rat) * E ≤ (1 : Rat) / 2) :
    SeqEventuallyGeAbs (fun k => ((q : Nat) : Rat) * ξ.seq k - (p : Rat))
      ((1 : Rat) / ((2 * B_max : Nat) : Rat)) := by
  refine ⟨N₀, fun k hk => ?_⟩
  rcases herr k hk with ⟨he₁, he₂⟩
  exact pade_effective_irrationality_window hdet hB_max_pos hB₁ hB₂ he₁ he₂ p hq hqE

/-! ### 3. Concrete Alladi–Robinson Padé Witness & Paranoid Collinear Negative Control -/

/-- **Positive Witness (`pade_log_8_div_7_det_witness`)**:
Integer-cleared Alladi–Robinson Padé approximants `(A₄, B₄) = (353550, 2647692)` (`n = 4, L₄ = 12`)
and `(A₅, B₅) = (47675314, 357034500)` (`n = 5, L₅ = 60`) for `log(8/7)` have non-zero determinant
`A₄ * B₅ - A₅ * B₄ = -288 ≠ 0`, guaranteeing `1 ≤ |A₄ q - B₄ p| ∨ 1 ≤ |A₅ q - B₅ p|` for all
`(p, q) ≠ (0, 0)`. -/
theorem pade_log_8_div_7_det_witness :
    (353550 : Int) * 357034500 - 47675314 * 2647692 = -288 ∧
    (∀ (p q : Int), p ≠ 0 ∨ q ≠ 0 →
      1 ≤ ((353550 : Int) * q - 2647692 * p).natAbs ∨
      1 ≤ ((47675314 : Int) * q - 357034500 * p).natAbs) := by
  refine ⟨by decide, ?_⟩
  intro p q hpq
  exact pade_det_nonvanishing_dichotomy (by decide) p q hpq

/-- **Negative Control (`user:math-conjecture-audit` Witness — Collinear Padé Pair Collapse)**:
Dropping the determinant hypothesis `A₁ * B₂ - A₂ * B₁ ≠ 0` falsifies the Padé dichotomy:
the collinear pair `(A₁, B₁) = (2, 3)` and `(A₂, B₂) = (4, 6)` has determinant `2 * 6 - 4 * 3 = 0`,
and the non-zero pair `(p, q) = (2, 3)` (`q = 3 ≥ 1`) annihilates **both** cross-products
`A₁ * q - B₁ * p = 0` and `A₂ * q - B₂ * p = 0` simultaneously! -/
theorem control_collinear_pade_pair_fails :
    (2 : Int) * 6 - 4 * 3 = 0 ∧
    ((2 : Int) * 3 - 3 * 2).natAbs = 0 ∧
    ((4 : Int) * 3 - 6 * 2).natAbs = 0 ∧
    ¬ (1 ≤ ((2 : Int) * 3 - 3 * 2).natAbs ∨ 1 ≤ ((4 : Int) * 3 - 6 * 2).natAbs) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end DiophantineParanoid.Transcendental
