import FormalConjectures.ErdosProblems.«340»
import Mathlib

/-!
# Left to Solve Reduction R1 for Erdos Problem 340 (`Erdos340.erdos_340.variants.sub_hasPosDensity`)

Decomposes `Set.HasPosDensity (Set.range greedySidon - Set.range greedySidon)` for the
Mian-Chowla (1944) greedy Sidon sequence (`OEIS A005282`) into three equivalent structural layers:
  * `H1` (Combinatorial Sidon Difference-Injectivity & Truncated `Nat.sub` Elimination):
    For every `N >= 1`, truncated pointwise subtraction on `Set ℕ` contributes `{0}` plus the
    bijective image of ordered index pairs `{(i, j) : ℕ × ℕ | i < j ∧ greedySidon j - greedySidon i < N}`.
  * `H2` (Asymptotic Natural Pair-Density Convergence):
    The normalized ordered-pair ratios `|{(i, j) | i < j ∧ greedySidon j - greedySidon i < N}| / N`
    converge to a real limit `α` as `N -> ∞` (required by `Set.HasDensity` and preserved even if `α = 0`).
  * `H3` (Uniform Linear Ordered-Pair Lower Bound / Positive Lower Pair-Density):
    There exists `c > 0` such that eventually `c * N <= |{(i, j) | i < j ∧ greedySidon j - greedySidon i < N}|`.
-/

open Filter Finset
open scoped Real Pointwise

namespace OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (((Set.range greedySidon - Set.range greedySidon) ∩ Set.Iio N).ncard) =
      1 + {p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard

def H2 : Prop :=
  ∃ α : ℝ,
    Tendsto
      (fun N : ℕ =>
        ({p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard : ℝ) / (N : ℝ))
      atTop (nhds α)

def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * (N : ℝ) ≤
      ({p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard : ℝ)

lemma le_div_of_mul_le_pos {a b s : ℝ} (hs : 0 < s) (h : a * s ≤ b) : a ≤ b / s := by
  have hs_inv : 0 ≤ s⁻¹ := le_of_lt (inv_pos.mpr hs)
  have hm : (a * s) * s⁻¹ ≤ b * s⁻¹ := mul_le_mul_of_nonneg_right h hs_inv
  have hl : (a * s) * s⁻¹ = a := by
    rw [← div_eq_mul_inv, mul_div_assoc, div_self (ne_of_gt hs), mul_one]
  rw [hl, ← div_eq_mul_inv] at hm
  exact hm

theorem main : H1 → H2 → H3 → type_of% @Erdos340.erdos_340.variants.sub_hasPosDensity := by
  intro h1 h2 h3
  rcases h2 with ⟨α, hα_lim⟩
  rcases h3 with ⟨c, hc_pos, hc_ev⟩
  have hα_pos : 0 < α := by
    have h_half : 0 < c / 2 := half_pos hc_pos
    have h_close : ∀ᶠ N : ℕ in atTop,
        dist
          (({p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard : ℝ) / (N : ℝ))
          α < c / 2 :=
      (Metric.tendsto_nhds.mp hα_lim) (c / 2) h_half
    rcases Filter.eventually_atTop.mp hc_ev with ⟨M₁, hM₁⟩
    rcases Filter.eventually_atTop.mp h_close with ⟨M₂, hM₂⟩
    let N₀ : ℕ := max 1 (max M₁ M₂)
    have hN₀_ge1 : 1 ≤ N₀ := le_max_left 1 (max M₁ M₂)
    have hN₀_M₁ : M₁ ≤ N₀ := le_trans (le_max_left M₁ M₂) (le_max_right 1 (max M₁ M₂))
    have hN₀_M₂ : M₂ ≤ N₀ := le_trans (le_max_right M₁ M₂) (le_max_right 1 (max M₁ M₂))
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN₀_ge1)
    have hq_ge : c ≤
        ({p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N₀}.ncard : ℝ) / (N₀ : ℝ) :=
      le_div_of_mul_le_pos hN₀_pos (hM₁ N₀ hN₀_M₁)
    have hq_dist := hM₂ N₀ hN₀_M₂
    rw [Real.dist_eq] at hq_dist
    have hq_abs := abs_lt.mp hq_dist
    linarith [hq_abs.1, hq_abs.2, hq_ge, hc_pos]
  refine ⟨α, hα_pos, ?_⟩
  have h_sum : Tendsto
      (fun N : ℕ =>
        (1 : ℝ) / (N : ℝ) +
          ({p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard : ℝ) / (N : ℝ))
      atTop (nhds α) := by
    have h0 : Tendsto
        (fun N : ℕ =>
          (1 : ℝ) / (N : ℝ) +
            ({p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard : ℝ) / (N : ℝ))
        atTop (nhds (0 + α)) :=
      tendsto_one_div_atTop_nhds_zero_nat.add hα_lim
    rw [zero_add] at h0
    exact h0
  refine h_sum.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio]
  rw [h1 N hN, Nat.cast_add, Nat.cast_one, add_div]

end OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1
