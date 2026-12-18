import FormalConjectures.ErdosProblems.«416»
import Mathlib

/-
Left to Solve Reduction R1 for `Erdos416.erdos_416.variants.Maier_Pomerance`
(Maier and Pomerance, Acta Arithmetica 49:3 (1988), 263-275).

Decomposes the Maier-Pomerance totient-value theorem into its three primary components:
- `H1`: Generating-series root characterization `F(ρ) = 1` with `ρ ∈ (1/2, 1)` for
        `F(y) = ∑_{k≥1} ((k+1) log(k+1) - k log k - 1) y^k` and `C = -1 / (2 log ρ)`.
- `H2`: Maier-Pomerance Section 3 asymptotic upper bound
        `∀ ε > 0, ∀ᶠ x in atTop, V(x) ≤ (x / log x) exp((C + ε) (log_3 x)^2)`.
- `H3`: Maier-Pomerance Section 4 asymptotic lower bound
        `∀ ε > 0, ∀ᶠ x in atTop, (x / log x) exp((C - ε) (log_3 x)^2) ≤ V(x)`.

NOTE (Pipeline v2.1.0 CI Safeguard): Upstream `FormalConjectures/ErdosProblems/416.lean`
(commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) defines
`Erdos416.erdos_416.variants.Maier_Pomerance.answer : ℝ := sorry` (`data/placeholders.json`),
and OMA `tools/lint.py` emits `skipAxiomsOf` only for `proofs/<id>.lean` (`ftype == proof`),
not `reductions/<id>.R<n>.lean`. Stage in `LeftToSolve-Storage` (`HOLD_LIVE_OMA_REDUCTION_PR`)
until upstream replaces `Maier_Pomerance.answer := sorry` with an explicit definition.
-/

open Filter Asymptotics Real Erdos416
open scoped Topology Real

namespace OMA.R_Erdos416_erdos_416_variants_Maier_Pomerance_R1

def H1 : Prop :=
  ∃ ρ : ℝ, (1 : ℝ) / 2 < ρ ∧ ρ < 1 ∧
    HasSum (fun n : ℕ =>
      (((n + 2 : ℝ) * Real.log (n + 2) - (n + 1 : ℝ) * Real.log (n + 1) - 1) * ρ ^ (n + 1))) 1 ∧
    erdos_416.variants.Maier_Pomerance.answer = -1 / (2 * Real.log ρ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
    V x ≤ x / x.log *
      Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε) * x.log.log.log ^ 2)

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
    x / x.log *
      Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε) * x.log.log.log ^ 2) ≤ V x

lemma le_div_of_mul_le_pos {a b s : ℝ} (hs : 0 < s) (h : a * s ≤ b) : a ≤ b / s := by
  have hs_inv : 0 ≤ s⁻¹ := le_of_lt (inv_pos.mpr hs)
  have hm : (a * s) * s⁻¹ ≤ b * s⁻¹ := mul_le_mul_of_nonneg_right h hs_inv
  have hl : (a * s) * s⁻¹ = a := by
    rw [← div_eq_mul_inv, mul_div_assoc, div_self (ne_of_gt hs), mul_one]
  rw [hl, ← div_eq_mul_inv] at hm
  exact hm

lemma div_le_of_le_mul_pos {a b s : ℝ} (hs : 0 < s) (h : a ≤ b * s) : a / s ≤ b := by
  have hs_inv : 0 ≤ s⁻¹ := le_of_lt (inv_pos.mpr hs)
  have hm : a * s⁻¹ ≤ (b * s) * s⁻¹ := mul_le_mul_of_nonneg_right h hs_inv
  have hr : (b * s) * s⁻¹ = b := by
    rw [← div_eq_mul_inv, mul_div_assoc, div_self (ne_of_gt hs), mul_one]
  rw [hr, ← div_eq_mul_inv] at hm
  exact hm

theorem main : H1 → H2 → H3 → type_of% @Erdos416.erdos_416.variants.Maier_Pomerance := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · rcases h1 with ⟨ρ, hρ_half, hρ_one, _, hC_eq⟩
    have hρ_pos : (0 : ℝ) < ρ := by linarith
    have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_one
    have hden_neg : 2 * Real.log ρ < 0 := by linarith
    rw [hC_eq]
    exact div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hden_neg
  · let f : ℝ → ℝ := fun x : ℝ =>
      Real.log (V x * (x.log / x)) / (x.log.log.log ^ 2) -
        erdos_416.variants.Maier_Pomerance.answer
    have h_x1 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) < x :=
      Filter.eventually_gt_atTop (1 : ℝ)
    have h_l3_top : Filter.Tendsto (fun x : ℝ => x.log.log.log) Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp Real.tendsto_log_atTop
    have h_l3_pos : ∀ᶠ x : ℝ in Filter.atTop, (0 : ℝ) < x.log.log.log :=
      h_l3_top.eventually_gt_atTop (0 : ℝ)
    have h_dom : ∀ᶠ x : ℝ in Filter.atTop,
        (1 : ℝ) < x ∧ (0 : ℝ) < x.log ∧ (0 : ℝ) < x.log.log.log ∧ (0 : ℝ) < V x := by
      refine (h_x1.and (h_l3_pos.and (h3 (1 : ℝ) (by norm_num)))).mono ?_
      intro x hx
      rcases hx with ⟨hx1, hl3, hlow1⟩
      have hx0 : (0 : ℝ) < x := by linarith
      have hlog0 : (0 : ℝ) < x.log := Real.log_pos hx1
      have hq_pos : (0 : ℝ) < x / x.log := div_pos hx0 hlog0
      have hexp_pos : (0 : ℝ) <
          Real.exp ((erdos_416.variants.Maier_Pomerance.answer - 1) * x.log.log.log ^ 2) :=
        Real.exp_pos _
      have hV_pos : (0 : ℝ) < V x := lt_of_lt_of_le (mul_pos hq_pos hexp_pos) hlow1
      exact ⟨hx1, hlog0, hl3, hV_pos⟩
    refine ⟨f, ?_, ?_⟩
    · rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_nhds]
      intro ε hε
      have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
      refine ((h_dom.and (h2 (ε / 2) hε2)).and (h3 (ε / 2) hε2)).mono ?_
      intro x hx
      rcases hx with ⟨⟨⟨hx1, hlog0, hl3, hV_pos⟩, h_up⟩, h_dn⟩
      have hx0 : (0 : ℝ) < x := by linarith
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have hlog_ne : x.log ≠ 0 := ne_of_gt hlog0
      have hratio_pos : (0 : ℝ) < x.log / x := div_pos hlog0 hx0
      have hl3_sq_pos : (0 : ℝ) < x.log.log.log ^ 2 := pow_pos hl3 2
      have harg_pos : (0 : ℝ) < V x * (x.log / x) := mul_pos hV_pos hratio_pos
      have hcancel : (x / x.log) * (x.log / x) = 1 := by
        rw [div_mul_div_comm, mul_comm x x.log, div_self (mul_ne_zero hlog_ne hx_ne)]
      have h_exp_up_pos : (0 : ℝ) <
          Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2) :=
        Real.exp_pos _
      have h_exp_dn_pos : (0 : ℝ) <
          Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2) :=
        Real.exp_pos _
      have h_mul_up : V x * (x.log / x) ≤
          Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right h_up (le_of_lt hratio_pos)
        have hr : (x / x.log *
            Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2)) *
            (x.log / x) =
            Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2) := by
          calc (x / x.log *
              Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2)) *
              (x.log / x)
            _ = Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2) *
                ((x / x.log) * (x.log / x)) := by ring
            _ = Real.exp ((erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2) := by
                rw [hcancel, mul_one]
        rw [hr] at hm
        exact hm
      have h_mul_dn :
          Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2) ≤
          V x * (x.log / x) := by
        have hm := mul_le_mul_of_nonneg_right h_dn (le_of_lt hratio_pos)
        have hl : (x / x.log *
            Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2)) *
            (x.log / x) =
            Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2) := by
          calc (x / x.log *
              Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2)) *
              (x.log / x)
            _ = Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2) *
                ((x / x.log) * (x.log / x)) := by ring
            _ = Real.exp ((erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2) := by
                rw [hcancel, mul_one]
        rw [hl] at hm
        exact hm
      have h_log_up : Real.log (V x * (x.log / x)) ≤
          (erdos_416.variants.Maier_Pomerance.answer + ε / 2) * x.log.log.log ^ 2 := by
        have hl := (Real.log_le_log_iff harg_pos h_exp_up_pos).mpr h_mul_up
        rw [Real.log_exp] at hl
        exact hl
      have h_log_dn :
          (erdos_416.variants.Maier_Pomerance.answer - ε / 2) * x.log.log.log ^ 2 ≤
          Real.log (V x * (x.log / x)) := by
        have hl := (Real.log_le_log_iff h_exp_dn_pos harg_pos).mpr h_mul_dn
        rw [Real.log_exp] at hl
        exact hl
      have h_q_up : Real.log (V x * (x.log / x)) / (x.log.log.log ^ 2) ≤
          erdos_416.variants.Maier_Pomerance.answer + ε / 2 :=
        div_le_of_le_mul_pos hl3_sq_pos h_log_up
      have h_q_dn : erdos_416.variants.Maier_Pomerance.answer - ε / 2 ≤
          Real.log (V x * (x.log / x)) / (x.log.log.log ^ 2) :=
        le_div_of_mul_le_pos hl3_sq_pos h_log_dn
      have hf_up : f x ≤ ε / 2 := by
        dsimp only [f]; linarith
      have hf_dn : -(ε / 2) ≤ f x := by
        dsimp only [f]; linarith
      rw [Real.dist_eq, sub_zero]
      have habs : |f x| ≤ ε / 2 := abs_le.mpr ⟨hf_dn, hf_up⟩
      linarith
    · refine h_dom.mono ?_
      intro x hx
      rcases hx with ⟨hx1, hlog0, hl3, hV_pos⟩
      have hx0 : (0 : ℝ) < x := by linarith
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have hlog_ne : x.log ≠ 0 := ne_of_gt hlog0
      have hl3_sq_pos : (0 : ℝ) < x.log.log.log ^ 2 := pow_pos hl3 2
      have hl3_sq_ne : x.log.log.log ^ 2 ≠ 0 := ne_of_gt hl3_sq_pos
      have harg_pos : (0 : ℝ) < V x * (x.log / x) := mul_pos hV_pos (div_pos hlog0 hx0)
      have hexponent :
          (erdos_416.variants.Maier_Pomerance.answer + f x) * x.log.log.log ^ 2 =
          Real.log (V x * (x.log / x)) := by
        dsimp only [f]
        calc (erdos_416.variants.Maier_Pomerance.answer +
              (Real.log (V x * (x.log / x)) / x.log.log.log ^ 2 -
                erdos_416.variants.Maier_Pomerance.answer)) * x.log.log.log ^ 2
          _ = Real.log (V x * (x.log / x)) * (x.log.log.log ^ 2 / x.log.log.log ^ 2) := by ring
          _ = Real.log (V x * (x.log / x)) * 1 := by rw [div_self hl3_sq_ne]
          _ = Real.log (V x * (x.log / x)) := mul_one _
      change V x = x / x.log *
        Real.exp ((erdos_416.variants.Maier_Pomerance.answer + f x) * x.log.log.log ^ 2)
      rw [hexponent, Real.exp_log harg_pos]
      have hcancel : (x / x.log) * (x.log / x) = 1 := by
        rw [div_mul_div_comm, mul_comm x x.log, div_self (mul_ne_zero hlog_ne hx_ne)]
      calc V x
        _ = V x * 1 := (mul_one (V x)).symm
        _ = V x * ((x / x.log) * (x.log / x)) := by rw [hcancel]
        _ = x / x.log * (V x * (x.log / x)) := by ring

end OMA.R_Erdos416_erdos_416_variants_Maier_Pomerance_R1
