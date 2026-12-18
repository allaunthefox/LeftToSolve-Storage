import FormalConjectures.ErdosProblems.«282»
import Mathlib

/-!
# Reduction `Erdos282.erdos_282.variants.sq.R2` of Erdos Problem 282 (Square Denominators)

Structurally reduces `Erdos282.erdos_282.variants.sq` from the disconnected real-transcendental
domain `(x : ℝ) ∈ [0, π^2 / 6 - 1) ∪ [1, π^2 / 6)` with history-mutating set deletions `A \ {n}`
down to the purely rational, `π`-free, memoryless small-tail core `r ∈ Set.Ioo (0 : ℚ) (1 / 9)`:

1. **Unconditional Glue (`Glue`, proved `sorry`-free in-file)**:
   - Closes boundary endpoints `x = 0` and `x = 1` directly.
   - Proves the telescoping rational Basel partial-sum bound
     `∑_{i=0}^{M-1} 1 / (i + 2)^2 ≤ 1 - 1 / (M + 1) < 1` over `ℚ` without invoking `Real.pi`
     numerical approximations.
   - Proves the Master Prefix-Erasure Theorem (`rem_diff_eq_of_upper_bound`): whenever a set `U`
     of previously consumed denominators satisfies `∀ u ∈ U, (u : ℚ) * B < 1`, deleting `U` from
     `A` has zero effect on `greedyUnitFractionRem` along the entire trajectory from any `y ≤ B`.
   - Proves `sInf {n | n ∈ {k | IsSquare k} ∧ 1 / x ≤ n} = 1` for `1 ≤ x` and combines it with
     prefix erasure at `U = {1}` to establish the Exact Step-0 Interval-Folding Identity
     `greedyUnitFractionRem {n | IsSquare n} x (t + 1) = greedyUnitFractionRem {n | IsSquare n} (x - 1) t`
     for all `1 < x < 2`, folding `(1, π^2 / 6)` identically onto `(0, π^2 / 6 - 1)`.

2. **Three-Step Decomposition (`H1 → H2 → H3 → Erdos282.erdos_282.variants.sq`)**:
   - `H1`: Transcendental-to-rational Basel partial-sum domination on `(0, π^2 / 6 - 1)`
     (provable directly from Euler's Basel series `hasSum_zeta_two`).
   - `H2`: Purely rational finite prefix release from `0 < x < ∑_{i=0}^{M-1} 1 / (i + 2)^2`
     into either finite termination or `r ∈ (0, 1 / 9)` with `∀ u ∈ U, (u : ℚ) * r < 1`.
   - `H3`: Purely rational small-tail square-greedy termination on `r ∈ Set.Ioo (0 : ℚ) (1 / 9)`
     (free of `ℝ` and `π`, where `m ≥ 4` ensures `1 / (m - 1)^2 < 2 / m^2` collision-freedom).
-/

namespace OMA.R_Erdos282_erdos_282_variants_sq_R2

open Erdos282 Filter Real

/-- Every rational strictly in `(0, π^2 / 6 - 1)` is strictly bounded above by a finite
Basel partial sum `∑_{i=0}^{M-1} 1 / (i + 2)^2` of reciprocal squares `≥ 4`. -/
def H1 : Prop :=
  ∀ x : ℚ, (x : ℝ) ∈ Set.Ioo 0 (π ^ 2 / 6 - 1) →
    ∃ M : ℕ, x < ∑ i ∈ Finset.range M, (1 : ℚ) / (((i + 2 : ℕ) : ℚ) ^ 2)

/-- Starting from any rational `0 < x < ∑_{i=0}^{M-1} 1 / (i + 2)^2`, the square-denominator
greedy process either reaches a non-positive remainder (terminating) or exits its initial
prefix at some step `T` into a remainder `r ∈ (0, 1 / 9)` whose previously consumed
denominators `U` all satisfy `(u : ℚ) * r < 1`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ x : ℚ, 0 < x →
    x < ∑ i ∈ Finset.range M, (1 : ℚ) / (((i + 2 : ℕ) : ℚ) ^ 2) →
    (∃ T : ℕ, greedyUnitFractionRem {n | IsSquare n} x T ≤ 0) ∨
    (∃ T : ℕ, ∃ r : ℚ, ∃ U : Set ℕ,
      0 < r ∧ r < 1 / 9 ∧ (∀ u ∈ U, (u : ℚ) * r < 1) ∧
      ∀ t : ℕ, greedyUnitFractionRem {n | IsSquare n} x (T + 1 + t) =
        greedyUnitFractionRem ({n | IsSquare n} \ U) r t)

/-- Purely rational small-tail termination core: the greedy square-denominator process
terminates for every rational `r ∈ (0, 1 / 9)` (where `m ≥ 4` makes distinctness automatic). -/
def H3 : Prop :=
  ∀ r : ℚ, r ∈ Set.Ioo 0 (1 / 9) →
    greedyUnitFractionRem {n | IsSquare n} r =ᶠ[atTop] 0

namespace Glue

theorem rem_eq_zero_of_nonpos (A : Set ℕ) {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    greedyUnitFractionRem A x t = 0 := by
  cases t <;> unfold greedyUnitFractionRem <;> rw [if_pos hx]

theorem rem_succ_eq_zero_of_nonpos {A : Set ℕ} {x : ℚ} {t : ℕ}
    (h : greedyUnitFractionRem A x t ≤ 0) :
    greedyUnitFractionRem A x (t + 1) = 0 := by
  induction t generalizing A x with
  | zero =>
    unfold greedyUnitFractionRem at h ⊢
    split at h <;> rename_i hx
    · rw [if_pos hx]
    · rw [if_neg hx]
      exact rem_eq_zero_of_nonpos _ h 0
  | succ t ih =>
    unfold greedyUnitFractionRem at h ⊢
    split at h <;> rename_i hx
    · rw [if_pos hx]
    · rw [if_neg hx]
      exact ih h

theorem eventually_zero_of_step_nonpos {A : Set ℕ} {x : ℚ} {T : ℕ}
    (h : greedyUnitFractionRem A x T ≤ 0) :
    greedyUnitFractionRem A x =ᶠ[atTop] 0 := by
  apply eventually_atTop.mpr
  refine ⟨T + 1, fun t ht => ?_⟩
  exact Nat.le_induction (rem_succ_eq_zero_of_nonpos h)
    (fun _ _ hz => rem_succ_eq_zero_of_nonpos (le_of_eq hz)) t ht

theorem eventually_zero_of_shift {f : ℕ → ℚ} (K : ℕ)
    (h : (fun t => f (K + t)) =ᶠ[atTop] 0) :
    f =ᶠ[atTop] 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨K + N, fun t ht => ?_⟩
  have hsub : N ≤ t - K := by omega
  have heq : K + (t - K) = t := by omega
  have hstep : f (K + (t - K)) = 0 := hN (t - K) hsub
  rwa [heq] at hstep

/-- Rational telescoping upper bound `∑_{i=0}^{M-1} 1 / (i + 2)^2 ≤ 1 - 1 / (M + 1)`. -/
theorem partial_sq_sum_le_one_sub (M : ℕ) :
    (∑ i ∈ Finset.range M, (1 : ℚ) / (((i + 2 : ℕ) : ℚ) ^ 2)) ≤
      1 - 1 / (((M + 1 : ℕ) : ℚ)) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    let a : ℚ := ((M + 1 : ℕ) : ℚ)
    have ha_pos : (0 : ℚ) < a := by positivity
    have ha1_pos : (0 : ℚ) < a + 1 := by positivity
    have hcast_a1 : (((M + 2 : ℕ) : ℚ)) = a + 1 := by
      dsimp [a]
      push_cast
      ring
    have hcast_succ : (((M + 1 + 1 : ℕ) : ℚ)) = a + 1 := by
      dsimp [a]
      push_cast
      ring
    rw [hcast_a1, hcast_succ]
    have hmul_le : a * (a + 1) ≤ (a + 1) ^ 2 := by nlinarith
    have hterm_le : 1 / ((a + 1) ^ 2) ≤ 1 / (a * (a + 1)) :=
      one_div_le_one_div_of_le (mul_pos ha_pos ha1_pos) hmul_le
    have htele : 1 - 1 / a + 1 / (a * (a + 1)) = 1 - 1 / (a + 1) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have ha1_ne : a + 1 ≠ 0 := ne_of_gt ha1_pos
      field_simp
      ring
    linarith

theorem partial_sq_sum_lt_one (M : ℕ) :
    (∑ i ∈ Finset.range M, (1 : ℚ) / (((i + 2 : ℕ) : ℚ) ^ 2)) < 1 := by
  have hle := partial_sq_sum_le_one_sub M
  have hpos : (0 : ℚ) < 1 / (((M + 1 : ℕ) : ℚ)) := by positivity
  linarith

/-- Master Prefix-Erasure Theorem: deleting any set `U` whose elements satisfy `(u : ℚ) * B < 1`
leaves `greedyUnitFractionRem` unchanged at all steps starting from any `y ≤ B`. -/
theorem rem_diff_eq_of_upper_bound {U : Set ℕ} {B : ℚ}
    (hU : ∀ u ∈ U, (u : ℚ) * B < 1) :
    ∀ (t : ℕ) (A : Set ℕ) {y : ℚ}, y ≤ B →
      greedyUnitFractionRem (A \ U) y t = greedyUnitFractionRem A y t := by
  intro t
  induction t with
  | zero =>
    intro A y hyB
    unfold greedyUnitFractionRem
    by_cases hy0 : y ≤ 0
    · rw [if_pos hy0, if_pos hy0]
    · rw [if_neg hy0, if_neg hy0]
      have hy_pos : 0 < y := lt_of_not_ge hy0
      have hset : {n : ℕ | n ∈ A \ U ∧ 1 / y ≤ (n : ℚ)} =
          {n : ℕ | n ∈ A ∧ 1 / y ≤ (n : ℚ)} := by
        ext n
        simp only [Set.mem_setOf_eq, Set.mem_diff]
        constructor
        · intro h
          exact ⟨h.1.1, h.2⟩
        · intro h
          refine ⟨⟨h.1, fun hnU => ?_⟩, h.2⟩
          have hub : (n : ℚ) * B < 1 := hU n hnU
          have hny_le_nB : (n : ℚ) * y ≤ (n : ℚ) * B :=
            mul_le_mul_of_nonneg_left hyB (Nat.cast_nonneg n)
          have h1_le_ny : 1 ≤ (n : ℚ) * y := by
            have hmul : (1 / y) * y ≤ (n : ℚ) * y :=
              mul_le_mul_of_nonneg_right h.2 (le_of_lt hy_pos)
            rwa [one_div_mul_cancel (ne_of_gt hy_pos)] at hmul
          linarith
      rw [hset]
  | succ t ih =>
    intro A y hyB
    unfold greedyUnitFractionRem
    by_cases hy0 : y ≤ 0
    · rw [if_pos hy0, if_pos hy0]
    · rw [if_neg hy0, if_neg hy0]
      have hy_pos : 0 < y := lt_of_not_ge hy0
      have hset : {n : ℕ | n ∈ A \ U ∧ 1 / y ≤ (n : ℚ)} =
          {n : ℕ | n ∈ A ∧ 1 / y ≤ (n : ℚ)} := by
        ext n
        simp only [Set.mem_setOf_eq, Set.mem_diff]
        constructor
        · intro h
          exact ⟨h.1.1, h.2⟩
        · intro h
          refine ⟨⟨h.1, fun hnU => ?_⟩, h.2⟩
          have hub : (n : ℚ) * B < 1 := hU n hnU
          have hny_le_nB : (n : ℚ) * y ≤ (n : ℚ) * B :=
            mul_le_mul_of_nonneg_left hyB (Nat.cast_nonneg n)
          have h1_le_ny : 1 ≤ (n : ℚ) * y := by
            have hmul : (1 / y) * y ≤ (n : ℚ) * y :=
              mul_le_mul_of_nonneg_right h.2 (le_of_lt hy_pos)
            rwa [one_div_mul_cancel (ne_of_gt hy_pos)] at hmul
          linarith
      rw [hset]
      let n0 := sInf {n : ℕ | n ∈ A ∧ 1 / y ≤ (n : ℚ)}
      have hdiff : (A \ U) \ {n0} = (A \ {n0}) \ U := by
        ext k
        simp only [Set.mem_diff, Set.mem_singleton_iff]
        tauto
      have hrem_le : y - 1 / (n0 : ℚ) ≤ B := by
        have hinv_nn : (0 : ℚ) ≤ 1 / (n0 : ℚ) :=
          one_div_nonneg.mpr (Nat.cast_nonneg n0)
        linarith
      rw [hdiff]
      exact ih (A \ {n0}) hrem_le

theorem sInf_sq_eq_one_of_ge_one {x : ℚ} (hx : 1 ≤ x) :
    sInf {n : ℕ | n ∈ {k : ℕ | IsSquare k} ∧ 1 / x ≤ (n : ℚ)} = 1 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨1, rfl⟩, ?_⟩, ?_⟩
  · have hx_pos : (0 : ℚ) < x := by linarith
    by_contra hgt
    have hlt : (1 : ℚ) < 1 / x := lt_of_not_ge hgt
    have hmul : (1 : ℚ) * x < (1 / x) * x := mul_lt_mul_of_pos_right hlt hx_pos
    rw [one_mul, one_div_mul_cancel (ne_of_gt hx_pos)] at hmul
    linarith
  · intro n hn
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    have hx_pos : (0 : ℚ) < x := by linarith
    have hle0 : 1 / x ≤ (0 : ℚ) := by simpa using hn.2
    have hmul : (1 / x) * x ≤ (0 : ℚ) * x :=
      mul_le_mul_of_nonneg_right hle0 (le_of_lt hx_pos)
    rw [one_div_mul_cancel (ne_of_gt hx_pos), zero_mul] at hmul
    linarith

/-- Exact Step-0 Interval-Folding Identity: for `1 < x < 2`, step `0` consumes `1 = 1^2`
and `1` is permanently ineligible for `x - 1 < 1` across all subsequent steps. -/
theorem rem_sq_shift_of_one_lt_lt_two {x : ℚ} (hx1 : 1 < x) (hx2 : x < 2) (t : ℕ) :
    greedyUnitFractionRem {n | IsSquare n} x (t + 1) =
      greedyUnitFractionRem {n | IsSquare n} (x - 1) t := by
  conv => lhs; unfold greedyUnitFractionRem
  have hx_not_le : ¬ (x ≤ 0) := by linarith
  rw [if_neg hx_not_le]
  dsimp only
  rw [sInf_sq_eq_one_of_ge_one (le_of_lt hx1)]
  have hcast1 : (1 : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [hcast1]
  apply rem_diff_eq_of_upper_bound (B := x - 1)
  · intro u hu
    have hu1 : u = 1 := Set.mem_singleton_iff.mp hu
    subst hu1
    have hc : ((1 : ℕ) : ℚ) = 1 := Nat.cast_one
    rw [hc, one_mul]
    linarith
  · exact le_refl (x - 1)

theorem terminate_on_lower_open (h1 : H1) (h2 : H2) (h3 : H3)
    {y : ℚ} (hy : (y : ℝ) ∈ Set.Ioo 0 (π ^ 2 / 6 - 1)) :
    greedyUnitFractionRem {n | IsSquare n} y =ᶠ[atTop] 0 := by
  have hy_pos_real : (0 : ℝ) < (y : ℝ) := hy.1
  have hy_pos : (0 : ℚ) < y := by exact_mod_cast hy_pos_real
  obtain ⟨M, hM⟩ := h1 y hy
  rcases h2 M y hy_pos hM with ⟨T, hT⟩ | ⟨T, r, U, hr_pos, hr_lt, hU, hshift⟩
  · exact eventually_zero_of_step_nonpos hT
  · apply eventually_zero_of_shift (T + 1)
    have htail_eq : ∀ t : ℕ,
        greedyUnitFractionRem {n | IsSquare n} y (T + 1 + t) =
          greedyUnitFractionRem {n | IsSquare n} r t := by
      intro t
      rw [hshift t]
      exact rem_diff_eq_of_upper_bound hU t {n | IsSquare n} (le_refl r)
    have hfun_eq : (fun t => greedyUnitFractionRem {n | IsSquare n} y (T + 1 + t)) =
        greedyUnitFractionRem {n | IsSquare n} r :=
      funext htail_eq
    rw [hfun_eq]
    exact h3 r ⟨hr_pos, hr_lt⟩

end Glue

theorem main : H1 → H2 → H3 → type_of% @Erdos282.erdos_282.variants.sq := by
  intro h1 h2 h3 x hx
  rcases hx with hx_low | hx_high
  · have hx0_real : (0 : ℝ) ≤ (x : ℝ) := hx_low.1
    have hx0 : (0 : ℚ) ≤ x := by exact_mod_cast hx0_real
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · apply eventually_atTop.mpr
      exact ⟨0, fun t _ => Glue.rem_eq_zero_of_nonpos {n | IsSquare n} (le_refl 0) t⟩
    · have hx_pos_real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
      exact Glue.terminate_on_lower_open h1 h2 h3 ⟨hx_pos_real, hx_low.2⟩
  · have hx1_real : (1 : ℝ) ≤ (x : ℝ) := hx_high.1
    have hx1 : (1 : ℚ) ≤ x := by exact_mod_cast hx1_real
    rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
    · exact Glue.eventually_zero_of_step_nonpos (le_of_eq greedyUnitFractionRem_sq_one)
    · have hy_mem : ((x - 1 : ℚ) : ℝ) ∈ Set.Ioo 0 (π ^ 2 / 6 - 1) := by
        push_cast
        have hx1_lt_real : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx_gt1
        exact ⟨by linarith, by linarith [hx_high.2]⟩
      obtain ⟨M, hM⟩ := h1 (x - 1) hy_mem
      have hsum_lt1 : (∑ i ∈ Finset.range M, (1 : ℚ) / (((i + 2 : ℕ) : ℚ) ^ 2)) < 1 :=
        Glue.partial_sq_sum_lt_one M
      have hx_lt2 : x < 2 := by linarith
      apply Glue.eventually_zero_of_shift 1
      have hfun_eq : (fun t => greedyUnitFractionRem {n | IsSquare n} x (1 + t)) =
          greedyUnitFractionRem {n | IsSquare n} (x - 1) := by
        funext t
        have hadd : 1 + t = t + 1 := Nat.add_comm 1 t
        rw [hadd]
        exact Glue.rem_sq_shift_of_one_lt_lt_two hx_gt1 hx_lt2 t
      rw [hfun_eq]
      exact Glue.terminate_on_lower_open h1 h2 h3 hy_mem

end OMA.R_Erdos282_erdos_282_variants_sq_R2
