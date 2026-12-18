import FormalConjectures.ErdosProblems.«961»
import Mathlib

/-!
# Reduction R1 for Erdos Problem 961 (`erdos_961.variants.erdos_upper_bound`)

Decomposes Erdős's 1955 theorem (`Nieuw Arch. Wisk. (3) 3 (1955), 124-128`, Theorem 1
sharpened to constant `3`) that `∀ᶠ k in atTop, f k < 3 * k / log k` into three
self-contained number-theoretic lemmas:

- `H1`: Erdős's 1934/1955 smooth-block binomial valuation bound: if all `t` consecutive
  integers `u + 1, ..., u + t` (`t ≥ 1`) are `(k + 1)`-smooth (all prime factors `≤ k`),
  then `Nat.choose (u + t) t ≤ (u + t) ^ Nat.primeCounting k`.
- `H2`: Ingham's 1937 short-interval prime gap bound (`Quart. J. Math. 8 (1937), 255-266`,
  `p_{n+1} - p_n = O(p_n^{5/8 + ε})`) instantiated at rational exponent `7 / 11 > 5 / 8`:
  for all sufficiently large `m`, there is a prime `p ≥ m` with `(p - m) ^ 11 ≤ m ^ 7`.
- `H3`: Explicit prime-counting upper bound from the Prime Number Theorem:
  for all sufficiently large `k`, `π(k) ≤ (21 / 20) * k / log k`.

`main` combines `H1`, `H2`, and `H3` via Erdős's two-regime split at `(u + t) ^ 9 ≥ k ^ 14`
(`α = 14 / 9`, balancing `(14 / 5) * (21 / 20) = 147 / 50 = 2.94 < 2.97 < 3` in the large-`m`
regime against `(14 / 9) * (7 / 11) = 98 / 99 < 1` in the small-`m` regime), proving all
binomial lower bounds `(u + t) ^ t ≤ t ^ t * Nat.choose (u + t) t`, base-cancellation steps,
and `Real.log` vs polynomial growth estimates directly in the reduction.
-/

namespace OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1

open Classical

/-- Erdős's 1955 smooth-block binomial valuation upper bound. -/
def H1 : Prop :=
  ∀ k u t : ℕ, 0 < t →
    (∀ i ∈ Set.Ico (u + 1) (u + 1 + t), i ∈ Nat.smoothNumbers (k + 1)) →
    Nat.choose (u + t) t ≤ (u + t) ^ Nat.primeCounting k

/-- Ingham's 1937 prime-gap bound instantiated at rational exponent `7 / 11 > 5 / 8`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ∃ p : ℕ, Nat.Prime p ∧ m ≤ p ∧ (p - m) ^ 11 ≤ m ^ 7

/-- Prime Number Theorem upper bound `π(k) ≤ (21 / 20) * k / log k` for large `k`. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in Filter.atTop,
    (Nat.primeCounting k : ℝ) ≤ (21 : ℝ) / 20 * (k : ℝ) / Real.log (k : ℝ)

lemma pow_le_pow_left_nat {a b : ℕ} (hle : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left_nat hle n) hle

lemma pow_le_pow_right_nat {b e1 e2 : ℕ} (hb : 0 < b) (hle : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hdiff : e2 = e1 + (e2 - e1) := (Nat.add_sub_of_le hle).symm
  rw [hdiff, Nat.pow_add]
  have hp_pos : 1 ≤ b ^ (e2 - e1) := Nat.pow_pos hb
  calc
    b ^ e1 = b ^ e1 * 1 := (Nat.mul_one _).symm
    _ ≤ b ^ e1 * b ^ (e2 - e1) := Nat.mul_le_mul_left _ hp_pos

lemma pow_lt_pow_left_nat {a b : ℕ} (hab : a < b) : ∀ {n : ℕ}, 0 < n → a ^ n < b ^ n
  | 0, h0 => by omega
  | 1, _ => by simpa using hab
  | n2 + 2, _ => by
    rw [Nat.pow_succ, Nat.pow_succ]
    have ih := pow_lt_pow_left_nat hab (n := n2 + 1) (by omega)
    have hb_pos : 0 < b := by omega
    calc
      a ^ (n2 + 1) * a ≤ a ^ (n2 + 1) * b := Nat.mul_le_mul_left _ (by omega)
      _ < b ^ (n2 + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb_pos

lemma le_of_pow_le_pow_base_ge_two {b e1 e2 : ℕ} (hb : 2 ≤ b) (hpow : b ^ e1 ≤ b ^ e2) :
    e1 ≤ e2 := by
  by_cases hle : e1 ≤ e2
  · exact hle
  · exfalso
    have hgt : e2 + 1 ≤ e1 := by omega
    have h1 : b ^ (e2 + 1) ≤ b ^ e1 := pow_le_pow_right_nat (by omega) hgt
    have h2 : b ^ e2 * 2 ≤ b ^ e2 * b := Nat.mul_le_mul_left _ hb
    have hpos : 0 < b ^ e2 := Nat.pow_pos (by omega)
    rw [Nat.pow_succ] at h1
    omega

/-- Erdős 1955 eq. (6) exact cross-multiplied lower bound: `(u + t) ^ t ≤ t ^ t * choose (u + t) t`. -/
lemma pow_add_le_pow_mul_choose : ∀ (t u : ℕ),
    (u + t) ^ t ≤ t ^ t * Nat.choose (u + t) t
  | 0, u => by
    rw [Nat.pow_zero, Nat.pow_zero, Nat.choose_zero_right]
    omega
  | t + 1, u => by
    cases t with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one, Nat.one_mul, Nat.choose_one_right]
      omega
    | succ t1 =>
      let r := t1 + 1
      have hr_pos : 0 < r := by omega
      have hrr_pos : 0 < r ^ r := Nat.pow_pos hr_pos
      have ih := pow_add_le_pow_mul_choose r u
      have hbase : r * (u + r + 1) ≤ (r + 1) * (u + r) := by
        have h1 : r * ((u + r) + 1) = r * (u + r) + r := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : (r + 1) * (u + r) = r * (u + r) + (u + r) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hpow_step : r ^ r * (u + r + 1) ^ r ≤ r ^ r * ((r + 1) ^ r * Nat.choose (u + r) r) := by
        calc
          r ^ r * (u + r + 1) ^ r = (r * (u + r + 1)) ^ r := by rw [Nat.mul_pow]
          _ ≤ ((r + 1) * (u + r)) ^ r := pow_le_pow_left_nat hbase r
          _ = (r + 1) ^ r * (u + r) ^ r := by rw [Nat.mul_pow]
          _ ≤ (r + 1) ^ r * (r ^ r * Nat.choose (u + r) r) := Nat.mul_le_mul_left _ ih
          _ = r ^ r * ((r + 1) ^ r * Nat.choose (u + r) r) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((r + 1) ^ r) (r ^ r), Nat.mul_assoc]
      have hcancelled : (u + r + 1) ^ r ≤ (r + 1) ^ r * Nat.choose (u + r) r :=
        Nat.le_of_mul_le_mul_left hpow_step hrr_pos
      have hadd_eq : u + (r + 1) = u + r + 1 := by omega
      rw [hadd_eq]
      calc
        (u + r + 1) ^ (r + 1) = (u + r + 1) ^ r * (u + r + 1) := by rw [Nat.pow_succ]
        _ ≤ ((r + 1) ^ r * Nat.choose (u + r) r) * (u + r + 1) :=
          Nat.mul_le_mul_right _ hcancelled
        _ = (r + 1) ^ r * ((u + r + 1) * Nat.choose (u + r) r) := by
          rw [Nat.mul_assoc, Nat.mul_comm (Nat.choose (u + r) r) (u + r + 1)]
        _ = (r + 1) ^ r * (Nat.choose (u + r + 1) (r + 1) * (r + 1)) := by
          rw [Nat.add_one_mul_choose_eq (u + r) r]
        _ = ((r + 1) ^ r * (r + 1)) * Nat.choose (u + r + 1) (r + 1) := by
          rw [Nat.mul_comm (Nat.choose (u + r + 1) (r + 1)) (r + 1), ← Nat.mul_assoc]
        _ = (r + 1) ^ (r + 1) * Nat.choose (u + r + 1) (r + 1) := by
          rw [← Nat.pow_succ]

/-- Large-`u` pure-Nat exponent deduction from `H1`:
    if `2 ≤ k`, `1 ≤ t ≤ k`, `k ^ 14 ≤ (u + t) ^ 9`, and `[u + 1, u + 1 + t)` is `(k + 1)`-smooth,
    then `5 * t ≤ 14 * Nat.primeCounting k`. -/
lemma large_u_exponent_bound {k u t : ℕ} (hH1 : H1)
    (hk : 2 ≤ k) (ht0 : 0 < t) (htk : t ≤ k) (hbig : k ^ 14 ≤ (u + t) ^ 9)
    (hsmooth : ∀ i ∈ Set.Ico (u + 1) (u + 1 + t), i ∈ Nat.smoothNumbers (k + 1)) :
    5 * t ≤ 14 * Nat.primeCounting k := by
  by_cases hle : t ≤ Nat.primeCounting k
  · omega
  · have hbin : Nat.choose (u + t) t ≤ (u + t) ^ Nat.primeCounting k :=
      hH1 k u t ht0 hsmooth
    have hlow : (u + t) ^ t ≤ t ^ t * Nat.choose (u + t) t :=
      pow_add_le_pow_mul_choose t u
    have hcomb : (u + t) ^ (t - Nat.primeCounting k) * (u + t) ^ Nat.primeCounting k ≤
        t ^ t * (u + t) ^ Nat.primeCounting k := by
      calc
        (u + t) ^ (t - Nat.primeCounting k) * (u + t) ^ Nat.primeCounting k
            = (u + t) ^ (t - Nat.primeCounting k + Nat.primeCounting k) := (Nat.pow_add _ _ _).symm
        _ = (u + t) ^ t := by rw [Nat.sub_add_cancel (by omega)]
        _ ≤ t ^ t * Nat.choose (u + t) t := hlow
        _ ≤ t ^ t * (u + t) ^ Nat.primeCounting k := Nat.mul_le_mul_left _ hbin
    have hcancel : (u + t) ^ (t - Nat.primeCounting k) ≤ t ^ t :=
      Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))
    have hut_le : (u + t) ^ (t - Nat.primeCounting k) ≤ k ^ t :=
      Nat.le_trans hcancel (pow_le_pow_left_nat htk t)
    have hpow9 : k ^ (14 * (t - Nat.primeCounting k)) ≤ k ^ (9 * t) := by
      calc
        k ^ (14 * (t - Nat.primeCounting k))
            = (k ^ 14) ^ (t - Nat.primeCounting k) := Nat.pow_mul k 14 _
        _ ≤ ((u + t) ^ 9) ^ (t - Nat.primeCounting k) := pow_le_pow_left_nat hbig _
        _ = (u + t) ^ (9 * (t - Nat.primeCounting k)) := (Nat.pow_mul _ 9 _).symm
        _ = (u + t) ^ ((t - Nat.primeCounting k) * 9) := by rw [Nat.mul_comm 9]
        _ = ((u + t) ^ (t - Nat.primeCounting k)) ^ 9 := Nat.pow_mul _ _ 9
        _ ≤ (k ^ t) ^ 9 := pow_le_pow_left_nat hut_le 9
        _ = k ^ (t * 9) := (Nat.pow_mul k t 9).symm
        _ = k ^ (9 * t) := by rw [Nat.mul_comm t 9]
    have hexp := le_of_pow_le_pow_base_ge_two hk hpow9
    have hdist : 14 * (t - Nat.primeCounting k) = 14 * t - 14 * Nat.primeCounting k :=
      Nat.mul_sub_left_distrib 14 t (Nat.primeCounting k)
    omega

lemma real_pow_le_pow_left {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    have ih := real_pow_le_pow_left ha hab n
    have han : 0 ≤ a ^ n := pow_nonneg ha n
    have hb : 0 ≤ b := le_trans ha hab
    calc
      a ^ n * a ≤ a ^ n * b := by nlinarith
      _ ≤ b ^ n * b := by nlinarith

lemma real_one_le_pow {a : ℝ} (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have ih := real_one_le_pow ha n
    nlinarith

/-- Elementary convexity proof (via `y + 1 ≤ Real.exp y` at `y = log k / 100`) that for all
    sufficiently large `k`, `100 ≤ log k`, `100 * log k ≤ k`, and `(log k) ^ 99 ≤ k`. -/
lemma log_pow_99_le_self_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      100 ≤ Real.log (k : ℝ) ∧ 100 * Real.log (k : ℝ) ≤ (k : ℝ) ∧ Real.log (k : ℝ) ^ 99 ≤ (k : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp ((100 : ℝ) ^ 100)) + 2, ?_⟩
  intro k hk
  have hceil_le : (Nat.ceil (Real.exp ((100 : ℝ) ^ 100)) : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (by omega)
  have hexp_le : Real.exp ((100 : ℝ) ^ 100) ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil (Real.exp ((100 : ℝ) ^ 100))) hceil_le
  have hexp_pos : 0 < Real.exp ((100 : ℝ) ^ 100) := Real.exp_pos _
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hexp_pos hexp_le
  have hlog_ge : (100 : ℝ) ^ 100 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log hexp_pos hexp_le
    rw [Real.log_exp] at h1
    exact h1
  let C100 : ℝ := (100 : ℝ) ^ 100
  have hC100_pos : 0 < C100 := pow_pos (by norm_num : (0 : ℝ) < 100) 100
  have h100_pow99 : (1 : ℝ) ≤ (100 : ℝ) ^ 99 := real_one_le_pow (by norm_num) 99
  have h100_le_C100 : (100 : ℝ) ≤ C100 := by
    have hsplit : C100 = (100 : ℝ) ^ 99 * 100 := pow_succ (100 : ℝ) 99
    linarith
  have hlog_ge_C100 : C100 ≤ Real.log (k : ℝ) := hlog_ge
  have hlog_100 : (100 : ℝ) ≤ Real.log (k : ℝ) := le_trans h100_le_C100 hlog_ge_C100
  let y : ℝ := Real.log (k : ℝ) / 100
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    linarith
  have hy_le_exp : y ≤ Real.exp y := by
    have h1 := Real.add_one_le_exp y
    linarith
  have hy_pow : y ^ 100 ≤ (k : ℝ) := by
    have h1 : y ^ 100 ≤ (Real.exp y) ^ 100 := real_pow_le_pow_left hy_nonneg hy_le_exp 100
    have h2 : (Real.exp y) ^ 100 = Real.exp (((100 : ℕ) : ℝ) * y) :=
      (Real.exp_nat_mul y 100).symm
    have h3 : ((100 : ℕ) : ℝ) * y = Real.log (k : ℝ) := by
      dsimp [y]
      ring
    rw [h2, h3, Real.exp_log hk_pos] at h1
    exact h1
  have hlog_pow100 : Real.log (k : ℝ) ^ 100 ≤ (k : ℝ) * C100 := by
    have hy100 : Real.log (k : ℝ) = y * 100 := by
      dsimp [y]
      ring
    have h1 : Real.log (k : ℝ) ^ 100 = y ^ 100 * C100 := by
      dsimp [C100]
      rw [hy100, mul_pow y 100 100]
    rw [h1]
    nlinarith
  have hlog_pow99 : Real.log (k : ℝ) ^ 99 ≤ (k : ℝ) := by
    have h99_nonneg : 0 ≤ Real.log (k : ℝ) ^ 99 := pow_nonneg (by linarith) 99
    have hstep : Real.log (k : ℝ) ^ 99 * C100 ≤ Real.log (k : ℝ) ^ 99 * Real.log (k : ℝ) := by
      nlinarith
    have h100_eq : Real.log (k : ℝ) ^ 99 * Real.log (k : ℝ) = Real.log (k : ℝ) ^ 100 :=
      (pow_succ (Real.log (k : ℝ)) 99).symm
    have hmul : Real.log (k : ℝ) ^ 99 * C100 ≤ (k : ℝ) * C100 := by
      linarith
    nlinarith
  have h100_mul_log : 100 * Real.log (k : ℝ) ≤ (k : ℝ) := by
    have hlog98 : (1 : ℝ) ≤ Real.log (k : ℝ) ^ 98 := real_one_le_pow (by linarith) 98
    have hstep1 : 100 * Real.log (k : ℝ) ≤ Real.log (k : ℝ) * Real.log (k : ℝ) := by nlinarith
    have hlog97 : (1 : ℝ) ≤ Real.log (k : ℝ) ^ 97 := real_one_le_pow (by linarith) 97
    have hstep2 : Real.log (k : ℝ) * Real.log (k : ℝ) ≤ Real.log (k : ℝ) ^ 99 := by
      have hrew : Real.log (k : ℝ) ^ 99 = Real.log (k : ℝ) ^ 97 * (Real.log (k : ℝ) * Real.log (k : ℝ)) := by
        ring
      rw [hrew]
      have hsq_nonneg : 0 ≤ Real.log (k : ℝ) * Real.log (k : ℝ) := by nlinarith
      nlinarith
    linarith
  exact ⟨hlog_100, h100_mul_log, hlog_pow99⟩

lemma f_le_of_erdos961Prop {k t : ℕ} (hk : 0 < k) (ht : Erdos961.Erdos961Prop k t) :
    Erdos961.f k ≤ t := by
  unfold Erdos961.f
  split
  · apply Nat.find_min'
    exact ht
  · contradiction

theorem main : H1 → H2 → H3 → type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  intro hH1 hH2 hH3
  rcases Filter.eventually_atTop.mp hH2 with ⟨M0, hM0⟩
  rcases Filter.eventually_atTop.mp hH3 with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp log_pow_99_le_self_eventually with ⟨K2, hK2⟩
  refine Filter.eventually_atTop.mpr ⟨K1 + K2 + M0 + 2, ?_⟩
  intro k hk
  have hk_K1 : K1 ≤ k := by omega
  have hk_K2 : K2 ≤ k := by omega
  have hk_M0 : M0 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  rcases hK2 k hk_K2 with ⟨hlog100, h100log_le, hlog99_le⟩
  have hpi_ub : (Nat.primeCounting k : ℝ) ≤ (21 : ℝ) / 20 * (k : ℝ) / Real.log (k : ℝ) :=
    hK1 k hk_K1
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := (k : ℝ) / Real.log (k : ℝ)
  have hq_pos : 0 < q := div_pos hk_real_pos hlog_pos
  have hq_ge_100 : 100 ≤ q := by
    dsimp [q]
    exact (le_div_iff₀ hlog_pos).mpr h100log_le
  let t : ℕ := Nat.floor ((297 : ℝ) / 100 * q)
  have ht_arg_nonneg : 0 ≤ (297 : ℝ) / 100 * q := by linarith
  have ht_upper_297 : (t : ℝ) ≤ (297 : ℝ) / 100 * q := Nat.floor_le ht_arg_nonneg
  have ht_lt_3q : (t : ℝ) < 3 * (k : ℝ) / Real.log (k : ℝ) := by
    have h3 : (297 : ℝ) / 100 * q < 3 * q := by linarith
    have hrew : 3 * q = 3 * (k : ℝ) / Real.log (k : ℝ) := by
      dsimp [q]
      ring
    linarith
  have ht_lower_296 : (296 : ℝ) / 100 * q < (t : ℝ) := by
    have hfl : (297 : ℝ) / 100 * q < (t : ℝ) + 1 := Nat.lt_floor_add_one ((297 : ℝ) / 100 * q)
    linarith
  have ht0 : 0 < t := by
    have ht_real_pos : (0 : ℝ) < (t : ℝ) := by linarith
    exact Nat.cast_pos.mp ht_real_pos
  have htk : t ≤ k := by
    have hq_le_k3 : 3 * q ≤ (k : ℝ) := by
      have hrew3 : 3 * q = (3 * (k : ℝ)) / Real.log (k : ℝ) := by
        dsimp [q]
        ring
      rw [hrew3]
      exact (div_le_iff₀ hlog_pos).mpr (by nlinarith)
    have ht_le_k_real : (t : ℝ) ≤ (k : ℝ) := by linarith
    exact Nat.cast_le.mp ht_le_k_real
  have hk98_le_t99 : k ^ 98 ≤ t ^ 99 := by
    have hq_le_t : q ≤ (t : ℝ) := by linarith
    have hk_le_tlog : (k : ℝ) ≤ (t : ℝ) * Real.log (k : ℝ) := by
      have h1 : (k : ℝ) / Real.log (k : ℝ) ≤ (t : ℝ) := hq_le_t
      exact (div_le_iff₀ hlog_pos).mp h1
    have hk99_le : (k : ℝ) ^ 99 ≤ (t : ℝ) ^ 99 * (k : ℝ) := by
      calc
        (k : ℝ) ^ 99 ≤ ((t : ℝ) * Real.log (k : ℝ)) ^ 99 :=
          real_pow_le_pow_left (le_of_lt hk_real_pos) hk_le_tlog 99
        _ = (t : ℝ) ^ 99 * Real.log (k : ℝ) ^ 99 := mul_pow (t : ℝ) (Real.log (k : ℝ)) 99
        _ ≤ (t : ℝ) ^ 99 * (k : ℝ) := by
          have ht99_nonneg : (0 : ℝ) ≤ (t : ℝ) ^ 99 := pow_nonneg (Nat.cast_nonneg t) 99
          nlinarith
    have hk98_real : (k : ℝ) ^ 98 ≤ (t : ℝ) ^ 99 := by
      have hsplit : (k : ℝ) ^ 99 = (k : ℝ) ^ 98 * (k : ℝ) := pow_succ (k : ℝ) 98
      rw [hsplit] at hk99_le
      nlinarith
    have hcast : ((k ^ 98 : ℕ) : ℝ) ≤ ((t ^ 99 : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow] using hk98_real
    exact Nat.cast_le.mp hcast
  have hprop : Erdos961.Erdos961Prop k t := by
    intro m hm
    let u : ℕ := m - 1
    have hu1 : u + 1 = m := by omega
    by_cases hbig : k ^ 14 ≤ (u + t) ^ 9
    · by_contra hnone
      have hall : ∀ i ∈ Set.Ico (u + 1) (u + 1 + t), i ∈ Nat.smoothNumbers (k + 1) := by
        intro i hi
        by_contra hns
        apply hnone
        refine ⟨i, ?_, hns⟩
        rw [← hu1]
        exact hi
      have h5t_nat : 5 * t ≤ 14 * Nat.primeCounting k :=
        large_u_exponent_bound hH1 hk2 ht0 htk hbig hall
      have h5t_cast : ((5 * t : ℕ) : ℝ) ≤ ((14 * Nat.primeCounting k : ℕ) : ℝ) :=
        Nat.cast_le.mpr h5t_nat
      rw [Nat.cast_mul, Nat.cast_mul] at h5t_cast
      have h5_eq : ((5 : ℕ) : ℝ) = 5 := by norm_num
      have h14_eq : ((14 : ℕ) : ℝ) = 14 := by norm_num
      rw [h5_eq, h14_eq] at h5t_cast
      have hpi_q : (Nat.primeCounting k : ℝ) ≤ (21 : ℝ) / 20 * q := by
        have hrew : (21 : ℝ) / 20 * (k : ℝ) / Real.log (k : ℝ) = (21 : ℝ) / 20 * q := by
          dsimp [q]
          ring
        linarith
      linarith
    · have hm_le_ut : m ≤ u + t := by omega
      have hm9_lt : m ^ 9 < k ^ 14 := by
        have h1 : m ^ 9 ≤ (u + t) ^ 9 := pow_le_pow_left_nat hm_le_ut 9
        omega
      have hm_M0 : M0 ≤ m := by omega
      rcases hM0 m hm_M0 with ⟨p, hp, hmp, hgap⟩
      have hgap99 : (p - m) ^ 99 < t ^ 99 := by
        calc
          (p - m) ^ 99 = ((p - m) ^ 11) ^ 9 := Nat.pow_mul (p - m) 11 9
          _ ≤ (m ^ 7) ^ 9 := pow_le_pow_left_nat hgap 9
          _ = m ^ (7 * 9) := (Nat.pow_mul m 7 9).symm
          _ = m ^ (9 * 7) := by rfl
          _ = (m ^ 9) ^ 7 := Nat.pow_mul m 9 7
          _ < (k ^ 14) ^ 7 := pow_lt_pow_left_nat hm9_lt (by decide)
          _ = k ^ 98 := (Nat.pow_mul k 14 7).symm
          _ ≤ t ^ 99 := hk98_le_t99
      have hpm_lt : p - m < t := by
        by_cases hlt : p - m < t
        · exact hlt
        · exfalso
          have hge : t ≤ p - m := by omega
          have hpow_ge : t ^ 99 ≤ (p - m) ^ 99 := pow_le_pow_left_nat hge 99
          omega
      refine ⟨p, ⟨hmp, by omega⟩, ?_⟩
      intro hpsmooth
      have hplt : p < k + 1 :=
        (Nat.mem_smoothNumbers'.mp hpsmooth) p hp (Nat.dvd_refl p)
      omega
  have hfle : Erdos961.f k ≤ t := f_le_of_erdos961Prop (by omega) hprop
  have hfle_real : (Erdos961.f k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hfle
  exact lt_of_le_of_lt hfle_real ht_lt_3q

end OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1
