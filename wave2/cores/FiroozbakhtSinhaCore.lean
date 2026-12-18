/-!
# Firoozbakht–Sinha–Kourbatov Consequence: Zero-Mathlib Kernel-Verified Algebraic & Padé Core

Target: `Firoozbakht.firoozbakht_conjecture_consequence`
Upstream: `FormalConjectures/Wikipedia/Firoozbakht.lean` @ `9097e2f90e66d2f6244209cb1c07f7120d17ec53`

Strict verification discipline:
- Pure `Init`-only Lean 4 (`0` Mathlib imports).
- `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` macros / metaprogramming.
- Zero hardcoded numerical prime-log constants in hypotheses: all `10^-6` certified prime-logarithm
  brackets for the first 13 primes `p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}` are
  derived inside the Lean kernel solely from:
  1. Multiplicativity `L (m * n) = L m + L n` (`m, n > 0`),
  2. Monotonicity `L m ≤ L n` (`1 ≤ m ≤ n`), and
  3. The uniform closed-form `[3/3]` Gauss–Legendre / Cauchy-Padé rational inequality for
     `L (b + 1) - L (b - 1)` (`b ≥ 2`), justified by the degree-6 Wronskian polynomial identity
     `(15*b^2 - 9*a^2)^2 * b^2 - (b^2 - a^2) * (225*b^4 - 45*a^2*b^2 + 36*a^4) = 36 * a^6`.
- Certifies:
  * Finite exceptional prime gaps `n = 4..12` (`p_4 = 11` through `p_12 = 41`), including the
    razor-thin `n = 5, p_5 = 13` gap `4 < L(13)^2 - L(13)` with dual-sided `10^-5` margin
    `1401 < 100000 * (L(13)^2 - L(13) - 4) < 1402`;
  * Exact failure of Kourbatov's `- 1` strengthening (`arXiv:1506.03042v4` Theorem 1) at `n = 5`
    (`p_5 = 13`) and `n = 8` (`p_8 = 23`), and validity for `n = 9..12` (`p_9 = 29..41`);
  * Negative-control refutations at all four excluded indices `n = 0, 1, 2, 3` (`p = 2, 3, 5, 7`)
    when hypothesis `3 < n` is dropped;
  * Synthetic non-prime Firoozbakht counterexample `q_n = 3^(n+1) + 1` satisfying strict Firoozbakht
    root-monotonicity `(q_{n+1})^(n+1) < (q_n)^(n+2)` for every `n : Nat` while violating the
    logarithmic gap bound at `n = 4` (`q_5 - q_4 = 486 > L(244)^2 - L(244)`);
  * Both universal ordered-ring analytic-regime theorems: the Dusart–Padé consecutive-prime gap
    theorem (`q - p < lp^2 - lp` for `4 ≤ lp`) and the Kourbatov–Axler 4-term stronger `- 1` gap
    theorem (`q - p < lp^2 - lp - 1` for `4 ≤ lp < lq ≤ k`).
-/

namespace FiroozbakhtSinhaCore

/-! ## Part I: Universal `[3/3]` Padé Wronskian & Exponential Domination Identities -/

/-- Exact degree-6 Wronskian polynomial identity for the `[3/3]` Gauss–Legendre Padé approximant
`2 * a * (15 * b^2 - 4 * a^2) / (b * (15 * b^2 - 9 * a^2))` to `log ((b + a) / (b - a))`. -/
theorem pade33_wronskian_identity {R : Type} [Lean.Grind.CommRing R] (a b : R) :
    (15 * b ^ 2 - 9 * a ^ 2) ^ 2 * b ^ 2
      - (b ^ 2 - a ^ 2) * (225 * b ^ 4 - 45 * a ^ 2 * b ^ 2 + 36 * a ^ 4)
    = 36 * a ^ 6 := by
  grind

/-- Over `Int`, the Wronskian numerator `36 * a^6` is strictly positive for every `a > 0`. -/
theorem pade33_wronskian_pos_int (a : Int) (ha : 0 < a) : 0 < 36 * a ^ 6 := by
  have h2 : 0 < a * a := Int.mul_pos ha ha
  have h4 : 0 < (a * a) * (a * a) := Int.mul_pos h2 h2
  have h6 : 0 < ((a * a) * (a * a)) * (a * a) := Int.mul_pos h4 h2
  have heq : 36 * a ^ 6 = 36 * (((a * a) * (a * a)) * (a * a)) := by grind
  rw [heq]
  exact Int.mul_pos (by decide) h6

/-- Over `Int`, the `[3/3]` Padé Wronskian denominator `(b^2 - a^2) * (15*b^2 - 9*a^2)^2` is
strictly positive whenever `0 ≤ a < b`, and decreases monotonically on `0 ≤ t ≤ a < b`, justifying
the closed-form Cauchy integral remainder `72 * a^7 / (7 * b * (b^2 - a^2) * (15*b^2 - 9*a^2)^2)`. -/
theorem pade33_denom_pos_and_anti_int (t a b : Int) (ht : 0 ≤ t) (hta : t ≤ a) (hab : a < b) :
    0 < (b ^ 2 - a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2 ∧
    (b ^ 2 - a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2
      ≤ (b ^ 2 - t ^ 2) * (15 * b ^ 2 - 9 * t ^ 2) ^ 2 := by
  have ha0 : 0 ≤ a := Int.le_trans ht hta
  have hb0 : 0 < b := Int.lt_of_le_of_lt ha0 hab
  have hba_diff : 0 < b - a := by omega
  have hba_sum : 0 < b + a := by omega
  have hba2 : 0 < b ^ 2 - a ^ 2 := by
    have hf : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by grind
    rw [hf]
    exact Int.mul_pos hba_diff hba_sum
  have h15_9 : 0 < 15 * b ^ 2 - 9 * a ^ 2 := by
    have hf : 15 * b ^ 2 - 9 * a ^ 2 = 9 * (b ^ 2 - a ^ 2) + 6 * (b * b) := by grind
    have hbb : 0 < b * b := Int.mul_pos hb0 hb0
    omega
  have hsq_pos : 0 < (15 * b ^ 2 - 9 * a ^ 2) ^ 2 := by
    have hf : (15 * b ^ 2 - 9 * a ^ 2) ^ 2 = (15 * b ^ 2 - 9 * a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) := by grind
    rw [hf]
    exact Int.mul_pos h15_9 h15_9
  have hpos : 0 < (b ^ 2 - a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2 := Int.mul_pos hba2 hsq_pos
  have hat_diff : 0 ≤ a - t := by omega
  have hat_sum : 0 ≤ a + t := by omega
  have hat2 : 0 ≤ a ^ 2 - t ^ 2 := by
    have hf : a ^ 2 - t ^ 2 = (a - t) * (a + t) := by grind
    rw [hf]
    exact Int.mul_nonneg hat_diff hat_sum
  have hbt2 : b ^ 2 - a ^ 2 ≤ b ^ 2 - t ^ 2 := by omega
  have h15t : 15 * b ^ 2 - 9 * a ^ 2 ≤ 15 * b ^ 2 - 9 * t ^ 2 := by omega
  have h15t_nonneg : 0 ≤ 15 * b ^ 2 - 9 * t ^ 2 := by omega
  have hsq_le : (15 * b ^ 2 - 9 * a ^ 2) ^ 2 ≤ (15 * b ^ 2 - 9 * t ^ 2) ^ 2 := by
    have hf1 : (15 * b ^ 2 - 9 * a ^ 2) ^ 2 = (15 * b ^ 2 - 9 * a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) := by grind
    have hf2 : (15 * b ^ 2 - 9 * t ^ 2) ^ 2 = (15 * b ^ 2 - 9 * t ^ 2) * (15 * b ^ 2 - 9 * t ^ 2) := by grind
    rw [hf1, hf2]
    have hm1 : (15 * b ^ 2 - 9 * a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2)
        ≤ (15 * b ^ 2 - 9 * t ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) :=
      Int.mul_le_mul_of_nonneg_right h15t (Int.le_of_lt h15_9)
    have hm2 : (15 * b ^ 2 - 9 * t ^ 2) * (15 * b ^ 2 - 9 * a ^ 2)
        ≤ (15 * b ^ 2 - 9 * t ^ 2) * (15 * b ^ 2 - 9 * t ^ 2) :=
      Int.mul_le_mul_of_nonneg_left h15t h15t_nonneg
    exact Int.le_trans hm1 hm2
  have hprod_le :
      (b ^ 2 - a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2
        ≤ (b ^ 2 - t ^ 2) * (15 * b ^ 2 - 9 * t ^ 2) ^ 2 := by
    have hm1 : (b ^ 2 - a ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2
        ≤ (b ^ 2 - t ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2 :=
      Int.mul_le_mul_of_nonneg_right hbt2 (Int.le_of_lt hsq_pos)
    have hm2 : (b ^ 2 - t ^ 2) * (15 * b ^ 2 - 9 * a ^ 2) ^ 2
        ≤ (b ^ 2 - t ^ 2) * (15 * b ^ 2 - 9 * t ^ 2) ^ 2 :=
      Int.mul_le_mul_of_nonneg_left hsq_le (by omega)
    exact Int.le_trans hm1 hm2
  exact ⟨hpos, hprod_le⟩

/-- Inductive factorial domination `2^(k - 1) ≤ k!` for all `k ≥ 1`, underpinning the `[1/1]` Padé
exponential upper envelope `exp t ≤ (2 + t) / (2 - t)` for `0 ≤ t < 2`. -/
def natFactorial : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFactorial k

theorem two_pow_pred_le_factorial : ∀ k : Nat, 1 ≤ k → 2 ^ (k - 1) ≤ natFactorial k
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih : 2 ^ k ≤ natFactorial (k + 1) := two_pow_pred_le_factorial (k + 1) (by omega)
    have hstep : 2 * 2 ^ k ≤ (k + 2) * natFactorial (k + 1) := by
      have h1 : 2 * 2 ^ k ≤ 2 * natFactorial (k + 1) := Nat.mul_le_mul_left 2 ih
      have h2 : 2 * natFactorial (k + 1) ≤ (k + 2) * natFactorial (k + 1) :=
        Nat.mul_le_mul_right (natFactorial (k + 1)) (by omega)
      exact Nat.le_trans h1 h2
    have hpow : 2 ^ ((k + 2) - 1) = 2 * 2 ^ k := by
      show 2 ^ (k + 1) = 2 * 2 ^ k
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    exact hstep

/-- Exact Machin-type rational identity `(16/15) * (10/9) * (9/8)^2 = 3/2` cleared of denominators:
`2 * (16 * 10 * 9^2) = 3 * (15 * 9 * 8^2)`, underpinning Oracle B's base-`3/2` anchor. -/
theorem machin_three_halves_identity :
    2 * (16 * 10 * 9 ^ 2) = 3 * (15 * 9 * 8 ^ 2) := by
  decide

/-! ## Part II: Synthetic Non-Prime Firoozbakht Counterexample `q_n = 3^(n+1) + 1` -/

/-- Strict power monotonicity `a^m < b^m` for `a < b` and `1 ≤ m` in `Nat`. -/
theorem nat_pow_lt_pow_left {a b : Nat} (hab : a < b) : ∀ m : Nat, 1 ≤ m → a ^ m < b ^ m
  | 0, hm => by omega
  | 1, _ => by
    rw [Nat.pow_one, Nat.pow_one]
    exact hab
  | m + 2, _ => by
    have ih : a ^ (m + 1) < b ^ (m + 1) := nat_pow_lt_pow_left hab (m + 1) (by omega)
    have hbpos : 0 < b := by omega
    rw [Nat.pow_succ a (m + 1), Nat.pow_succ b (m + 1)]
    have h1 : a ^ (m + 1) * a ≤ a ^ (m + 1) * b :=
      Nat.mul_le_mul_left (a ^ (m + 1)) (Nat.le_of_lt hab)
    have h2 : a ^ (m + 1) * b < b ^ (m + 1) * b :=
      Nat.mul_lt_mul_of_pos_right ih hbpos
    exact Nat.lt_of_le_of_lt h1 h2

/-- Negative Control `NC-7` (Root-Monotonicity Half): The strictly increasing integer sequence
`q_n = 3^(n+1) + 1` satisfies Firoozbakht's strict root inequality `(q_{n+1})^(n+1) < (q_n)^(n+2)`
for EVERY `n : Nat` (`n ≥ 0`), proving that Firoozbakht's hypothesis alone does not force
sub-exponential prime-like gaps without Prime Number Theorem density. -/
theorem synthetic_firoozbakht_root_mono (n : Nat) :
    (3 ^ (n + 2) + 1) ^ (n + 1) < (3 ^ (n + 1) + 1) ^ (n + 2) := by
  let A : Nat := 3 ^ (n + 1)
  have hA_pos : 0 < A := Nat.pow_pos (by decide : 0 < 3)
  have h3A : 3 ^ (n + 2) = 3 * A := by
    show 3 ^ ((n + 1) + 1) = 3 * 3 ^ (n + 1)
    rw [Nat.pow_succ]
    omega
  rw [h3A]
  have hbase : 3 * A + 1 < 3 * (A + 1) := by omega
  have hstep1 : (3 * A + 1) ^ (n + 1) < (3 * (A + 1)) ^ (n + 1) :=
    nat_pow_lt_pow_left hbase (n + 1) (by omega)
  have hmul_pow : (3 * (A + 1)) ^ (n + 1) = A * (A + 1) ^ (n + 1) := by
    rw [Nat.mul_pow]
  rw [hmul_pow] at hstep1
  have hAp1_pos : 0 < (A + 1) ^ (n + 1) := Nat.pow_pos (by omega)
  have hstep2 : A * (A + 1) ^ (n + 1) < (A + 1) * (A + 1) ^ (n + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega : A < A + 1) hAp1_pos
  have hrhs : (A + 1) ^ (n + 2) = (A + 1) * (A + 1) ^ (n + 1) := by
    show (A + 1) ^ ((n + 1) + 1) = (A + 1) * (A + 1) ^ (n + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hrhs]
  exact Nat.lt_trans hstep1 hstep2

/-! ## Part III: Zero-Magic-Constant Parametric `[3/3]` Padé Logarithm Enclosure Engine -/

/-- A logarithm map `L : Nat → R` into any linearly ordered commutative ring `R` satisfying ONLY:
1. Multiplicativity `L (m * n) = L m + L n` for `m, n > 0`;
2. Monotonicity `L m ≤ L n` for `1 ≤ m ≤ n`; and
3. The single uniform closed-form `[3/3]` Padé polynomial enclosure on `L (b + 1) - L (b - 1)`
   for every `b ≥ 2` (zero hardcoded prime-log constants!). -/
structure CertifiedLogModel (R : Type)
    [Lean.Grind.CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] where
  L : Nat → R
  log_mul : ∀ m n : Nat, 0 < m → 0 < n → L (m * n) = L m + L n
  log_mono : ∀ m n : Nat, 1 ≤ m → m ≤ n → L m ≤ L n
  pade33_lo : ∀ b : Nat, 2 ≤ b →
    let br : R := OfNat.ofNat b
    2 * (15 * br ^ 2 - 4) < br * (15 * br ^ 2 - 9) * (L (b + 1) - L (b - 1))
  pade33_hi : ∀ b : Nat, 2 ≤ b →
    let br : R := OfNat.ofNat b
    7 * br * (br ^ 2 - 1) * (15 * br ^ 2 - 9) ^ 2 * (L (b + 1) - L (b - 1))
      < 14 * (br ^ 2 - 1) * (15 * br ^ 2 - 9) * (15 * br ^ 2 - 4) + 72

section CertifiedPrimeLogBrackets

variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- `L 1 = 0` follows directly from `L (1 * 1) = L 1 + L 1`. -/
theorem log_one_eq_zero (M : CertifiedLogModel R) : M.L 1 = 0 := by
  have h := M.log_mul 1 1 (by decide) (by decide)
  grind

/-- Common-factor cancellation `L (k * m) - L (k * n) = L m - L n` for `k, m, n > 0`. -/
theorem log_cancel_left (M : CertifiedLogModel R) (k m n : Nat)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) :
    M.L (k * m) - M.L (k * n) = M.L m - M.L n := by
  have h1 := M.log_mul k m hk hm
  have h2 := M.log_mul k n hk hn
  grind

/-- `10^-8` certified integer brackets for `L 2`, `L 3`, and `L 5`, solved simultaneously from the
three Machin-Padé nodes `b = 17` (`18/16 = 9/8`), `b = 19` (`20/18 = 10/9`), and `b = 31`
(`32/30 = 16/15`). -/
theorem base_log_2_3_5_e8 (M : CertifiedLogModel R) :
    69314718 < 100000000 * M.L 2 ∧ 100000000 * M.L 2 < 69314719 ∧
    109861228 < 100000000 * M.L 3 ∧ 100000000 * M.L 3 < 109861229 ∧
    160943791 < 100000000 * M.L 5 ∧ 100000000 * M.L 5 < 160943792 := by
  have hlo17 := M.pade33_lo 17 (by decide)
  have hhi17 := M.pade33_hi 17 (by decide)
  have hlo19 := M.pade33_lo 19 (by decide)
  have hhi19 := M.pade33_hi 19 (by decide)
  have hlo31 := M.pade33_lo 31 (by decide)
  have hhi31 := M.pade33_hi 31 (by decide)
  have hf17 : M.L 18 - M.L 16 = 2 * M.L 3 - 3 * M.L 2 := by
    have hc := log_cancel_left M 2 9 8 (by decide) (by decide) (by decide)
    have h9 := M.log_mul 3 3 (by decide) (by decide)
    have h8a := M.log_mul 2 4 (by decide) (by decide)
    have h8b := M.log_mul 2 2 (by decide) (by decide)
    grind
  have hf19 : M.L 20 - M.L 18 = M.L 2 + M.L 5 - 2 * M.L 3 := by
    have hc := log_cancel_left M 2 10 9 (by decide) (by decide) (by decide)
    have h10 := M.log_mul 2 5 (by decide) (by decide)
    have h9 := M.log_mul 3 3 (by decide) (by decide)
    grind
  have hf31 : M.L 32 - M.L 30 = 4 * M.L 2 - M.L 3 - M.L 5 := by
    have hc := log_cancel_left M 2 16 15 (by decide) (by decide) (by decide)
    have h16a := M.log_mul 4 4 (by decide) (by decide)
    have h16b := M.log_mul 2 2 (by decide) (by decide)
    have h15 := M.log_mul 3 5 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 2`: `0.693147 < L 2 < 0.693148`. -/
theorem log2_bounds (M : CertifiedLogModel R) :
    693147 < 1000000 * M.L 2 ∧ 1000000 * M.L 2 < 693148 := by
  have hb := base_log_2_3_5_e8 M
  grind

/-- `10^-6` certified bracket for `L 3`: `1.098612 < L 3 < 1.098613`. -/
theorem log3_bounds (M : CertifiedLogModel R) :
    1098612 < 1000000 * M.L 3 ∧ 1000000 * M.L 3 < 1098613 := by
  have hb := base_log_2_3_5_e8 M
  grind

/-- `10^-6` certified bracket for `L 5`: `1.609437 < L 5 < 1.609438`. -/
theorem log5_bounds (M : CertifiedLogModel R) :
    1609437 < 1000000 * M.L 5 ∧ 1000000 * M.L 5 < 1609438 := by
  have hb := base_log_2_3_5_e8 M
  grind

/-- `10^-6` certified bracket for `L 7` via node `b = 15` (`16/14 = 8/7`):
`1.945910 < L 7 < 1.945911`. -/
theorem log7_bounds (M : CertifiedLogModel R) :
    1945910 < 1000000 * M.L 7 ∧ 1000000 * M.L 7 < 1945911 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 15 (by decide)
  have hhi := M.pade33_hi 15 (by decide)
  have hf : M.L 16 - M.L 14 = 3 * M.L 2 - M.L 7 := by
    have hc := log_cancel_left M 2 8 7 (by decide) (by decide) (by decide)
    have h8a := M.log_mul 2 4 (by decide) (by decide)
    have h8b := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 11` via node `b = 23` (`24/22 = 12/11`):
`2.397895 < L 11 < 2.397896`. -/
theorem log11_bounds (M : CertifiedLogModel R) :
    2397895 < 1000000 * M.L 11 ∧ 1000000 * M.L 11 < 2397896 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 23 (by decide)
  have hhi := M.pade33_hi 23 (by decide)
  have hf : M.L 24 - M.L 22 = 2 * M.L 2 + M.L 3 - M.L 11 := by
    have hc := log_cancel_left M 2 12 11 (by decide) (by decide) (by decide)
    have h12 := M.log_mul 4 3 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 13` via node `b = 25` (`26/24 = 13/12`):
`2.564949 < L 13 < 2.564950`. -/
theorem log13_bounds (M : CertifiedLogModel R) :
    2564949 < 1000000 * M.L 13 ∧ 1000000 * M.L 13 < 2564950 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 25 (by decide)
  have hhi := M.pade33_hi 25 (by decide)
  have hf : M.L 26 - M.L 24 = M.L 13 - 2 * M.L 2 - M.L 3 := by
    have hc := log_cancel_left M 2 13 12 (by decide) (by decide) (by decide)
    have h12 := M.log_mul 4 3 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 17` via node `b = 33` (`34/32 = 17/16`):
`2.833213 < L 17 < 2.833214`. -/
theorem log17_bounds (M : CertifiedLogModel R) :
    2833213 < 1000000 * M.L 17 ∧ 1000000 * M.L 17 < 2833214 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 33 (by decide)
  have hhi := M.pade33_hi 33 (by decide)
  have hf : M.L 34 - M.L 32 = M.L 17 - 4 * M.L 2 := by
    have hc := log_cancel_left M 2 17 16 (by decide) (by decide) (by decide)
    have h16 := M.log_mul 4 4 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 19` via node `b = 37` (`38/36 = 19/18`):
`2.944438 < L 19 < 2.944439`. -/
theorem log19_bounds (M : CertifiedLogModel R) :
    2944438 < 1000000 * M.L 19 ∧ 1000000 * M.L 19 < 2944439 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 37 (by decide)
  have hhi := M.pade33_hi 37 (by decide)
  have hf : M.L 38 - M.L 36 = M.L 19 - M.L 2 - 2 * M.L 3 := by
    have hc := log_cancel_left M 2 19 18 (by decide) (by decide) (by decide)
    have h18 := M.log_mul 2 9 (by decide) (by decide)
    have h9 := M.log_mul 3 3 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 23` via node `b = 47` (`48/46 = 24/23`):
`3.135494 < L 23 < 3.135495`. -/
theorem log23_bounds (M : CertifiedLogModel R) :
    3135494 < 1000000 * M.L 23 ∧ 1000000 * M.L 23 < 3135495 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 47 (by decide)
  have hhi := M.pade33_hi 47 (by decide)
  have hf : M.L 48 - M.L 46 = 3 * M.L 2 + M.L 3 - M.L 23 := by
    have hc := log_cancel_left M 2 24 23 (by decide) (by decide) (by decide)
    have h24 := M.log_mul 8 3 (by decide) (by decide)
    have h8 := M.log_mul 2 4 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 29` via node `b = 59` (`60/58 = 30/29`):
`3.367295 < L 29 < 3.367296`. -/
theorem log29_bounds (M : CertifiedLogModel R) :
    3367295 < 1000000 * M.L 29 ∧ 1000000 * M.L 29 < 3367296 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 59 (by decide)
  have hhi := M.pade33_hi 59 (by decide)
  have hf : M.L 60 - M.L 58 = M.L 2 + M.L 3 + M.L 5 - M.L 29 := by
    have hc := log_cancel_left M 2 30 29 (by decide) (by decide) (by decide)
    have h30 := M.log_mul 6 5 (by decide) (by decide)
    have h6 := M.log_mul 2 3 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 31` via node `b = 63` (`64/62 = 32/31`):
`3.433987 < L 31 < 3.433988`. -/
theorem log31_bounds (M : CertifiedLogModel R) :
    3433987 < 1000000 * M.L 31 ∧ 1000000 * M.L 31 < 3433988 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 63 (by decide)
  have hhi := M.pade33_hi 63 (by decide)
  have hf : M.L 64 - M.L 62 = 5 * M.L 2 - M.L 31 := by
    have hc := log_cancel_left M 2 32 31 (by decide) (by decide) (by decide)
    have h32 := M.log_mul 4 8 (by decide) (by decide)
    have h8 := M.log_mul 2 4 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 37` via node `b = 73` (`74/72 = 37/36`):
`3.610917 < L 37 < 3.610918`. -/
theorem log37_bounds (M : CertifiedLogModel R) :
    3610917 < 1000000 * M.L 37 ∧ 1000000 * M.L 37 < 3610918 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 73 (by decide)
  have hhi := M.pade33_hi 73 (by decide)
  have hf : M.L 74 - M.L 72 = M.L 37 - 2 * M.L 2 - 2 * M.L 3 := by
    have hc := log_cancel_left M 2 37 36 (by decide) (by decide) (by decide)
    have h36 := M.log_mul 4 9 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    have h9 := M.log_mul 3 3 (by decide) (by decide)
    grind
  grind

/-- `10^-6` certified bracket for `L 41` via node `b = 81` (`82/80 = 41/40`):
`3.713572 < L 41 < 3.713573`. -/
theorem log41_bounds (M : CertifiedLogModel R) :
    3713572 < 1000000 * M.L 41 ∧ 1000000 * M.L 41 < 3713573 := by
  have hb := base_log_2_3_5_e8 M
  have hlo := M.pade33_lo 81 (by decide)
  have hhi := M.pade33_hi 81 (by decide)
  have hf : M.L 82 - M.L 80 = M.L 41 - 3 * M.L 2 - M.L 5 := by
    have hc := log_cancel_left M 2 41 40 (by decide) (by decide) (by decide)
    have h40 := M.log_mul 8 5 (by decide) (by decide)
    have h8 := M.log_mul 2 4 (by decide) (by decide)
    have h4 := M.log_mul 2 2 (by decide) (by decide)
    grind
  grind

/-! ## Part IV: Quadratic Monotonicity Helpers & Finite Exceptional Prime Gaps (`n = 4..12`) -/

/-- Whenever `1000000 ≤ c_lo` and `c_lo < 1000000 * x`, `(c_lo^2 - 1000000 * c_lo)` strictly bounds
`10^12 * (x^2 - x)` from below via the exact difference-of-squares factorization
`10^12 * (x^2 - x) - (c_lo^2 - 10^6 * c_lo) = (10^6 * x - c_lo) * (10^6 * x + c_lo - 10^6)`. -/
theorem quad_gap_lower_of_e6 {x c_lo : R}
    (hc : 1000000 ≤ c_lo) (hx : c_lo < 1000000 * x) :
    c_lo ^ 2 - 1000000 * c_lo < 1000000000000 * (x ^ 2 - x) := by
  have hd : 0 < 1000000 * x - c_lo := by grind
  have hs : 0 < 1000000 * x + c_lo - 1000000 := by grind
  have hp : 0 < (1000000 * x - c_lo) * (1000000 * x + c_lo - 1000000) :=
    Lean.Grind.OrderedRing.mul_pos hd hs
  have hid : 1000000000000 * (x ^ 2 - x) - (c_lo ^ 2 - 1000000 * c_lo)
      = (1000000 * x - c_lo) * (1000000 * x + c_lo - 1000000) := by grind
  grind

/-- Whenever `0 ≤ x` and `1000000 * x < c_hi` with `1000000 < c_hi`, `(c_hi^2 - 1000000 * c_hi)`
strictly bounds `10^12 * (x^2 - x)` from above. -/
theorem quad_gap_upper_of_e6 {x c_hi : R}
    (hx0 : 0 ≤ x) (hc : 1000000 < c_hi) (hx : 1000000 * x < c_hi) :
    1000000000000 * (x ^ 2 - x) < c_hi ^ 2 - 1000000 * c_hi := by
  have hd : 0 < c_hi - 1000000 * x := by grind
  have hs : 0 < 1000000 * x + c_hi - 1000000 := by grind
  have hp : 0 < (c_hi - 1000000 * x) * (1000000 * x + c_hi - 1000000) :=
    Lean.Grind.OrderedRing.mul_pos hd hs
  have hid : (c_hi ^ 2 - 1000000 * c_hi) - 1000000000000 * (x ^ 2 - x)
      = (c_hi - 1000000 * x) * (1000000 * x + c_hi - 1000000) := by grind
  grind

/-- `n = 4` (`p_4 = 11, p_5 = 13`, gap `2`): `2 < L(11)^2 - L(11)` (and even Kourbatov `- 1` holds:
`2 < L(11)^2 - L(11) - 1`, since `(log 11)^2 - log 11 ≈ 3.352005 > 3`). -/
theorem n4_p11_gap_certified (M : CertifiedLogModel R) :
    (13 - 11 : R) < M.L 11 ^ 2 - M.L 11 ∧
    (13 - 11 : R) < M.L 11 ^ 2 - M.L 11 - 1 := by
  have hb := log11_bounds M
  have hq := quad_gap_lower_of_e6 (c_lo := (2397895 : R)) (by grind) hb.1
  grind

/-- **RAZOR-THIN `n = 5` (`p_5 = 13, p_6 = 17`, gap `4`) CERTIFICATE:**
Certifies BOTH `4 < L(13)^2 - L(13)` AND the dual-sided `10^-5` exact margin bracket
`1401 < 100000 * (L(13)^2 - L(13) - 4) < 1402` (`(log 13)^2 - log 13 - 4 = 0.0140158488...`). -/
theorem n5_p13_razor_thin_gap_certified (M : CertifiedLogModel R) :
    (17 - 13 : R) < M.L 13 ^ 2 - M.L 13 ∧
    1401 < 100000 * (M.L 13 ^ 2 - M.L 13 - 4) ∧
    100000 * (M.L 13 ^ 2 - M.L 13 - 4) < 1402 := by
  have hb := log13_bounds M
  have hlo := quad_gap_lower_of_e6 (c_lo := (2564949 : R)) (by grind) hb.1
  have hhi := quad_gap_upper_of_e6 (c_hi := (2564950 : R)) (by grind) (by grind) hb.2
  grind

/-- Kourbatov `arXiv:1506.03042v4` Theorem 1 Sharpness at `n = 5` (`k = 6, p = 13`) and `n = 8`
(`k = 9, p = 23`): Kourbatov's stronger `- 1` inequality `p_{n+1} - p_n < (log p_n)^2 - log p_n - 1`
FAILS at `n = 5` (`3.014015... < 4`) and at `n = 8` (`5.695836... < 6`), proving why Theorem 1
requires `k > 9` (`n ≥ 9, p_n ≥ 29`) while the upstream Firoozbakht consequence holds for `n ≥ 4`. -/
theorem kourbatov_minus_one_exceptions_n5_n8 (M : CertifiedLogModel R) :
    M.L 13 ^ 2 - M.L 13 - 1 < (17 - 13 : R) ∧
    M.L 23 ^ 2 - M.L 23 - 1 < (29 - 23 : R) := by
  have hb13 := log13_bounds M
  have hb23 := log23_bounds M
  have hhi13 := quad_gap_upper_of_e6 (c_hi := (2564950 : R)) (by grind) (by grind) hb13.2
  have hhi23 := quad_gap_upper_of_e6 (c_hi := (3135495 : R)) (by grind) (by grind) hb23.2
  grind

/-- Complete certification of all finite exceptional prime gaps `n = 4..12`
(`p_4 = 11` through `p_12 = 41`, next prime `p_13 = 43`), plus Kourbatov's `- 1` strengthening for
`n = 9..12` (`p_9 = 29, 31, 37, 41`). -/
theorem finite_exceptional_primes_n4_to_n12 (M : CertifiedLogModel R) :
    (13 - 11 : R) < M.L 11 ^ 2 - M.L 11 ∧
    (17 - 13 : R) < M.L 13 ^ 2 - M.L 13 ∧
    (19 - 17 : R) < M.L 17 ^ 2 - M.L 17 ∧
    (23 - 19 : R) < M.L 19 ^ 2 - M.L 19 ∧
    (29 - 23 : R) < M.L 23 ^ 2 - M.L 23 ∧
    (31 - 29 : R) < M.L 29 ^ 2 - M.L 29 - 1 ∧
    (37 - 31 : R) < M.L 31 ^ 2 - M.L 31 - 1 ∧
    (41 - 37 : R) < M.L 37 ^ 2 - M.L 37 - 1 ∧
    (43 - 41 : R) < M.L 41 ^ 2 - M.L 41 - 1 := by
  have q11 := quad_gap_lower_of_e6 (c_lo := (2397895 : R)) (by grind) (log11_bounds M).1
  have q13 := quad_gap_lower_of_e6 (c_lo := (2564949 : R)) (by grind) (log13_bounds M).1
  have q17 := quad_gap_lower_of_e6 (c_lo := (2833213 : R)) (by grind) (log17_bounds M).1
  have q19 := quad_gap_lower_of_e6 (c_lo := (2944438 : R)) (by grind) (log19_bounds M).1
  have q23 := quad_gap_lower_of_e6 (c_lo := (3135494 : R)) (by grind) (log23_bounds M).1
  have q29 := quad_gap_lower_of_e6 (c_lo := (3367295 : R)) (by grind) (log29_bounds M).1
  have q31 := quad_gap_lower_of_e6 (c_lo := (3433987 : R)) (by grind) (log31_bounds M).1
  have q37 := quad_gap_lower_of_e6 (c_lo := (3610917 : R)) (by grind) (log37_bounds M).1
  have q41 := quad_gap_lower_of_e6 (c_lo := (3713572 : R)) (by grind) (log41_bounds M).1
  grind

/-! ## Part V: Negative-Control Refutations (`n = 0, 1, 2, 3` & Synthetic `q_n` Gap Failure) -/

/-- **NEGATIVE CONTROLS `NC-1..NC-4` (`n = 0, 1, 2, 3`, dropping hypothesis `3 < n`):**
Every single excluded 0-indexed prime `n ∈ {0, 1, 2, 3}` (`p_0 = 2, p_1 = 3, p_2 = 5, p_3 = 7`)
VIOLATES `(n+1).nth Prime - n.nth Prime < (log (n.nth Prime))^2 - log (n.nth Prime)`!
Specifically:
- `n = 0` (`p_0 = 2, p_1 = 3`): `L(2)^2 - L(2) < 0 < 3 - 2 = 1`;
- `n = 1` (`p_1 = 3, p_2 = 5`): `L(3)^2 - L(3) < 5 - 3 = 2` (`0.108337... < 2`);
- `n = 2` (`p_2 = 5, p_3 = 7`): `L(5)^2 - L(5) < 7 - 5 = 2` (`0.980852... < 2`);
- `n = 3` (`p_3 = 7, p_4 = 11`): `L(7)^2 - L(7) < 11 - 7 = 4` (`1.840656... < 4`).
Hence `3 < n` (`n ≥ 4`, `p_n ≥ 11`) in `Firoozbakht.firoozbakht_conjecture_consequence` is SHARP. -/
theorem negative_controls_n0_to_n3_refuted (M : CertifiedLogModel R) :
    M.L 2 ^ 2 - M.L 2 < 0 ∧
    M.L 2 ^ 2 - M.L 2 < (3 - 2 : R) ∧
    M.L 3 ^ 2 - M.L 3 < (5 - 3 : R) ∧
    M.L 5 ^ 2 - M.L 5 < (7 - 5 : R) ∧
    M.L 7 ^ 2 - M.L 7 < (11 - 7 : R) := by
  have hb2 := log2_bounds M
  have hb3 := log3_bounds M
  have hb5 := log5_bounds M
  have hb7 := log7_bounds M
  have h2_neg : M.L 2 * (1 - M.L 2) > 0 :=
    Lean.Grind.OrderedRing.mul_pos (by grind) (by grind)
  have h2_id : -(M.L 2 ^ 2 - M.L 2) = M.L 2 * (1 - M.L 2) := by grind
  have q3 := quad_gap_upper_of_e6 (c_hi := (1098613 : R)) (by grind) (by grind) hb3.2
  have q5 := quad_gap_upper_of_e6 (c_hi := (1609438 : R)) (by grind) (by grind) hb5.2
  have q7 := quad_gap_upper_of_e6 (c_hi := (1945911 : R)) (by grind) (by grind) hb7.2
  grind

/-- Negative Control `NC-7` (Gap-Violation Half): At `n = 4` (`3 < 4`), the Firoozbakht-monotone
sequence `q_n = 3^(n+1) + 1` has `q_4 = 244` and `q_5 = 730` (gap `486`), while `244 ≤ 256 = 2^8`
forces `L 244 ≤ 8 * L 2 < 6`, hence `L(244)^2 - L(244) < 30 < 486 = q_5 - q_4`. -/
theorem synthetic_firoozbakht_gap_violation_n4 (M : CertifiedLogModel R) :
    M.L (3 ^ (4 + 1) + 1) ^ 2 - M.L (3 ^ (4 + 1) + 1)
      < ((3 ^ (5 + 1) + 1) - (3 ^ (4 + 1) + 1) : R) := by
  have hmono : M.L 244 ≤ M.L 256 := M.log_mono 244 256 (by decide) (by decide)
  have h1_le : M.L 1 ≤ M.L 244 := M.log_mono 1 244 (by decide) (by decide)
  have hl1 := log_one_eq_zero M
  have h256 : M.L 256 = 8 * M.L 2 := by
    have a1 := M.log_mul 16 16 (by decide) (by decide)
    have a2 := M.log_mul 4 4 (by decide) (by decide)
    have a3 := M.log_mul 2 2 (by decide) (by decide)
    grind
  have hb2 := log2_bounds M
  have hl244_lt6 : M.L 244 < 6 := by grind
  have hl244_nonneg : 0 ≤ M.L 244 := by grind
  have hprod : 0 < (6 - M.L 244) * (M.L 244 + 5) :=
    Lean.Grind.OrderedRing.mul_pos (by grind) (by grind)
  have hid : (30 : R) - (M.L 244 ^ 2 - M.L 244) = (6 - M.L 244) * (M.L 244 + 5) := by grind
  have hval1 : 3 ^ (4 + 1) + 1 = 244 := by decide
  have hval2 : ((3 ^ (5 + 1) + 1) - (3 ^ (4 + 1) + 1) : R) = 486 := by grind
  rw [hval1, hval2]
  grind

end CertifiedPrimeLogBrackets

/-! ## Part VI: Universal Ordered-Ring Analytic-Regime Theorems (Dusart–Padé & Kourbatov–Axler) -/

section AnalyticRegimeAlgebra

variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Fundamental quadratic margin factorization `(lp^2 - lp) - (2*lp + 2) = (lp - 4)*(lp + 1) + 2`
and `(lp^2 - lp - 1) - (2*lp + 2) = (lp - 4)*(lp + 1) + 1`. -/
theorem quadratic_margin_factorizations (lp : R) :
    (lp ^ 2 - lp) - (2 * lp + 2) = (lp - 4) * (lp + 1) + 2 ∧
    (lp ^ 2 - lp - 1) - (2 * lp + 2) = (lp - 4) * (lp + 1) + 1 := by
  grind

/-- **Universal Ordered-Ring Dusart–Padé Consecutive-Prime Gap Theorem (`q - p < lp^2 - lp`):**
Over ANY linearly ordered commutative ring `R`, if `4 ≤ lp < lq`,
- `h_roots : k * (lq - lp) < lp` (logarithmic form of Firoozbakht `q^(1/(k+1)) < p^(1/k)`),
- `h_dusart : q - 1 ≤ k * (lq - 1)` (Dusart prime-counting bound at `q - 1`, valid for `p ≥ 5393`),
- `h_pade11 : 2 * (q - p) < (lq - lp) * (q + p)` (`[1/1]` Padé / `artanh` lower bound on `log(q/p)`),
then strictly `q - p < lp^2 - lp`. -/
theorem dusart_pade_analytic_gap_bound {p q k lp lq : R}
    (hlp4 : 4 ≤ lp)
    (hlpq : lp < lq)
    (h_roots : k * (lq - lp) < lp)
    (h_dusart : q - 1 ≤ k * (lq - 1))
    (h_pade11 : 2 * (q - p) < (lq - lp) * (q + p)) :
    q - p < lp ^ 2 - lp := by
  have hd_pos : 0 < lq - lp := by grind
  have hlq1_pos : 0 < lq - 1 := by grind
  have h_step1a : (lq - lp) * (q - 1) ≤ (lq - lp) * (k * (lq - 1)) := by
    have hsub : 0 ≤ k * (lq - 1) - (q - 1) := by grind
    have hmul : 0 ≤ (lq - lp) * (k * (lq - 1) - (q - 1)) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) hsub
    grind
  have h_step1b : (k * (lq - lp)) * (lq - 1) < lp * (lq - 1) :=
    Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_roots hlq1_pos
  have h_key : (lq - lp) * (q - 1 - lp) < lp ^ 2 - lp := by
    have hid : lp * (lq - 1) - (lq - lp) * (q - 1)
        = (lp ^ 2 - lp) - (lq - lp) * (q - 1 - lp) := by grind
    have hassoc : (lq - lp) * (k * (lq - 1)) = (k * (lq - lp)) * (lq - 1) := by grind
    grind
  have h_quad_margin : 2 * lp + 2 < lp ^ 2 - lp := by
    have hnonneg : 0 ≤ (lp - 4) * (lp + 1) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
    have hid := (quadratic_margin_factorizations lp).1
    grind
  have h_contra : ¬ (lp ^ 2 - lp ≤ q - p) := by
    intro hge
    have h_qp_lt : q + p < 2 * (q - 1 - lp) := by
      have hid : 2 * (q - 1 - lp) - (q + p) = (q - p) - (2 * lp + 2) := by grind
      grind
    have h_mul : (lq - lp) * (q + p) < (lq - lp) * (2 * (q - 1 - lp)) :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h_qp_lt hd_pos
    have hassoc2 : (lq - lp) * (2 * (q - 1 - lp)) = 2 * ((lq - lp) * (q - 1 - lp)) := by grind
    grind
  grind

/-- **Universal Ordered-Ring Kourbatov–Axler 4-Term Stronger `- 1` Gap Theorem (`q - p < lp^2 - lp - 1`):**
Replacing Dusart's `q - 1 ≤ k * (lq - 1)` by Axler's 4-term prime-counting lower bound
`lq^2 * (q - 1) ≤ k * (lq^3 - lq^2 - lq - 1)` (`arXiv:1506.03042v4` Theorem 1, valid for
`q - 1 ≥ 1772201`) with `lq ≤ k` yields Kourbatov's stronger `- 1` bound `q - p < lp^2 - lp - 1`
for all `4 ≤ lp < lq ≤ k`. -/
theorem kourbatov_axler_minus_one_gap_bound {p q k lp lq : R}
    (hlp4 : 4 ≤ lp)
    (hlpq : lp < lq)
    (hlqk : lq ≤ k)
    (h_roots : k * (lq - lp) < lp)
    (h_axler4 : lq ^ 2 * (q - 1) ≤ k * (lq ^ 3 - lq ^ 2 - lq - 1))
    (h_pade11 : 2 * (q - p) < (lq - lp) * (q + p)) :
    q - p < lp ^ 2 - lp - 1 := by
  have hd_pos : 0 < lq - lp := by grind
  have hlq_pos : 0 < lq := by grind
  have hlq2_pos : 0 < lq ^ 2 := by
    have hmul : 0 < lq * lq := Lean.Grind.OrderedRing.mul_pos hlq_pos hlq_pos
    have hid : lq ^ 2 = lq * lq := by grind
    grind
  have hlq_cub_pos : 0 < lq ^ 3 - lq ^ 2 - lq - 1 := by
    have hnonneg1 : 0 ≤ (lq - 4) * (lq ^ 2) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
    have hnonneg2 : 0 ≤ (lq - 4) * (3 * lq + 11) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
    have hid : lq ^ 3 - lq ^ 2 - lq - 1
        = (lq - 4) * (lq ^ 2) + (lq - 4) * (3 * lq + 11) + 43 := by grind
    grind
  have h_lqk_mul : lq * (lq - lp) ≤ k * (lq - lp) := by
    have hmul : 0 ≤ (k - lq) * (lq - lp) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
    grind
  have h_step1a : (lq - lp) * (lq ^ 2 * (q - 1)) ≤ (lq - lp) * (k * (lq ^ 3 - lq ^ 2 - lq - 1)) := by
    have hsub : 0 ≤ k * (lq ^ 3 - lq ^ 2 - lq - 1) - lq ^ 2 * (q - 1) := by grind
    have hmul : 0 ≤ (lq - lp) * (k * (lq ^ 3 - lq ^ 2 - lq - 1) - lq ^ 2 * (q - 1)) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) hsub
    grind
  have h_step1b : (k * (lq - lp)) * (lq ^ 3 - lq ^ 2 - lq - 1) < lp * (lq ^ 3 - lq ^ 2 - lq - 1) :=
    Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h_roots hlq_cub_pos
  have h_lq2_key : lq ^ 2 * ((lq - lp) * (q - 1 - lp)) < lq ^ 2 * (lp ^ 2 - lp - 1) := by
    have hid : lq ^ 2 * ((lp ^ 2 - lp - 1) - (lq - lp) * (q - 1 - lp))
        = (lp * (lq ^ 3 - lq ^ 2 - lq - 1) - (lq - lp) * (lq ^ 2 * (q - 1)))
          + (lp - lq * (lq - lp)) := by grind
    have hassoc : (lq - lp) * (k * (lq ^ 3 - lq ^ 2 - lq - 1))
        = (k * (lq - lp)) * (lq ^ 3 - lq ^ 2 - lq - 1) := by grind
    grind
  have h_key : (lq - lp) * (q - 1 - lp) < lp ^ 2 - lp - 1 := by
    have hnot : ¬ (lp ^ 2 - lp - 1 ≤ (lq - lp) * (q - 1 - lp)) := by
      intro hge
      have hmul : 0 ≤ lq ^ 2 * ((lq - lp) * (q - 1 - lp) - (lp ^ 2 - lp - 1)) :=
        Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
      have hdist : lq ^ 2 * ((lq - lp) * (q - 1 - lp) - (lp ^ 2 - lp - 1))
          = lq ^ 2 * ((lq - lp) * (q - 1 - lp)) - lq ^ 2 * (lp ^ 2 - lp - 1) := by grind
      grind
    grind
  have h_quad_margin : 2 * lp + 2 < lp ^ 2 - lp - 1 := by
    have hnonneg : 0 ≤ (lp - 4) * (lp + 1) :=
      Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
    have hid := (quadratic_margin_factorizations lp).2
    grind
  have h_contra : ¬ (lp ^ 2 - lp - 1 ≤ q - p) := by
    intro hge
    have h_qp_lt : q + p < 2 * (q - 1 - lp) := by
      have hid : 2 * (q - 1 - lp) - (q + p) = (q - p) - (2 * lp + 2) := by grind
      grind
    have h_mul : (lq - lp) * (q + p) < (lq - lp) * (2 * (q - 1 - lp)) :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h_qp_lt hd_pos
    have hassoc2 : (lq - lp) * (2 * (q - 1 - lp)) = 2 * ((lq - lp) * (q - 1 - lp)) := by grind
    grind
  grind

end AnalyticRegimeAlgebra

end FiroozbakhtSinhaCore
