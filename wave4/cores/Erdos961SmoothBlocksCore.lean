/-
Copyright 2026 Left to Solve Outside-Audit Pipeline.
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib (Init-only) Lean 4 formal core for Erdos Problem 961
(erdos_961.variants.erdos_upper_bound):
  - Gauss-Euclid primality, minFac, and k-smooth numbers (IsSmooth)
  - Structural theorem: in [k + 1, 2 * k], k-smoothness <-> compositeness
  - Exact unconditional characterizations f(1) = 1, f(2) = 2, f(3) = 3, f(4) = 3
  - Exact counterexample witnesses refuting the un-shifted k^{pi(k)} decoy
  - Exact p-adic valuation padicVal, multiplicativity, FTA divisibility criterion,
    and Legendre factorial valuation formula
  - Sylvester-Schur-Erdos max-p-power witness deletion theorem:
      deleted product divides (t - 1)!,
      p^{v_p(binom(u + t, t))} <= u + t (Erdos 1934 / 1955 Lemma),
      t * binom(u + t, t) <= (u + t)^{pi(k)} and binom(u + t, t) <= (u + t)^{pi(k)},
      (u + 1)^{t - pi(k)} <= (t - 1)!
  - Cross-multiplied binomial lower bound (u + t)^t <= t^t * binom(u + t, t),
    exact base-cancelled bound (u + t)^{t - pi(k)} <= t^t,
    large-u algebraic reduction 5 * t <= 14 * pi(k) for (u + t)^9 >= k^14,
    and complete two-regime synthesis proving Erdos961PropCore k t.
-/

namespace Erdos961SmoothBlocksCore

theorem ite_pos {α : Type} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_neg {α : Type} {c : Prop} [Decidable c] (hnc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ## Section 1: Primality, Smallest Prime Factor, Euclid's Lemma, and Smoothness -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hd_pos : 0 < d := by
    rcases hd with ⟨q, hq⟩
    cases d with
    | zero => omega
    | succ _ => omega
  have hcases : d = 1 ∨ d = 2 := by omega
  exact hcases

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hd_le : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hd_pos : 0 < d := by
    rcases hd with ⟨q, hq⟩
    cases d with
    | zero => omega
    | succ _ => omega
  have hnot2 : d ≠ 2 := by
    intro h2
    subst h2
    rcases hd with ⟨q, hq⟩
    omega
  have hcases : d = 1 ∨ d = 3 := by omega
  exact hcases

theorem not_isPrime_zero : ¬ IsPrime 0 := by
  intro h
  exact absurd h.1 (by omega)

theorem not_isPrime_one : ¬ IsPrime 1 := by
  intro h
  exact absurd h.1 (by omega)

theorem not_isPrime_four : ¬ IsPrime 4 := by
  intro h
  have h2 : (2 : Nat) ∣ 4 := ⟨2, rfl⟩
  rcases h.2 2 h2 with h1 | h4 <;> omega

def findDivAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel1 + 1 =>
    if d * d > n then n
    else if d ∣ n then d
    else findDivAux n (d + 1) fuel1

def minFac (n : Nat) : Nat :=
  if n < 2 then n else findDivAux n 2 n

theorem findDivAux_spec : ∀ (fuel n d : Nat),
    2 ≤ n → 2 ≤ d → n < d + fuel →
    (∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ n)) →
    2 ≤ findDivAux n d fuel ∧ findDivAux n d fuel ∣ n ∧
      ∀ k : Nat, 2 ≤ k → k < findDivAux n d fuel → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d hn2 _ hlt hmin
    unfold findDivAux
    refine ⟨hn2, Nat.dvd_refl n, ?_⟩
    intro k hk2 hkn
    exact hmin k hk2 (by omega)
  | succ fuel1 ih =>
    intro n d hn2 hd hlt hmin
    unfold findDivAux
    by_cases hsq : d * d > n
    · rw [ite_pos hsq]
      refine ⟨hn2, Nat.dvd_refl n, ?_⟩
      intro k hk2 hkn hkdvd
      rcases hkdvd with ⟨q, hq⟩
      by_cases hkd : k < d
      · exact hmin k hk2 hkd ⟨q, hq⟩
      · have hdk : d ≤ k := by omega
        have hq_pos : 0 < q := by
          cases q with
          | zero => omega
          | succ _ => omega
        by_cases hq1 : q = 1
        · subst hq1
          omega
        · have hq2 : 2 ≤ q := by omega
          by_cases hqd : q < d
          · have hqdvd : q ∣ n := ⟨k, by rw [Nat.mul_comm]; exact hq⟩
            exact hmin q hq2 hqd hqdvd
          · have hdq : d ≤ q := by omega
            have hmul : d * d ≤ k * q := Nat.mul_le_mul hdk hdq
            omega
    · rw [ite_neg hsq]
      by_cases hddvd : d ∣ n
      · rw [ite_pos hddvd]
        exact ⟨hd, hddvd, hmin⟩
      · rw [ite_neg hddvd]
        apply ih n (d + 1) hn2 (by omega) (by omega)
        intro k hk2 hkd1
        by_cases hkd : k < d
        · exact hmin k hk2 hkd
        · have hkeq : k = d := by omega
          subst hkeq
          exact hddvd

theorem minFac_prime_and_dvd {n : Nat} (hn : 2 ≤ n) :
    IsPrime (minFac n) ∧ minFac n ∣ n := by
  unfold minFac
  have hnot : ¬ (n < 2) := by omega
  rw [ite_neg hnot]
  have hspec := findDivAux_spec n n 2 hn (Nat.le_refl 2) (by omega) (by intro k hk2 hklt; omega)
  rcases hspec with ⟨hp2, hpdvd, hpmin⟩
  refine ⟨⟨hp2, ?_⟩, hpdvd⟩
  intro d hddvd
  have hd_le : d ≤ findDivAux n 2 n := Nat.le_of_dvd (by omega) hddvd
  have hd_pos : 0 < d := by
    rcases hddvd with ⟨q, hq⟩
    cases d with
    | zero => omega
    | succ _ => omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdeq : d = findDivAux n 2 n
    · exact Or.inr hdeq
    · exfalso
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < findDivAux n 2 n := by omega
      exact hpmin d hd2 hdlt (Nat.dvd_trans hddvd hpdvd)

theorem exists_prime_dvd_of_two_le {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n :=
  ⟨minFac n, (minFac_prime_and_dvd hn).1, (minFac_prime_and_dvd hn).2⟩

theorem dvd_sub_of_add_eq {p x y z : Nat} (hsum : x + y = z) (hx : p ∣ x) (hz : p ∣ z) :
    p ∣ y := by
  by_cases hp0 : p = 0
  · subst hp0
    rcases hx with ⟨qx, hqx⟩
    rcases hz with ⟨qz, hqz⟩
    simp at hqx hqz
    subst hqx
    have hy0 : y = 0 := by omega
    subst hy0
    exact Nat.dvd_refl 0
  · rcases hx with ⟨k1, hk1⟩
    rcases hz with ⟨k2, hk2⟩
    have hk_le : k1 ≤ k2 := by
      by_cases hle : k1 ≤ k2
      · exact hle
      · exfalso
        have hgt : k2 + 1 ≤ k1 := by omega
        have hmul : p * k2 + p ≤ p * k1 := by
          calc
            p * k2 + p = p * (k2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ p * k1 := Nat.mul_le_mul_left p hgt
        omega
    refine ⟨k2 - k1, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

/-- Gauss's pure-Nat Disquisitiones Arithmeticae proof of Euclid's Lemma. -/
theorem euclid_aux (p : Nat) (hp : IsPrime p) :
    ∀ (m : Nat) (a : Nat), 0 < a → a ≤ m → a < p → ∀ (b : Nat), p ∣ a * b → p ∣ b := by
  intro m
  induction m with
  | zero =>
    intro a ha0 ham
    omega
  | succ m1 ih =>
    intro a ha0 ham hap b hpab
    by_cases ha1 : a = 1
    · subst ha1
      simpa using hpab
    · by_cases halem : a ≤ m1
      · exact ih a ha0 halem hap b hpab
      · have hnotdvd : ¬ (a ∣ p) := by
          intro hadp
          rcases hp.2 a hadp with h1 | hp_eq <;> omega
        have hr_lt : p % a < a := Nat.mod_lt p ha0
        have hr_pos : 0 < p % a := by
          cases hrem : p % a with
          | zero =>
            exfalso
            exact hnotdvd (Nat.dvd_of_mod_eq_zero hrem)
          | succ _ => omega
        have hdiv : a * (p / a) + p % a = p := Nat.div_add_mod p a
        have hmul : (a * (p / a)) * b + (p % a) * b = p * b := by
          calc
            (a * (p / a)) * b + (p % a) * b = (a * (p / a) + p % a) * b := by
              rw [Nat.add_mul]
            _ = p * b := by rw [hdiv]
        have hdvd1 : p ∣ (a * (p / a)) * b := by
          have hrew : (a * (p / a)) * b = (a * b) * (p / a) := by
            rw [Nat.mul_assoc, Nat.mul_comm (p / a) b, ← Nat.mul_assoc]
          rw [hrew]
          exact Nat.dvd_mul_right_of_dvd hpab (p / a)
        have hdvd_rem : p ∣ (p % a) * b :=
          dvd_sub_of_add_eq hmul hdvd1 (Nat.dvd_mul_right p b)
        exact ih (p % a) hr_pos (by omega) (by omega) b hdvd_rem

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hp_pos : 0 < p := by have := hp.1; omega
    have hr_pos : 0 < a % p := by
      cases hrem : a % p with
      | zero =>
        exfalso
        exact hpa (Nat.dvd_of_mod_eq_zero hrem)
      | succ _ => omega
    have hr_lt : a % p < p := Nat.mod_lt a hp_pos
    have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
    have hmul : p * ((a / p) * b) + (a % p) * b = a * b := by
      calc
        p * ((a / p) * b) + (a % p) * b = (p * (a / p)) * b + (a % p) * b := by
          rw [Nat.mul_assoc]
        _ = (p * (a / p) + a % p) * b := by rw [Nat.add_mul]
        _ = a * b := by rw [hdiv]
    have hdvd_rem : p ∣ (a % p) * b :=
      dvd_sub_of_add_eq hmul (Nat.dvd_mul_right p ((a / p) * b)) h
    exact euclid_aux p hp (a % p) (a % p) hr_pos (Nat.le_refl _) hr_lt b hdvd_rem

/-- Smoothness matching `m ∈ Nat.smoothNumbers (k + 1)`: `m ≠ 0` and all prime divisors `p ≤ k`. -/
def IsSmooth (k m : Nat) : Prop :=
  m ≠ 0 ∧ ∀ p : Nat, IsPrime p → p ∣ m → p ≤ k

theorem isSmooth_one (k : Nat) : IsSmooth k 1 := by
  refine ⟨by omega, ?_⟩
  intro p hp hpdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hpdvd
  have hp2 : 2 ≤ p := hp.1
  omega

theorem IsSmooth.of_dvd {k m d : Nat} (hm : IsSmooth k m) (hd : d ∣ m) : IsSmooth k d := by
  refine ⟨?_, ?_⟩
  · intro hd0
    subst hd0
    rcases hd with ⟨q, hq⟩
    exact hm.1 (by omega)
  · intro p hp hpd
    exact hm.2 p hp (Nat.dvd_trans hpd hd)

theorem IsSmooth.mul {k a b : Nat} (ha : IsSmooth k a) (hb : IsSmooth k b) :
    IsSmooth k (a * b) := by
  refine ⟨?_, ?_⟩
  · intro hab0
    rcases Nat.mul_eq_zero.mp hab0 with ha0 | hb0
    · exact ha.1 ha0
    · exact hb.1 hb0
  · intro p hp hpab
    rcases hp.dvd_mul hpab with hpa | hpb
    · exact ha.2 p hp hpa
    · exact hb.2 p hp hpb

theorem not_isSmooth_of_prime_gt {k p : Nat} (hp : IsPrime p) (hgt : k < p) :
    ¬ IsSmooth k p := by
  intro hs
  have hle : p ≤ k := hs.2 p hp (Nat.dvd_refl p)
  omega

/-- Key adversarial structural theorem: for `k + 1 ≤ x ≤ 2 * k`, `x` is `k`-smooth iff `x` is NOT prime. -/
theorem composite_in_k_to_2k_iff_isSmooth {k x : Nat} (hlo : k + 1 ≤ x) (hhi : x ≤ 2 * k) :
    IsSmooth k x ↔ ¬ IsPrime x := by
  constructor
  · intro hs hpx
    have hle : x ≤ k := hs.2 x hpx (Nat.dvd_refl x)
    omega
  · intro hnotp
    refine ⟨by omega, ?_⟩
    intro p hp hpx
    rcases hpx with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      cases q with
      | zero => omega
      | succ _ => omega
    by_cases hq1 : q = 1
    · subst hq1
      rw [Nat.mul_one] at hq
      subst hq
      exact absurd hp hnotp
    · have hq2 : 2 ≤ q := by omega
      have h2p : 2 * p ≤ p * q := by
        calc
          2 * p = p * 2 := Nat.mul_comm 2 p
          _ ≤ p * q := Nat.mul_le_mul_left p hq2
      omega

/-! ## Section 2: Unconditional Small-k Exact Characterizations for Erdos 961 -/

def Erdos961PropCore (k n : Nat) : Prop :=
  ∀ m : Nat, k + 1 ≤ m → ∃ i : Nat, m ≤ i ∧ i < m + n ∧ ¬ IsSmooth k i

theorem erdos961Prop_one_one : Erdos961PropCore 1 1 := by
  intro m hm
  refine ⟨m, Nat.le_refl m, by omega, ?_⟩
  intro hs
  rcases exists_prime_dvd_of_two_le (by omega : 2 ≤ m) with ⟨p, hp, hpm⟩
  have hple : p ≤ 1 := hs.2 p hp hpm
  have hp2 : 2 ≤ p := hp.1
  omega

theorem not_erdos961Prop_one_zero : ¬ Erdos961PropCore 1 0 := by
  intro h
  rcases h 2 (Nat.le_refl 2) with ⟨i, hlo, hhi, _⟩
  omega

theorem odd_ge_three_not_two_smooth {x : Nat} (hx3 : 3 ≤ x) (hodd : x % 2 = 1) :
    ¬ IsSmooth 2 x := by
  intro hs
  rcases exists_prime_dvd_of_two_le (by omega : 2 ≤ x) with ⟨p, hp, hpx⟩
  have hple : p ≤ 2 := hs.2 p hp hpx
  have hp2 : 2 ≤ p := hp.1
  have hpeq : p = 2 := by omega
  subst hpeq
  rcases hpx with ⟨q, hq⟩
  omega

theorem erdos961Prop_two_two : Erdos961PropCore 2 2 := by
  intro m hm
  by_cases hmod : m % 2 = 1
  · exact ⟨m, Nat.le_refl m, by omega, odd_ge_three_not_two_smooth hm hmod⟩
  · have hmod1 : (m + 1) % 2 = 1 := by omega
    exact ⟨m + 1, by omega, by omega, odd_ge_three_not_two_smooth (by omega) hmod1⟩

theorem isSmooth_two_four : IsSmooth 2 4 := by
  have h2 : IsSmooth 2 2 := ⟨by omega, fun p _ hpd => Nat.le_of_dvd (by omega) hpd⟩
  exact h2.mul h2

theorem not_erdos961Prop_two_one : ¬ Erdos961PropCore 2 1 := by
  intro h
  rcases h 4 (by omega) with ⟨i, hlo, hhi, hns⟩
  have hieq : i = 4 := by omega
  subst hieq
  exact hns isSmooth_two_four

theorem coprime_two_three_not_three_smooth {x : Nat}
    (hx2 : 2 ≤ x) (hnot2 : ¬ (2 ∣ x)) (hnot3 : ¬ (3 ∣ x)) : ¬ IsSmooth 3 x := by
  intro hs
  rcases exists_prime_dvd_of_two_le hx2 with ⟨p, hp, hpx⟩
  have hple : p ≤ 3 := hs.2 p hp hpx
  have hp2 : 2 ≤ p := hp.1
  have hp23 : p = 2 ∨ p = 3 := by omega
  rcases hp23 with rfl | rfl
  · exact hnot2 hpx
  · exact hnot3 hpx

theorem three_smooth_not_dvd_three_dvd_two {x : Nat}
    (hx2 : 2 ≤ x) (hs : IsSmooth 3 x) (hnot3 : ¬ (3 ∣ x)) : 2 ∣ x := by
  by_cases h2 : 2 ∣ x
  · exact h2
  · exfalso
    exact coprime_two_three_not_three_smooth hx2 h2 hnot3 hs

theorem no_three_smooth_not_dvd_three_gap_two {a : Nat}
    (ha4 : 4 ≤ a) (hsa : IsSmooth 3 a) (hsa2 : IsSmooth 3 (a + 2))
    (h3a : ¬ (3 ∣ a)) (h3a2 : ¬ (3 ∣ (a + 2))) : False := by
  have h2a : 2 ∣ a := three_smooth_not_dvd_three_dvd_two (by omega) hsa h3a
  rcases h2a with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by omega
  have hsq : IsSmooth 3 q := hsa.of_dvd ⟨2, by rw [Nat.mul_comm]; exact hq⟩
  have h2q1 : a + 2 = 2 * (q + 1) := by omega
  have hsq1 : IsSmooth 3 (q + 1) := hsa2.of_dvd ⟨2, by rw [Nat.mul_comm]; exact h2q1⟩
  have hnot3q : ¬ (3 ∣ q) := by
    intro h3q
    apply h3a
    rw [hq]
    exact Nat.dvd_mul_left_of_dvd h3q 2
  have hnot3q1 : ¬ (3 ∣ (q + 1)) := by
    intro h3q1
    apply h3a2
    rw [h2q1]
    exact Nat.dvd_mul_left_of_dvd h3q1 2
  have h2q_dvd : 2 ∣ q := three_smooth_not_dvd_three_dvd_two hq2 hsq hnot3q
  have h2q1_dvd : 2 ∣ (q + 1) := three_smooth_not_dvd_three_dvd_two (by omega) hsq1 hnot3q1
  rcases h2q_dvd with ⟨u1, hu1⟩
  rcases h2q1_dvd with ⟨u2, hu2⟩
  omega

/-- Unconditional proof over ALL `m ≥ 4` that every 3 consecutive integers `≥ 4` contain
    a non-3-smooth integer (hence `f(3) = 3` and `f(4) = 3`). -/
theorem erdos961Prop_three_three : Erdos961PropCore 3 3 := by
  intro m hm
  by_cases hs0 : IsSmooth 3 m
  · by_cases hs1 : IsSmooth 3 (m + 1)
    · by_cases hs2 : IsSmooth 3 (m + 2)
      · exfalso
        by_cases hm_odd : m % 2 = 1
        · have hnot2_0 : ¬ (2 ∣ m) := by
            rintro ⟨q, hq⟩
            omega
          have hnot2_2 : ¬ (2 ∣ (m + 2)) := by
            rintro ⟨q, hq⟩
            omega
          by_cases h3_0 : 3 ∣ m
          · have hnot3_2 : ¬ (3 ∣ (m + 2)) := by
              rcases h3_0 with ⟨u1, hu1⟩
              rintro ⟨u2, hu2⟩
              omega
            exact coprime_two_three_not_three_smooth (by omega) hnot2_2 hnot3_2 hs2
          · exact coprime_two_three_not_three_smooth (by omega) hnot2_0 h3_0 hs0
        · have hnot2_1 : ¬ (2 ∣ (m + 1)) := by
            rintro ⟨q, hq⟩
            omega
          by_cases h3_1 : 3 ∣ (m + 1)
          · rcases h3_1 with ⟨u1, hu1⟩
            have hnot3_0 : ¬ (3 ∣ m) := by
              rintro ⟨u0, hu0⟩
              omega
            have hnot3_2 : ¬ (3 ∣ (m + 2)) := by
              rintro ⟨u2, hu2⟩
              omega
            exact no_three_smooth_not_dvd_three_gap_two hm hs0 hs2 hnot3_0 hnot3_2
          · exact coprime_two_three_not_three_smooth (by omega) hnot2_1 h3_1 hs1
      · exact ⟨m + 2, by omega, by omega, hs2⟩
    · exact ⟨m + 1, by omega, by omega, hs1⟩
  · exact ⟨m, Nat.le_refl m, by omega, hs0⟩

theorem isSmooth_three_eight : IsSmooth 3 8 := by
  have h2 : IsSmooth 3 2 := ⟨by omega, fun p _ hpd => by
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hpd
    omega⟩
  exact (h2.mul h2).mul h2

theorem isSmooth_three_nine : IsSmooth 3 9 := by
  have h3 : IsSmooth 3 3 := ⟨by omega, fun p _ hpd => Nat.le_of_dvd (by omega) hpd⟩
  exact h3.mul h3

theorem not_erdos961Prop_three_two : ¬ Erdos961PropCore 3 2 := by
  intro h
  rcases h 8 (by omega) with ⟨i, hlo, hhi, hns⟩
  have hi : i = 8 ∨ i = 9 := by omega
  rcases hi with rfl | rfl
  · exact hns isSmooth_three_eight
  · exact hns isSmooth_three_nine

theorem isSmooth_four_iff_three (m : Nat) : IsSmooth 4 m ↔ IsSmooth 3 m := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro p hp hpm
    have h4 : p ≤ 4 := h.2 p hp hpm
    by_cases hp4 : p = 4
    · subst hp4
      exact absurd hp not_isPrime_four
    · omega
  · intro h
    refine ⟨h.1, ?_⟩
    intro p hp hpm
    have h3 : p ≤ 3 := h.2 p hp hpm
    omega

theorem erdos961Prop_four_three : Erdos961PropCore 4 3 := by
  intro m hm
  rcases erdos961Prop_three_three m (by omega) with ⟨i, hlo, hhi, hns3⟩
  exact ⟨i, hlo, hhi, fun hs4 => hns3 ((isSmooth_four_iff_three i).mp hs4)⟩

theorem not_erdos961Prop_four_two : ¬ Erdos961PropCore 4 2 := by
  intro h
  rcases h 8 (by omega) with ⟨i, hlo, hhi, hns4⟩
  have hi : i = 8 ∨ i = 9 := by omega
  rcases hi with rfl | rfl
  · exact hns4 ((isSmooth_four_iff_three 8).mpr isSmooth_three_eight)
  · exact hns4 ((isSmooth_four_iff_three 9).mpr isSmooth_three_nine)

/-! ## Section 3: Factorials, Binomial Coefficients, Prime Counting, and Decoy Falsification -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (by omega) (fact_pos n)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp]
theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

@[simp]
theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [binom_succ_succ, binom_eq_zero_of_lt (by omega), binom_eq_zero_of_lt (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt (by omega : n < n + 1), Nat.add_zero]

theorem binom_one_right : ∀ m : Nat, binom m 1 = m
  | 0 => rfl
  | m + 1 => by
    rw [binom_succ_succ, binom_zero_right, binom_one_right m]
    omega

theorem add_one_mul_binom_eq : ∀ (n k : Nat),
    (n + 1) * binom n k = binom (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [binom_zero_succ, binom_eq_zero_of_lt (by omega : 1 < k + 2)]
    simp
  | n + 1, 0 => by
    rw [binom_zero_right, binom_one_right (n + 2), Nat.mul_one]
  | n + 1, k + 1 => by
    have ih1 := add_one_mul_binom_eq n k
    have ih2 := add_one_mul_binom_eq n (k + 1)
    calc
      (n + 1 + 1) * binom (n + 1) (k + 1)
          = (n + 1) * binom (n + 1) (k + 1) + 1 * binom (n + 1) (k + 1) :=
            Nat.add_mul (n + 1) 1 _
      _ = (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
            rw [Nat.one_mul, binom_succ_succ n k]
      _ = ((n + 1) * binom n k + (n + 1) * binom n (k + 1)) + binom (n + 1) (k + 1) := by
            rw [Nat.mul_add]
      _ = (binom (n + 1) (k + 1) * (k + 1) + binom (n + 1) (k + 1 + 1) * (k + 1 + 1)) +
            binom (n + 1) (k + 1) := by
            rw [ih1, ih2]
      _ = (binom (n + 1) (k + 1) * (k + 1) + binom (n + 1) (k + 1) * 1) +
            binom (n + 1) (k + 1 + 1) * (k + 1 + 1) := by
            rw [Nat.mul_one]
            omega
      _ = binom (n + 1) (k + 1) * (k + 1 + 1) + binom (n + 1) (k + 1 + 1) * (k + 1 + 1) := by
            rw [← Nat.mul_add]
      _ = (binom (n + 1) (k + 1) + binom (n + 1) (k + 1 + 1)) * (k + 1 + 1) := by
            rw [← Nat.add_mul]
      _ = binom (n + 1 + 1) (k + 1 + 1) * (k + 1 + 1) := rfl

/-- Product of `t` consecutive integers `(u + 1) * (u + 2) * ... * (u + t)`. -/
def blockProd (u : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => blockProd u t * (u + t + 1)

theorem blockProd_zero (u : Nat) : blockProd u 0 = 1 := rfl
theorem blockProd_succ (u t : Nat) : blockProd u (t + 1) = blockProd u t * (u + t + 1) := rfl

theorem blockProd_pos (u : Nat) : ∀ t : Nat, 0 < blockProd u t
  | 0 => Nat.zero_lt_one
  | t + 1 => Nat.mul_pos (blockProd_pos u t) (by omega)

theorem fact_mul_binom_eq_blockProd (u : Nat) : ∀ t : Nat,
    fact t * binom (u + t) t = blockProd u t
  | 0 => by simp [fact_zero, blockProd_zero]
  | t + 1 => by
    rw [fact_succ, blockProd_succ]
    have ih := fact_mul_binom_eq_blockProd u t
    have hadd : u + (t + 1) = (u + t) + 1 := by omega
    rw [hadd]
    have hstep1 : ((t + 1) * fact t) * binom (u + t + 1) (t + 1) =
        fact t * (binom (u + t + 1) (t + 1) * (t + 1)) := by
      rw [Nat.mul_comm (t + 1) (fact t), Nat.mul_assoc,
        Nat.mul_comm (t + 1) (binom (u + t + 1) (t + 1))]
    rw [hstep1, ← add_one_mul_binom_eq (u + t) t]
    calc
      fact t * ((u + t + 1) * binom (u + t) t)
          = fact t * (binom (u + t) t * (u + t + 1)) := by
            rw [Nat.mul_comm (u + t + 1) (binom (u + t) t)]
      _ = (fact t * binom (u + t) t) * (u + t + 1) := by
            rw [← Nat.mul_assoc]
      _ = blockProd u t * (u + t + 1) := by rw [ih]

theorem blockProd_mul_fact (u : Nat) : ∀ t : Nat, blockProd u t * fact u = fact (u + t)
  | 0 => by simp [blockProd_zero]
  | t1 + 1 => by
    rw [blockProd_succ]
    have ih := blockProd_mul_fact u t1
    have hrew : u + (t1 + 1) = (u + t1) + 1 := by omega
    rw [hrew, fact_succ]
    calc
      (blockProd u t1 * (u + t1 + 1)) * fact u
          = (u + t1 + 1) * (blockProd u t1 * fact u) := by
            rw [Nat.mul_comm (blockProd u t1) (u + t1 + 1), Nat.mul_assoc]
      _ = (u + t1 + 1) * fact (u + t1) := by rw [ih]

theorem binom_mul_fact_mul_fact : ∀ {n k : Nat}, k ≤ n →
    binom n k * (fact k * fact (n - k)) = fact n := by
  intro n k hkn
  have heq : (n - k) + k = n := Nat.sub_add_cancel hkn
  have h1 := fact_mul_binom_eq_blockProd (n - k) k
  rw [heq] at h1
  calc
    binom n k * (fact k * fact (n - k))
        = (fact k * binom n k) * fact (n - k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (binom n k) (fact k)]
    _ = blockProd (n - k) k * fact (n - k) := by rw [h1]
    _ = fact ((n - k) + k) := blockProd_mul_fact (n - k) k
    _ = fact n := by rw [heq]

theorem binom_pos {n k : Nat} (h : k ≤ n) : 0 < binom n k := by
  have hf := binom_mul_fact_mul_fact h
  have hfn : 0 < fact n := fact_pos n
  cases hbk : binom n k with
  | zero =>
    rw [hbk, Nat.zero_mul] at hf
    omega
  | succ _ => omega

/-- Decidable prime recognizer matching `IsPrime`. -/
def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && decide (minFac n = n)

theorem isPrimeBool_eq_true_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool
  constructor
  · intro h
    cases h1 : decide (2 ≤ n) <;> cases h2 : decide (minFac n = n)
    · rw [h1, h2] at h; contradiction
    · rw [h1, h2] at h; contradiction
    · rw [h1, h2] at h; contradiction
    · have hn2 : 2 ≤ n := of_decide_eq_true h1
      have hmf : minFac n = n := of_decide_eq_true h2
      have hp := (minFac_prime_and_dvd hn2).1
      rw [hmf] at hp
      exact hp
  · intro hp
    have hn2 : 2 ≤ n := hp.1
    have hmf_dvd := (minFac_prime_and_dvd hn2).2
    have hmf_p := (minFac_prime_and_dvd hn2).1
    rcases hp.2 (minFac n) hmf_dvd with h1 | hpeq
    · have : 2 ≤ minFac n := hmf_p.1
      omega
    · rw [decide_eq_true hn2, decide_eq_true hpeq]
      rfl

def primesUpTo : Nat → List Nat
  | 0 => []
  | k + 1 => if isPrimeBool (k + 1) then primesUpTo k ++ [k + 1] else primesUpTo k

def primeCounting (k : Nat) : Nat :=
  (primesUpTo k).length

theorem mem_primesUpTo_iff : ∀ (k p : Nat), p ∈ primesUpTo k ↔ IsPrime p ∧ p ≤ k := by
  intro k
  induction k with
  | zero =>
    intro p
    simp [primesUpTo]
    intro hp
    have : 2 ≤ p := hp.1
    omega
  | succ k1 ih =>
    intro p
    unfold primesUpTo
    by_cases hpb : isPrimeBool (k1 + 1) = true
    · simp only [hpb, ↓reduceIte, List.mem_append, List.mem_singleton, ih p]
      have hpk1 : IsPrime (k1 + 1) := (isPrimeBool_eq_true_iff (k1 + 1)).mp hpb
      constructor
      · rintro (⟨hp, hle⟩ | rfl)
        · exact ⟨hp, by omega⟩
        · exact ⟨hpk1, Nat.le_refl _⟩
      · rintro ⟨hp, hle⟩
        by_cases heq : p = k1 + 1
        · exact Or.inr heq
        · exact Or.inl ⟨hp, by omega⟩
    · have hnot : isPrimeBool (k1 + 1) = false := by
        cases h : isPrimeBool (k1 + 1) <;> simp_all
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, ih p]
      constructor
      · rintro ⟨hp, hle⟩
        exact ⟨hp, by omega⟩
      · rintro ⟨hp, hle⟩
        by_cases heq : p = k1 + 1
        · subst heq
          have htrue : isPrimeBool (k1 + 1) = true :=
            (isPrimeBool_eq_true_iff (k1 + 1)).mpr hp
          rw [htrue] at hnot
          contradiction
        · exact ⟨hp, by omega⟩

/-- Formal falsification of the un-shifted decoy `binom(u + t, t) ≤ k^{pi(k)}`
    on `(k, u, t) = (3, 7, 2)` (`{8, 9}`, where `binom 9 2 = 36 > 9 = 3^2`). -/
theorem unshifted_k_pow_pi_falsified_3_7_2 :
    3 ≤ 7 ∧ (∀ i : Nat, i < 2 → IsSmooth 3 (7 + 1 + i)) ∧
      3 ^ primeCounting 3 < binom (7 + 2) 2 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · exact isSmooth_three_eight
    · exact isSmooth_three_nine
  · decide

/-! ## Section 4: Exact p-adic Valuation, Multiplicativity, and FTA Divisibility -/

def padicValAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel1 + 1, n =>
    if p ≤ 1 ∨ n = 0 then 0
    else if p ∣ n then 1 + padicValAux p fuel1 (n / p)
    else 0

def padicVal (p n : Nat) : Nat :=
  padicValAux p n n

theorem padicValAux_eq_of_ge (p : Nat) :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → padicValAux p f1 n = padicValAux p f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n hn1 _
    have hn0 : n = 0 := by omega
    subst hn0
    cases f2 with
    | zero => rfl
    | succ _ => simp [padicValAux]
  | succ f1a ih =>
    intro f2 n hn1 hn2
    cases f2 with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      simp [padicValAux]
    | succ f2a =>
      unfold padicValAux
      by_cases hbad : p ≤ 1 ∨ n = 0
      · rw [ite_pos hbad, ite_pos hbad]
      · rw [ite_neg hbad, ite_neg hbad]
        by_cases hdvd : p ∣ n
        · rw [ite_pos hdvd, ite_pos hdvd]
          have hn_pos : 0 < n := by omega
          have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos (by omega)
          rw [ih f2a (n / p) (by omega) (by omega)]
        · rw [ite_neg hdvd, ite_neg hdvd]

theorem padicVal_of_not_dvd {p n : Nat} (hnd : ¬ (p ∣ n)) : padicVal p n = 0 := by
  unfold padicVal
  cases n with
  | zero => rfl
  | succ n1 =>
    unfold padicValAux
    by_cases hbad : p ≤ 1 ∨ n1 + 1 = 0
    · rw [ite_pos hbad]
    · rw [ite_neg hbad, ite_neg hnd]

theorem padicVal_dvd_step {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) (hd : p ∣ n) :
    padicVal p n = 1 + padicVal p (n / p) := by
  unfold padicVal
  cases n with
  | zero => contradiction
  | succ n1 =>
    conv => lhs; unfold padicValAux
    have hnbad : ¬ (p ≤ 1 ∨ n1 + 1 = 0) := by omega
    rw [ite_neg hnbad, ite_pos hd]
    have hlt : (n1 + 1) / p < n1 + 1 := Nat.div_lt_self (by omega) (by omega)
    rw [padicValAux_eq_of_ge p n1 ((n1 + 1) / p) ((n1 + 1) / p) (by omega) (Nat.le_refl _)]

theorem padicVal_one (p : Nat) (hp : 2 ≤ p) : padicVal p 1 = 0 := by
  apply padicVal_of_not_dvd
  intro hd
  have : p ≤ 1 := Nat.le_of_dvd (by omega) hd
  omega

theorem pow_padicVal_dvd_aux (p : Nat) (hp : 2 ≤ p) :
    ∀ (m n : Nat), n ≤ m → n ≠ 0 → p ^ padicVal p n ∣ n := by
  intro m
  induction m with
  | zero =>
    intro n hle hn0
    omega
  | succ m1 ih =>
    intro n hle hn0
    by_cases hd : p ∣ n
    · rw [padicVal_dvd_step hp hn0 hd]
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hdiv_ne : n / p ≠ 0 := by
        rcases hd with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by
          intro hq0
          subst hq0
          omega
        have heq : (p * q) / p = q := Nat.mul_div_right q (by omega)
        rw [hq, heq]
        exact hq_ne
      rcases ih (n / p) (by omega) hdiv_ne with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hpow : p ^ (1 + padicVal p (n / p)) = p * p ^ padicVal p (n / p) := by
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc, ← hu]
      exact (Nat.mul_div_cancel' hd).symm
    · rw [padicVal_of_not_dvd hd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem pow_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    p ^ padicVal p n ∣ n :=
  pow_padicVal_dvd_aux p hp n n (Nat.le_refl n) hn

theorem not_pow_succ_padicVal_dvd_aux (p : Nat) (hp : 2 ≤ p) :
    ∀ (m n : Nat), n ≤ m → n ≠ 0 → ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  intro m
  induction m with
  | zero =>
    intro n hle hn0
    omega
  | succ m1 ih =>
    intro n hle hn0 hdvd
    by_cases hd : p ∣ n
    · rw [padicVal_dvd_step hp hn0 hd] at hdvd
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hdiv_ne : n / p ≠ 0 := by
        rcases hd with ⟨q, hq⟩
        have heq : (p * q) / p = q := Nat.mul_div_right q (by omega)
        rw [hq, heq]
        intro hq0
        subst hq0
        omega
      rcases hdvd with ⟨u, hu⟩
      have hpow : p ^ (1 + padicVal p (n / p) + 1) = p * p ^ (padicVal p (n / p) + 1) := by
        have hexp : 1 + padicVal p (n / p) + 1 = (padicVal p (n / p) + 1) + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc] at hu
      have hndiv : p * (n / p) = n := Nat.mul_div_cancel' hd
      have heq2 : p * (n / p) = p * (p ^ (padicVal p (n / p) + 1) * u) :=
        Eq.trans hndiv hu
      have hcancel : n / p = p ^ (padicVal p (n / p) + 1) * u :=
        Nat.eq_of_mul_eq_mul_left (by omega) heq2
      exact ih (n / p) (by omega) hdiv_ne ⟨u, hcancel⟩
    · rw [padicVal_of_not_dvd hd] at hdvd
      simp [Nat.pow_one] at hdvd
      exact hd hdvd

theorem not_pow_succ_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) :=
  not_pow_succ_padicVal_dvd_aux p hp n n (Nat.le_refl n) hn

theorem le_padicVal_iff_pow_dvd {p n e : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    e ≤ padicVal p n ↔ p ^ e ∣ n := by
  constructor
  · intro hle
    have hpow : p ^ e ∣ p ^ padicVal p n := by
      refine ⟨p ^ (padicVal p n - e), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    exact Nat.dvd_trans hpow (pow_padicVal_dvd hp hn)
  · intro hdvd
    by_cases hle : e ≤ padicVal p n
    · exact hle
    · exfalso
      have hgt : padicVal p n + 1 ≤ e := by omega
      have hpow : p ^ (padicVal p n + 1) ∣ p ^ e := by
        refine ⟨p ^ (e - (padicVal p n + 1)), ?_⟩
        rw [← Nat.pow_add, Nat.add_sub_of_le hgt]
      exact not_pow_succ_padicVal_dvd hp hn (Nat.dvd_trans hpow hdvd)

theorem IsPrime.not_dvd_pow_coprime_quot {p n : Nat} (hp : IsPrime p) (hn : n ≠ 0) :
    ∃ q : Nat, n = p ^ padicVal p n * q ∧ ¬ (p ∣ q) := by
  let e := padicVal p n
  have hdvd : p ^ e ∣ n := pow_padicVal_dvd hp.1 hn
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, hq, ?_⟩
  intro hpq
  rcases hpq with ⟨u, hu⟩
  apply not_pow_succ_padicVal_dvd hp.1 hn
  show p ^ (e + 1) ∣ n
  refine ⟨u, ?_⟩
  calc
    n = p ^ e * q := hq
    _ = p ^ e * (p * u) := by rw [hu]
    _ = (p ^ e * p) * u := by rw [Nat.mul_assoc]
    _ = p ^ (e + 1) * u := by rw [← Nat.pow_succ]

theorem IsPrime.not_dvd_mul {p a b : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    ¬ (p ∣ a * b) := by
  intro hab
  rcases hp.dvd_mul hab with h1 | h2
  · exact ha h1
  · exact hb h2

theorem padicVal_eq_of_decomposition {p n e q : Nat} (hp : 2 ≤ p) (hn : n ≠ 0)
    (hdec : n = p ^ e * q) (hnd : ¬ (p ∣ q)) : padicVal p n = e := by
  have hle : e ≤ padicVal p n := (le_padicVal_iff_pow_dvd hp hn).mpr ⟨q, hdec⟩
  by_cases hge : padicVal p n ≤ e
  · omega
  · exfalso
    have hgt : e + 1 ≤ padicVal p n := by omega
    have hdvd : p ^ (e + 1) ∣ n := (le_padicVal_iff_pow_dvd hp hn).mp hgt
    rcases hdvd with ⟨u, hu⟩
    have heq : p ^ e * q = p ^ e * (p * u) := by
      calc
        p ^ e * q = n := hdec.symm
        _ = p ^ (e + 1) * u := hu
        _ = (p ^ e * p) * u := by rw [Nat.pow_succ]
        _ = p ^ e * (p * u) := by rw [Nat.mul_assoc]
    have hpow_pos : 0 < p ^ e := Nat.pow_pos (by omega)
    have hq_eq : q = p * u := Nat.eq_of_mul_eq_mul_left hpow_pos heq
    exact hnd ⟨u, hq_eq⟩

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  let ea := padicVal p a
  let eb := padicVal p b
  rcases hp.not_dvd_pow_coprime_quot ha with ⟨qa, hqa, hnda⟩
  rcases hp.not_dvd_pow_coprime_quot hb with ⟨qb, hqb, hndb⟩
  have hqa_e : a = p ^ ea * qa := hqa
  have hqb_e : b = p ^ eb * qb := hqb
  have hab_ne : a * b ≠ 0 := by
    intro h0
    rcases Nat.mul_eq_zero.mp h0 with h1 | h2 <;> contradiction
  have hdec : a * b = p ^ (ea + eb) * (qa * qb) := by
    calc
      a * b = (p ^ ea * qa) * (p ^ eb * qb) := by rw [← hqa_e, ← hqb_e]
      _ = (p ^ ea * p ^ eb) * (qa * qb) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc qa, Nat.mul_comm qa (p ^ eb),
          Nat.mul_assoc, ← Nat.mul_assoc]
      _ = p ^ (ea + eb) * (qa * qb) := by rw [← Nat.pow_add]
  exact padicVal_eq_of_decomposition hp.1 hab_ne hdec (hp.not_dvd_mul hnda hndb)

theorem padicVal_le_of_dvd {p a b : Nat} (hp : 2 ≤ p) (hb : b ≠ 0) (hab : a ∣ b) :
    padicVal p a ≤ padicVal p b := by
  have ha : a ≠ 0 := by
    intro ha0
    subst ha0
    rcases hab with ⟨q, hq⟩
    simp at hq
    exact hb hq
  exact (le_padicVal_iff_pow_dvd hp hb).mpr (Nat.dvd_trans (pow_padicVal_dvd hp ha) hab)

theorem padicVal_prime_self {p : Nat} (hp : IsPrime p) : padicVal p p = 1 := by
  apply padicVal_eq_of_decomposition hp.1 (by have := hp.1; omega) (e := 1) (q := 1)
  · simp [Nat.pow_one]
  · intro hd
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hd
    have : 2 ≤ p := hp.1
    omega

/-- Fundamental Theorem of Arithmetic divisibility criterion in pure Init. -/
theorem dvd_of_forall_prime_padicVal_le_aux :
    ∀ (fuel a b : Nat), a ≤ fuel → a ≠ 0 → b ≠ 0 →
      (∀ p : Nat, IsPrime p → padicVal p a ≤ padicVal p b) → a ∣ b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a _ hle ha0
    omega
  | succ _ ih =>
    intro a b hle ha0 hb0 hval
    by_cases ha1 : a = 1
    · subst ha1
      exact Nat.one_dvd b
    · have ha2 : 2 ≤ a := by omega
      rcases exists_prime_dvd_of_two_le ha2 with ⟨p, hp, hpa⟩
      rcases hpa with ⟨a1, ha1_eq⟩
      have ha1_ne : a1 ≠ 0 := by
        intro h0
        subst h0
        omega
      have hvpa : 1 ≤ padicVal p a := by
        rw [ha1_eq, padicVal_mul hp (by have := hp.1; omega) ha1_ne, padicVal_prime_self hp]
        omega
      have hvpb : 1 ≤ padicVal p b := Nat.le_trans hvpa (hval p hp)
      have hpb : p ∣ b := by
        have h1 : p ^ 1 ∣ b := (le_padicVal_iff_pow_dvd hp.1 hb0).mp hvpb
        simpa [Nat.pow_one] using h1
      rcases hpb with ⟨b1, hb1_eq⟩
      have hb1_ne : b1 ≠ 0 := by
        intro h0
        subst h0
        omega
      have ha1_lt : a1 < a := by
        have hp2 : 2 ≤ p := hp.1
        have : 1 * a1 < p * a1 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hval1 : ∀ q : Nat, IsPrime q → padicVal q a1 ≤ padicVal q b1 := by
        intro q hq
        have hqa := hval q hq
        rw [ha1_eq, hb1_eq, padicVal_mul hq (by have := hp.1; omega) ha1_ne,
          padicVal_mul hq (by have := hp.1; omega) hb1_ne] at hqa
        omega
      rcases ih a1 b1 (by omega) ha1_ne hb1_ne hval1 with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hb1_eq, hu, ha1_eq, Nat.mul_assoc]

theorem dvd_of_forall_prime_padicVal_le {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : ∀ p : Nat, IsPrime p → padicVal p a ≤ padicVal p b) : a ∣ b :=
  dvd_of_forall_prime_padicVal_le_aux a a b (Nat.le_refl a) ha hb hval

theorem eq_of_forall_prime_padicVal_eq {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : ∀ p : Nat, IsPrime p → padicVal p a = padicVal p b) : a = b := by
  have hab : a ∣ b := dvd_of_forall_prime_padicVal_le ha hb (fun p hp => by
    rw [hval p hp]; exact Nat.le_refl _)
  have hba : b ∣ a := dvd_of_forall_prime_padicVal_le hb ha (fun p hp => by
    rw [hval p hp]; exact Nat.le_refl _)
  exact Nat.dvd_antisymm hab hba

/-! ## Section 5: Legendre Factorial Valuation Formula in Pure Init -/

def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => legendreSum p n j + n / (p ^ (j + 1))

def indDivSum (p m : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => indDivSum p m j + (if p ^ (j + 1) ∣ m then 1 else 0)

theorem count_multiples_step (d n : Nat) :
    (n + 1) / d = n / d + (if d ∣ (n + 1) then 1 else 0) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hd_pos : 0 < d := by omega
    have hdiv := Nat.div_add_mod n d
    by_cases hrem : n % d + 1 = d
    · have heq : n + 1 = d * (n / d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdvd : d ∣ (n + 1) := ⟨n / d + 1, heq⟩
      rw [ite_pos hdvd, heq, Nat.mul_div_right _ hd_pos]
    · have hlt : n % d + 1 < d := by
        have : n % d < d := Nat.mod_lt n hd_pos
        omega
      have hndvd : ¬ (d ∣ (n + 1)) := by
        rintro ⟨q, hq⟩
        have hmod0 : (n + 1) % d = 0 := by
          rw [hq, Nat.mul_comm]
          exact Nat.mul_mod_left q d
        have hrew : n + 1 = (n % d + 1) + d * (n / d) := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at hmod0
        omega
      rw [ite_neg hndvd, Nat.add_zero]
      have hrew : n + 1 = (n % d + 1) + d * (n / d) := by omega
      rw [hrew, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_zero_iff.mpr (Or.inr hlt)]
      omega

theorem indDivSum_eq_self_of_le {p m : Nat} (hp : 2 ≤ p) (hm : m ≠ 0) :
    ∀ j : Nat, j ≤ padicVal p m → indDivSum p m j = j
  | 0, _ => rfl
  | j1 + 1, hjle => by
    unfold indDivSum
    have hdvd : p ^ (j1 + 1) ∣ m := (le_padicVal_iff_pow_dvd hp hm).mp hjle
    rw [ite_pos hdvd, indDivSum_eq_self_of_le hp hm j1 (by omega)]

theorem indDivSum_eq_padicVal {p m : Nat} (hp : 2 ≤ p) (hm : m ≠ 0) :
    ∀ L : Nat, padicVal p m ≤ L → indDivSum p m L = padicVal p m := by
  intro L
  induction L with
  | zero =>
    intro hle
    have hv0 : padicVal p m = 0 := by omega
    rw [hv0]
    rfl
  | succ L1 ih =>
    intro hle
    by_cases hlt : padicVal p m ≤ L1
    · unfold indDivSum
      have hnd : ¬ (p ^ (L1 + 1) ∣ m) := by
        intro hdvd
        have : L1 + 1 ≤ padicVal p m := (le_padicVal_iff_pow_dvd hp hm).mpr hdvd
        omega
      rw [ite_neg hnd, Nat.add_zero]
      exact ih hlt
    · have heq : padicVal p m = L1 + 1 := by omega
      have h1 := indDivSum_eq_self_of_le hp hm (L1 + 1) (by omega)
      omega

/-- Legendre's exact formula for `v_p(n!)` for any truncation depth `L ≥ n`. -/
theorem padicVal_fact_eq_legendre {p : Nat} (hp : IsPrime p) :
    ∀ (n L : Nat), n ≤ L → padicVal p (fact n) = legendreSum p n L := by
  intro n
  induction n with
  | zero =>
    intro L _
    have hzero : ∀ r : Nat, legendreSum p 0 r = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r1 ihr =>
        unfold legendreSum
        rw [ihr, Nat.zero_div, Nat.add_zero]
    rw [hzero L]
    exact padicVal_one p hp.1
  | succ n1 ih =>
    intro L hnL
    rw [fact_succ, padicVal_mul hp (by omega) (by have := fact_pos n1; omega)]
    rw [ih L (by omega)]
    have hpow_gt : ∀ e : Nat, e < p ^ e := by
      intro e
      induction e with
      | zero => exact Nat.zero_lt_one
      | succ e1 ihe =>
        rw [Nat.pow_succ]
        have hp2 : 2 ≤ p := hp.1
        have hmul : p ^ e1 * 2 ≤ p ^ e1 * p := Nat.mul_le_mul_left _ hp2
        omega
    have hv_le : padicVal p (n1 + 1) ≤ L := by
      have hdvd := pow_padicVal_dvd hp.1 (n := n1 + 1) (by omega)
      have hle1 : p ^ padicVal p (n1 + 1) ≤ n1 + 1 := Nat.le_of_dvd (by omega) hdvd
      have hlt1 := hpow_gt (padicVal p (n1 + 1))
      omega
    have hstep : ∀ r : Nat,
        legendreSum p (n1 + 1) r = legendreSum p n1 r + indDivSum p (n1 + 1) r := by
      intro r
      induction r with
      | zero => rfl
      | succ r1 ihr =>
        unfold legendreSum indDivSum
        rw [count_multiples_step (p ^ (r1 + 1)) n1, ihr]
        omega
    rw [hstep L, indDivSum_eq_padicVal hp.1 (by omega) L hv_le, Nat.add_comm]

/-! ## Section 6: Sylvester-Schur-Erdos Max-p-Power Witness Deletion & Smooth Block Bounds -/

def maxValIdx (p u : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | t + 1 =>
    let prev := maxValIdx p u t
    if padicVal p (u + 1 + prev) < padicVal p (u + 1 + t) then t else prev

theorem maxValIdx_succ_succ (p u t : Nat) :
    maxValIdx p u (t + 2) =
      (if padicVal p (u + 1 + maxValIdx p u (t + 1)) < padicVal p (u + 1 + (t + 1))
       then t + 1 else maxValIdx p u (t + 1)) := rfl

theorem maxValIdx_lt (p u : Nat) : ∀ {t : Nat}, 0 < t → maxValIdx p u t < t
  | 1, _ => Nat.zero_lt_one
  | t + 2, _ => by
    rw [maxValIdx_succ_succ]
    have ih := maxValIdx_lt p u (t := t + 1) (by omega)
    by_cases hcmp : padicVal p (u + 1 + maxValIdx p u (t + 1)) < padicVal p (u + 1 + (t + 1))
    · rw [ite_pos hcmp]; omega
    · rw [ite_neg hcmp]; omega

theorem maxValIdx_ge (p u : Nat) :
    ∀ {t i : Nat}, i < t → padicVal p (u + 1 + i) ≤ padicVal p (u + 1 + maxValIdx p u t)
  | 0, _, hi => by omega
  | 1, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    exact Nat.le_refl _
  | t + 2, i, hi => by
    rw [maxValIdx_succ_succ]
    by_cases hcmp : padicVal p (u + 1 + maxValIdx p u (t + 1)) < padicVal p (u + 1 + (t + 1))
    · rw [ite_pos hcmp]
      by_cases hieq : i = t + 1
      · subst hieq; exact Nat.le_refl _
      · have ih := maxValIdx_ge p u (t := t + 1) (i := i) (by omega)
        omega
    · rw [ite_neg hcmp]
      by_cases hieq : i = t + 1
      · subst hieq; omega
      · exact maxValIdx_ge p u (t := t + 1) (i := i) (by omega)

/-- Product of `u + 1 + i` over `0 ≤ i < t` satisfying boolean filter `keep i = true`. -/
def blockFilteredProd (u : Nat) (keep : Nat → Bool) : Nat → Nat
  | 0 => 1
  | t + 1 =>
    blockFilteredProd u keep t * (if keep t then u + 1 + t else 1)

theorem blockFilteredProd_pos (u : Nat) (keep : Nat → Bool) :
    ∀ t : Nat, 0 < blockFilteredProd u keep t
  | 0 => Nat.zero_lt_one
  | t + 1 => by
    unfold blockFilteredProd
    refine Nat.mul_pos (blockFilteredProd_pos u keep t) ?_
    cases keep t <;> simp <;> omega

theorem blockFilteredProd_all_true (u : Nat) :
    ∀ t : Nat, blockFilteredProd u (fun _ => true) t = blockProd u t
  | 0 => rfl
  | t + 1 => by
    unfold blockFilteredProd
    rw [blockProd_succ, blockFilteredProd_all_true u t]
    simp [Nat.add_assoc, Nat.add_comm 1 t]

theorem blockFilteredProd_split (u : Nat) (keep : Nat → Bool) :
    ∀ t : Nat,
      blockFilteredProd u keep t * blockFilteredProd u (fun i => !keep i) t = blockProd u t
  | 0 => rfl
  | t + 1 => by
    unfold blockFilteredProd
    rw [blockProd_succ]
    have ih := blockFilteredProd_split u keep t
    cases hk : keep t
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.mul_one]
      rw [← Nat.mul_assoc, ih]
      have : u + 1 + t = u + t + 1 := by omega
      rw [this]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.mul_one]
      calc
        (blockFilteredProd u keep t * (u + 1 + t)) * blockFilteredProd u (fun i => !keep i) t
            = (blockFilteredProd u keep t * blockFilteredProd u (fun i => !keep i) t) * (u + 1 + t) := by
              rw [Nat.mul_assoc, Nat.mul_comm (u + 1 + t), ← Nat.mul_assoc]
        _ = blockProd u t * (u + t + 1) := by
              rw [ih]
              have : u + 1 + t = u + t + 1 := by omega
              rw [this]

/-- Distance product `∏_{i < r, i ≠ w} |i - w|`. -/
def distDeletedProd (w : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 =>
    distDeletedProd w r * (if r = w then 1 else if r < w then w - r else r - w)

theorem distDeletedProd_pos (w : Nat) : ∀ r : Nat, 0 < distDeletedProd w r
  | 0 => Nat.zero_lt_one
  | r + 1 => by
    unfold distDeletedProd
    refine Nat.mul_pos (distDeletedProd_pos w r) ?_
    by_cases hrw : r = w
    · rw [ite_pos hrw]; exact Nat.zero_lt_one
    · rw [ite_neg hrw]
      by_cases hlt : r < w
      · rw [ite_pos hlt]; omega
      · rw [ite_neg hlt]; omega

theorem distDeletedProd_le_w (w : Nat) :
    ∀ r : Nat, r ≤ w → distDeletedProd w r * fact (w - r) = fact w := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [distDeletedProd]
  | succ r1 ih =>
    intro hrle
    unfold distDeletedProd
    have hne : ¬ (r1 = w) := by omega
    have hlt : r1 < w := by omega
    rw [ite_neg hne, ite_pos hlt]
    have hsub : w - r1 = (w - (r1 + 1)) + 1 := by omega
    have hfact : (w - r1) * fact (w - (r1 + 1)) = fact (w - r1) := by
      have hf := fact_succ (w - (r1 + 1))
      rw [← hsub] at hf
      exact hf.symm
    calc
      (distDeletedProd w r1 * (w - r1)) * fact (w - (r1 + 1))
          = distDeletedProd w r1 * ((w - r1) * fact (w - (r1 + 1))) := by rw [Nat.mul_assoc]
      _ = distDeletedProd w r1 * fact (w - r1) := by rw [hfact]
      _ = fact w := ih (by omega)

theorem distDeletedProd_eq_mul_fact (w : Nat) :
    ∀ t : Nat, w < t → distDeletedProd w t = fact w * fact (t - 1 - w) := by
  intro t
  induction t with
  | zero =>
    intro hw
    omega
  | succ t1 ih =>
    intro hw
    by_cases hwt1 : w = t1
    · subst hwt1
      unfold distDeletedProd
      rw [ite_pos rfl, Nat.mul_one]
      have h0 := distDeletedProd_le_w w w (Nat.le_refl w)
      simp [fact_zero] at h0 ⊢
      exact h0
    · have hwlt : w < t1 := by omega
      unfold distDeletedProd
      have hne : ¬ (t1 = w) := by omega
      have hnlt : ¬ (t1 < w) := by omega
      rw [ite_neg hne, ite_neg hnlt, ih hwlt]
      have hsub : t1 + 1 - 1 - w = (t1 - 1 - w) + 1 := by omega
      have hterm : t1 - w = (t1 - 1 - w) + 1 := by omega
      rw [hsub, hterm, fact_succ, Nat.mul_assoc,
        Nat.mul_comm (t1 - 1 - w + 1) (fact (t1 - 1 - w))]

theorem padicVal_filtered_le_distDeleted {p u w t_lim : Nat} (hp : IsPrime p)
    (hw_max : ∀ i : Nat, i < t_lim → padicVal p (u + 1 + i) ≤ padicVal p (u + 1 + w))
    (keep : Nat → Bool) (hkeep_w : keep w = false) :
    ∀ r : Nat, r ≤ t_lim →
      padicVal p (blockFilteredProd u keep r) ≤ padicVal p (distDeletedProd w r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [blockFilteredProd, distDeletedProd]
  | succ r1 ih =>
    intro hrle
    unfold blockFilteredProd distDeletedProd
    have hpos1 : blockFilteredProd u keep r1 ≠ 0 := by
      have := blockFilteredProd_pos u keep r1; omega
    have hpos2 : (if keep r1 then u + 1 + r1 else 1) ≠ 0 := by
      cases keep r1 <;> simp <;> omega
    have hpos3 : distDeletedProd w r1 ≠ 0 := by
      have := distDeletedProd_pos w r1; omega
    have hpos4 : (if r1 = w then 1 else if r1 < w then w - r1 else r1 - w) ≠ 0 := by
      by_cases h1 : r1 = w
      · rw [ite_pos h1]; omega
      · rw [ite_neg h1]
        by_cases h2 : r1 < w
        · rw [ite_pos h2]; omega
        · rw [ite_neg h2]; omega
    rw [padicVal_mul hp hpos1 hpos2, padicVal_mul hp hpos3 hpos4]
    have ih_sub := ih (by omega)
    have hterm_le :
        padicVal p (if keep r1 then u + 1 + r1 else 1) ≤
          padicVal p (if r1 = w then 1 else if r1 < w then w - r1 else r1 - w) := by
      by_cases hrw : r1 = w
      · subst hrw
        rw [hkeep_w, ite_pos rfl]
        simp
      · rw [ite_neg hrw]
        cases hk : keep r1
        · simp [padicVal_one p hp.1]
        · simp only [↓reduceIte]
          have hmax := hw_max r1 (by omega)
          have hdvd_r1 : p ^ padicVal p (u + 1 + r1) ∣ (u + 1 + r1) :=
            pow_padicVal_dvd hp.1 (by omega)
          have hdvd_w : p ^ padicVal p (u + 1 + r1) ∣ (u + 1 + w) :=
            (le_padicVal_iff_pow_dvd hp.1 (by omega)).mp hmax
          by_cases hlt : r1 < w
          · rw [ite_pos hlt]
            have hdiff : w - r1 = (u + 1 + w) - (u + 1 + r1) := by omega
            have hdvd_diff : p ^ padicVal p (u + 1 + r1) ∣ (w - r1) := by
              rw [hdiff]
              exact Nat.dvd_sub hdvd_w hdvd_r1
            exact (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr hdvd_diff
          · rw [ite_neg hlt]
            have hdiff : r1 - w = (u + 1 + r1) - (u + 1 + w) := by omega
            have hdvd_diff : p ^ padicVal p (u + 1 + r1) ∣ (r1 - w) := by
              rw [hdiff]
              exact Nat.dvd_sub hdvd_r1 hdvd_w
            exact (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr hdvd_diff
    omega

/-- Core Sylvester-Schur-Erdos Witness-Deletion Valuation Lemma:
    If boolean filter `keep` excludes the max-`p`-power witness `maxValIdx p u t`,
    then `v_p(∏_{keep i} (u + 1 + i)) ≤ v_p((t - 1)!)`. -/
theorem sum_padicVal_excluding_witness_le_fact {p u t : Nat} (hp : IsPrime p) (ht : 0 < t)
    (keep : Nat → Bool) (hexcl : keep (maxValIdx p u t) = false) :
    padicVal p (blockFilteredProd u keep t) ≤ padicVal p (fact (t - 1)) := by
  let w := maxValIdx p u t
  have hwlt : w < t := maxValIdx_lt p u ht
  have h1 := padicVal_filtered_le_distDeleted (t_lim := t) hp
    (fun i hi => maxValIdx_ge p u hi) keep hexcl t (Nat.le_refl t)
  have h2 : distDeletedProd w t = fact w * fact (t - 1 - w) :=
    distDeletedProd_eq_mul_fact w t hwlt
  have hdvd : fact w * fact (t - 1 - w) ∣ fact (t - 1) := by
    refine ⟨binom (t - 1) w, ?_⟩
    rw [Nat.mul_comm]
    exact (binom_mul_fact_mul_fact (by omega : w ≤ t - 1)).symm
  have h3 : padicVal p (distDeletedProd w t) ≤ padicVal p (fact (t - 1)) := by
    rw [h2]
    exact padicVal_le_of_dvd hp.1 (by have := fact_pos (t - 1); omega) hdvd
  exact Nat.le_trans h1 h3

/-- Erdos's 1934 (p. 283) & 1955 (p. 126 Lemma) Binomial Prime-Power Bound:
    `p ^ v_p(binom(u + t, t)) ≤ u + t` for `0 < u + t`, derived directly from witness deletion! -/
theorem pow_padicVal_binom_le {p u t : Nat} (hp : IsPrime p) (hut : 0 < u + t) :
    p ^ padicVal p (binom (u + t) t) ≤ u + t := by
  cases t with
  | zero =>
    rw [Nat.add_zero, binom_zero_right, padicVal_one p hp.1, Nat.pow_zero]
    omega
  | succ t1 =>
    let w := maxValIdx p u (t1 + 1)
    have hwlt : w < t1 + 1 := maxValIdx_lt p u (by omega)
    let keep : Nat → Bool := fun i => !(decide (i = w))
    have hexcl : keep w = false := by simp [keep]
    have hv_del := sum_padicVal_excluding_witness_le_fact hp (by omega : 0 < t1 + 1) keep hexcl
    have hsplit := blockFilteredProd_split u keep (t1 + 1)
    have hsingle : ∀ r : Nat,
        blockFilteredProd u (fun i => !keep i) r = (if w < r then u + 1 + w else 1) := by
      intro r
      induction r with
      | zero => simp [blockFilteredProd]
      | succ r1 ihr =>
        unfold blockFilteredProd
        rw [ihr]
        have hnotkeep : (!keep r1) = decide (r1 = w) := by simp [keep]
        rw [hnotkeep]
        by_cases hrw : r1 = w
        · subst hrw
          simp
        · have hdec : decide (r1 = w) = false := decide_eq_false hrw
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
          by_cases hlt1 : w < r1
          · rw [ite_pos hlt1, ite_pos (by omega : w < r1 + 1)]
          · rw [ite_neg hlt1, ite_neg (by omega : ¬ (w < r1 + 1))]
    rw [hsingle (t1 + 1), ite_pos hwlt] at hsplit
    have hfb := fact_mul_binom_eq_blockProd u (t1 + 1)
    have hbin_pos : binom (u + (t1 + 1)) (t1 + 1) ≠ 0 := by
      have := binom_pos (n := u + (t1 + 1)) (k := t1 + 1) (by omega); omega
    have hfact_ne : fact (t1 + 1) ≠ 0 := by have := fact_pos (t1 + 1); omega
    have hbf_ne : blockFilteredProd u keep (t1 + 1) ≠ 0 := by
      have := blockFilteredProd_pos u keep (t1 + 1); omega
    have hv_eq :
        padicVal p (fact (t1 + 1)) + padicVal p (binom (u + (t1 + 1)) (t1 + 1)) =
          padicVal p (blockFilteredProd u keep (t1 + 1)) + padicVal p (u + 1 + w) := by
      rw [← padicVal_mul hp hfact_ne hbin_pos, hfb, ← hsplit,
        padicVal_mul hp hbf_ne (by omega)]
    have hfact_dvd : fact t1 ∣ fact (t1 + 1) := ⟨t1 + 1, by rw [fact_succ, Nat.mul_comm]⟩
    have hv_fact_le : padicVal p (fact t1) ≤ padicVal p (fact (t1 + 1)) :=
      padicVal_le_of_dvd hp.1 hfact_ne hfact_dvd
    have hv_le_w : padicVal p (binom (u + (t1 + 1)) (t1 + 1)) ≤ padicVal p (u + 1 + w) := by
      simp at hv_del
      omega
    have hpow_dvd : p ^ padicVal p (binom (u + (t1 + 1)) (t1 + 1)) ∣ (u + 1 + w) :=
      (le_padicVal_iff_pow_dvd hp.1 (by omega)).mp hv_le_w
    have hpow_le : p ^ padicVal p (binom (u + (t1 + 1)) (t1 + 1)) ≤ u + 1 + w :=
      Nat.le_of_dvd (by omega) hpow_dvd
    omega

/-! ## Section 7: Witness-Set Deletion on k-Smooth Blocks & Sharpened Binomial Bounds -/

def witnessIndices (u t : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => maxValIdx p u t :: witnessIndices u t ps

theorem witnessIndices_length (u t : Nat) :
    ∀ ps : List Nat, (witnessIndices u t ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [witnessIndices, witnessIndices_length u t ps]

def listContainsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (x = y) || listContainsNat x ys

theorem listContainsNat_cons (x y : Nat) (ys : List Nat) :
    listContainsNat x (y :: ys) = (decide (x = y) || listContainsNat x ys) := rfl

theorem listContainsNat_of_mem {x : Nat} :
    ∀ {ys : List Nat}, x ∈ ys → listContainsNat x ys = true
  | [], h => by contradiction
  | _ :: _, h => by
    unfold listContainsNat
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp
    · rw [listContainsNat_of_mem hmem, Bool.or_true]

theorem mem_witnessIndices_of_mem (u t : Nat) :
    ∀ {p : Nat} {ps : List Nat}, p ∈ ps → maxValIdx p u t ∈ witnessIndices u t ps
  | _, [], h => by contradiction
  | _, _ :: _, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp [witnessIndices]
    · simp [witnessIndices, mem_witnessIndices_of_mem u t hmem]

def isNotWitnessBool (u t k i : Nat) : Bool :=
  !listContainsNat i (witnessIndices u t (primesUpTo k))

def isWitnessBool (u t k i : Nat) : Bool :=
  !isNotWitnessBool u t k i

def countKeep (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => countKeep keep j + (if keep j then 1 else 0)

theorem countKeep_succ (keep : Nat → Bool) (j : Nat) :
    countKeep keep (j + 1) = countKeep keep j + (if keep j then 1 else 0) := rfl

theorem countKeep_ext (f1 f2 : Nat → Bool) (heq : ∀ i : Nat, f1 i = f2 i) :
    ∀ r : Nat, countKeep f1 r = countKeep f2 r
  | 0 => rfl
  | r1 + 1 => by
    rw [countKeep_succ, countKeep_succ, countKeep_ext f1 f2 heq r1, heq r1]

theorem countKeep_add_not (keep : Nat → Bool) :
    ∀ r : Nat, countKeep keep r + countKeep (fun i => !keep i) r = r
  | 0 => rfl
  | r1 + 1 => by
    rw [countKeep_succ, countKeep_succ]
    have ih := countKeep_add_not keep r1
    cases keep r1 <;> simp <;> omega

theorem countKeep_listContains_cons_le (w : Nat) (ws1 : List Nat) :
    ∀ j : Nat,
      countKeep (fun m => listContainsNat m (w :: ws1)) j ≤
        countKeep (fun m => listContainsNat m ws1) j + (if w < j then 1 else 0)
  | 0 => Nat.le_refl 0
  | j1 + 1 => by
    rw [countKeep_succ, countKeep_succ]
    have ihj := countKeep_listContains_cons_le w ws1 j1
    rw [listContainsNat_cons j1 w ws1]
    by_cases hjw : j1 = w
    · subst hjw
      rw [ite_neg (Nat.lt_irrefl j1), Nat.add_zero] at ihj
      rw [ite_pos (Nat.lt_succ_self j1), decide_eq_true rfl, Bool.true_or]
      simp only [↓reduceIte]
      cases listContainsNat j1 ws1 <;> simp <;> omega
    · rw [decide_eq_false hjw, Bool.false_or]
      by_cases hlt1 : w < j1
      · rw [ite_pos hlt1] at ihj
        rw [ite_pos (by omega : w < j1 + 1)]
        cases listContainsNat j1 ws1 <;> simp <;> omega
      · rw [ite_neg hlt1, Nat.add_zero] at ihj
        rw [ite_neg (by omega : ¬ (w < j1 + 1)), Nat.add_zero]
        cases listContainsNat j1 ws1 <;> simp <;> omega

theorem countKeep_listContains_le_length :
    ∀ (ws : List Nat) (r : Nat),
      countKeep (fun m => listContainsNat m ws) r ≤ ws.length
  | [], 0 => Nat.le_refl 0
  | [], r1 + 1 => by
    rw [countKeep_succ]
    have ih := countKeep_listContains_le_length [] r1
    have hfalse : listContainsNat r1 [] = false := rfl
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih
  | w :: ws1, r => by
    have h1 := countKeep_listContains_cons_le w ws1 r
    have h2 := countKeep_listContains_le_length ws1 r
    simp only [List.length_cons]
    by_cases hlt : w < r
    · rw [ite_pos hlt] at h1
      omega
    · rw [ite_neg hlt] at h1
      omega

theorem blockFilteredProd_le_pow_count {t_max : Nat} (u B : Nat) (keep : Nat → Bool)
    (hbnd : ∀ i : Nat, i < t_max → keep i = true → u + 1 + i ≤ B) :
    ∀ r : Nat, r ≤ t_max →
      blockFilteredProd u keep r ≤ B ^ countKeep keep r
  | 0, _ => by simp [blockFilteredProd, countKeep]
  | r1 + 1, hrle => by
    unfold blockFilteredProd
    rw [countKeep_succ]
    have ih_sub := blockFilteredProd_le_pow_count u B keep hbnd r1 (by omega)
    cases hk : keep r1
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.add_zero]
      exact ih_sub
    · simp only [↓reduceIte, Nat.pow_succ]
      exact Nat.mul_le_mul ih_sub (hbnd r1 (by omega) hk)

theorem pow_le_blockFilteredProd (u : Nat) (keep : Nat → Bool) :
    ∀ r : Nat, (u + 1) ^ countKeep keep r ≤ blockFilteredProd u keep r
  | 0 => by simp [blockFilteredProd, countKeep]
  | r1 + 1 => by
    unfold blockFilteredProd
    rw [countKeep_succ]
    have ihr := pow_le_blockFilteredProd u keep r1
    cases hk : keep r1
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_one]
      exact ihr
    · simp only [↓reduceIte, Nat.pow_succ]
      exact Nat.mul_le_mul ihr (by omega)

theorem pow_le_pow_right_nat {b e1 e2 : Nat} (hb : 0 < b) (hle : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hdiff : e2 = e1 + (e2 - e1) := (Nat.add_sub_of_le hle).symm
  rw [hdiff, Nat.pow_add]
  have hp_pos : 1 ≤ b ^ (e2 - e1) := Nat.pow_pos hb
  calc
    b ^ e1 = b ^ e1 * 1 := (Nat.mul_one _).symm
    _ ≤ b ^ e1 * b ^ (e2 - e1) := Nat.mul_le_mul_left _ hp_pos

theorem pow_le_pow_left_nat {a b : Nat} (hle : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left_nat hle n) hle

/-- Master Witness-Deletion Divisibility Theorem:
    For any `k`-smooth block `{u + 1, ..., u + t}` (`t ≥ 1`), deleting at most `pi(k)`
    max-`p`-power witnesses leaves a product that DIVIDES `(t - 1)!`. -/
theorem smooth_block_deleted_prod_dvd_fact {k u t : Nat} (ht : 0 < t)
    (hsmooth : ∀ i : Nat, i < t → IsSmooth k (u + 1 + i)) :
    blockFilteredProd u (isNotWitnessBool u t k) t ∣ fact (t - 1) := by
  have hdel_smooth : ∀ r : Nat, r ≤ t →
      IsSmooth k (blockFilteredProd u (isNotWitnessBool u t k) r) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact isSmooth_one k
    | succ r1 ih =>
      intro hrle
      unfold blockFilteredProd
      cases isNotWitnessBool u t k r1
      · simp [ih (by omega)]
      · simp only [↓reduceIte]
        exact (ih (by omega)).mul (hsmooth r1 (by omega))
  have hds := hdel_smooth t (Nat.le_refl t)
  apply dvd_of_forall_prime_padicVal_le hds.1 (by have := fact_pos (t - 1); omega)
  intro p hp
  by_cases hpk : p ≤ k
  · have hmem : p ∈ primesUpTo k := (mem_primesUpTo_iff k p).mpr ⟨hp, hpk⟩
    have hwmem : maxValIdx p u t ∈ witnessIndices u t (primesUpTo k) :=
      mem_witnessIndices_of_mem u t hmem
    have hexcl : isNotWitnessBool u t k (maxValIdx p u t) = false := by
      unfold isNotWitnessBool
      rw [listContainsNat_of_mem hwmem]
      rfl
    exact sum_padicVal_excluding_witness_le_fact hp ht (isNotWitnessBool u t k) hexcl
  · have hnd : ¬ (p ∣ blockFilteredProd u (isNotWitnessBool u t k) t) := by
      intro hpd
      exact hpk (hds.2 p hp hpd)
    rw [padicVal_of_not_dvd hnd]
    exact Nat.zero_le _

/-- Sharpened Sylvester-Schur-Erdos Smooth-Block Inequality:
    If `{u + 1, ..., u + t}` (`t ≥ 1`) are all `k`-smooth, then
    `t * binom (u + t) t ≤ (u + t) ^ primeCounting k`
    (strengthening Erdos 1955 eq. (7) `binom (u + t) t ≤ (u + t) ^ primeCounting k` by a factor of `t`). -/
theorem smooth_block_mul_binom_le_pow_primeCounting {k u t : Nat} (ht : 0 < t)
    (hsmooth : ∀ i : Nat, i < t → IsSmooth k (u + 1 + i)) :
    t * binom (u + t) t ≤ (u + t) ^ primeCounting k := by
  have hdvd := smooth_block_deleted_prod_dvd_fact ht hsmooth
  have hdel_le : blockFilteredProd u (isNotWitnessBool u t k) t ≤ fact (t - 1) :=
    Nat.le_of_dvd (fact_pos (t - 1)) hdvd
  let ws := witnessIndices u t (primesUpTo k)
  have hwit_le1 := blockFilteredProd_le_pow_count (t_max := t) u (u + t) (isWitnessBool u t k)
    (fun i hi _ => by omega) t (Nat.le_refl t)
  have hcnt_eq : countKeep (isWitnessBool u t k) t =
      countKeep (fun m => listContainsNat m ws) t := by
    apply countKeep_ext
    intro i
    unfold isWitnessBool isNotWitnessBool
    simp [ws]
  have hcnt_le : countKeep (isWitnessBool u t k) t ≤ primeCounting k := by
    rw [hcnt_eq]
    have hc := countKeep_listContains_le_length ws t
    have hlen : ws.length = primeCounting k := by
      simp [ws, witnessIndices_length, primeCounting]
    omega
  have hwit_le2 : blockFilteredProd u (isWitnessBool u t k) t ≤ (u + t) ^ primeCounting k :=
    Nat.le_trans hwit_le1 (pow_le_pow_right_nat (by omega) hcnt_le)
  have hsplit := blockFilteredProd_split u (isNotWitnessBool u t k) t
  have hfb := fact_mul_binom_eq_blockProd u t
  have hfact_split : fact t = fact (t - 1) * t := by
    cases t with
    | zero => omega
    | succ t1 =>
      rw [fact_succ, Nat.mul_comm]
      rfl
  have hprod_le :
      fact (t - 1) * (t * binom (u + t) t) ≤ fact (t - 1) * ((u + t) ^ primeCounting k) := by
    calc
      fact (t - 1) * (t * binom (u + t) t)
          = fact t * binom (u + t) t := by rw [← Nat.mul_assoc, ← hfact_split]
      _ = blockProd u t := hfb
      _ = blockFilteredProd u (isNotWitnessBool u t k) t *
            blockFilteredProd u (isWitnessBool u t k) t := by
            rw [← hsplit]; rfl
      _ ≤ fact (t - 1) * ((u + t) ^ primeCounting k) := Nat.mul_le_mul hdel_le hwit_le2
  exact Nat.le_of_mul_le_mul_left hprod_le (fact_pos (t - 1))

theorem erdos1955_smooth_block_binom_le {k u t : Nat} (ht : 0 < t)
    (hsmooth : ∀ i : Nat, i < t → IsSmooth k (u + 1 + i)) :
    binom (u + t) t ≤ (u + t) ^ primeCounting k := by
  have h1 := smooth_block_mul_binom_le_pow_primeCounting ht hsmooth
  have h2 : 1 * binom (u + t) t ≤ t * binom (u + t) t :=
    Nat.mul_le_mul_right (binom (u + t) t) ht
  omega

/-- Witness-Deletion Lower-vs-Factorial Bound: `(u + 1) ^ (t - pi(k)) ≤ (t - 1)!`. -/
theorem smooth_block_pow_sub_primeCounting_le_fact {k u t : Nat} (ht : 0 < t)
    (hsmooth : ∀ i : Nat, i < t → IsSmooth k (u + 1 + i)) :
    (u + 1) ^ (t - primeCounting k) ≤ fact (t - 1) := by
  have hdvd := smooth_block_deleted_prod_dvd_fact ht hsmooth
  have hdel_le : blockFilteredProd u (isNotWitnessBool u t k) t ≤ fact (t - 1) :=
    Nat.le_of_dvd (fact_pos (t - 1)) hdvd
  let ws := witnessIndices u t (primesUpTo k)
  have hsum := countKeep_add_not (isNotWitnessBool u t k) t
  have hcnt_eq : countKeep (fun i => !isNotWitnessBool u t k i) t =
      countKeep (fun m => listContainsNat m ws) t := by
    apply countKeep_ext
    intro i
    unfold isNotWitnessBool
    simp [ws]
  have hcnt_w_le : countKeep (fun i => !isNotWitnessBool u t k i) t ≤ primeCounting k := by
    rw [hcnt_eq]
    have hc := countKeep_listContains_le_length ws t
    have hlen : ws.length = primeCounting k := by
      simp [ws, witnessIndices_length, primeCounting]
    omega
  have hcnt_not_ge : t - primeCounting k ≤ countKeep (isNotWitnessBool u t k) t := by
    omega
  exact Nat.le_trans
    (Nat.le_trans (pow_le_pow_right_nat (by omega) hcnt_not_ge)
      (pow_le_blockFilteredProd u (isNotWitnessBool u t k) t))
    hdel_le

/-! ## Section 8: Cross-Multiplied Binomial Lower Bound & Two-Regime Synthesis -/

/-- Erdos 1955 eq. (6) exact cross-multiplied lower bound: `(u + t)^t ≤ t^t * binom(u + t, t)`. -/
theorem pow_add_le_pow_mul_binom : ∀ (t u : Nat),
    (u + t) ^ t ≤ t ^ t * binom (u + t) t
  | 0, _ => by simp
  | t + 1, u => by
    cases t with
    | zero =>
      simp [binom_one_right (u + 1)]
    | succ t1 =>
      let r := t1 + 1
      have hr_pos : 0 < r := by omega
      have hrr_pos : 0 < r ^ r := Nat.pow_pos hr_pos
      have ih := pow_add_le_pow_mul_binom r u
      have hbase : r * (u + r + 1) ≤ (r + 1) * (u + r) := by
        have h1 : r * ((u + r) + 1) = r * (u + r) + r := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : (r + 1) * (u + r) = r * (u + r) + (u + r) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hpow_step : r ^ r * (u + r + 1) ^ r ≤ r ^ r * ((r + 1) ^ r * binom (u + r) r) := by
        calc
          r ^ r * (u + r + 1) ^ r = (r * (u + r + 1)) ^ r := by rw [Nat.mul_pow]
          _ ≤ ((r + 1) * (u + r)) ^ r := pow_le_pow_left_nat hbase r
          _ = (r + 1) ^ r * (u + r) ^ r := by rw [Nat.mul_pow]
          _ ≤ (r + 1) ^ r * (r ^ r * binom (u + r) r) := Nat.mul_le_mul_left _ ih
          _ = r ^ r * ((r + 1) ^ r * binom (u + r) r) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((r + 1) ^ r) (r ^ r), Nat.mul_assoc]
      have hcancelled : (u + r + 1) ^ r ≤ (r + 1) ^ r * binom (u + r) r :=
        Nat.le_of_mul_le_mul_left hpow_step hrr_pos
      have hadd_eq : u + (r + 1) = u + r + 1 := by omega
      rw [hadd_eq]
      calc
        (u + r + 1) ^ (r + 1) = (u + r + 1) ^ r * (u + r + 1) := by rw [Nat.pow_succ]
        _ ≤ ((r + 1) ^ r * binom (u + r) r) * (u + r + 1) :=
          Nat.mul_le_mul_right _ hcancelled
        _ = (r + 1) ^ r * ((u + r + 1) * binom (u + r) r) := by
          rw [Nat.mul_assoc, Nat.mul_comm (binom (u + r) r) (u + r + 1)]
        _ = (r + 1) ^ r * (binom (u + r + 1) (r + 1) * (r + 1)) := by
          rw [add_one_mul_binom_eq (u + r) r]
        _ = ((r + 1) ^ r * (r + 1)) * binom (u + r + 1) (r + 1) := by
          rw [Nat.mul_comm (binom (u + r + 1) (r + 1)) (r + 1), ← Nat.mul_assoc]
        _ = (r + 1) ^ (r + 1) * binom (u + r + 1) (r + 1) := by
          rw [← Nat.pow_succ]

/-- Exact base-cancelled smooth-block bound: `(u + t) ^ (t - pi(k)) ≤ t ^ t`. -/
theorem smooth_block_pow_sub_le_pow {k u t : Nat} (ht : 0 < t)
    (hsmooth : ∀ i : Nat, i < t → IsSmooth k (u + 1 + i)) :
    (u + t) ^ (t - primeCounting k) ≤ t ^ t := by
  by_cases hle : t ≤ primeCounting k
  · have hsub : t - primeCounting k = 0 := by omega
    rw [hsub, Nat.pow_zero]
    exact Nat.pow_pos ht
  · have hbin := erdos1955_smooth_block_binom_le ht hsmooth
    have hlow := pow_add_le_pow_mul_binom t u
    have hcomb : (u + t) ^ (t - primeCounting k) * (u + t) ^ primeCounting k ≤
        t ^ t * (u + t) ^ primeCounting k := by
      calc
        (u + t) ^ (t - primeCounting k) * (u + t) ^ primeCounting k
            = (u + t) ^ (t - primeCounting k + primeCounting k) := (Nat.pow_add _ _ _).symm
        _ = (u + t) ^ t := by rw [Nat.sub_add_cancel (by omega)]
        _ ≤ t ^ t * binom (u + t) t := hlow
        _ ≤ t ^ t * (u + t) ^ primeCounting k := Nat.mul_le_mul_left _ hbin
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))

theorem le_of_pow_le_pow_base_ge_two {b e1 e2 : Nat} (hb : 2 ≤ b) (hpow : b ^ e1 ≤ b ^ e2) :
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

/-- Large-`u` pure-Nat exponent reduction:
    For `2 ≤ k`, `1 ≤ t ≤ k`, and `k ^ 14 ≤ (u + t) ^ 9` (`alpha = 14 / 9`),
    any `k`-smooth block `{u + 1, ..., u + t}` satisfies `5 * t ≤ 14 * primeCounting k`. -/
theorem smooth_block_large_u_bound {k u t : Nat} (hk : 2 ≤ k) (ht0 : 0 < t) (htk : t ≤ k)
    (hbig : k ^ 14 ≤ (u + t) ^ 9)
    (hsmooth : ∀ i : Nat, i < t → IsSmooth k (u + 1 + i)) :
    5 * t ≤ 14 * primeCounting k := by
  by_cases hle : t ≤ primeCounting k
  · omega
  · have hcancel := smooth_block_pow_sub_le_pow ht0 hsmooth
    have htk_pow : t ^ t ≤ k ^ t := pow_le_pow_left_nat htk t
    have hut_le : (u + t) ^ (t - primeCounting k) ≤ k ^ t := Nat.le_trans hcancel htk_pow
    have hpow9 :
        k ^ (14 * (t - primeCounting k)) ≤ k ^ (9 * t) := by
      calc
        k ^ (14 * (t - primeCounting k))
            = (k ^ 14) ^ (t - primeCounting k) := Nat.pow_mul k 14 _
        _ ≤ ((u + t) ^ 9) ^ (t - primeCounting k) := pow_le_pow_left_nat hbig _
        _ = (u + t) ^ (9 * (t - primeCounting k)) := (Nat.pow_mul _ 9 _).symm
        _ = (u + t) ^ ((t - primeCounting k) * 9) := by rw [Nat.mul_comm 9]
        _ = ((u + t) ^ (t - primeCounting k)) ^ 9 := Nat.pow_mul _ _ 9
        _ ≤ (k ^ t) ^ 9 := pow_le_pow_left_nat hut_le 9
        _ = k ^ (t * 9) := (Nat.pow_mul k t 9).symm
        _ = k ^ (9 * t) := by rw [Nat.mul_comm t 9]
    have hexp := le_of_pow_le_pow_base_ge_two hk hpow9
    have hdist : 14 * (t - primeCounting k) = 14 * t - 14 * primeCounting k :=
      Nat.mul_sub_left_distrib 14 t (primeCounting k)
    omega

theorem pow_lt_pow_left_nat {a b : Nat} (hab : a < b) : ∀ {n : Nat}, 0 < n → a ^ n < b ^ n
  | 0, h0 => by omega
  | 1, _ => by simpa using hab
  | n2 + 2, _ => by
    rw [Nat.pow_succ, Nat.pow_succ]
    have ih := pow_lt_pow_left_nat hab (n := n2 + 1) (by omega)
    have hb_pos : 0 < b := by omega
    calc
      a ^ (n2 + 1) * a ≤ a ^ (n2 + 1) * b := Nat.mul_le_mul_left _ (by omega)
      _ < b ^ (n2 + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb_pos

/-- Complete Two-Regime Erdos 1955 Synthesis Theorem in pure Init:
    Whenever `2 ≤ k`, `1 ≤ t ≤ k`, `14 * pi(k) < 5 * t`, `k ^ 98 ≤ t ^ 99`,
    and every `m ≥ k + 1` with `m ^ 9 < k ^ 14` admits a prime `p ≥ m` with
    `(p - m) ^ 11 ≤ m ^ 7` (Ingham 1937 exponent `7 / 11 > 5 / 8`),
    every consecutive block `[m, m + t)` (`m ≥ k + 1`) contains a non-`k`-smooth integer. -/
theorem erdos961_two_regime_prop_core {k t : Nat}
    (hk : 2 ≤ k) (ht0 : 0 < t) (htk : t ≤ k)
    (hlarge_budget : 14 * primeCounting k < 5 * t)
    (hsmall_budget : k ^ 98 ≤ t ^ 99)
    (hingham_gap : ∀ m : Nat, k + 1 ≤ m → m ^ 9 < k ^ 14 →
      ∃ p : Nat, IsPrime p ∧ m ≤ p ∧ (p - m) ^ 11 ≤ m ^ 7) :
    Erdos961PropCore k t := by
  intro m hm
  let u := m - 1
  by_cases hregime : k ^ 14 ≤ (u + t) ^ 9
  · cases Classical.em (∃ i : Nat, m ≤ i ∧ i < m + t ∧ ¬ IsSmooth k i) with
    | inl hex => exact hex
    | inr hnone =>
      exfalso
      have hall : ∀ idx : Nat, idx < t → IsSmooth k (u + 1 + idx) := by
        intro idx hidx
        cases Classical.em (IsSmooth k (u + 1 + idx)) with
        | inl hs => exact hs
        | inr hns =>
          exfalso
          exact hnone ⟨u + 1 + idx, by omega, by omega, hns⟩
      have hbound := smooth_block_large_u_bound hk ht0 htk hregime hall
      omega
  · have hm_le_ut : m ≤ u + t := by omega
    have hm9_lt : m ^ 9 < k ^ 14 := by
      have h1 : m ^ 9 ≤ (u + t) ^ 9 := pow_le_pow_left_nat hm_le_ut 9
      omega
    rcases hingham_gap m hm hm9_lt with ⟨p, hp, hmp, hgap⟩
    have hgap99 : (p - m) ^ 99 < t ^ 99 := by
      calc
        (p - m) ^ 99 = ((p - m) ^ 11) ^ 9 := Nat.pow_mul (p - m) 11 9
        _ ≤ (m ^ 7) ^ 9 := pow_le_pow_left_nat hgap 9
        _ = m ^ (7 * 9) := (Nat.pow_mul m 7 9).symm
        _ = m ^ (9 * 7) := by rfl
        _ = (m ^ 9) ^ 7 := Nat.pow_mul m 9 7
        _ < (k ^ 14) ^ 7 := pow_lt_pow_left_nat hm9_lt (by decide)
        _ = k ^ 98 := (Nat.pow_mul k 14 7).symm
        _ ≤ t ^ 99 := hsmall_budget
    have hpm_lt : p - m < t := by
      by_cases hlt : p - m < t
      · exact hlt
      · exfalso
        have hge : t ≤ p - m := by omega
        have hpow_ge : t ^ 99 ≤ (p - m) ^ 99 := pow_le_pow_left_nat hge 99
        omega
    exact ⟨p, hmp, by omega, not_isSmooth_of_prime_gt hp (by omega)⟩

end Erdos961SmoothBlocksCore
