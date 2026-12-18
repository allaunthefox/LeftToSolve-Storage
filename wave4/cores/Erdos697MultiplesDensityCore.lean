/-
  Erdos697MultiplesDensityCore.lean
  Zero-Mathlib (Init-only) Lean 4 formal core for Erdos Problem 697
  (Erdos697.erdos_697.variants.delta_lt and Erdos697.density_exists).

  Formalizes:
  1. Congruence parameterization (d % m = 1 % m and 1 < d iff d = k * m + 1 with 1 <= k),
     including the m = 0 empty-set boundary and the m = 1 exact witness d = 2.
  2. Constructive LCM periodicity of finite sets of multiples for arithmetic-progression
     divisors D_K(m) = {k * m + 1 : 1 <= k <= K}, exact quotient-remainder counting identity,
     Cesaro convergence error bounds, and strict < 1 density exclusion via n = 1.
  3. Subadditive union bound over a full period and strict subadditivity for K >= 2
     via common divisibility at n = 0.
  4. Exact rational harmonic sum cross-multiplication, arbitrary-degree Taylor and geometric
     exponential factor bounds, telescoping product < K * m + 1, and master strict
     bound C / L < (m^alpha + 1) / m.
-/

namespace Erdos697Core

/-! ## Section 1: Divisor Congruence Parameterization and Boundary Regimes -/

def modOneGtOne (m d : Nat) : Prop :=
  d % m = 1 % m ∧ 1 < d

theorem modOneGtOne_zero_false (d : Nat) : ¬ modOneGtOne 0 d := by
  intro h
  rcases h with ⟨hmod, hgt⟩
  simp [Nat.mod_zero] at hmod
  omega

theorem progDiv_pos (m k : Nat) : 0 < k * m + 1 := by
  omega

theorem progDiv_gt_one (m k : Nat) (hm : 0 < m) (hk : 1 ≤ k) : 1 < k * m + 1 := by
  have hkm : 1 ≤ k * m := by
    calc
      1 = 1 * 1 := by omega
      _ ≤ k * m := Nat.mul_le_mul hk hm
  omega

theorem progDiv_mod_eq (m k : Nat) : (k * m + 1) % m = 1 % m := by
  have hcomm : k * m + 1 = 1 + m * k := by
    rw [Nat.mul_comm k m, Nat.add_comm]
  rw [hcomm, Nat.add_mul_mod_self_left]

theorem progDiv_modOneGtOne (m k : Nat) (hm : 0 < m) (hk : 1 ≤ k) :
    modOneGtOne m (k * m + 1) :=
  ⟨progDiv_mod_eq m k, progDiv_gt_one m k hm hk⟩

theorem modOneGtOne_iff_exists_prog (m d : Nat) (hm : 0 < m) :
    modOneGtOne m d ↔ ∃ k : Nat, 1 ≤ k ∧ d = k * m + 1 := by
  constructor
  · intro h
    rcases h with ⟨hmod, hgt⟩
    by_cases hm1 : m = 1
    · refine ⟨d - 1, ?_, ?_⟩
      · omega
      · subst hm1
        omega
    · have hm2 : 1 < m := by omega
      have h1mod : 1 % m = 1 := Nat.mod_eq_of_lt hm2
      have hdmod : d % m = 1 := by rw [hmod, h1mod]
      have hdiv : (d / m) * m + d % m = d := by
        rw [Nat.mul_comm (d / m) m]
        exact Nat.div_add_mod d m
      have hq_pos : 1 ≤ d / m := by
        cases hq : d / m with
        | zero =>
            rw [hq, Nat.zero_mul, Nat.zero_add, hdmod] at hdiv
            omega
        | succ q1 =>
            omega
      refine ⟨d / m, hq_pos, ?_⟩
      rw [hdmod] at hdiv
      exact hdiv.symm
  · intro h
    rcases h with ⟨k, hk, rfl⟩
    exact progDiv_modOneGtOne m k hm hk

theorem progDiv_injective (m k1 k2 : Nat) (hm : 0 < m)
    (h : k1 * m + 1 = k2 * m + 1) : k1 = k2 := by
  have hmul : k1 * m = k2 * m := by omega
  exact Nat.eq_of_mul_eq_mul_right hm hmul

theorem m_eq_one_unique_divisor_below_three (d : Nat) :
    (modOneGtOne 1 d ∧ d < 3) ↔ d = 2 := by
  unfold modOneGtOne
  simp [Nat.mod_one]
  omega

/-! ## Section 2: Constructive LCM and Periodic Multiples Structure -/

def natLcm (a b : Nat) : Nat :=
  (a / Nat.gcd a b) * b

theorem dvd_natLcm_right (a b : Nat) : b ∣ natLcm a b :=
  ⟨a / Nat.gcd a b, Nat.mul_comm _ _⟩

theorem dvd_natLcm_left (a b : Nat) : a ∣ natLcm a b := by
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  rcases hgb with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  change (a / g) * b = a * k
  rw [hk, ← Nat.mul_assoc, Nat.div_mul_cancel hga]

theorem natLcm_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < natLcm a b := by
  unfold natLcm
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hg_le : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hq_pos : 0 < a / Nat.gcd a b := Nat.div_pos hg_le hg_pos
  exact Nat.mul_pos hq_pos hb

def periodLcm (m : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => natLcm (periodLcm m K) ((K + 1) * m + 1)

theorem periodLcm_pos (m K : Nat) : 0 < periodLcm m K := by
  induction K with
  | zero =>
      simp only [periodLcm]
      omega
  | succ K ih =>
      simp only [periodLcm]
      exact natLcm_pos (periodLcm m K) ((K + 1) * m + 1) ih (progDiv_pos m (K + 1))

theorem periodLcm_dvd_succ (m K : Nat) : periodLcm m K ∣ periodLcm m (K + 1) := by
  simp only [periodLcm]
  exact dvd_natLcm_left (periodLcm m K) ((K + 1) * m + 1)

theorem progDiv_dvd_periodLcm (m K k : Nat) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (k * m + 1) ∣ periodLcm m K := by
  induction K with
  | zero =>
      omega
  | succ K ih =>
      by_cases hEq : k = K + 1
      · subst hEq
        simp only [periodLcm]
        exact dvd_natLcm_right (periodLcm m K) ((K + 1) * m + 1)
      · have hk_le : k ≤ K := by omega
        exact Nat.dvd_trans (ih hk_le) (periodLcm_dvd_succ m K)

theorem periodLcm_ge_two (m K : Nat) (hm : 0 < m) (hK : 1 ≤ K) :
    2 ≤ periodLcm m K := by
  have hdvd : (1 * m + 1) ∣ periodLcm m K := progDiv_dvd_periodLcm m K 1 (by omega) hK
  have hle : 1 * m + 1 ≤ periodLcm m K := Nat.le_of_dvd (periodLcm_pos m K) hdvd
  omega

def dividesBool (d n : Nat) : Bool :=
  n % d == 0

theorem dividesBool_iff (d n : Nat) : dividesBool d n = true ↔ d ∣ n := by
  unfold dividesBool
  simp [Nat.dvd_iff_mod_eq_zero]

theorem dividesBool_add_multiple (d L n : Nat) (hdL : d ∣ L) :
    dividesBool d (n + L) = dividesBool d n := by
  rcases hdL with ⟨q, rfl⟩
  unfold dividesBool
  rw [Nat.add_mul_mod_self_left]

def isProgMultiple (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | K + 1, n => isProgMultiple m K n || dividesBool ((K + 1) * m + 1) n

theorem isProgMultiple_iff (m K n : Nat) :
    isProgMultiple m K n = true ↔ ∃ k : Nat, 1 ≤ k ∧ k ≤ K ∧ (k * m + 1) ∣ n := by
  induction K with
  | zero =>
      simp [isProgMultiple]
      intro k hk1 hk0
      omega
  | succ K ih =>
      simp [isProgMultiple, Bool.or_eq_true, ih, dividesBool_iff]
      constructor
      · intro h
        rcases h with ⟨k, hk1, hkK, hdvd⟩ | hdvd
        · exact ⟨k, hk1, by omega, hdvd⟩
        · exact ⟨K + 1, by omega, by omega, hdvd⟩
      · intro h
        rcases h with ⟨k, hk1, hkK1, hdvd⟩
        by_cases hEq : k = K + 1
        · subst hEq
          exact Or.inr hdvd
        · exact Or.inl ⟨k, hk1, by omega, hdvd⟩

theorem isProgMultiple_periodic_aux (m K L n : Nat)
    (hL : ∀ k : Nat, 1 ≤ k → k ≤ K → (k * m + 1) ∣ L) :
    isProgMultiple m K (n + L) = isProgMultiple m K n := by
  induction K with
  | zero =>
      rfl
  | succ K ih =>
      simp only [isProgMultiple]
      have h1 : isProgMultiple m K (n + L) = isProgMultiple m K n :=
        ih (fun k hk1 hkK => hL k hk1 (by omega))
      have h2 : dividesBool ((K + 1) * m + 1) (n + L) = dividesBool ((K + 1) * m + 1) n :=
        dividesBool_add_multiple ((K + 1) * m + 1) L n (hL (K + 1) (by omega) (by omega))
      rw [h1, h2]

theorem isProgMultiple_periodic (m K n : Nat) :
    isProgMultiple m K (n + periodLcm m K) = isProgMultiple m K n :=
  isProgMultiple_periodic_aux m K (periodLcm m K) n (progDiv_dvd_periodLcm m K)

theorem isProgMultiple_periodic_mul (m K n q : Nat) :
    isProgMultiple m K (n + q * periodLcm m K) = isProgMultiple m K n := by
  induction q with
  | zero =>
      simp
  | succ q ih =>
      have hsplit : n + (q + 1) * periodLcm m K = (n + q * periodLcm m K) + periodLcm m K := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hsplit, isProgMultiple_periodic, ih]

/-! ## Section 3: Exact Counting Function, Periodic Decomposition, and Strict < 1 Bound -/

def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

def countWindow (m K start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countWindow m K start len + boolToNat (isProgMultiple m K (start + len))

def countProgMultiples (m K N : Nat) : Nat :=
  countWindow m K 0 N

@[simp]
theorem countProgMultiples_zero (m K : Nat) : countProgMultiples m K 0 = 0 := rfl

theorem countProgMultiples_succ (m K N : Nat) :
    countProgMultiples m K (N + 1) =
      countProgMultiples m K N + boolToNat (isProgMultiple m K N) := by
  simp [countProgMultiples, countWindow]

theorem countWindow_le (m K start len : Nat) : countWindow m K start len ≤ len := by
  induction len with
  | zero =>
      simp [countWindow]
  | succ len ih =>
      simp [countWindow, boolToNat]
      split <;> omega

theorem countProgMultiples_le (m K N : Nat) : countProgMultiples m K N ≤ N :=
  countWindow_le m K 0 N

theorem countProgMultiples_zero_K (m N : Nat) : countProgMultiples m 0 N = 0 := by
  induction N with
  | zero =>
      rfl
  | succ N ih =>
      rw [countProgMultiples_succ, ih]
      rfl

theorem countWindow_add (m K start a b : Nat) :
    countWindow m K start (a + b) =
      countWindow m K start a + countWindow m K (start + a) b := by
  induction b with
  | zero =>
      simp [countWindow]
  | succ b ih =>
      simp [countWindow, ih, Nat.add_assoc]

theorem countWindow_shift_period_mul (m K start q len : Nat) :
    countWindow m K (start + q * periodLcm m K) len = countWindow m K start len := by
  induction len with
  | zero =>
      rfl
  | succ len ih =>
      simp [countWindow, ih]
      have harg : start + q * periodLcm m K + len = (start + len) + q * periodLcm m K := by
        omega
      rw [harg, isProgMultiple_periodic_mul]

theorem countProgMultiples_mul_period (m K q : Nat) :
    countProgMultiples m K (q * periodLcm m K) =
      q * countProgMultiples m K (periodLcm m K) := by
  induction q with
  | zero =>
      simp [countProgMultiples, countWindow]
  | succ q ih =>
      have hsplit : (q + 1) * periodLcm m K = q * periodLcm m K + periodLcm m K := by
        rw [Nat.add_mul, Nat.one_mul]
      unfold countProgMultiples at *
      rw [hsplit, countWindow_add, ih]
      have hshift : countWindow m K (0 + q * periodLcm m K) (periodLcm m K) =
          countWindow m K 0 (periodLcm m K) :=
        countWindow_shift_period_mul m K 0 q (periodLcm m K)
      rw [hshift, Nat.add_mul, Nat.one_mul]

theorem countProgMultiples_div_mod (m K N : Nat) :
    countProgMultiples m K N =
      (N / periodLcm m K) * countProgMultiples m K (periodLcm m K) +
        countProgMultiples m K (N % periodLcm m K) := by
  let L := periodLcm m K
  have hdecomp : N = (N / L) * L + N % L := by
    rw [Nat.mul_comm (N / L) L]
    exact (Nat.div_add_mod N L).symm
  conv =>
    lhs
    rw [hdecomp]
  unfold countProgMultiples
  rw [countWindow_add]
  have h1 : countWindow m K 0 ((N / L) * L) = (N / L) * countWindow m K 0 L :=
    countProgMultiples_mul_period m K (N / L)
  have h2 : countWindow m K (0 + (N / L) * L) (N % L) = countWindow m K 0 (N % L) :=
    countWindow_shift_period_mul m K 0 (N / L) (N % L)
  rw [h1, h2]

theorem cesaro_density_lower_bound (m K N : Nat) :
    N * countProgMultiples m K (periodLcm m K) ≤
      periodLcm m K * countProgMultiples m K N +
        periodLcm m K * countProgMultiples m K (periodLcm m K) := by
  have hLpos : 0 < periodLcm m K := periodLcm_pos m K
  have hmod_lt : N % periodLcm m K < periodLcm m K := Nat.mod_lt N hLpos
  have hN : N ≤ (N / periodLcm m K) * periodLcm m K + periodLcm m K := by
    have hdiv : periodLcm m K * (N / periodLcm m K) + N % periodLcm m K = N :=
      Nat.div_add_mod N (periodLcm m K)
    rw [Nat.mul_comm (periodLcm m K) (N / periodLcm m K)] at hdiv
    omega
  have hcount :
      (N / periodLcm m K) * countProgMultiples m K (periodLcm m K) ≤
        countProgMultiples m K N := by
    have hdm := countProgMultiples_div_mod m K N
    omega
  calc
    N * countProgMultiples m K (periodLcm m K)
        ≤ ((N / periodLcm m K) * periodLcm m K + periodLcm m K) *
            countProgMultiples m K (periodLcm m K) :=
          Nat.mul_le_mul_right _ hN
    _ = periodLcm m K * ((N / periodLcm m K) * countProgMultiples m K (periodLcm m K)) +
          periodLcm m K * countProgMultiples m K (periodLcm m K) := by
          rw [Nat.add_mul]
          simp [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ periodLcm m K * countProgMultiples m K N +
          periodLcm m K * countProgMultiples m K (periodLcm m K) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (periodLcm m K) hcount) _

theorem cesaro_density_upper_bound (m K N : Nat) :
    periodLcm m K * countProgMultiples m K N ≤
      N * countProgMultiples m K (periodLcm m K) + periodLcm m K * periodLcm m K := by
  let L := periodLcm m K
  let C := countProgMultiples m K L
  have hLpos : 0 < L := periodLcm_pos m K
  have hrem_le : countProgMultiples m K (N % L) ≤ L := by
    have h1 : countProgMultiples m K (N % L) ≤ N % L := countProgMultiples_le m K (N % L)
    have h2 : N % L < L := Nat.mod_lt N hLpos
    omega
  have hql_le : (N / L) * L ≤ N := by
    have hdiv : L * (N / L) + N % L = N := Nat.div_add_mod N L
    rw [Nat.mul_comm L (N / L)] at hdiv
    omega
  have hdm : countProgMultiples m K N = (N / L) * C + countProgMultiples m K (N % L) :=
    countProgMultiples_div_mod m K N
  calc
    L * countProgMultiples m K N
        = L * ((N / L) * C) + L * countProgMultiples m K (N % L) := by
          rw [hdm, Nat.mul_add]
    _ = ((N / L) * L) * C + L * countProgMultiples m K (N % L) := by
          rw [← Nat.mul_assoc, Nat.mul_comm L (N / L)]
    _ ≤ N * C + L * L :=
          Nat.add_le_add (Nat.mul_le_mul_right C hql_le) (Nat.mul_le_mul_left L hrem_le)

theorem one_not_isProgMultiple (m K : Nat) (hm : 0 < m) :
    isProgMultiple m K 1 = false := by
  cases h : isProgMultiple m K 1 with
  | false => rfl
  | true =>
      rw [isProgMultiple_iff] at h
      rcases h with ⟨k, hk1, _, hdvd⟩
      have hgt : 1 < k * m + 1 := progDiv_gt_one m k hm hk1
      have hle : k * m + 1 ≤ 1 := Nat.le_of_dvd (by omega) hdvd
      omega

theorem countWindow_lt_of_false_at (m K n len : Nat) (hge : 2 ≤ len)
    (hf : isProgMultiple m K (n + 1) = false) :
    countWindow m K n len < len := by
  obtain ⟨r, rfl⟩ : ∃ r : Nat, len = 2 + r := ⟨len - 2, by omega⟩
  rw [countWindow_add m K n 2 r]
  have hw2 : countWindow m K n 2 ≤ 1 := by
    simp [countWindow, hf, boolToNat]
    split <;> omega
  have hwr : countWindow m K (n + 2) r ≤ r := countWindow_le m K (n + 2) r
  omega

theorem countProgMultiples_period_lt (m K : Nat) (hm : 0 < m) :
    countProgMultiples m K (periodLcm m K) < periodLcm m K := by
  cases K with
  | zero =>
      simp [periodLcm, countProgMultiples, countWindow, isProgMultiple, boolToNat]
  | succ K =>
      have hge2 : 2 ≤ periodLcm m (K + 1) := periodLcm_ge_two m (K + 1) hm (by omega)
      have hf : isProgMultiple m (K + 1) (0 + 1) = false := one_not_isProgMultiple m (K + 1) hm
      exact countWindow_lt_of_false_at m (K + 1) 0 (periodLcm m (K + 1)) hge2 hf

theorem m_eq_one_exact_period_density :
    periodLcm 1 1 = 2 ∧ countProgMultiples 1 1 2 = 1 ∧
      countProgMultiples 1 1 2 < 2 * periodLcm 1 1 := by
  decide

/-! ## Section 4: Finite Union Bound and Strict Zero-Overlap Subadditivity -/

def countSingleDiv (d : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => countSingleDiv d N + boolToNat (dividesBool d N)

theorem countSingleDiv_add_period (d N : Nat) (hd : 0 < d) :
    countSingleDiv d (N + d) = countSingleDiv d N + 1 := by
  induction N with
  | zero =>
      cases d with
      | zero => omega
      | succ d1 =>
          have htail : ∀ t : Nat, t ≤ d1 → countSingleDiv (d1 + 1) (t + 1) = 1 := by
            intro t ht
            induction t with
            | zero =>
                simp [countSingleDiv, dividesBool, boolToNat]
            | succ t ih =>
                have hlt : t + 1 < d1 + 1 := by omega
                have hmod : (t + 1) % (d1 + 1) = t + 1 := Nat.mod_eq_of_lt hlt
                have hfalse : dividesBool (d1 + 1) (t + 1) = false := by
                  unfold dividesBool
                  simp [hmod]
                rw [countSingleDiv, ih (by omega), hfalse]
                rfl
          simpa [countSingleDiv] using htail d1 (Nat.le_refl d1)
  | succ N ih =>
      have h1 : N + 1 + d = (N + d) + 1 := by omega
      rw [h1, countSingleDiv, ih]
      have hdiv : dividesBool d (N + d) = dividesBool d N :=
        dividesBool_add_multiple d d N (Nat.dvd_refl d)
      rw [hdiv]
      simp [countSingleDiv]
      omega

theorem countSingleDiv_mul (d q : Nat) (hd : 0 < d) :
    countSingleDiv d (q * d) = q := by
  induction q with
  | zero =>
      simp [countSingleDiv]
  | succ q ih =>
      have h1 : (q + 1) * d = q * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, countSingleDiv_add_period d (q * d) hd, ih]

theorem countSingleDiv_of_dvd (d L : Nat) (hd : 0 < d) (hdvd : d ∣ L) :
    countSingleDiv d L = L / d := by
  rcases hdvd with ⟨q, rfl⟩
  have hmul : d * q = q * d := Nat.mul_comm d q
  rw [hmul, countSingleDiv_mul d q hd, Nat.mul_div_cancel q hd]

theorem boolToNat_or_le (a b : Bool) :
    boolToNat (a || b) ≤ boolToNat a + boolToNat b := by
  cases a <;> cases b <;> decide

theorem countProgMultiples_step_le (m K N : Nat) :
    countProgMultiples m (K + 1) N ≤
      countProgMultiples m K N + countSingleDiv ((K + 1) * m + 1) N := by
  induction N with
  | zero =>
      simp [countProgMultiples, countWindow, countSingleDiv]
  | succ N ih =>
      rw [countProgMultiples_succ, countProgMultiples_succ]
      simp [countSingleDiv, isProgMultiple]
      have hor := boolToNat_or_le (isProgMultiple m K N) (dividesBool ((K + 1) * m + 1) N)
      omega

theorem countProgMultiples_step_strict_of_pos (m K N : Nat) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    countProgMultiples m (K + 1) N + 1 ≤
      countProgMultiples m K N + countSingleDiv ((K + 1) * m + 1) N := by
  obtain ⟨M, rfl⟩ : ∃ M : Nat, N = M + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction M with
  | zero =>
      have h0K : isProgMultiple m K 0 = true := by
        rw [isProgMultiple_iff]
        exact ⟨1, by omega, hK, Nat.dvd_zero (1 * m + 1)⟩
      have h0d : dividesBool ((K + 1) * m + 1) 0 = true := by
        rw [dividesBool_iff]
        exact Nat.dvd_zero ((K + 1) * m + 1)
      simp [countProgMultiples, countWindow, countSingleDiv, isProgMultiple, h0K, h0d, boolToNat]
  | succ M ih =>
      rw [countProgMultiples_succ m (K + 1) (M + 1), countProgMultiples_succ m K (M + 1)]
      change countProgMultiples m (K + 1) (M + 1) +
          boolToNat (isProgMultiple m K (M + 1) || dividesBool ((K + 1) * m + 1) (M + 1)) + 1 ≤
        (countProgMultiples m K (M + 1) + boolToNat (isProgMultiple m K (M + 1))) +
          (countSingleDiv ((K + 1) * m + 1) (M + 1) +
            boolToNat (dividesBool ((K + 1) * m + 1) (M + 1)))
      have hor := boolToNat_or_le (isProgMultiple m K (M + 1))
        (dividesBool ((K + 1) * m + 1) (M + 1))
      omega

def periodQuotaSum (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, L => periodQuotaSum m K L + L / ((K + 1) * m + 1)

theorem countProgMultiples_le_quotaSum_of_dvd (m K L : Nat)
    (hdiv : ∀ k : Nat, 1 ≤ k → k ≤ K → (k * m + 1) ∣ L) :
    countProgMultiples m K L ≤ periodQuotaSum m K L := by
  induction K with
  | zero =>
      simp [countProgMultiples_zero_K, periodQuotaSum]
  | succ K ih =>
      simp [periodQuotaSum]
      have hstep := countProgMultiples_step_le m K L
      have hih := ih (fun k hk1 hkK => hdiv k hk1 (by omega))
      have hdvd_last : ((K + 1) * m + 1) ∣ L := hdiv (K + 1) (by omega) (by omega)
      have hsingle : countSingleDiv ((K + 1) * m + 1) L = L / ((K + 1) * m + 1) :=
        countSingleDiv_of_dvd ((K + 1) * m + 1) L (progDiv_pos m (K + 1)) hdvd_last
      omega

theorem countProgMultiples_period_le_quotaSum (m K : Nat) :
    countProgMultiples m K (periodLcm m K) ≤ periodQuotaSum m K (periodLcm m K) :=
  countProgMultiples_le_quotaSum_of_dvd m K (periodLcm m K) (progDiv_dvd_periodLcm m K)

theorem countProgMultiples_lt_quotaSum_of_dvd (m K L : Nat) (hL : 1 ≤ L) (hK : 2 ≤ K)
    (hdiv : ∀ k : Nat, 1 ≤ k → k ≤ K → (k * m + 1) ∣ L) :
    countProgMultiples m K L < periodQuotaSum m K L := by
  obtain ⟨K1, rfl⟩ : ∃ K1 : Nat, K = K1 + 1 := ⟨K - 1, by omega⟩
  have hK1 : 1 ≤ K1 := by omega
  simp [periodQuotaSum]
  have hstrict := countProgMultiples_step_strict_of_pos m K1 L hK1 hL
  have hprev := countProgMultiples_le_quotaSum_of_dvd m K1 L
    (fun k hk1 hkK => hdiv k hk1 (by omega))
  have hdvd_last : ((K1 + 1) * m + 1) ∣ L := hdiv (K1 + 1) (by omega) (by omega)
  have hsingle : countSingleDiv ((K1 + 1) * m + 1) L = L / ((K1 + 1) * m + 1) :=
    countSingleDiv_of_dvd ((K1 + 1) * m + 1) L (progDiv_pos m (K1 + 1)) hdvd_last
  omega

theorem countProgMultiples_period_lt_quotaSum_of_two_le (m K : Nat) (hK : 2 ≤ K) :
    countProgMultiples m K (periodLcm m K) < periodQuotaSum m K (periodLcm m K) :=
  countProgMultiples_lt_quotaSum_of_dvd m K (periodLcm m K)
    (periodLcm_pos m K) hK (progDiv_dvd_periodLcm m K)

/-! ## Section 5: Rational Harmonic Cross-Multiplication and Telescoping Exponential Bounds -/

def harmDen (m : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => harmDen m K * ((K + 1) * m + 1)

def harmNum (m : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => harmNum m K * ((K + 1) * m + 1) + harmDen m K

theorem harmDen_pos (m K : Nat) : 0 < harmDen m K := by
  induction K with
  | zero =>
      simp only [harmDen]
      omega
  | succ K ih =>
      simp only [harmDen]
      exact Nat.mul_pos ih (progDiv_pos m (K + 1))

theorem quotaSum_mul_harmDen_eq (m K L : Nat)
    (hdiv : ∀ k : Nat, 1 ≤ k → k ≤ K → (k * m + 1) ∣ L) :
    periodQuotaSum m K L * harmDen m K = L * harmNum m K := by
  induction K with
  | zero =>
      simp [periodQuotaSum, harmDen, harmNum]
  | succ K ih =>
      let d := (K + 1) * m + 1
      have hdvd : d ∣ L := hdiv (K + 1) (by omega) (by omega)
      have hdiv_mul : (L / d) * d = L := Nat.div_mul_cancel hdvd
      have hih : periodQuotaSum m K L * harmDen m K = L * harmNum m K :=
        ih (fun k hk1 hkK => hdiv k hk1 (by omega))
      simp only [periodQuotaSum, harmDen, harmNum]
      calc
        (periodQuotaSum m K L + L / d) * (harmDen m K * d)
            = (periodQuotaSum m K L * harmDen m K) * d + ((L / d) * d) * harmDen m K := by
              rw [Nat.add_mul]
              have ha : periodQuotaSum m K L * (harmDen m K * d) =
                  (periodQuotaSum m K L * harmDen m K) * d :=
                (Nat.mul_assoc _ _ _).symm
              have hb : (L / d) * (harmDen m K * d) = ((L / d) * d) * harmDen m K := by
                rw [Nat.mul_comm (harmDen m K) d, Nat.mul_assoc]
              rw [ha, hb]
        _ = (L * harmNum m K) * d + L * harmDen m K := by
              rw [hih, hdiv_mul]
        _ = L * (harmNum m K * d + harmDen m K) := by
              rw [Nat.mul_add L (harmNum m K * d) (harmDen m K),
                  Nat.mul_assoc L (harmNum m K) d]

theorem periodic_density_le_harmonic_cross (m K : Nat) :
    countProgMultiples m K (periodLcm m K) * harmDen m K ≤
      periodLcm m K * harmNum m K := by
  have hle := countProgMultiples_period_le_quotaSum m K
  have hmul := Nat.mul_le_mul_right (harmDen m K) hle
  rw [quotaSum_mul_harmDen_eq m K (periodLcm m K) (progDiv_dvd_periodLcm m K)] at hmul
  exact hmul

theorem step_sub_identity (m k : Nat) (hk : 1 ≤ k) :
    (k * m + 1) - m = (k - 1) * m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j + 1 := ⟨k - 1, by omega⟩
  have hsub : j + 1 - 1 = j := by omega
  have h1 : (j + 1) * m + 1 = (j * m + 1) + m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hsub, h1, Nat.add_sub_cancel]

theorem step_square_gap_identity (m k : Nat) (hk : 1 ≤ k) :
    ((k - 1) * m + 1) * ((k + 1) * m + 1) + m * m = (k * m + 1) * (k * m + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j + 1 := ⟨k - 1, by omega⟩
  have hsub : j + 1 - 1 = j := by omega
  rw [hsub]
  have h2 : (j + 1 + 1) * m = j * m + m + m := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have h1 : (j + 1) * m = j * m + m := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h2, h1]
  let A := j * m
  change (A + 1) * (A + m + m + 1) + m * m = (A + m + 1) * (A + m + 1)
  have hcomm : m * A = A * m := Nat.mul_comm m A
  simp only [Nat.mul_add, Nat.add_mul, hcomm, Nat.mul_one, Nat.one_mul]
  omega

theorem step_linear_exp_lt (m k : Nat) (hm : 0 < m) (hk : 1 ≤ k) :
    ((k - 1) * m + 1) * ((k + 1) * m + 1) < (k * m + 1) * (k * m + 1) := by
  have hid := step_square_gap_identity m k hk
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  omega

def linExpNum (m : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => linExpNum m K * ((K + 2) * m + 1)

theorem linExpNum_le_telescoped (m K : Nat) :
    linExpNum m K ≤ (K * m + 1) * harmDen m K := by
  induction K with
  | zero =>
      simp [linExpNum, harmDen]
  | succ K ih =>
      simp only [linExpNum, harmDen]
      have hstep : (K * m + 1) * ((K + 2) * m + 1) ≤ ((K + 1) * m + 1) * ((K + 1) * m + 1) := by
        have hid := step_square_gap_identity m (K + 1) (by omega)
        have hsub : K + 1 - 1 = K := by omega
        have hK2 : K + 1 + 1 = K + 2 := by omega
        rw [hsub, hK2] at hid
        exact Nat.le.intro hid
      calc
        linExpNum m K * ((K + 2) * m + 1)
            ≤ ((K * m + 1) * harmDen m K) * ((K + 2) * m + 1) :=
              Nat.mul_le_mul_right ((K + 2) * m + 1) ih
        _ = harmDen m K * ((K * m + 1) * ((K + 2) * m + 1)) := by
              rw [Nat.mul_comm (K * m + 1) (harmDen m K), Nat.mul_assoc]
        _ ≤ harmDen m K * (((K + 1) * m + 1) * ((K + 1) * m + 1)) :=
              Nat.mul_le_mul_left (harmDen m K) hstep
        _ = ((K + 1) * m + 1) * (harmDen m K * ((K + 1) * m + 1)) := by
              simp [Nat.mul_comm, Nat.mul_left_comm]

theorem linExpNum_lt_telescoped (m K : Nat) (hm : 0 < m) (hK : 1 ≤ K) :
    linExpNum m K < (K * m + 1) * harmDen m K := by
  obtain ⟨K1, rfl⟩ : ∃ K1 : Nat, K = K1 + 1 := ⟨K - 1, by omega⟩
  simp only [linExpNum, harmDen]
  have ih := linExpNum_le_telescoped m K1
  have hstep : (K1 * m + 1) * ((K1 + 2) * m + 1) < ((K1 + 1) * m + 1) * ((K1 + 1) * m + 1) := by
    have hlt := step_linear_exp_lt m (K1 + 1) hm (by omega)
    have hsub : K1 + 1 - 1 = K1 := by omega
    have hK2 : K1 + 1 + 1 = K1 + 2 := by omega
    rw [hsub, hK2] at hlt
    exact hlt
  have hden_pos : 0 < harmDen m K1 := harmDen_pos m K1
  calc
    linExpNum m K1 * ((K1 + 2) * m + 1)
        ≤ ((K1 * m + 1) * harmDen m K1) * ((K1 + 2) * m + 1) :=
          Nat.mul_le_mul_right ((K1 + 2) * m + 1) ih
    _ = harmDen m K1 * ((K1 * m + 1) * ((K1 + 2) * m + 1)) := by
          rw [Nat.mul_comm (K1 * m + 1) (harmDen m K1), Nat.mul_assoc]
    _ < harmDen m K1 * (((K1 + 1) * m + 1) * ((K1 + 1) * m + 1)) :=
          Nat.mul_lt_mul_of_pos_left hstep hden_pos
    _ = ((K1 + 1) * m + 1) * (harmDen m K1 * ((K1 + 1) * m + 1)) := by
          simp [Nat.mul_comm, Nat.mul_left_comm]

/-! ## Section 6: Arbitrary-Degree Taylor Exponential Dominance and Master Synthesis -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero =>
      simp only [natFact]
      omega
  | succ n ih =>
      simp only [natFact]
      exact Nat.mul_pos (by omega) ih

def geomScaledSum : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | D + 1, p, q => q * geomScaledSum D p q + p ^ (D + 1)

theorem geomScaledSum_telescope (D p q : Nat) (hpq : p ≤ q) :
    (q - p) * geomScaledSum D p q + p ^ (D + 1) = q ^ (D + 1) := by
  induction D with
  | zero =>
      simp [geomScaledSum, Nat.pow_succ]
      omega
  | succ D ih =>
      simp only [geomScaledSum]
      rw [Nat.mul_add]
      have h1 : (q - p) * (q * geomScaledSum D p q) = q * ((q - p) * geomScaledSum D p q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (q - p) q, Nat.mul_assoc]
      have h2 : (q - p) * p ^ (D + 1) + p ^ (D + 2) = q * p ^ (D + 1) := by
        calc
          (q - p) * p ^ (D + 1) + p ^ (D + 2)
              = (q - p) * p ^ (D + 1) + p * p ^ (D + 1) := by
                rw [Nat.pow_succ p (D + 1), Nat.mul_comm (p ^ (D + 1)) p]
          _ = (q - p + p) * p ^ (D + 1) := by
                rw [← Nat.add_mul]
          _ = q * p ^ (D + 1) := by
                rw [Nat.sub_add_cancel hpq]
      rw [h1, Nat.add_assoc, h2, ← Nat.mul_add, ih, Nat.pow_succ q (D + 1),
          Nat.mul_comm q (q ^ (D + 1))]

def taylorScaledSum : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | D + 1, p, q => (D + 1) * q * taylorScaledSum D p q + p ^ (D + 1)

theorem taylorScaledSum_le_fact_geom (D p q : Nat) :
    taylorScaledSum D p q ≤ natFact D * geomScaledSum D p q := by
  induction D with
  | zero =>
      simp [taylorScaledSum, natFact, geomScaledSum]
  | succ D ih =>
      simp only [taylorScaledSum, natFact, geomScaledSum]
      have hfpos : 1 ≤ (D + 1) * natFact D := natFact_pos (D + 1)
      have hleft : (D + 1) * q * taylorScaledSum D p q ≤
          (D + 1) * natFact D * (q * geomScaledSum D p q) := by
        calc
          (D + 1) * q * taylorScaledSum D p q
              ≤ (D + 1) * q * (natFact D * geomScaledSum D p q) :=
                Nat.mul_le_mul_left ((D + 1) * q) ih
          _ = (D + 1) * (q * (natFact D * geomScaledSum D p q)) :=
                Nat.mul_assoc _ _ _
          _ = (D + 1) * (natFact D * (q * geomScaledSum D p q)) := by
                rw [← Nat.mul_assoc q, Nat.mul_comm q (natFact D), Nat.mul_assoc (natFact D)]
          _ = (D + 1) * natFact D * (q * geomScaledSum D p q) :=
                (Nat.mul_assoc _ _ _).symm
      have hright : p ^ (D + 1) ≤ (D + 1) * natFact D * p ^ (D + 1) := by
        simpa using Nat.mul_le_mul_right (p ^ (D + 1)) hfpos
      calc
        (D + 1) * q * taylorScaledSum D p q + p ^ (D + 1)
            ≤ (D + 1) * natFact D * (q * geomScaledSum D p q) +
                (D + 1) * natFact D * p ^ (D + 1) :=
              Nat.add_le_add hleft hright
        _ = (D + 1) * natFact D * (q * geomScaledSum D p q + p ^ (D + 1)) := by
              rw [← Nat.mul_add]

theorem step_taylor_factor_lt (D m k : Nat) (hm : 0 < m) (hk : 1 ≤ k) :
    ((k - 1) * m + 1) * taylorScaledSum D m (k * m + 1) <
      natFact D * (k * m + 1) ^ (D + 1) := by
  have hm_le : m ≤ k * m + 1 := by
    have hkm : m ≤ k * m := by
      simpa using Nat.mul_le_mul_right m hk
    omega
  have hsub : (k * m + 1) - m = (k - 1) * m + 1 := step_sub_identity m k hk
  have htay := taylorScaledSum_le_fact_geom D m (k * m + 1)
  have hmul1 : ((k - 1) * m + 1) * taylorScaledSum D m (k * m + 1) ≤
      natFact D * (((k - 1) * m + 1) * geomScaledSum D m (k * m + 1)) := by
    calc
      ((k - 1) * m + 1) * taylorScaledSum D m (k * m + 1)
          ≤ ((k - 1) * m + 1) * (natFact D * geomScaledSum D m (k * m + 1)) :=
            Nat.mul_le_mul_left ((k - 1) * m + 1) htay
      _ = natFact D * (((k - 1) * m + 1) * geomScaledSum D m (k * m + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((k - 1) * m + 1) (natFact D), Nat.mul_assoc]
  have hgeom : ((k - 1) * m + 1) * geomScaledSum D m (k * m + 1) < (k * m + 1) ^ (D + 1) := by
    have htel := geomScaledSum_telescope D m (k * m + 1) hm_le
    rw [hsub] at htel
    have hm_pow : 0 < m ^ (D + 1) := Nat.pow_pos hm
    omega
  exact Nat.lt_of_le_of_lt hmul1 (Nat.mul_lt_mul_of_pos_left hgeom (natFact_pos D))

def taylorProdNum (D m : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => taylorProdNum D m K * taylorScaledSum D m ((K + 1) * m + 1)

def taylorProdDen (D m : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => taylorProdDen D m K * (natFact D * ((K + 1) * m + 1) ^ D)

theorem taylorProdDen_pos (D m K : Nat) : 0 < taylorProdDen D m K := by
  induction K with
  | zero =>
      simp only [taylorProdDen]
      omega
  | succ K ih =>
      simp only [taylorProdDen]
      exact Nat.mul_pos ih (Nat.mul_pos (natFact_pos D) (Nat.pow_pos (progDiv_pos m (K + 1))))

theorem taylorProd_le_telescoped (D m K : Nat) (hm : 0 < m) :
    taylorProdNum D m K ≤ (K * m + 1) * taylorProdDen D m K := by
  induction K with
  | zero =>
      simp [taylorProdNum, taylorProdDen]
  | succ K ih =>
      let d := (K + 1) * m + 1
      have hstep : (K * m + 1) * taylorScaledSum D m d ≤ natFact D * d ^ (D + 1) := by
        have hlt := step_taylor_factor_lt D m (K + 1) hm (by omega)
        have hsub : K + 1 - 1 = K := by omega
        rw [hsub] at hlt
        exact Nat.le_of_lt hlt
      simp only [taylorProdNum, taylorProdDen]
      calc
        taylorProdNum D m K * taylorScaledSum D m d
            ≤ ((K * m + 1) * taylorProdDen D m K) * taylorScaledSum D m d :=
              Nat.mul_le_mul_right _ ih
        _ = taylorProdDen D m K * ((K * m + 1) * taylorScaledSum D m d) := by
              rw [Nat.mul_comm (K * m + 1) (taylorProdDen D m K), Nat.mul_assoc]
        _ ≤ taylorProdDen D m K * (natFact D * d ^ (D + 1)) :=
              Nat.mul_le_mul_left (taylorProdDen D m K) hstep
        _ = d * (taylorProdDen D m K * (natFact D * d ^ D)) := by
              rw [Nat.pow_succ d D]
              simp [Nat.mul_comm, Nat.mul_left_comm]

theorem taylorProd_lt_telescoped (D m K : Nat) (hm : 0 < m) (hK : 1 ≤ K) :
    taylorProdNum D m K < (K * m + 1) * taylorProdDen D m K := by
  obtain ⟨K1, rfl⟩ : ∃ K1 : Nat, K = K1 + 1 := ⟨K - 1, by omega⟩
  let d := (K1 + 1) * m + 1
  have ih := taylorProd_le_telescoped D m K1 hm
  have hstep : (K1 * m + 1) * taylorScaledSum D m d < natFact D * d ^ (D + 1) := by
    have hlt := step_taylor_factor_lt D m (K1 + 1) hm (by omega)
    have hsub : K1 + 1 - 1 = K1 := by omega
    rw [hsub] at hlt
    exact hlt
  simp only [taylorProdNum, taylorProdDen]
  calc
    taylorProdNum D m K1 * taylorScaledSum D m d
        ≤ ((K1 * m + 1) * taylorProdDen D m K1) * taylorScaledSum D m d :=
          Nat.mul_le_mul_right _ ih
    _ = taylorProdDen D m K1 * ((K1 * m + 1) * taylorScaledSum D m d) := by
          rw [Nat.mul_comm (K1 * m + 1) (taylorProdDen D m K1), Nat.mul_assoc]
    _ < taylorProdDen D m K1 * (natFact D * d ^ (D + 1)) :=
          Nat.mul_lt_mul_of_pos_left hstep (taylorProdDen_pos D m K1)
    _ = d * (taylorProdDen D m K1 * (natFact D * d ^ D)) := by
          rw [Nat.pow_succ d D]
          simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Master rational synthesis theorem:
    Whenever `m * H_K(m) <= rNum / rDen` (with `0 < m` and `0 < rDen`, representing `m^alpha`),
    the exact periodic natural density `C / L` of `D_K(m)` satisfies the strict target bound
    `C / L < (rNum / rDen + 1) / m`, i.e., `C * (m * rDen) < L * (rNum + rDen)`. -/
theorem erdos697_discrete_delta_lt_synthesis (m K rNum rDen : Nat)
    (_hm : 0 < m) (hrDen : 0 < rDen)
    (h_harm_le : m * harmNum m K * rDen ≤ harmDen m K * rNum) :
    countProgMultiples m K (periodLcm m K) * (m * rDen) <
      periodLcm m K * (rNum + rDen) := by
  let L := periodLcm m K
  let C := countProgMultiples m K L
  let D := harmDen m K
  let N := harmNum m K
  have hLpos : 0 < L := periodLcm_pos m K
  have hDpos : 0 < D := harmDen_pos m K
  have hCD : C * D ≤ L * N := periodic_density_le_harmonic_cross m K
  have h1 : (C * (m * rDen)) * D ≤ (L * rNum) * D := by
    calc
      (C * (m * rDen)) * D
          = (C * D) * (m * rDen) := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (L * N) * (m * rDen) :=
            Nat.mul_le_mul_right (m * rDen) hCD
      _ = L * (m * N * rDen) := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ L * (D * rNum) :=
            Nat.mul_le_mul_left L h_harm_le
      _ = (L * rNum) * D := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
  have h2 : C * (m * rDen) ≤ L * rNum :=
    Nat.le_of_mul_le_mul_right h1 hDpos
  have hLr_pos : 0 < L * rDen := Nat.mul_pos hLpos hrDen
  calc
    C * (m * rDen) ≤ L * rNum := h2
    _ < L * rNum + L * rDen := Nat.lt_add_of_pos_right hLr_pos
    _ = L * (rNum + rDen) := (Nat.mul_add L rNum rDen).symm

end Erdos697Core
