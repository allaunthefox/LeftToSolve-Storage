/-
Copyright 2026 Left to Solve Outside-Audit Pipeline.
Zero-Mathlib (`Init`-only) Lean 4.36.0 Formal Core for Erdos Problem #416
(`Erdos416.erdos_416.variants.Maier_Pomerance` and `Erdos416.erdos_416.variants.Ford`).

Contents:
1. Exact Euler totient function `totient` (`φ(1) = φ(2) = 1`), involution parity collapse
   (`2 ∣ φ(m)` for all `m ≥ 3`), and image parity bound `V(N) ≤ N / 2 + 1` (`≤ N / 2` for `N ≥ 14`).
2. `Init`-only Chinese Remainder Theorem multiplicativity `φ(a * b) = φ(a) * φ(b)` for coprime `a, b`,
   exact prime-power totient formula `φ(p^e) = p^(e-1) * (p - 1)`, safe-prime characterization
   proving unconditionally over all `m : Nat` that `14, 26, 34, 38` are nontotients, and Pillai's
   `2^k`-divisibility prime-product totient compression theorem.
3. Exact positive-denominator rational arithmetic `QNN`, artanh logarithm power-series monotonicity
   and geometric tail bounds, Maier-Pomerance coefficient positivity `1/(2k+1) ≤ a_k ≤ k`, exact
   arithmetico-geometric power-series tail telescoping, and certified outward-rounded `D = 10^6`
   interval bridge proving uniformly for ALL truncations `K' ≥ 14, J' ≥ 5` that
   `F(1/2) < 1`, `F(27/50) < 1`, and `1 < F(6/11)`, trapping `ρ ∈ (27/50, 6/11) ⊂ (1/2, 1)` and
   certifying `C_1 = 1 / (2 |log ρ|) ∈ (4/5, 5/6)` (`C_1 > 0`).
4. Exact asymptotic reduction over any `OrderedExpLogField` proving that Ford's `Θ`-formula
   `V(x) ≍ (x / log x) exp(C_1 (L_3 - L_4)^2 + C_2 L_3 - C_3 L_4)` implies Maier-Pomerance's
   formula `V(x) = (x / log x) exp((C_1 + f(x)) L_3^2)` with `f(x) = o(1)`, plus uniqueness of `C_1`.
-/

namespace Erdos416TotientValuesCore

/-!
## Section 1: Exact Euler Totient Function and Involution Parity Collapse
-/

def isCoprimeB (k m : Nat) : Bool :=
  Nat.gcd k m == 1

def countCoprimeRange (m start len : Nat) : Nat :=
  match len with
  | 0 => 0
  | len' + 1 => (if isCoprimeB start m then 1 else 0) + countCoprimeRange m (start + 1) len'

def totient (m : Nat) : Nat :=
  countCoprimeRange m 1 m

theorem isCoprimeB_iff (k m : Nat) : isCoprimeB k m = true ↔ Nat.gcd k m = 1 := by
  unfold isCoprimeB
  exact beq_iff_eq

theorem countCoprimeRange_zero (m start : Nat) :
    countCoprimeRange m start 0 = 0 := rfl

theorem countCoprimeRange_succ (m start len : Nat) :
    countCoprimeRange m start (len + 1) =
      (if isCoprimeB start m then 1 else 0) + countCoprimeRange m (start + 1) len := rfl

theorem totient_zero : totient 0 = 0 := rfl
theorem totient_one : totient 1 = 1 := rfl
theorem totient_two : totient 2 = 1 := rfl
theorem totient_three : totient 3 = 2 := rfl
theorem totient_four : totient 4 = 2 := rfl
theorem totient_six : totient 6 = 2 := rfl

theorem countCoprimeRange_append (m start len1 len2 : Nat) :
    countCoprimeRange m start (len1 + len2) =
      countCoprimeRange m start len1 + countCoprimeRange m (start + len1) len2 := by
  induction len1 generalizing start with
  | zero =>
    rw [Nat.zero_add, countCoprimeRange_zero, Nat.add_zero, Nat.zero_add]
  | succ l ih =>
    rw [Nat.succ_add, countCoprimeRange_succ, countCoprimeRange_succ, ih (start + 1)]
    have h1 : start + 1 + l = start + (l + 1) := by omega
    rw [h1]
    omega

theorem totient_pos (m : Nat) (hm : 1 ≤ m) : 1 ≤ totient m := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold totient
    rw [countCoprimeRange_succ]
    have h1 : isCoprimeB 1 (m' + 1) = true := by
      rw [isCoprimeB_iff]
      exact Nat.gcd_one_left (m' + 1)
    rw [h1]
    simp

theorem isCoprimeB_self_of_ge_two (m : Nat) (hm : 2 ≤ m) :
    isCoprimeB m m = false := by
  cases h : isCoprimeB m m with
  | false => rfl
  | true =>
    have hg : Nat.gcd m m = 1 := (isCoprimeB_iff m m).mp h
    rw [Nat.gcd_self] at hg
    omega

theorem isCoprimeB_zero_of_ge_two (m : Nat) (hm : 2 ≤ m) :
    isCoprimeB 0 m = false := by
  cases h : isCoprimeB 0 m with
  | false => rfl
  | true =>
    have hg : Nat.gcd 0 m = 1 := (isCoprimeB_iff 0 m).mp h
    rw [Nat.gcd_zero_left] at hg
    omega

theorem totient_eq_pred_range_of_ge_two (m : Nat) (hm : 2 ≤ m) :
    totient m = countCoprimeRange m 1 (m - 1) := by
  unfold totient
  have h : countCoprimeRange m 1 ((m - 1) + 1) = countCoprimeRange m 1 (m - 1) := by
    rw [countCoprimeRange_append m 1 (m - 1) 1]
    have h1 : 1 + (m - 1) = m := by omega
    rw [h1, countCoprimeRange_succ, countCoprimeRange_zero, isCoprimeB_self_of_ge_two m hm]
    simp
  have hm1 : (m - 1) + 1 = m := by omega
  rw [hm1] at h
  exact h

theorem totient_eq_zero_range (m : Nat) (hm : 1 ≤ m) :
    totient m = countCoprimeRange m 0 m := by
  by_cases hm1 : m = 1
  · subst hm1; rfl
  · have hm2 : 2 ≤ m := by omega
    rw [totient_eq_pred_range_of_ge_two m hm2]
    have h : countCoprimeRange m 0 ((m - 1) + 1) = countCoprimeRange m 1 (m - 1) := by
      have hcomm : (m - 1) + 1 = 1 + (m - 1) := by omega
      rw [hcomm, countCoprimeRange_append m 0 1 (m - 1)]
      rw [countCoprimeRange_succ, countCoprimeRange_zero, isCoprimeB_zero_of_ge_two m hm2]
      simp
    have hm' : (m - 1) + 1 = m := by omega
    rw [hm'] at h
    exact h.symm

theorem gcd_eq_one_of_add_eq (a b m : Nat) (hab : a + b = m) (ha : Nat.gcd a m = 1) :
    Nat.gcd b m = 1 := by
  let d := Nat.gcd b m
  have hdb : d ∣ b := Nat.gcd_dvd_left b m
  have hdm : d ∣ m := Nat.gcd_dvd_right b m
  have hda : d ∣ a := by
    have hdm' : d ∣ b + a := by
      have hba : b + a = m := by omega
      rw [hba]; exact hdm
    exact (Nat.dvd_add_right hdb).mp hdm'
  have hdg : d ∣ Nat.gcd a m := Nat.dvd_gcd hda hdm
  rw [ha] at hdg
  exact Nat.eq_one_of_dvd_one hdg

theorem isCoprimeB_symm_of_add_eq (a b m : Nat) (hab : a + b = m) :
    isCoprimeB a m = isCoprimeB b m := by
  cases ha : isCoprimeB a m with
  | true =>
    have hga : Nat.gcd a m = 1 := (isCoprimeB_iff a m).mp ha
    have hgb : Nat.gcd b m = 1 := gcd_eq_one_of_add_eq a b m hab hga
    exact ((isCoprimeB_iff b m).mpr hgb).symm
  | false =>
    cases hb : isCoprimeB b m with
    | false => rfl
    | true =>
      have hgb : Nat.gcd b m = 1 := (isCoprimeB_iff b m).mp hb
      have hba : b + a = m := by omega
      have hga : Nat.gcd a m = 1 := gcd_eq_one_of_add_eq b a m hba hgb
      have ha' : isCoprimeB a m = true := (isCoprimeB_iff a m).mpr hga
      rw [ha] at ha'
      cases ha'

theorem isCoprimeB_midpoint_false_of_ge_three (a m : Nat) (hm : 3 ≤ m) (hab : a + a = m) :
    isCoprimeB a m = false := by
  cases ha : isCoprimeB a m with
  | false => rfl
  | true =>
    have hga : Nat.gcd a m = 1 := (isCoprimeB_iff a m).mp ha
    have hdvd : a ∣ m := ⟨2, by omega⟩
    have hself : Nat.gcd a m = a := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_eq_right hdvd
    omega

theorem countCoprimeRange_even_by_fuel (fuel m start len : Nat)
    (hfuel : len ≤ fuel) (hm : 3 ≤ m) (hinv : 2 * start + len = m + 1) :
    countCoprimeRange m start len % 2 = 0 := by
  induction fuel generalizing start len with
  | zero =>
    have h0 : len = 0 := by omega
    subst h0; rfl
  | succ f ih =>
    cases len with
    | zero => rfl
    | succ len1 =>
      cases len1 with
      | zero =>
        rw [countCoprimeRange_succ, countCoprimeRange_zero]
        have hmid : start + start = m := by omega
        rw [isCoprimeB_midpoint_false_of_ge_three start m hm hmid]
        rfl
      | succ len2 =>
        rw [countCoprimeRange_succ]
        rw [countCoprimeRange_append m (start + 1) len2 1]
        rw [countCoprimeRange_succ, countCoprimeRange_zero]
        have hend : start + 1 + len2 + start = m := by omega
        have hsym : isCoprimeB (start + 1 + len2) m = isCoprimeB start m :=
          isCoprimeB_symm_of_add_eq (start + 1 + len2) start m hend
        rw [hsym]
        have hmid_even : countCoprimeRange m (start + 1) len2 % 2 = 0 :=
          ih (start + 1) len2 (by omega) (by omega)
        cases isCoprimeB start m <;> simp <;> omega

theorem totient_even_of_ge_three (m : Nat) (hm : 3 ≤ m) :
    totient m % 2 = 0 := by
  rw [totient_eq_pred_range_of_ge_two m (by omega)]
  exact countCoprimeRange_even_by_fuel (m - 1) m 1 (m - 1) (Nat.le_refl _) hm (by omega)

theorem two_dvd_totient_of_ge_three (m : Nat) (hm : 3 ≤ m) :
    2 ∣ totient m :=
  Nat.dvd_of_mod_eq_zero (totient_even_of_ge_three m hm)

def IsTotient (n : Nat) : Prop :=
  ∃ m : Nat, totient m = n

theorem isTotient_one : IsTotient 1 := ⟨1, totient_one⟩
theorem isTotient_two : IsTotient 2 := ⟨3, totient_three⟩

theorem isTotient_even_of_ge_two (n : Nat) (ht : IsTotient n) (hn : 2 ≤ n) :
    n % 2 = 0 := by
  rcases ht with ⟨m, rfl⟩
  cases m with
  | zero => rw [totient_zero] at hn; omega
  | succ m1 =>
    cases m1 with
    | zero => rw [totient_one] at hn; omega
    | succ m2 =>
      cases m2 with
      | zero => rw [totient_two] at hn; omega
      | succ m3 => exact totient_even_of_ge_three (m3 + 3) (by omega)

theorem not_isTotient_odd_ge_three (k : Nat) : ¬ IsTotient (2 * k + 3) := by
  intro ht
  have hev : (2 * k + 3) % 2 = 0 := isTotient_even_of_ge_two (2 * k + 3) ht (by omega)
  omega

def countIndicatorUpTo (chi : Nat → Bool) (N : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => countIndicatorUpTo chi n + (if chi (n + 1) then 1 else 0)

theorem countIndicatorUpTo_zero (chi : Nat → Bool) :
    countIndicatorUpTo chi 0 = 0 := rfl

theorem countIndicatorUpTo_succ (chi : Nat → Bool) (n : Nat) :
    countIndicatorUpTo chi (n + 1) = countIndicatorUpTo chi n + (if chi (n + 1) then 1 else 0) := rfl

theorem countIndicatorUpTo_le_half_plus_one (chi : Nat → Bool)
    (hparity : ∀ n : Nat, 2 ≤ n → n % 2 = 1 → chi n = false) :
    ∀ N : Nat, countIndicatorUpTo chi N ≤ N / 2 + 1 := by
  intro N
  induction N with
  | zero => rw [countIndicatorUpTo_zero]; omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [countIndicatorUpTo_succ, countIndicatorUpTo_zero]
      cases chi 1 <;> simp
    | succ n' =>
      rw [countIndicatorUpTo_succ]
      by_cases hodd : (n' + 2) % 2 = 1
      · rw [hparity (n' + 2) (by omega) hodd]
        have h0 : (if false = true then 1 else 0) = 0 := rfl
        rw [h0]; omega
      · cases chi (n' + 2)
        · have h0 : (if false = true then 1 else 0) = 0 := rfl
          rw [h0]; omega
        · have h1 : (if true = true then 1 else 0) = 1 := rfl
          rw [h1]; omega

theorem countIndicatorUpTo_le_half_of_not_14 (chi : Nat → Bool)
    (hparity : ∀ n : Nat, 2 ≤ n → n % 2 = 1 → chi n = false)
    (h14 : chi 14 = false) :
    ∀ N : Nat, 14 ≤ N → countIndicatorUpTo chi N ≤ N / 2 := by
  intro N hN
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h13 : n = 13
    · subst h13
      have hb : countIndicatorUpTo chi 13 ≤ 13 / 2 + 1 :=
        countIndicatorUpTo_le_half_plus_one chi hparity 13
      rw [countIndicatorUpTo_succ, h14]
      have h0 : (if false = true then 1 else 0) = 0 := rfl
      rw [h0]; omega
    · have hn14 : 14 ≤ n := by omega
      have ihn : countIndicatorUpTo chi n ≤ n / 2 := ih hn14
      rw [countIndicatorUpTo_succ]
      by_cases hodd : (n + 1) % 2 = 1
      · rw [hparity (n + 1) (by omega) hodd]
        have h0 : (if false = true then 1 else 0) = 0 := rfl
        rw [h0]; omega
      · cases chi (n + 1)
        · have h0 : (if false = true then 1 else 0) = 0 := rfl
          rw [h0]; omega
        · have h1 : (if true = true then 1 else 0) = 1 := rfl
          rw [h1]; omega

/-!
## Section 2: CRT Multiplicativity, Prime-Power Totients, Nontotient Certificates, and Pillai Compression
-/

theorem dvd_sub_of_mod_eq {a r n : Nat} (hle : r ≤ n) (hmod : r % a = n % a) :
    a ∣ (n - r) := by
  refine ⟨n / a - r / a, ?_⟩
  have hn : a * (n / a) + n % a = n := Nat.div_add_mod n a
  have hr : a * (r / a) + r % a = r := Nat.div_add_mod r a
  have hq : r / a ≤ n / a := Nat.div_le_div_right hle
  rw [Nat.mul_sub_left_distrib]
  omega

def countResiduePair (a b u v n : Nat) : Nat :=
  match n with
  | 0 => 0
  | r + 1 => countResiduePair a b u v r + (if r % a == u && r % b == v then 1 else 0)

theorem countResiduePair_zero (a b u v : Nat) :
    countResiduePair a b u v 0 = 0 := rfl

theorem countResiduePair_succ (a b u v r : Nat) :
    countResiduePair a b u v (r + 1) =
      countResiduePair a b u v r + (if r % a == u && r % b == v then 1 else 0) := rfl

theorem exists_of_countResiduePair_pos {a b u v n : Nat} (hpos : 1 ≤ countResiduePair a b u v n) :
    ∃ r : Nat, r < n ∧ r % a = u ∧ r % b = v := by
  induction n with
  | zero => rw [countResiduePair_zero] at hpos; omega
  | succ r ih =>
    rw [countResiduePair_succ] at hpos
    by_cases hhit : (r % a == u && r % b == v) = true
    · have h1 : (r % a == u) = true ∧ (r % b == v) = true := Bool.and_eq_true_iff.mp hhit
      exact ⟨r, Nat.lt_succ_self r, beq_iff_eq.mp h1.1, beq_iff_eq.mp h1.2⟩
    · have h0 : (if r % a == u && r % b == v then 1 else 0) = 0 := by
        cases h : (r % a == u && r % b == v) <;> simp_all
      rw [h0] at hpos
      rcases ih (by omega) with ⟨r0, hr0, ha0, hb0⟩
      exact ⟨r0, Nat.lt_trans hr0 (Nat.lt_succ_self r), ha0, hb0⟩

theorem countResiduePair_le_one (a b u v n : Nat)
    (hab : Nat.Coprime a b) (hn : n ≤ a * b) :
    countResiduePair a b u v n ≤ 1 := by
  induction n with
  | zero => rw [countResiduePair_zero]; omega
  | succ r ih =>
    have ihr : countResiduePair a b u v r ≤ 1 := ih (by omega)
    rw [countResiduePair_succ]
    by_cases hhit : (r % a == u && r % b == v) = true
    · by_cases hprev : 1 ≤ countResiduePair a b u v r
      · rcases exists_of_countResiduePair_pos hprev with ⟨r0, hr0, ha0, hb0⟩
        have h1 : (r % a == u) = true ∧ (r % b == v) = true := Bool.and_eq_true_iff.mp hhit
        have hra : r % a = u := beq_iff_eq.mp h1.1
        have hrb : r % b = v := beq_iff_eq.mp h1.2
        have hda : a ∣ (r - r0) := dvd_sub_of_mod_eq (Nat.le_of_lt hr0) (by rw [ha0, hra])
        have hdb : b ∣ (r - r0) := dvd_sub_of_mod_eq (Nat.le_of_lt hr0) (by rw [hb0, hrb])
        have hdab : a * b ∣ (r - r0) := hab.mul_dvd_of_dvd_of_dvd hda hdb
        rcases hdab with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k' =>
          have hge : a * b ≤ a * b * (k' + 1) := Nat.le_mul_of_pos_right (a * b) (by omega)
          omega
      · rw [hhit]
        have h1 : (if true = true then 1 else 0) = 1 := rfl
        rw [h1]; omega
    · have h0 : (if r % a == u && r % b == v then 1 else 0) = 0 := by
        cases h : (r % a == u && r % b == v) <;> simp_all
      rw [h0]; omega

def sumNatUpTo (len : Nat) (f : Nat → Nat) : Nat :=
  match len with
  | 0 => 0
  | k + 1 => sumNatUpTo k f + f k

theorem sumNatUpTo_zero (f : Nat → Nat) : sumNatUpTo 0 f = 0 := rfl
theorem sumNatUpTo_succ (k : Nat) (f : Nat → Nat) :
    sumNatUpTo (k + 1) f = sumNatUpTo k f + f k := rfl

theorem sumNatUpTo_const_zero (len : Nat) : sumNatUpTo len (fun _ => 0) = 0 := by
  induction len with
  | zero => rfl
  | succ k ih => rw [sumNatUpTo_succ, ih]

theorem sumNatUpTo_const_one (len : Nat) : sumNatUpTo len (fun _ => 1) = len := by
  induction len with
  | zero => rfl
  | succ k ih => rw [sumNatUpTo_succ, ih]

theorem sumNatUpTo_congr (len : Nat) (f g : Nat → Nat) (h : ∀ i, i < len → f i = g i) :
    sumNatUpTo len f = sumNatUpTo len g := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNatUpTo_add (len : Nat) (f g : Nat → Nat) :
    sumNatUpTo len (fun i => f i + g i) = sumNatUpTo len f + sumNatUpTo len g := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ, sumNatUpTo_succ, ih]
    omega

theorem sumNatUpTo_const_mul (len c : Nat) (f : Nat → Nat) :
    sumNatUpTo len (fun i => c * f i) = c * sumNatUpTo len f := by
  induction len with
  | zero => simp [sumNatUpTo_zero]
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ, ih, Nat.mul_add]

theorem sumNatUpTo_mul_const (len c : Nat) (f : Nat → Nat) :
    sumNatUpTo len (fun i => f i * c) = sumNatUpTo len f * c := by
  induction len with
  | zero => simp [sumNatUpTo_zero]
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ, ih, Nat.add_mul]

theorem sumNatUpTo_delta_outside (len target : Nat) (hout : len ≤ target) (w : Nat → Nat) :
    sumNatUpTo len (fun i => if i == target then w i else 0) = 0 := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sumNatUpTo_succ, ih (by omega)]
    have hne : (k == target) = false := beq_false_of_ne (by omega)
    rw [hne]; rfl

theorem sumNatUpTo_delta (len target : Nat) (ht : target < len) (w : Nat → Nat) :
    sumNatUpTo len (fun i => if i == target then w i else 0) = w target := by
  induction len with
  | zero => omega
  | succ k ih =>
    rw [sumNatUpTo_succ]
    by_cases hkt : k = target
    · subst hkt
      rw [sumNatUpTo_delta_outside k k (Nat.le_refl k) w]
      simp
    · have hlt : target < k := by omega
      rw [ih hlt]
      have hne : (k == target) = false := beq_false_of_ne hkt
      rw [hne]; simp

theorem sumNatUpTo_le_bound (len : Nat) (f g : Nat → Nat) (h : ∀ i, i < len → f i ≤ g i) :
    sumNatUpTo len f ≤ sumNatUpTo len g := by
  induction len with
  | zero => rw [sumNatUpTo_zero, sumNatUpTo_zero]; omega
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ]
    have h1 : sumNatUpTo k f ≤ sumNatUpTo k g := ih (fun i hi => h i (by omega))
    have h2 : f k ≤ g k := h k (by omega)
    omega

theorem sumNatUpTo_eq_of_le_of_sum_eq (len : Nat) (f g : Nat → Nat)
    (hle : ∀ i, i < len → f i ≤ g i)
    (hsum : sumNatUpTo len f = sumNatUpTo len g) :
    ∀ i, i < len → f i = g i := by
  induction len with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ] at hsum
    have hsum_le : sumNatUpTo k f ≤ sumNatUpTo k g :=
      sumNatUpTo_le_bound k f g (fun j hj => hle j (by omega))
    have hfk_le : f k ≤ g k := hle k (by omega)
    have hsum_eq : sumNatUpTo k f = sumNatUpTo k g := by omega
    have hfk_eq : f k = g k := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk_eq
    · exact ih (fun j hj => hle j (by omega)) hsum_eq i (by omega)

theorem gridSum_countResiduePair (a b n : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sumNatUpTo a (fun u => sumNatUpTo b (fun v => countResiduePair a b u v n)) = n := by
  induction n with
  | zero =>
    have h0 : ∀ u, u < a → sumNatUpTo b (fun v => countResiduePair a b u v 0) = 0 := by
      intro u _
      have hc : sumNatUpTo b (fun v => countResiduePair a b u v 0) = sumNatUpTo b (fun _ => 0) :=
        sumNatUpTo_congr b _ (fun _ => 0) (fun _ _ => rfl)
      rw [hc, sumNatUpTo_const_zero]
    rw [sumNatUpTo_congr a _ (fun _ => 0) h0, sumNatUpTo_const_zero]
  | succ r ih =>
    have hstep :
        sumNatUpTo a (fun u => sumNatUpTo b (fun v => countResiduePair a b u v (r + 1))) =
        sumNatUpTo a (fun u => sumNatUpTo b (fun v => countResiduePair a b u v r)) +
        sumNatUpTo a (fun u => sumNatUpTo b (fun v => if r % a == u && r % b == v then 1 else 0)) := by
      rw [← sumNatUpTo_add]
      apply sumNatUpTo_congr
      intro u _
      rw [← sumNatUpTo_add]
      rfl
    rw [hstep, ih]
    have hinner : ∀ u, u < a →
        sumNatUpTo b (fun v => if r % a == u && r % b == v then 1 else 0) =
          if u == r % a then 1 else 0 := by
      intro u _
      by_cases hua : u = r % a
      · have htrue1 : (r % a == u) = true := beq_iff_eq.mpr hua.symm
        have htrue2 : (u == r % a) = true := beq_iff_eq.mpr hua
        rw [htrue2]
        have hcong : sumNatUpTo b (fun v => if r % a == u && r % b == v then 1 else 0) =
            sumNatUpTo b (fun v => if v == r % b then 1 else 0) := by
          apply sumNatUpTo_congr
          intro v _
          rw [htrue1, Bool.true_and]
          by_cases hvb : v = r % b
          · rw [beq_iff_eq.mpr hvb.symm, beq_iff_eq.mpr hvb]
          · rw [beq_false_of_ne (fun h => hvb h.symm), beq_false_of_ne hvb]
        rw [hcong, sumNatUpTo_delta b (r % b) (Nat.mod_lt r (by omega)) (fun _ => 1)]
        rfl
      · have hfalse1 : (r % a == u) = false := beq_false_of_ne (fun h => hua h.symm)
        have hfalse2 : (u == r % a) = false := beq_false_of_ne hua
        rw [hfalse2]
        have hcong : sumNatUpTo b (fun v => if r % a == u && r % b == v then 1 else 0) =
            sumNatUpTo b (fun _ => 0) := by
          apply sumNatUpTo_congr
          intro v _
          rw [hfalse1]; rfl
        rw [hcong, sumNatUpTo_const_zero]
        rfl
    rw [sumNatUpTo_congr a _ _ hinner]
    rw [sumNatUpTo_delta a (r % a) (Nat.mod_lt r (by omega)) (fun _ => 1)]

theorem countResiduePair_eq_one (a b u v : Nat)
    (hab : Nat.Coprime a b) (hu : u < a) (hv : v < b) :
    countResiduePair a b u v (a * b) = 1 := by
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hrow_le : ∀ u0, u0 < a →
      sumNatUpTo b (fun v0 => countResiduePair a b u0 v0 (a * b)) ≤ b := by
    intro u0 _
    have h1 := sumNatUpTo_le_bound b
      (fun v0 => countResiduePair a b u0 v0 (a * b)) (fun _ => 1)
      (fun v0 _ => countResiduePair_le_one a b u0 v0 (a * b) hab (Nat.le_refl _))
    rw [sumNatUpTo_const_one] at h1
    exact h1
  have htot : sumNatUpTo a (fun u0 => sumNatUpTo b (fun v0 => countResiduePair a b u0 v0 (a * b))) =
      sumNatUpTo a (fun _ => b) := by
    rw [gridSum_countResiduePair a b (a * b) ha hb]
    have hc : sumNatUpTo a (fun _ => 1 * b) = sumNatUpTo a (fun _ => 1) * b :=
      sumNatUpTo_mul_const a b (fun _ => 1)
    simp [sumNatUpTo_const_one] at hc
    rw [hc]
  have hrow_eq : sumNatUpTo b (fun v0 => countResiduePair a b u v0 (a * b)) =
      sumNatUpTo b (fun _ => 1) := by
    rw [sumNatUpTo_const_one]
    exact sumNatUpTo_eq_of_le_of_sum_eq a _ (fun _ => b) hrow_le htot u hu
  exact sumNatUpTo_eq_of_le_of_sum_eq b
    (fun v0 => countResiduePair a b u v0 (a * b)) (fun _ => 1)
    (fun v0 _ => countResiduePair_le_one a b u v0 (a * b) hab (Nat.le_refl _))
    hrow_eq v hv

theorem gcd_mod_left_eq (r a : Nat) : Nat.gcd (r % a) a = Nat.gcd r a := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · let g := Nat.gcd (r % a) a
      have h1 : g ∣ a := Nat.gcd_dvd_right (r % a) a
      have h2 : g ∣ r % a := Nat.gcd_dvd_left (r % a) a
      have hdiv : a * (r / a) + r % a = r := Nat.div_add_mod r a
      have hmul : g ∣ a * (r / a) := Nat.dvd_mul_right_of_dvd h1 (r / a)
      have hsum : g ∣ a * (r / a) + r % a := Nat.dvd_add hmul h2
      rw [hdiv] at hsum
      exact hsum
    · exact Nat.gcd_dvd_right (r % a) a
  · apply Nat.dvd_gcd
    · let g := Nat.gcd r a
      have h1 : g ∣ r := Nat.gcd_dvd_left r a
      have h2 : g ∣ a := Nat.gcd_dvd_right r a
      have hdiv : a * (r / a) + r % a = r := Nat.div_add_mod r a
      have hmul : g ∣ a * (r / a) := Nat.dvd_mul_right_of_dvd h2 (r / a)
      have h1' : g ∣ a * (r / a) + r % a := by rw [hdiv]; exact h1
      exact (Nat.dvd_add_right hmul).mp h1'
    · exact Nat.gcd_dvd_right r a

theorem isCoprimeB_mul_eq (a b r : Nat) :
    isCoprimeB r (a * b) = (isCoprimeB (r % a) a && isCoprimeB (r % b) b) := by
  cases h : isCoprimeB r (a * b) with
  | true =>
    have hg : Nat.gcd r (a * b) = 1 := (isCoprimeB_iff r (a * b)).mp h
    have hga : Nat.gcd (r % a) a = 1 := by
      rw [gcd_mod_left_eq]
      apply Nat.eq_one_of_dvd_one
      rw [← hg]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left r a) (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right r a) b)
    have hgb : Nat.gcd (r % b) b = 1 := by
      rw [gcd_mod_left_eq]
      apply Nat.eq_one_of_dvd_one
      rw [← hg]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left r b) (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right r b) a)
    rw [(isCoprimeB_iff (r % a) a).mpr hga, (isCoprimeB_iff (r % b) b).mpr hgb]
    rfl
  | false =>
    cases hrhs : (isCoprimeB (r % a) a && isCoprimeB (r % b) b) with
    | false => rfl
    | true =>
      have h12 := Bool.and_eq_true_iff.mp hrhs
      have hga : Nat.gcd r a = 1 := by
        rw [← gcd_mod_left_eq]; exact (isCoprimeB_iff (r % a) a).mp h12.1
      have hgb : Nat.gcd r b = 1 := by
        rw [← gcd_mod_left_eq]; exact (isCoprimeB_iff (r % b) b).mp h12.2
      let d := Nat.gcd r (a * b)
      have hdr : d ∣ r := Nat.gcd_dvd_left r (a * b)
      have hdab : d ∣ a * b := Nat.gcd_dvd_right r (a * b)
      have hda_cop : Nat.Coprime d a := by
        unfold Nat.Coprime
        apply Nat.eq_one_of_dvd_one
        rw [← hga]
        exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d a) hdr) (Nat.gcd_dvd_right d a)
      have hdb : d ∣ b := hda_cop.dvd_of_dvd_mul_left hdab
      have hd1 : d = 1 := by
        apply Nat.eq_one_of_dvd_one
        rw [← hgb]
        exact Nat.dvd_gcd hdr hdb
      have htrue : isCoprimeB r (a * b) = true := (isCoprimeB_iff r (a * b)).mpr hd1
      rw [h] at htrue
      cases htrue

theorem countCoprimeRange_zero_eq_sumNatUpTo (m n : Nat) :
    countCoprimeRange m 0 n = sumNatUpTo n (fun r => if isCoprimeB r m then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ r ih =>
    rw [sumNatUpTo_succ, ← ih]
    rw [countCoprimeRange_append m 0 r 1, Nat.zero_add, countCoprimeRange_succ, countCoprimeRange_zero, Nat.add_zero]

theorem weighted_gridSum_eq_countCoprime (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sumNatUpTo a (fun u =>
      sumNatUpTo b (fun v =>
        (if isCoprimeB u a then 1 else 0) *
        (if isCoprimeB v b then 1 else 0) *
        countResiduePair a b u v n)) =
    countCoprimeRange (a * b) 0 n := by
  rw [countCoprimeRange_zero_eq_sumNatUpTo]
  induction n with
  | zero =>
    have h0 : ∀ u, u < a →
        sumNatUpTo b (fun v =>
          (if isCoprimeB u a then 1 else 0) *
          (if isCoprimeB v b then 1 else 0) *
          countResiduePair a b u v 0) = 0 := by
      intro u _
      have hc : sumNatUpTo b (fun v =>
          (if isCoprimeB u a then 1 else 0) *
          (if isCoprimeB v b then 1 else 0) *
          countResiduePair a b u v 0) = sumNatUpTo b (fun _ => 0) :=
        sumNatUpTo_congr b _ (fun _ => 0) (fun _ _ => by simp [countResiduePair_zero])
      rw [hc, sumNatUpTo_const_zero]
    rw [sumNatUpTo_congr a _ (fun _ => 0) h0, sumNatUpTo_const_zero, sumNatUpTo_zero]
  | succ r ih =>
    rw [sumNatUpTo_succ, ← ih]
    have hstep :
        sumNatUpTo a (fun u =>
          sumNatUpTo b (fun v =>
            (if isCoprimeB u a then 1 else 0) *
            (if isCoprimeB v b then 1 else 0) *
            countResiduePair a b u v (r + 1))) =
        sumNatUpTo a (fun u =>
          sumNatUpTo b (fun v =>
            (if isCoprimeB u a then 1 else 0) *
            (if isCoprimeB v b then 1 else 0) *
            countResiduePair a b u v r)) +
        sumNatUpTo a (fun u =>
          sumNatUpTo b (fun v =>
            (if isCoprimeB u a then 1 else 0) *
            (if isCoprimeB v b then 1 else 0) *
            (if r % a == u && r % b == v then 1 else 0))) := by
      rw [← sumNatUpTo_add]
      apply sumNatUpTo_congr
      intro u _
      rw [← sumNatUpTo_add]
      apply sumNatUpTo_congr
      intro v _
      rw [countResiduePair_succ, Nat.mul_add]
    rw [hstep]
    have hdelta_outer :
        sumNatUpTo a (fun u =>
          sumNatUpTo b (fun v =>
            (if isCoprimeB u a then 1 else 0) *
            (if isCoprimeB v b then 1 else 0) *
            (if r % a == u && r % b == v then 1 else 0))) =
        (if isCoprimeB r (a * b) then 1 else 0) := by
      have hinner : ∀ u, u < a →
          sumNatUpTo b (fun v =>
            (if isCoprimeB u a then 1 else 0) *
            (if isCoprimeB v b then 1 else 0) *
            (if r % a == u && r % b == v then 1 else 0)) =
          if u == r % a then
            (if isCoprimeB u a then 1 else 0) * (if isCoprimeB (r % b) b then 1 else 0)
          else 0 := by
        intro u _
        by_cases hua : u = r % a
        · have ht1 : (r % a == u) = true := beq_iff_eq.mpr hua.symm
          have ht2 : (u == r % a) = true := beq_iff_eq.mpr hua
          rw [ht2]
          have hc : sumNatUpTo b (fun v =>
              (if isCoprimeB u a then 1 else 0) *
              (if isCoprimeB v b then 1 else 0) *
              (if r % a == u && r % b == v then 1 else 0)) =
            sumNatUpTo b (fun v =>
              if v == r % b then
                (if isCoprimeB u a then 1 else 0) * (if isCoprimeB v b then 1 else 0)
              else 0) := by
            apply sumNatUpTo_congr
            intro v _
            rw [ht1, Bool.true_and]
            by_cases hvb : v = r % b
            · rw [beq_iff_eq.mpr hvb.symm, beq_iff_eq.mpr hvb]; simp
            · rw [beq_false_of_ne (fun h => hvb h.symm), beq_false_of_ne hvb]; simp
          rw [hc, sumNatUpTo_delta b (r % b) (Nat.mod_lt r (by omega))]
          simp
        · have hf1 : (r % a == u) = false := beq_false_of_ne (fun h => hua h.symm)
          have hf2 : (u == r % a) = false := beq_false_of_ne hua
          rw [hf2]
          have hcz : sumNatUpTo b (fun v =>
              (if isCoprimeB u a then 1 else 0) *
              (if isCoprimeB v b then 1 else 0) *
              (if r % a == u && r % b == v then 1 else 0)) =
            sumNatUpTo b (fun _ => 0) :=
            sumNatUpTo_congr b _ (fun _ => 0) (fun _ _ => by rw [hf1]; simp)
          rw [hcz, sumNatUpTo_const_zero]
          rfl
      rw [sumNatUpTo_congr a _ _ hinner]
      rw [sumNatUpTo_delta a (r % a) (Nat.mod_lt r (by omega))]
      rw [isCoprimeB_mul_eq a b r]
      cases isCoprimeB (r % a) a <;> cases isCoprimeB (r % b) b <;> rfl
    rw [hdelta_outer]

theorem totient_mul_of_coprime (a b : Nat) (hab : Nat.Coprime a b) :
    totient (a * b) = totient a * totient b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [totient_zero]
  · by_cases hb0 : b = 0
    · subst hb0; simp [totient_zero]
    · have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      have hab_pos : 1 ≤ a * b := Nat.mul_pos ha hb
      rw [totient_eq_zero_range (a * b) hab_pos]
      rw [← weighted_gridSum_eq_countCoprime a b (a * b) ha hb]
      have h1 :
          sumNatUpTo a (fun u =>
            sumNatUpTo b (fun v =>
              (if isCoprimeB u a then 1 else 0) *
              (if isCoprimeB v b then 1 else 0) *
              countResiduePair a b u v (a * b))) =
          sumNatUpTo a (fun u =>
            (if isCoprimeB u a then 1 else 0) *
            sumNatUpTo b (fun v => if isCoprimeB v b then 1 else 0)) := by
        apply sumNatUpTo_congr
        intro u hu
        rw [← sumNatUpTo_const_mul]
        apply sumNatUpTo_congr
        intro v hv
        rw [countResiduePair_eq_one a b u v hab hu hv, Nat.mul_one]
      rw [h1, sumNatUpTo_mul_const]
      rw [← countCoprimeRange_zero_eq_sumNatUpTo a a, ← countCoprimeRange_zero_eq_sumNatUpTo b b]
      rw [← totient_eq_zero_range a ha, ← totient_eq_zero_range b hb]

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

inductive PairwiseCoprime : List Nat → Prop where
  | nil : PairwiseCoprime []
  | cons {x : Nat} {xs : List Nat} :
      (∀ y : Nat, y ∈ xs → Nat.Coprime x y) →
      PairwiseCoprime xs →
      PairwiseCoprime (x :: xs)

theorem coprime_mul_right_of_coprime {x a b : Nat}
    (hxa : Nat.Coprime x a) (hxb : Nat.Coprime x b) :
    Nat.Coprime x (a * b) := by
  unfold Nat.Coprime
  let d := Nat.gcd x (a * b)
  have hdx : d ∣ x := Nat.gcd_dvd_left x (a * b)
  have hdab : d ∣ a * b := Nat.gcd_dvd_right x (a * b)
  have hd_cop_a : Nat.Coprime d a := by
    unfold Nat.Coprime
    apply Nat.eq_one_of_dvd_one
    have h1 : Nat.gcd x a = 1 := hxa
    rw [← h1]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d a) hdx) (Nat.gcd_dvd_right d a)
  have hdb : d ∣ b := hd_cop_a.dvd_of_dvd_mul_left hdab
  apply Nat.eq_one_of_dvd_one
  have h2 : Nat.gcd x b = 1 := hxb
  rw [← h2]
  exact Nat.dvd_gcd hdx hdb

theorem coprime_prodList {x : Nat} {xs : List Nat}
    (h : ∀ y : Nat, y ∈ xs → Nat.Coprime x y) :
    Nat.Coprime x (prodList xs) := by
  induction xs with
  | nil =>
    unfold prodList Nat.Coprime
    exact Nat.gcd_one_right x
  | cons y ys ih =>
    unfold prodList
    apply coprime_mul_right_of_coprime
    · exact h y (List.Mem.head ys)
    · exact ih (fun z hz => h z (List.Mem.tail y hz))

theorem totient_prodList_of_pairwiseCoprime {qs : List Nat} (hpc : PairwiseCoprime qs) :
    totient (prodList qs) = prodList (qs.map totient) := by
  induction hpc with
  | nil =>
    unfold prodList
    exact totient_one
  | @cons x xs hx _ ih =>
    unfold prodList
    rw [totient_mul_of_coprime x (prodList xs) (coprime_prodList hx), ih]
    rfl

theorem mul_dvd_mul_both {a b c d : Nat} (h1 : a ∣ b) (h2 : c ∣ d) :
    a * c ∣ b * d := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 * k2, ?_⟩
  rw [Nat.mul_assoc, Nat.mul_left_comm k1 c k2, ← Nat.mul_assoc]

theorem pillai_two_pow_dvd_totient {qs : List Nat}
    (hpc : PairwiseCoprime qs)
    (hge3 : ∀ q : Nat, q ∈ qs → 3 ≤ q) :
    2 ^ qs.length ∣ totient (prodList qs) := by
  rw [totient_prodList_of_pairwiseCoprime hpc]
  induction qs with
  | nil =>
    simp [prodList]
  | cons q rest ih =>
    cases hpc with
    | cons _ hpc_rest =>
      have hq3 : 3 ≤ q := hge3 q (List.Mem.head rest)
      have hd1 : 2 ∣ totient q := two_dvd_totient_of_ge_three q hq3
      have hd2 : 2 ^ rest.length ∣ prodList (rest.map totient) :=
        ih hpc_rest (fun y hy => hge3 y (List.Mem.tail q hy))
      have hpow : 2 ^ (q :: rest).length = 2 * 2 ^ rest.length := by
        simp [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact mul_dvd_mul_both hd1 hd2

def countMultiplesUpTo (step N : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => countMultiplesUpTo step n + (if (n + 1) % step == 0 then 1 else 0)

def countNonMultiplesIndicator (chi : Nat → Bool) (step N : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 =>
      countNonMultiplesIndicator chi step n +
      (if chi (n + 1) && !((n + 1) % step == 0) then 1 else 0)

theorem countMultiplesUpTo_eq_div (step N : Nat) (hstep : 1 ≤ step) :
    countMultiplesUpTo step N = N / step := by
  induction N with
  | zero =>
    unfold countMultiplesUpTo
    rw [Nat.zero_div]
  | succ n ih =>
    unfold countMultiplesUpTo
    rw [ih]
    by_cases hmod : (n + 1) % step = 0
    · rw [beq_iff_eq.mpr hmod]
      have hd : step ∣ (n + 1) := Nat.dvd_of_mod_eq_zero hmod
      rcases hd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have hn_eq : n = (step - 1) + q' * step := by
          have hmul : step * (q' + 1) = step * q' + step := Nat.mul_succ step q'
          have hcomm : step * q' = q' * step := Nat.mul_comm step q'
          omega
        have hdiv1 : (n + 1) / step = q' + 1 := by
          rw [hq, Nat.mul_div_right (q' + 1) hstep]
        have hdiv0 : n / step = q' := by
          rw [hn_eq, Nat.add_mul_div_right (step - 1) q' hstep]
          have hlt : (step - 1) / step = 0 := Nat.div_eq_of_lt (by omega)
          rw [hlt, Nat.zero_add]
        rw [hdiv0, hdiv1]
        rfl
    · rw [beq_false_of_ne hmod]
      have hdiv_eq : (n + 1) / step = n / step := by
        have h1 : step * (n / step) + n % step = n := Nat.div_add_mod n step
        have hrem_lt : n % step < step := Nat.mod_lt n hstep
        have hnot_top : n % step + 1 < step := by
          by_cases heq : n % step + 1 = step
          · exfalso
            have hdvd : step ∣ (n + 1) := ⟨n / step + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
            exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · omega
        have hn1 : n + 1 = (n % step + 1) + (n / step) * step := by
          rw [Nat.mul_comm (n / step) step]; omega
        rw [hn1, Nat.add_mul_div_right (n % step + 1) (n / step) hstep]
        rw [Nat.div_eq_of_lt hnot_top, Nat.zero_add]
      rw [hdiv_eq]
      rfl

theorem pillai_finite_image_compression (chi : Nat → Bool) (k N : Nat) :
    countIndicatorUpTo chi N ≤ N / (2 ^ k) + countNonMultiplesIndicator chi (2 ^ k) N := by
  have hstep : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [← countMultiplesUpTo_eq_div (2 ^ k) N hstep]
  induction N with
  | zero =>
    unfold countIndicatorUpTo countMultiplesUpTo countNonMultiplesIndicator
    omega
  | succ n ih =>
    unfold countIndicatorUpTo countMultiplesUpTo countNonMultiplesIndicator
    cases chi (n + 1) <;> cases ((n + 1) % (2 ^ k) == 0) <;> simp at * <;> omega

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrimeNat p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  cases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with
  | inl h1 => exact h1
  | inr hp_eq =>
    exfalso
    have hd : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp_eq] at hd
    exact hnd hd

theorem isCoprimeB_prime_pow_iff {p e r : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e) :
    isCoprimeB r (p ^ e) = !(r % p == 0) := by
  cases h : isCoprimeB r (p ^ e) with
  | true =>
    have hg : Nat.gcd r (p ^ e) = 1 := (isCoprimeB_iff r (p ^ e)).mp h
    cases hm : (r % p == 0) with
    | false => rfl
    | true =>
      exfalso
      have hpr : p ∣ r := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
      have hppe : p ∣ p ^ e := by
        cases e with
        | zero => omega
        | succ k => rw [Nat.pow_succ]; exact ⟨p ^ k, Nat.mul_comm _ _⟩
      have hpg : p ∣ Nat.gcd r (p ^ e) := Nat.dvd_gcd hpr hppe
      rw [hg] at hpg
      have hp1 : p = 1 := Nat.eq_one_of_dvd_one hpg
      have hp2 := hp.1
      omega
  | false =>
    cases hm : (r % p == 0) with
    | true => rfl
    | false =>
      exfalso
      have hnd : ¬ (p ∣ r) := by
        intro hd
        have hz : (r % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        rw [hm] at hz; cases hz
      have hcop_p : Nat.Coprime r p := by
        unfold Nat.Coprime; rw [Nat.gcd_comm]; exact prime_coprime_of_not_dvd hp hnd
      have hcop_pe : Nat.Coprime r (p ^ e) := by
        clear h he
        induction e with
        | zero => unfold Nat.Coprime; exact Nat.gcd_one_right r
        | succ k ih =>
          rw [Nat.pow_succ]
          exact coprime_mul_right_of_coprime ih hcop_p
      have ht : isCoprimeB r (p ^ e) = true := (isCoprimeB_iff r (p ^ e)).mpr hcop_pe
      rw [h] at ht; cases ht

theorem sumNatUpTo_shift_zero (n : Nat) (f : Nat → Nat) :
    sumNatUpTo (n + 1) f = f 0 + sumNatUpTo n (fun j => f (j + 1)) := by
  induction n with
  | zero =>
    rw [sumNatUpTo_succ, sumNatUpTo_zero, sumNatUpTo_zero, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    rw [sumNatUpTo_succ (k + 1) f, ih, sumNatUpTo_succ k (fun j => f (j + 1)), Nat.add_assoc]

theorem countMultiplesUpTo_eq_sumNatUpTo (step N : Nat) :
    countMultiplesUpTo step N = sumNatUpTo N (fun j => if (j + 1) % step == 0 then 1 else 0) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold countMultiplesUpTo
    rw [ih, sumNatUpTo_succ]

theorem countNonMultiplesOfStep (step q : Nat) (hstep : 1 ≤ step) :
    sumNatUpTo (q * step) (fun r => if !(r % step == 0) then 1 else 0) = q * (step - 1) := by
  cases q with
  | zero => simp [sumNatUpTo_zero]
  | succ q' =>
    have hpos : 1 ≤ (q' + 1) * step := Nat.mul_pos (by omega) hstep
    have hpart :
        sumNatUpTo ((q' + 1) * step)
          (fun r => (if !(r % step == 0) then 1 else 0) + (if r % step == 0 then 1 else 0)) =
        (q' + 1) * step := by
      rw [sumNatUpTo_congr _ _ (fun _ => 1) (fun r _ => by cases (r % step == 0) <;> rfl)]
      exact sumNatUpTo_const_one _
    rw [sumNatUpTo_add] at hpart
    have hmult : sumNatUpTo ((q' + 1) * step) (fun r => if r % step == 0 then 1 else 0) = q' + 1 := by
      have hm1 : ((q' + 1) * step - 1) + 1 = (q' + 1) * step := by omega
      rw [← hm1, sumNatUpTo_shift_zero ((q' + 1) * step - 1)]
      have hf0 : (if (0 % step == 0) then 1 else 0) = 1 := by
        rw [Nat.zero_mod, beq_self_eq_true]; rfl
      rw [hf0, ← countMultiplesUpTo_eq_sumNatUpTo step ((q' + 1) * step - 1)]
      rw [countMultiplesUpTo_eq_div step ((q' + 1) * step - 1) hstep]
      have hsub : (q' + 1) * step - 1 = (step - 1) + q' * step := by
        rw [Nat.succ_mul]; omega
      rw [hsub, Nat.add_mul_div_right (step - 1) q' hstep]
      rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
      omega
    rw [hmult] at hpart
    have hdist : (q' + 1) * (step - 1) + (q' + 1) = (q' + 1) * step := by
      have h1 : (q' + 1) * (step - 1) + (q' + 1) * 1 = (q' + 1) * ((step - 1) + 1) :=
        (Nat.mul_add (q' + 1) (step - 1) 1).symm
      have hs : (step - 1) + 1 = step := by omega
      rw [hs, Nat.mul_one] at h1
      exact h1
    omega

theorem totient_prime_pow (p e : Nat) (hp : IsPrimeNat p) (he : 1 ≤ e) :
    totient (p ^ e) = p ^ (e - 1) * (p - 1) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hpe_pos : 1 ≤ p ^ e := Nat.pow_pos hp1
  rw [totient_eq_zero_range (p ^ e) hpe_pos, countCoprimeRange_zero_eq_sumNatUpTo]
  have hc : sumNatUpTo (p ^ e) (fun r => if isCoprimeB r (p ^ e) then 1 else 0) =
      sumNatUpTo (p ^ e) (fun r => if !(r % p == 0) then 1 else 0) := by
    apply sumNatUpTo_congr
    intro r _
    rw [isCoprimeB_prime_pow_iff hp he]
  rw [hc]
  have hpow_split : p ^ e = p ^ (e - 1) * p := by
    cases e with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  rw [hpow_split]
  exact countNonMultiplesOfStep p (p ^ (e - 1)) hp1

theorem totient_prime (p : Nat) (hp : IsPrimeNat p) :
    totient p = p - 1 := by
  have h := totient_prime_pow p 1 hp (Nat.le_refl 1)
  simp at h
  exact h

def findMinDivisor (m d fuel : Nat) : Nat :=
  match fuel with
  | 0 => m
  | f + 1 => if m % d == 0 then d else findMinDivisor m (d + 1) f

def minFac (m : Nat) : Nat :=
  if m < 2 then 1 else findMinDivisor m 2 m

theorem findMinDivisor_spec (m d fuel : Nat)
    (hd2 : 2 ≤ d) (hbound : d + fuel ≥ m) (hm : d ≤ m)
    (hnone : ∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ m)) :
    let p := findMinDivisor m d fuel
    p ∣ m ∧ IsPrimeNat p := by
  induction fuel generalizing d with
  | zero =>
    have hdm : d = m := by omega
    subst hdm
    unfold findMinDivisor
    refine ⟨Nat.dvd_refl d, ⟨hd2, ?_⟩⟩
    intro k hk
    have hkle : k ≤ d := Nat.le_of_dvd (by omega) hk
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · by_cases hkd : k = d
      · exact Or.inr hkd
      · exfalso
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
        exact hnone k (by omega) (by omega) hk
  | succ f ih =>
    unfold findMinDivisor
    by_cases hmod : m % d = 0
    · rw [beq_iff_eq.mpr hmod]
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
      refine ⟨hdm, ⟨hd2, ?_⟩⟩
      intro k hk
      have hkle : k ≤ d := Nat.le_of_dvd (by omega) hk
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · by_cases hkd : k = d
        · exact Or.inr hkd
        · exfalso
          have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
          exact hnone k (by omega) (by omega) (Nat.dvd_trans hk hdm)
    · rw [beq_false_of_ne hmod]
      by_cases hdeq : d = m
      · exfalso; subst hdeq; exact hmod (Nat.mod_self d)
      · apply ih (d + 1) (by omega) (by omega) (by omega)
        intro k hk2 hkd1 hkm
        by_cases hkd : k = d
        · subst hkd; exact hmod (Nat.mod_eq_zero_of_dvd hkm)
        · exact hnone k hk2 (by omega) hkm

theorem minFac_dvd_and_prime (m : Nat) (hm : 2 ≤ m) :
    minFac m ∣ m ∧ IsPrimeNat (minFac m) := by
  unfold minFac
  have heq : (if m < 2 then 1 else findMinDivisor m 2 m) = findMinDivisor m 2 m := by
    cases h : decide (m < 2) with
    | false =>
      have hn : ¬ (m < 2) := of_decide_eq_false h
      exact ite_eq_right_iff.mpr (fun hc => absurd hc hn)
    | true =>
      exfalso; have ht : m < 2 := of_decide_eq_true h; omega
  rw [heq]
  exact findMinDivisor_spec m 2 m (Nat.le_refl 2) (by omega) hm (fun _ hk2 hlt _ => by omega)

def splitPrimeFactor (p m fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, m)
  | f + 1 =>
      if m % p == 0 then
        let (e, q) := splitPrimeFactor p (m / p) f
        (e + 1, q)
      else
        (0, m)

theorem splitPrimeFactor_spec (p m fuel : Nat)
    (hp : 2 ≤ p) (hm : 1 ≤ m) (hfuel : m ≤ fuel) :
    let (e, q) := splitPrimeFactor p m fuel
    m = p ^ e * q ∧ 1 ≤ q ∧ ¬ (p ∣ q) := by
  induction fuel generalizing m with
  | zero => omega
  | succ f ih =>
    unfold splitPrimeFactor
    by_cases hmod : m % p = 0
    · rw [beq_iff_eq.mpr hmod]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp
      have hdiv_pos : 1 ≤ m / p := by
        rcases hdvd with ⟨q0, hq0⟩
        cases q0 with
        | zero => omega
        | succ q' =>
          rw [hq0, Nat.mul_div_right (q' + 1) (by omega)]
          omega
      have hrec := ih (m / p) hdiv_pos (by omega)
      cases hsp : splitPrimeFactor p (m / p) f with
      | mk e q =>
        rw [hsp] at hrec
        dsimp at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2⟩
        have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hdvd
        rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc, ← hrec.1, hm_eq]
    · rw [beq_false_of_ne hmod]
      dsimp
      refine ⟨by simp, hm, ?_⟩
      intro hd
      exact hmod (Nat.mod_eq_zero_of_dvd hd)

theorem coprime_pow_left_of_prime_not_dvd {p q : Nat} (e : Nat)
    (hp : IsPrimeNat p) (hnd : ¬ (p ∣ q)) :
    Nat.Coprime (p ^ e) q := by
  have hpq : Nat.Coprime p q := prime_coprime_of_not_dvd hp hnd
  have hqp : Nat.Coprime q p := by unfold Nat.Coprime at *; rw [Nat.gcd_comm]; exact hpq
  have hqpe : Nat.Coprime q (p ^ e) := by
    induction e with
    | zero => unfold Nat.Coprime; exact Nat.gcd_one_right q
    | succ k ih => rw [Nat.pow_succ]; exact coprime_mul_right_of_coprime ih hqp
  unfold Nat.Coprime at *; rw [Nat.gcd_comm]; exact hqpe

theorem isPrimeNat_two : IsPrimeNat 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd
  omega

theorem four_not_dvd_two_mul_odd {a b r : Nat} (hr_odd : r % 2 = 1) (heq : (2 * a) * (2 * b) = 2 * r) :
    False := by
  have h4 : 2 * (2 * (a * b)) = 2 * r := by
    calc 2 * (2 * (a * b))
      _ = 2 * ((2 * a) * b) := by rw [Nat.mul_assoc 2 a b]
      _ = 2 * (a * 2 * b) := by rw [Nat.mul_comm 2 a]
      _ = 2 * (a * (2 * b)) := by rw [Nat.mul_assoc a 2 b]
      _ = (2 * a) * (2 * b) := by rw [Nat.mul_assoc 2 a (2 * b)]
      _ = 2 * r := heq
  omega

theorem isTotient_two_mul_prime_iff_safe_prime (r : Nat) (hr : IsPrimeNat r) (hr5 : 5 ≤ r) :
    IsTotient (2 * r) ↔ IsPrimeNat (2 * r + 1) := by
  have hr_odd : r % 2 = 1 := by
    by_cases hev : r % 2 = 0
    · exfalso
      cases hr.2 2 (Nat.dvd_of_mod_eq_zero hev) with
      | inl h1 => omega
      | inr h2 => omega
    · omega
  constructor
  · rintro ⟨m, hm_tot⟩
    have hm_pos : 1 ≤ m := by
      cases m with
      | zero => rw [totient_zero] at hm_tot; omega
      | succ _ => omega
    have hsp2 := splitPrimeFactor_spec 2 m m (Nat.le_refl 2) hm_pos (Nat.le_refl m)
    cases h2eq : splitPrimeFactor 2 m m with
    | mk e2 q =>
      rw [h2eq] at hsp2
      dsimp at hsp2
      rcases hsp2 with ⟨hm_fac, hq_pos, h2_ndvd_q⟩
      have hcop2 : Nat.Coprime (2 ^ e2) q :=
        coprime_pow_left_of_prime_not_dvd e2 isPrimeNat_two h2_ndvd_q
      rw [hm_fac, totient_mul_of_coprime (2 ^ e2) q hcop2] at hm_tot
      have hq_odd : q % 2 = 1 := by
        by_cases hqe : q % 2 = 0
        · exfalso; exact h2_ndvd_q (Nat.dvd_of_mod_eq_zero hqe)
        · omega
      have hq_ge3 : 3 ≤ q := by
        by_cases hq1 : q = 1
        · exfalso
          subst hq1
          rw [totient_one, Nat.mul_one] at hm_tot
          cases e2 with
          | zero => simp [totient_one] at hm_tot; omega
          | succ e2' =>
            rw [totient_prime_pow 2 (e2' + 1) isPrimeNat_two (by omega)] at hm_tot
            simp at hm_tot
            cases e2' with
            | zero => omega
            | succ e2'' =>
              rw [Nat.pow_succ, Nat.mul_comm] at hm_tot
              have hreq : r = 2 ^ e2'' := by omega
              cases e2'' with
              | zero => omega
              | succ k => rw [Nat.pow_succ] at hreq; omega
        · omega
      have htot_2e : totient (2 ^ e2) = 1 := by
        cases e2 with
        | zero => exact totient_one
        | succ e2' =>
          cases e2' with
          | zero => exact totient_two
          | succ e2'' =>
            exfalso
            rw [totient_prime_pow 2 (e2'' + 2) isPrimeNat_two (by omega)] at hm_tot
            simp at hm_tot
            have h2a : 2 ∣ 2 ^ (e2'' + 1) := by rw [Nat.pow_succ]; exact ⟨2 ^ e2'', Nat.mul_comm _ _⟩
            have h2b : 2 ∣ totient q := two_dvd_totient_of_ge_three q hq_ge3
            rcases h2a with ⟨ka, hka⟩
            rcases h2b with ⟨kb, hkb⟩
            rw [hka, hkb] at hm_tot
            exact four_not_dvd_two_mul_odd hr_odd hm_tot
      rw [htot_2e, Nat.one_mul] at hm_tot
      rcases minFac_dvd_and_prime q (by omega) with ⟨hp_dvd_q, hp_prime⟩
      let p := minFac q
      have hp_odd : p % 2 = 1 := by
        by_cases hpe : p % 2 = 0
        · exfalso
          have h2q : 2 ∣ q := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hpe) hp_dvd_q
          exact h2_ndvd_q h2q
        · omega
      have hp_ge3 : 3 ≤ p := by have := hp_prime.1; omega
      have hsp_p := splitPrimeFactor_spec p q q hp_prime.1 hq_pos (Nat.le_refl q)
      cases hpeq : splitPrimeFactor p q q with
      | mk ep s =>
        rw [hpeq] at hsp_p
        dsimp at hsp_p
        rcases hsp_p with ⟨hq_fac, hs_pos, hp_ndvd_s⟩
        have hep_pos : 1 ≤ ep := by
          cases ep with
          | zero => simp at hq_fac; subst hq_fac; exact absurd hp_dvd_q hp_ndvd_s
          | succ _ => omega
        have hcop_p : Nat.Coprime (p ^ ep) s :=
          coprime_pow_left_of_prime_not_dvd ep hp_prime hp_ndvd_s
        rw [hq_fac, totient_mul_of_coprime (p ^ ep) s hcop_p] at hm_tot
        have hs_eq1 : s = 1 := by
          by_cases hs1 : s = 1
          · exact hs1
          · exfalso
            have hs_odd : s % 2 = 1 := by
              by_cases hse : s % 2 = 0
              · exfalso
                have h2s : 2 ∣ s := Nat.dvd_of_mod_eq_zero hse
                have h2q : 2 ∣ q := by rw [hq_fac]; exact Nat.dvd_mul_left_of_dvd h2s (p ^ ep)
                exact h2_ndvd_q h2q
              · omega
            have hs3 : 3 ≤ s := by omega
            have hpe3 : 3 ≤ p ^ ep := by
              cases ep with
              | zero => omega
              | succ ep' =>
                rw [Nat.pow_succ]
                have h1 : 1 ≤ p ^ ep' := Nat.pow_pos (by omega)
                have hmul : 1 * 3 ≤ p ^ ep' * p := Nat.mul_le_mul h1 hp_ge3
                omega
            rcases two_dvd_totient_of_ge_three (p ^ ep) hpe3 with ⟨ka, hka⟩
            rcases two_dvd_totient_of_ge_three s hs3 with ⟨kb, hkb⟩
            rw [hka, hkb] at hm_tot
            exact four_not_dvd_two_mul_odd hr_odd hm_tot
        subst hs_eq1
        rw [totient_one, Nat.mul_one, totient_prime_pow p ep hp_prime hep_pos] at hm_tot
        have hpm1_even : 2 ∣ (p - 1) := ⟨(p - 1) / 2, by omega⟩
        rcases hpm1_even with ⟨t, ht⟩
        rw [ht] at hm_tot
        have hpt_eq : p ^ (ep - 1) * t = r := by
          have h1 : p ^ (ep - 1) * (2 * t) = 2 * (p ^ (ep - 1) * t) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (p ^ (ep - 1)) 2, Nat.mul_assoc]
          rw [h1] at hm_tot
          omega
        have hpow_dvd_r : p ^ (ep - 1) ∣ r := ⟨t, hpt_eq.symm⟩
        cases hr.2 (p ^ (ep - 1)) hpow_dvd_r with
        | inl hpow1 =>
          have hep1 : ep = 1 := by
            cases ep with
            | zero => omega
            | succ ep' =>
              cases ep' with
              | zero => rfl
              | succ ep'' =>
                exfalso
                simp [Nat.pow_succ] at hpow1
                have h1 : 1 ≤ p ^ ep'' := Nat.pow_pos (by omega)
                have hm3 : 1 * 3 ≤ p ^ ep'' * p := Nat.mul_le_mul h1 hp_ge3
                omega
          subst hep1
          simp at hpt_eq
          have htr : t = r := hpt_eq
          have hp_eq : p = 2 * r + 1 := by omega
          rw [← hp_eq]
          exact hp_prime
        | inr hpow_r =>
          exfalso
          have ht1 : t = 1 := by
            rw [hpow_r] at hpt_eq
            cases t with
            | zero => simp at hpt_eq; omega
            | succ t' =>
              cases t' with
              | zero => rfl
              | succ t'' =>
                have hge : r * 2 ≤ r * (t'' + 2) := Nat.mul_le_mul_left r (by omega)
                rw [hpt_eq] at hge
                omega
          have hp3 : p = 3 := by omega
          rw [hp3] at hpow_r
          have h3_dvd_r : 3 ∣ r := by
            cases hm1 : ep - 1 with
            | zero => rw [hm1] at hpow_r; simp at hpow_r; omega
            | succ k => rw [hm1, Nat.pow_succ] at hpow_r; exact ⟨3 ^ k, by rw [Nat.mul_comm]; exact hpow_r.symm⟩
          cases hr.2 3 h3_dvd_r with
          | inl h1 => omega
          | inr h3 => omega
  · intro hsafe
    refine ⟨2 * r + 1, ?_⟩
    rw [totient_prime (2 * r + 1) hsafe]
    omega

def checkPrimeTrial (p d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | f + 1 =>
      if p ≤ d then true
      else if p % d == 0 then false
      else checkPrimeTrial p (d + 1) f

theorem isPrimeNat_of_trial (p : Nat) (hp2 : 2 ≤ p) (ht : checkPrimeTrial p 2 p = true) :
    IsPrimeNat p := by
  refine ⟨hp2, ?_⟩
  intro k hk
  have hkle : k ≤ p := Nat.le_of_dvd (by omega) hk
  have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  · by_cases hkp : k = p
    · exact Or.inr hkp
    · exfalso
      have hstep : ∀ d fuel, d ≤ k → k < p → p ≤ d + fuel → checkPrimeTrial p d fuel = false := by
        intro d fuel
        induction fuel generalizing d with
        | zero => intros; omega
        | succ f ih =>
          intro hdk hkp_lt hsum
          unfold checkPrimeTrial
          have hite :
              (if p ≤ d then true else if p % d == 0 then false else checkPrimeTrial p (d + 1) f) =
              (if p % d == 0 then false else checkPrimeTrial p (d + 1) f) := by
            cases hdec : decide (p ≤ d) with
            | false =>
              exact ite_eq_right_iff.mpr (fun hc => absurd hc (of_decide_eq_false hdec))
            | true =>
              exfalso; have := of_decide_eq_true hdec; omega
          rw [hite]
          by_cases hkd : d = k
          · subst hkd
            rw [beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hk)]
            rfl
          · by_cases hpd : p % d = 0
            · rw [beq_iff_eq.mpr hpd]; rfl
            · rw [beq_false_of_ne hpd]
              exact ih (d + 1) (by omega) hkp_lt (by omega)
      have hf := hstep 2 p (by omega) (by omega) (by omega)
      rw [ht] at hf
      cases hf

theorem not_isPrimeNat_of_composite (n a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = n) :
    ¬ IsPrimeNat n := by
  intro hp
  have hd : a ∣ n := ⟨b, hab.symm⟩
  cases hp.2 a hd with
  | inl h1 => omega
  | inr hn =>
    have hge : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega

theorem isPrimeNat_7 : IsPrimeNat 7 := isPrimeNat_of_trial 7 (by omega) rfl
theorem isPrimeNat_13 : IsPrimeNat 13 := isPrimeNat_of_trial 13 (by omega) rfl
theorem isPrimeNat_17 : IsPrimeNat 17 := isPrimeNat_of_trial 17 (by omega) rfl
theorem isPrimeNat_19 : IsPrimeNat 19 := isPrimeNat_of_trial 19 (by omega) rfl

theorem not_isTotient_14 : ¬ IsTotient 14 := by
  have h14 : 14 = 2 * 7 := rfl
  rw [h14, isTotient_two_mul_prime_iff_safe_prime 7 isPrimeNat_7 (by omega)]
  exact not_isPrimeNat_of_composite 15 3 5 (by omega) (by omega) rfl

theorem not_isTotient_26 : ¬ IsTotient 26 := by
  have h26 : 26 = 2 * 13 := rfl
  rw [h26, isTotient_two_mul_prime_iff_safe_prime 13 isPrimeNat_13 (by omega)]
  exact not_isPrimeNat_of_composite 27 3 9 (by omega) (by omega) rfl

theorem not_isTotient_34 : ¬ IsTotient 34 := by
  have h34 : 34 = 2 * 17 := rfl
  rw [h34, isTotient_two_mul_prime_iff_safe_prime 17 isPrimeNat_17 (by omega)]
  exact not_isPrimeNat_of_composite 35 5 7 (by omega) (by omega) rfl

theorem not_isTotient_38 : ¬ IsTotient 38 := by
  have h38 : 38 = 2 * 19 := rfl
  rw [h38, isTotient_two_mul_prime_iff_safe_prime 19 isPrimeNat_19 (by omega)]
  exact not_isPrimeNat_of_composite 39 3 13 (by omega) (by omega) rfl

/-!
## Section 3: Exact Rational Power-Series Root Enclosure for Maier-Pomerance's `F(ρ) = 1` and `C_1 ∈ (4/5, 5/6)`
-/

structure QNN where
  num : Nat
  denPred : Nat
deriving DecidableEq

def QNN.den (q : QNN) : Nat := q.denPred + 1

theorem QNN.den_pos (q : QNN) : 0 < q.den := Nat.succ_pos q.denPred

def mkQ (n d : Nat) : QNN := ⟨n, d - 1⟩

theorem mkQ_num (n d : Nat) : (mkQ n d).num = n := rfl

theorem mkQ_den (n d : Nat) (hd : 1 ≤ d) : (mkQ n d).den = d := by
  change (d - 1) + 1 = d
  omega

def leQ (a b : QNN) : Prop :=
  a.num * b.den ≤ b.num * a.den

def ltQ (a b : QNN) : Prop :=
  a.num * b.den < b.num * a.den

def addQ (a b : QNN) : QNN :=
  ⟨a.num * b.den + b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩

def mulQ (a b : QNN) : QNN :=
  ⟨a.num * b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩

def subQ (a b : QNN) : QNN :=
  ⟨a.num * b.den - b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩

def invQPos (a : QNN) : QNN :=
  mkQ a.den a.num

theorem prod_denPred_eq (u v : Nat) : u * v + u + v + 1 = (u + 1) * (v + 1) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem addQ_num (a b : QNN) : (addQ a b).num = a.num * b.den + b.num * a.den := rfl
theorem addQ_den (a b : QNN) : (addQ a b).den = a.den * b.den := prod_denPred_eq a.denPred b.denPred

theorem mulQ_num (a b : QNN) : (mulQ a b).num = a.num * b.num := rfl
theorem mulQ_den (a b : QNN) : (mulQ a b).den = a.den * b.den := prod_denPred_eq a.denPred b.denPred

theorem subQ_num (a b : QNN) : (subQ a b).num = a.num * b.den - b.num * a.den := rfl
theorem subQ_den (a b : QNN) : (subQ a b).den = a.den * b.den := prod_denPred_eq a.denPred b.denPred

theorem mul_le_cancel_right_pos {x y c : Nat} (_hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hm : (y + 1) * c ≤ x * c := Nat.mul_le_mul_right c (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

theorem mul_lt_cancel_right_pos {x y c : Nat} (_hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · exfalso
    have hm : y * c ≤ x * c := Nat.mul_le_mul_right c (by omega)
    omega

theorem leQ_refl (a : QNN) : leQ a a := Nat.le_refl _

theorem leQ_of_ltQ {a b : QNN} (h : ltQ a b) : leQ a b := Nat.le_of_lt h

theorem leQ_trans {a b c : QNN} (hab : leQ a b) (hbc : leQ b c) : leQ a c := by
  unfold leQ at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
      _ = (a.num * b.den) * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact mul_le_cancel_right_pos b.den_pos h3

theorem ltQ_of_leQ_of_ltQ {a b c : QNN} (hab : leQ a b) (hbc : ltQ b c) : ltQ a c := by
  unfold leQ ltQ at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Nat.mul_lt_mul_of_pos_right hbc a.den_pos
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
      _ = (a.num * b.den) * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ < (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact mul_lt_cancel_right_pos b.den_pos h3

theorem ltQ_of_ltQ_of_leQ {a b c : QNN} (hab : ltQ a b) (hbc : leQ b c) : ltQ a c := by
  unfold leQ ltQ at *
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Nat.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
      _ = (a.num * b.den) * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ < (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact mul_lt_cancel_right_pos b.den_pos h3

theorem addQ_le_addQ {a1 a2 b1 b2 : QNN} (ha : leQ a1 a2) (hb : leQ b1 b2) :
    leQ (addQ a1 b1) (addQ a2 b2) := by
  unfold leQ at *
  rw [addQ_num, addQ_num, addQ_den, addQ_den, Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · calc a1.num * b1.den * (a2.den * b2.den)
      _ = (a1.num * a2.den) * (b1.den * b2.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm b1.den a2.den b2.den, ← Nat.mul_assoc]
      _ ≤ (a2.num * a1.den) * (b1.den * b2.den) := Nat.mul_le_mul_right _ ha
      _ = a2.num * b2.den * (a1.den * b1.den) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc a1.den b1.den b2.den,
                Nat.mul_comm (a1.den * b1.den) b2.den, ← Nat.mul_assoc]
  · calc b1.num * a1.den * (a2.den * b2.den)
      _ = (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc a1.den a2.den b2.den,
                Nat.mul_comm (a1.den * a2.den) b2.den, ← Nat.mul_assoc]
      _ ≤ (b2.num * b1.den) * (a1.den * a2.den) := Nat.mul_le_mul_right _ hb
      _ = b2.num * a2.den * (a1.den * b1.den) := by
            rw [Nat.mul_assoc, Nat.mul_comm b1.den (a1.den * a2.den),
                Nat.mul_assoc a1.den a2.den b1.den,
                Nat.mul_left_comm a1.den a2.den b1.den, ← Nat.mul_assoc]

theorem mulQ_le_mulQ {a1 a2 b1 b2 : QNN} (ha : leQ a1 a2) (hb : leQ b1 b2) :
    leQ (mulQ a1 b1) (mulQ a2 b2) := by
  unfold leQ at *
  rw [mulQ_num, mulQ_num, mulQ_den, mulQ_den]
  calc a1.num * b1.num * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.num * b2.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm b1.num a2.den b2.den, ← Nat.mul_assoc]
    _ ≤ (a2.num * a1.den) * (b2.num * b1.den) := Nat.mul_le_mul ha hb
    _ = a2.num * b2.num * (a1.den * b1.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm a1.den b2.num b1.den, ← Nat.mul_assoc]

theorem leQ_add_nonneg_right (a b : QNN) : leQ a (addQ a b) := by
  unfold leQ
  rw [addQ_num, addQ_den, Nat.add_mul, Nat.mul_assoc a.num b.den a.den,
      Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact Nat.le_add_right _ _

theorem addQ_assoc_le (a b c : QNN) : leQ (addQ (addQ a b) c) (addQ a (addQ b c)) := by
  unfold leQ
  let D1 := a.den * (b.den * c.den)
  let D2 := a.den * b.den * c.den
  have hD : D1 = D2 := (Nat.mul_assoc a.den b.den c.den).symm
  rw [addQ_num, addQ_num, addQ_den, addQ_num, addQ_num, addQ_den, addQ_den, addQ_den, addQ_den]
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * D1 ≤
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * D2
  rw [hD]
  apply Nat.mul_le_mul_right D2
  rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
  apply Nat.add_le_add
  · rw [Nat.mul_assoc]
    exact Nat.le_refl _
  · apply Nat.add_le_add
    · rw [Nat.mul_assoc b.num a.den c.den, Nat.mul_comm a.den c.den, ← Nat.mul_assoc b.num c.den a.den]
      exact Nat.le_refl _
    · rw [Nat.mul_assoc c.num b.den a.den, Nat.mul_comm b.den a.den]
      exact Nat.le_refl _

def D6 : Nat := 1000000

def qOfD6 (n : Nat) : QNN := ⟨n, 999999⟩

theorem qOfD6_num (n : Nat) : (qOfD6 n).num = n := rfl
theorem qOfD6_den (n : Nat) : (qOfD6 n).den = D6 := rfl

theorem qOfD6_add (a b : Nat) : leQ (qOfD6 (a + b)) (addQ (qOfD6 a) (qOfD6 b)) ∧
    leQ (addQ (qOfD6 a) (qOfD6 b)) (qOfD6 (a + b)) := by
  constructor <;> {
    unfold leQ
    rw [qOfD6_num, qOfD6_den, addQ_num, addQ_den, qOfD6_num, qOfD6_num, qOfD6_den, qOfD6_den]
    rw [← Nat.add_mul, Nat.mul_assoc]
    exact Nat.le_refl _
  }

def floorD6 (num den : Nat) : Nat := (num * D6) / den
def ceilD6 (num den : Nat) : Nat := (num * D6 + den - 1) / den

theorem floorD6_sound (q : QNN) : leQ (qOfD6 (floorD6 q.num q.den)) q := by
  unfold leQ floorD6
  rw [qOfD6_num, qOfD6_den]
  exact Nat.div_mul_le_self (q.num * D6) q.den

theorem ceilD6_sound (q : QNN) : leQ q (qOfD6 (ceilD6 q.num q.den)) := by
  unfold leQ ceilD6
  rw [qOfD6_num, qOfD6_den]
  have hden : 0 < q.den := q.den_pos
  have hdm := Nat.div_add_mod (q.num * D6 + q.den - 1) q.den
  have hlt : (q.num * D6 + q.den - 1) % q.den < q.den := Nat.mod_lt _ hden
  rw [Nat.mul_comm ((q.num * D6 + q.den - 1) / q.den) q.den]
  omega

/-!
### Exact Artanh Series for `log(p/q)` and Universal Geometric Tail Theorem
-/

def artanhTermQ (zp zq j : Nat) : QNN :=
  mkQ (2 * zp ^ (2 * j + 1)) ((2 * j + 1) * zq ^ (2 * j + 1))

theorem artanhTermQ_den (zp zq j : Nat) (hz : 1 ≤ zq) :
    (artanhTermQ zp zq j).den = (2 * j + 1) * zq ^ (2 * j + 1) := by
  apply mkQ_den
  exact Nat.mul_pos (by omega) (Nat.pow_pos hz)

def artanhPartialQ (zp zq J : Nat) : QNN :=
  match J with
  | 0 => mkQ 0 1
  | j + 1 => addQ (artanhPartialQ zp zq j) (artanhTermQ zp zq j)

theorem artanhPartialQ_zero (zp zq : Nat) : artanhPartialQ zp zq 0 = mkQ 0 1 := rfl
theorem artanhPartialQ_succ (zp zq j : Nat) :
    artanhPartialQ zp zq (j + 1) = addQ (artanhPartialQ zp zq j) (artanhTermQ zp zq j) := rfl

def artanhGeomTailQ (zp zq J : Nat) : QNN :=
  mkQ (2 * zp ^ (2 * J + 1) * (zq * zq))
      ((2 * J + 1) * zq ^ (2 * J + 1) * (zq * zq - zp * zp))

theorem artanhGeomTailQ_den (zp zq J : Nat) (hlt : zp < zq) :
    (artanhGeomTailQ zp zq J).den =
      (2 * J + 1) * zq ^ (2 * J + 1) * (zq * zq - zp * zp) := by
  unfold artanhGeomTailQ
  apply mkQ_den
  have hz : 1 ≤ zq := by omega
  have hm : zp * zp < zq * zq := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hz)) (by omega)

theorem artanhPartialQ_mono (zp zq : Nat) {J1 J2 : Nat} (hJ : J1 ≤ J2) :
    leQ (artanhPartialQ zp zq J1) (artanhPartialQ zp zq J2) := by
  induction J2 with
  | zero =>
    have h0 : J1 = 0 := by omega
    subst h0; exact leQ_refl _
  | succ j ih =>
    by_cases heq : J1 = j + 1
    · subst heq; exact leQ_refl _
    · rw [artanhPartialQ_succ]
      exact leQ_trans (ih (by omega)) (leQ_add_nonneg_right _ _)

theorem artanhGeomTail_step (zp zq j : Nat) (hlt : zp < zq) :
    leQ (addQ (artanhTermQ zp zq j) (artanhGeomTailQ zp zq (j + 1)))
        (artanhGeomTailQ zp zq j) := by
  have hz : 1 ≤ zq := by omega
  let nextRelaxed : QNN :=
    mkQ (2 * zp ^ (2 * j + 3) * (zq * zq))
        ((2 * j + 1) * zq ^ (2 * j + 3) * (zq * zq - zp * zp))
  have hdiff_pos : 1 ≤ zq * zq - zp * zp := by
    have hm : zp * zp < zq * zq := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  have hrel_den : nextRelaxed.den = (2 * j + 1) * zq ^ (2 * j + 3) * (zq * zq - zp * zp) := by
    apply mkQ_den
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hz)) hdiff_pos
  have hstep1 : leQ (artanhGeomTailQ zp zq (j + 1)) nextRelaxed := by
    unfold leQ
    rw [artanhGeomTailQ_den zp zq (j + 1) hlt, hrel_den]
    unfold artanhGeomTailQ nextRelaxed
    rw [mkQ_num, mkQ_num]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    omega
  apply leQ_trans (addQ_le_addQ (leQ_refl _) hstep1)
  unfold leQ
  rw [addQ_num, addQ_den, artanhTermQ_den zp zq j hz, hrel_den,
      artanhGeomTailQ_den zp zq j hlt]
  unfold artanhTermQ nextRelaxed artanhGeomTailQ
  rw [mkQ_num, mkQ_num, mkQ_num]
  have hp_pow : zp ^ (2 * j + 3) = zp ^ (2 * j + 1) * (zp * zp) := by
    rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, Nat.pow_add, Nat.pow_two]
  have hq_pow : zq ^ (2 * j + 3) = zq ^ (2 * j + 1) * (zq * zq) := by
    rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, Nat.pow_add, Nat.pow_two]
  rw [hp_pow, hq_pow]
  have hsub_add : (zq * zq - zp * zp) + zp * zp = zq * zq := by
    have hm : zp * zp ≤ zq * zq := Nat.le_of_lt (Nat.mul_lt_mul_of_lt_of_lt hlt hlt)
    omega
  let A := zp ^ (2 * j + 1)
  let B := zq ^ (2 * j + 1)
  let P2 := zp * zp
  let Q2 := zq * zq
  let D := Q2 - P2
  let C := 2 * j + 1
  change (2 * A * (C * (B * Q2) * D) + 2 * (A * P2) * Q2 * (C * B)) * (C * B * D) ≤
         2 * A * Q2 * (C * B * (C * (B * Q2) * D))
  have hlhs :
      2 * A * (C * (B * Q2) * D) + 2 * (A * P2) * Q2 * (C * B) =
      2 * A * Q2 * (C * B) * (D + P2) := by
    rw [Nat.mul_add]
    congr 1
    · rw [show C * (B * Q2) * D = Q2 * (C * B) * D by
            rw [← Nat.mul_assoc C B Q2, Nat.mul_comm (C * B) Q2, Nat.mul_assoc]]
      rw [← Nat.mul_assoc (2 * A) (Q2 * (C * B)) D, ← Nat.mul_assoc (2 * A) Q2 (C * B)]
    · rw [show 2 * (A * P2) * Q2 * (C * B) = 2 * A * Q2 * (C * B) * P2 by
            rw [← Nat.mul_assoc 2 A P2, Nat.mul_assoc (2 * A) P2 Q2, Nat.mul_comm P2 Q2,
                ← Nat.mul_assoc (2 * A) Q2 P2, Nat.mul_assoc (2 * A * Q2) P2 (C * B),
                Nat.mul_comm P2 (C * B), ← Nat.mul_assoc]]
  rw [hlhs, hsub_add]
  have heq :
      2 * A * Q2 * (C * B) * Q2 * (C * B * D) =
      2 * A * Q2 * (C * B * (C * (B * Q2) * D)) := by
    rw [show C * (B * Q2) * D = Q2 * (C * B * D) by
          rw [← Nat.mul_assoc C B Q2, Nat.mul_comm (C * B) Q2, Nat.mul_assoc]]
    rw [← Nat.mul_assoc (C * B) Q2 (C * B * D), ← Nat.mul_assoc (2 * A * Q2) (C * B * Q2) (C * B * D),
        ← Nat.mul_assoc (2 * A * Q2) (C * B) Q2]
  rw [heq]
  exact Nat.le_refl _

theorem artanhPartialQ_le_tail (zp zq J J' : Nat) (hlt : zp < zq) (hJ : J ≤ J') :
    leQ (artanhPartialQ zp zq J')
        (addQ (artanhPartialQ zp zq J) (artanhGeomTailQ zp zq J)) := by
  have hback : ∀ d K0 : Nat,
      leQ (artanhPartialQ zp zq (K0 + d))
          (addQ (artanhPartialQ zp zq K0) (artanhGeomTailQ zp zq K0)) := by
    intro d
    induction d with
    | zero =>
      intro K0
      rw [Nat.add_zero]
      exact leQ_add_nonneg_right _ _
    | succ d' ih =>
      intro K0
      rw [show K0 + (d' + 1) = (K0 + 1) + d' by omega]
      apply leQ_trans (ih (K0 + 1))
      rw [artanhPartialQ_succ]
      exact leQ_trans (addQ_assoc_le _ _ _) (addQ_le_addQ (leQ_refl _) (artanhGeomTail_step zp zq K0 hlt))
  rw [← show J + (J' - J) = J' by omega]
  exact hback (J' - J) J

/-!
### Elementary Bounds on Maier-Pomerance Coefficients `a_k` (`1 / (2k+1) ≤ a_k ≤ k`)
-/

theorem artanh_step_lower (m J' : Nat) (hJ : 1 ≤ J') :
    leQ (mkQ 2 (2 * m + 1)) (artanhPartialQ 1 (2 * m + 1) J') := by
  apply leQ_trans _ (artanhPartialQ_mono 1 (2 * m + 1) hJ)
  rw [artanhPartialQ_succ, artanhPartialQ_zero]
  unfold leQ artanhTermQ
  have hden0 : (1 * (2 * m + 1) ^ 1) = 2 * m + 1 := by simp
  rw [addQ_num, addQ_den, mkQ_num, mkQ_den 0 1 (by omega), mkQ_num,
      mkQ_den 2 (2 * m + 1) (by omega), mkQ_num, mkQ_den _ _ (by change 1 ≤ 1 * (2 * m + 1) ^ 1; simp)]
  simp

theorem artanh_step_upper (m J' : Nat) (hm : 1 ≤ m) :
    leQ (artanhPartialQ 1 (2 * m + 1) J')
        (mkQ (2 * m + 1) (2 * m * (m + 1))) := by
  have hlt : 1 < 2 * m + 1 := by omega
  apply leQ_trans (artanhPartialQ_le_tail 1 (2 * m + 1) 0 J' hlt (Nat.zero_le J'))
  rw [artanhPartialQ_zero]
  unfold leQ
  rw [addQ_num, addQ_den, mkQ_num, mkQ_den 0 1 (by omega),
      artanhGeomTailQ_den 1 (2 * m + 1) 0 hlt,
      mkQ_num, mkQ_den (2 * m + 1) (2 * m * (m + 1)) (Nat.mul_pos (by omega) (by omega))]
  unfold artanhGeomTailQ
  rw [mkQ_num, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.one_mul]
  have hsq : (2 * m + 1) * (2 * m + 1) - 1 * 1 = 4 * m * (m + 1) := by
    calc (2 * m + 1) * (2 * m + 1) - 1 * 1
      _ = ((2 * m) * (2 * m) + 4 * m + 1) - 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
            omega
      _ = 4 * (m * m) + 4 * m := by
            rw [Nat.add_sub_cancel]
            have h22 : (2 * m) * (2 * m) = 4 * (m * m) := by
              calc (2 * m) * (2 * m)
                _ = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
                _ = 2 * ((2 * m) * m) := by rw [Nat.mul_comm m (2 * m)]
                _ = 2 * (2 * (m * m)) := by rw [Nat.mul_assoc 2 m m]
                _ = 4 * (m * m) := by rw [← Nat.mul_assoc 2 2 (m * m)]
            rw [h22]
      _ = 4 * m * (m + 1) := by
            rw [Nat.mul_assoc 4 m (m + 1), Nat.mul_add m m 1, Nat.mul_one, Nat.mul_add 4 (m * m) m]
  simp [Nat.pow_zero, Nat.pow_succ] at *
  rw [hsq]
  have heq :
      2 * ((2 * m + 1) * (2 * m + 1)) * (2 * m * (m + 1)) =
      (2 * m + 1) * ((2 * m + 1) * (4 * m * (m + 1))) := by
    have h24 : 2 * (2 * m * (m + 1)) = 4 * m * (m + 1) := by
      rw [← Nat.mul_assoc 2 (2 * m) (m + 1), ← Nat.mul_assoc 2 2 m]
    rw [Nat.mul_assoc 2 ((2 * m + 1) * (2 * m + 1)) _,
        Nat.mul_comm ((2 * m + 1) * (2 * m + 1)) (2 * m * (m + 1)),
        ← Nat.mul_assoc 2 (2 * m * (m + 1)) _, h24,
        Nat.mul_comm (4 * m * (m + 1)) ((2 * m + 1) * (2 * m + 1)),
        Nat.mul_assoc (2 * m + 1) (2 * m + 1) _]
  rw [heq]
  exact Nat.le_refl _

def logNatExactQ (k J' : Nat) : QNN :=
  match k with
  | 0 => mkQ 0 1
  | 1 => mkQ 0 1
  | m + 2 => addQ (logNatExactQ (m + 1) J') (artanhPartialQ 1 (2 * (m + 1) + 1) J')

def akPosPartQ (k J' : Nat) : QNN :=
  addQ (logNatExactQ k J')
       (mulQ (mkQ (k + 1) 1) (artanhPartialQ 1 (2 * k + 1) J'))

def akExactQ (k J' : Nat) : QNN :=
  subQ (akPosPartQ k J') (mkQ 1 1)

theorem logNatExactQ_le_pred (k J' : Nat) (hk : 1 ≤ k) :
    leQ (logNatExactQ k J') (mkQ (k - 1) 1) := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      unfold logNatExactQ
      exact leQ_refl _
    | succ m =>
      unfold logNatExactQ
      have ihm : leQ (logNatExactQ (m + 1) J') (mkQ m 1) := ih (by omega)
      have hstep : leQ (artanhPartialQ 1 (2 * (m + 1) + 1) J') (mkQ 1 1) := by
        apply leQ_trans (artanh_step_upper (m + 1) J' (by omega))
        unfold leQ
        rw [mkQ_num, mkQ_den _ _ (Nat.mul_pos (by omega) (by omega)), mkQ_num, mkQ_den 1 1 (by omega)]
        have hmul : 2 * (m + 1) * (m + 2) = (2 * m + 2) * m + 4 * m + 4 := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.mul_add (2 * m + 2) m 2]
          omega
        rw [Nat.mul_one, Nat.one_mul]
        change 2 * (m + 1) + 1 ≤ 2 * (m + 1) * (m + 2)
        rw [hmul]
        omega
      apply leQ_trans (addQ_le_addQ ihm hstep)
      unfold leQ
      rw [addQ_num, addQ_den, mkQ_num, mkQ_den m 1 (by omega), mkQ_num, mkQ_den 1 1 (by omega),
          mkQ_num, mkQ_den (m + 1 + 1 - 1) 1 (by omega)]
      omega

theorem akPosPartQ_lower (k J' : Nat) (hJ : 1 ≤ J') :
    leQ (mkQ (2 * k + 2) (2 * k + 1)) (akPosPartQ k J') := by
  unfold akPosPartQ
  have h0 : leQ (mkQ 0 1) (logNatExactQ k J') := by
    unfold leQ; rw [mkQ_num, Nat.zero_mul]; exact Nat.zero_le _
  have h2 := mulQ_le_mulQ (leQ_refl (mkQ (k + 1) 1)) (artanh_step_lower k J' hJ)
  apply leQ_trans _ (addQ_le_addQ h0 h2)
  unfold leQ
  rw [mkQ_num, mkQ_den _ _ (by omega), addQ_num, addQ_den, mkQ_num, mkQ_den 0 1 (by omega),
      mulQ_num, mulQ_den, mkQ_num, mkQ_den (k + 1) 1 (by omega),
      mkQ_num, mkQ_den 2 (2 * k + 1) (by omega)]
  simp [Nat.add_mul, Nat.mul_comm k 2]

theorem akExactQ_lower_bound (k J' : Nat) (_hk : 1 ≤ k) (hJ : 1 ≤ J') :
    leQ (mkQ 1 (2 * k + 1)) (akExactQ k J') := by
  have h1 := akPosPartQ_lower k J' hJ
  unfold akExactQ leQ at *
  rw [mkQ_num, mkQ_den _ _ (by omega)] at h1
  rw [mkQ_num, mkQ_den 1 (2 * k + 1) (by omega), subQ_num, subQ_den, mkQ_num, mkQ_den 1 1 (by omega)]
  simp only [Nat.mul_one, Nat.one_mul]
  have hsub : (2 * k + 2) * (akPosPartQ k J').den - (2 * k + 1) * (akPosPartQ k J').den ≤
      (akPosPartQ k J').num * (2 * k + 1) - (2 * k + 1) * (akPosPartQ k J').den :=
    Nat.sub_le_sub_right h1 ((2 * k + 1) * (akPosPartQ k J').den)
  have hl : (2 * k + 2) * (akPosPartQ k J').den - (2 * k + 1) * (akPosPartQ k J').den =
      (akPosPartQ k J').den := by
    rw [← Nat.sub_mul]; simp
  have hr : (akPosPartQ k J').num * (2 * k + 1) - (2 * k + 1) * (akPosPartQ k J').den =
      ((akPosPartQ k J').num - (akPosPartQ k J').den) * (2 * k + 1) := by
    rw [Nat.mul_comm (2 * k + 1) (akPosPartQ k J').den, ← Nat.sub_mul]
  rw [hl, hr] at hsub
  exact hsub

theorem akExactQ_upper_bound (k J' : Nat) (hk : 1 ≤ k) :
    leQ (akExactQ k J') (mkQ k 1) := by
  have hpos : leQ (akPosPartQ k J') (mkQ (2 * k * k + 1) (2 * k)) := by
    unfold akPosPartQ
    have h1 := logNatExactQ_le_pred k J' hk
    have h2 := mulQ_le_mulQ (leQ_refl (mkQ (k + 1) 1)) (artanh_step_upper k J' hk)
    apply leQ_trans (addQ_le_addQ h1 h2)
    unfold leQ
    rw [addQ_num, addQ_den, mkQ_num, mkQ_den (k - 1) 1 (by omega),
        mulQ_num, mulQ_den, mkQ_num, mkQ_den (k + 1) 1 (by omega),
        mkQ_num, mkQ_den (2 * k + 1) (2 * k * (k + 1)) (Nat.mul_pos (by omega) (by omega)),
        mkQ_num, mkQ_den (2 * k * k + 1) (2 * k) (by omega)]
    simp only [Nat.one_mul, Nat.mul_one]
    have hlhs : ((k - 1) * (2 * k * (k + 1)) + (k + 1) * (2 * k + 1)) * (2 * k) =
        (2 * k * k + 1) * (2 * k * (k + 1)) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hfactor :
            (m * (2 * (m + 1) * (m + 1 + 1)) + (m + 1 + 1) * (2 * (m + 1) + 1)) =
            (2 * (m + 1) * (m + 1) + 1) * (m + 1 + 1) := by
          rw [← Nat.mul_assoc m (2 * (m + 1)) (m + 1 + 1),
              Nat.mul_comm (m + 1 + 1) (2 * (m + 1) + 1),
              ← Nat.add_mul]
          congr 1
          calc m * (2 * (m + 1)) + (2 * (m + 1) + 1)
            _ = (2 * (m + 1) * m + 2 * (m + 1)) + 1 := by
                  rw [Nat.mul_comm m (2 * (m + 1)), ← Nat.add_assoc]
            _ = 2 * (m + 1) * (m + 1) + 1 := by
                  rw [Nat.mul_add (2 * (m + 1)) m 1, Nat.mul_one]
        rw [hfactor, Nat.mul_assoc, Nat.mul_comm (m + 1 + 1) (2 * (m + 1))]
    rw [hlhs]
    exact Nat.le_refl _
  unfold akExactQ leQ at *
  rw [mkQ_num, mkQ_den _ _ (by omega)] at hpos
  rw [subQ_num, subQ_den, mkQ_num, mkQ_den 1 1 (by omega), mkQ_num, mkQ_den k 1 (by omega)]
  simp only [Nat.mul_one, Nat.one_mul]
  have hmul_k : ((akPosPartQ k J').num - (akPosPartQ k J').den) * (2 * k) ≤
      (k * (akPosPartQ k J').den) * (2 * k) := by
    rw [Nat.sub_mul]
    have hge : (2 * k * k + 1) * (akPosPartQ k J').den - (akPosPartQ k J').den * (2 * k) ≤
        (k * (akPosPartQ k J').den) * (2 * k) := by
      rw [show (2 * k * k + 1) * (akPosPartQ k J').den =
            2 * k * k * (akPosPartQ k J').den + (akPosPartQ k J').den by
            rw [Nat.add_mul, Nat.one_mul]]
      have h1d : (akPosPartQ k J').den ≤ (akPosPartQ k J').den * (2 * k) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hkk : 2 * k * k * (akPosPartQ k J').den = (k * (akPosPartQ k J').den) * (2 * k) := by
        rw [Nat.mul_assoc k _ (2 * k), Nat.mul_comm (akPosPartQ k J').den (2 * k),
            ← Nat.mul_assoc k (2 * k) _, Nat.mul_comm k (2 * k), Nat.mul_assoc 2 k k]
      rw [hkk]
      omega
    omega
  exact mul_le_cancel_right_pos (by omega : 0 < 2 * k) hmul_k

/-!
### Exact Maier-Pomerance Power Series `F(y)` and Arithmetico-Geometric Tail Telescoping
-/

def mpTermQ (yp yq k J' : Nat) : QNN :=
  mulQ (akExactQ k J') (mkQ (yp ^ k) (yq ^ k))

def mpPartialQ (yp yq K' J' : Nat) : QNN :=
  match K' with
  | 0 => mkQ 0 1
  | k + 1 => addQ (mpPartialQ yp yq k J') (mpTermQ yp yq (k + 1) J')

theorem mpPartialQ_zero (yp yq J' : Nat) : mpPartialQ yp yq 0 J' = mkQ 0 1 := rfl
theorem mpPartialQ_succ (yp yq k J' : Nat) :
    mpPartialQ yp yq (k + 1) J' = addQ (mpPartialQ yp yq k J') (mpTermQ yp yq (k + 1) J') := rfl

def mpArithGeoTailQ (yp yq K : Nat) : QNN :=
  mkQ (yp ^ (K + 1) * ((K + 1) * (yq - yp) + yp))
      (yq ^ K * ((yq - yp) * (yq - yp)))

theorem mpArithGeoTailQ_den (yp yq K : Nat) (hlt : yp < yq) :
    (mpArithGeoTailQ yp yq K).den = yq ^ K * ((yq - yp) * (yq - yp)) := by
  unfold mpArithGeoTailQ
  apply mkQ_den
  have hy : 1 ≤ yq := by omega
  exact Nat.mul_pos (Nat.pow_pos hy) (Nat.mul_pos (by omega) (by omega))

theorem mpPartialQ_mono_K (yp yq J' : Nat) {K1 K2 : Nat} (hK : K1 ≤ K2) :
    leQ (mpPartialQ yp yq K1 J') (mpPartialQ yp yq K2 J') := by
  induction K2 with
  | zero =>
    have h0 : K1 = 0 := by omega
    subst h0; exact leQ_refl _
  | succ k ih =>
    by_cases heq : K1 = k + 1
    · subst heq; exact leQ_refl _
    · rw [mpPartialQ_succ]
      exact leQ_trans (ih (by omega)) (leQ_add_nonneg_right _ _)

theorem logNatExactQ_mono_J (k : Nat) {J1 J2 : Nat} (hJ : J1 ≤ J2) :
    leQ (logNatExactQ k J1) (logNatExactQ k J2) := by
  induction k with
  | zero => exact leQ_refl _
  | succ n ih =>
    cases n with
    | zero => exact leQ_refl _
    | succ m =>
      unfold logNatExactQ
      exact addQ_le_addQ ih (artanhPartialQ_mono 1 (2 * (m + 1) + 1) hJ)

theorem subQ_mono_left {a1 a2 b : QNN} (ha : leQ a1 a2) :
    leQ (subQ a1 b) (subQ a2 b) := by
  unfold leQ at *
  rw [subQ_num, subQ_den, subQ_num, subQ_den, Nat.sub_mul, Nat.sub_mul]
  have h1 : a1.num * b.den * (a2.den * b.den) ≤ a2.num * b.den * (a1.den * b.den) := by
    calc a1.num * b.den * (a2.den * b.den)
      _ = (a1.num * a2.den) * (b.den * b.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm b.den a2.den b.den, ← Nat.mul_assoc]
      _ ≤ (a2.num * a1.den) * (b.den * b.den) := Nat.mul_le_mul_right _ ha
      _ = a2.num * b.den * (a1.den * b.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm a1.den b.den b.den, ← Nat.mul_assoc]
  have h2 : b.num * a1.den * (a2.den * b.den) = b.num * a2.den * (a1.den * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a1.den a2.den b.den]
  rw [h2]
  exact Nat.sub_le_sub_right h1 _

theorem akExactQ_mono_J (k : Nat) {J1 J2 : Nat} (hJ : J1 ≤ J2) :
    leQ (akExactQ k J1) (akExactQ k J2) := by
  unfold akExactQ
  apply subQ_mono_left
  unfold akPosPartQ
  exact addQ_le_addQ (logNatExactQ_mono_J k hJ)
    (mulQ_le_mulQ (leQ_refl _) (artanhPartialQ_mono 1 (2 * k + 1) hJ))

theorem mpPartialQ_mono_J (yp yq K' : Nat) {J1 J2 : Nat} (hJ : J1 ≤ J2) :
    leQ (mpPartialQ yp yq K' J1) (mpPartialQ yp yq K' J2) := by
  induction K' with
  | zero => exact leQ_refl _
  | succ k ih =>
    rw [mpPartialQ_succ, mpPartialQ_succ]
    apply addQ_le_addQ ih
    unfold mpTermQ
    exact mulQ_le_mulQ (akExactQ_mono_J (k + 1) hJ) (leQ_refl _)

theorem mpPartialQ_mono_y {yp1 yq1 yp2 yq2 : Nat}
    (hy1 : 1 ≤ yq1) (hy2 : 1 ≤ yq2) (hy : yp1 * yq2 ≤ yp2 * yq1) (K' J' : Nat) :
    leQ (mpPartialQ yp1 yq1 K' J') (mpPartialQ yp2 yq2 K' J') := by
  have hpow : ∀ k : Nat, yp1 ^ k * yq2 ^ k ≤ yp2 ^ k * yq1 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      calc (yp1 ^ m * yp1) * (yq2 ^ m * yq2)
        _ = (yp1 ^ m * yq2 ^ m) * (yp1 * yq2) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm yp1 (yq2 ^ m) yq2, ← Nat.mul_assoc]
        _ ≤ (yp2 ^ m * yq1 ^ m) * (yp2 * yq1) := Nat.mul_le_mul ih hy
        _ = (yp2 ^ m * yp2) * (yq1 ^ m * yq1) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (yq1 ^ m) yp2 yq1, ← Nat.mul_assoc]
  induction K' with
  | zero => exact leQ_refl _
  | succ k ih =>
    rw [mpPartialQ_succ, mpPartialQ_succ]
    apply addQ_le_addQ ih
    unfold mpTermQ
    apply mulQ_le_mulQ (leQ_refl _)
    unfold leQ
    rw [mkQ_num, mkQ_num, mkQ_den _ _ (Nat.pow_pos hy1), mkQ_den _ _ (Nat.pow_pos hy2)]
    exact hpow (k + 1)

theorem mpArithGeoTail_step (yp yq k : Nat) (hlt : yp < yq) :
    leQ (addQ (mkQ ((k + 1) * yp ^ (k + 1)) (yq ^ (k + 1)))
              (mpArithGeoTailQ yp yq (k + 1)))
        (mpArithGeoTailQ yp yq k) := by
  have hy : 1 ≤ yq := by omega
  unfold leQ
  rw [addQ_num, addQ_den, mkQ_num, mkQ_den _ _ (Nat.pow_pos hy),
      mpArithGeoTailQ_den yp yq (k + 1) hlt, mpArithGeoTailQ_den yp yq k hlt]
  unfold mpArithGeoTailQ
  rw [mkQ_num, mkQ_num]
  let P := yp ^ (k + 1)
  let Q := yq ^ k
  let D := yq - yp
  have hQ1 : yq ^ (k + 1) = Q * yq := Nat.pow_succ yq k
  have hP1 : yp ^ (k + 2) = P * yp := Nat.pow_succ yp (k + 1)
  rw [hQ1, hP1]
  have hpoly : (k + 1) * (D * D) + yp * ((k + 2) * D + yp) = yq * ((k + 1) * D + yp) := by
    have hyd : D + yp = yq := by omega
    calc (k + 1) * (D * D) + yp * ((k + 2) * D + yp)
      _ = ((k + 1) * D) * D + yp * ((k + 1) * D) + yp * (D + yp) := by
            rw [show (k + 2) * D = (k + 1) * D + D by rw [Nat.succ_mul],
                ← Nat.mul_assoc (k + 1) D D, Nat.add_assoc ((k + 1) * D) D yp,
                Nat.mul_add yp ((k + 1) * D) (D + yp), ← Nat.add_assoc]
      _ = (D + yp) * ((k + 1) * D) + (D + yp) * yp := by
            rw [Nat.mul_comm ((k + 1) * D) D, ← Nat.add_mul D yp ((k + 1) * D),
                Nat.mul_comm yp (D + yp)]
      _ = yq * ((k + 1) * D + yp) := by
            rw [hyd, ← Nat.mul_add]
  let T2 := (k + 2) * D + yp
  change ((k + 1) * P * ((Q * yq) * (D * D)) + P * yp * T2 * (Q * yq)) *
           (Q * (D * D)) ≤
         P * ((k + 1) * D + yp) * ((Q * yq) * (Q * yq * (D * D)))
  have hlhs :
      (k + 1) * P * ((Q * yq) * (D * D)) + P * yp * T2 * (Q * yq) =
      P * (Q * yq) * ((k + 1) * (D * D) + yp * T2) := by
    have hA : (k + 1) * P * ((Q * yq) * (D * D)) = P * (Q * yq) * ((k + 1) * (D * D)) := by
      rw [Nat.mul_comm (k + 1) P, Nat.mul_assoc P (k + 1) _,
          Nat.mul_left_comm (k + 1) (Q * yq) (D * D), ← Nat.mul_assoc P (Q * yq) _]
    have hB : P * yp * T2 * (Q * yq) = P * (Q * yq) * (yp * T2) := by
      calc P * yp * T2 * (Q * yq)
        _ = P * (yp * T2) * (Q * yq) := by rw [Nat.mul_assoc P yp T2]
        _ = P * ((yp * T2) * (Q * yq)) := by rw [Nat.mul_assoc P (yp * T2) (Q * yq)]
        _ = P * ((Q * yq) * (yp * T2)) := by rw [Nat.mul_comm (yp * T2) (Q * yq)]
        _ = P * (Q * yq) * (yp * T2) := by rw [← Nat.mul_assoc P (Q * yq) (yp * T2)]
    rw [hA, hB, ← Nat.mul_add]
  rw [hlhs, hpoly]
  let M := (k + 1) * D + yp
  have hrhs :
      P * (Q * yq) * (yq * M) * (Q * (D * D)) =
      P * M * ((Q * yq) * (Q * yq * (D * D))) := by
    rw [show Q * yq * (D * D) = yq * (Q * (D * D)) by
          rw [Nat.mul_comm Q yq, Nat.mul_assoc]]
    rw [show P * (Q * yq) * (yq * M) = P * M * ((Q * yq) * yq) by
          rw [Nat.mul_comm yq M, ← Nat.mul_assoc (P * (Q * yq)) M yq,
              Nat.mul_assoc P (Q * yq) M, Nat.mul_comm (Q * yq) M,
              ← Nat.mul_assoc P M (Q * yq), Nat.mul_assoc (P * M) (Q * yq) yq]]
    rw [Nat.mul_assoc (P * M) ((Q * yq) * yq) (Q * (D * D)),
        Nat.mul_assoc (Q * yq) yq (Q * (D * D))]
  rw [hrhs]
  exact Nat.le_refl _

theorem mpPartialQ_le_tail (yp yq K K' J' : Nat) (hlt : yp < yq) (hK : K ≤ K') :
    leQ (mpPartialQ yp yq K' J')
        (addQ (mpPartialQ yp yq K J') (mpArithGeoTailQ yp yq K)) := by
  have hy : 1 ≤ yq := by omega
  have hterm_le : ∀ k : Nat,
      leQ (mpTermQ yp yq (k + 1) J')
          (mkQ ((k + 1) * yp ^ (k + 1)) (yq ^ (k + 1))) := by
    intro k
    unfold mpTermQ
    apply leQ_trans (mulQ_le_mulQ (akExactQ_upper_bound (k + 1) J' (by omega)) (leQ_refl _))
    unfold leQ
    rw [mulQ_num, mulQ_den, mkQ_num, mkQ_den (k + 1) 1 (by omega),
        mkQ_num, mkQ_den _ _ (Nat.pow_pos hy), mkQ_num, mkQ_den _ _ (Nat.pow_pos hy), Nat.one_mul]
    exact Nat.le_refl _
  have hback : ∀ d K0 : Nat,
      leQ (mpPartialQ yp yq (K0 + d) J')
          (addQ (mpPartialQ yp yq K0 J') (mpArithGeoTailQ yp yq K0)) := by
    intro d
    induction d with
    | zero =>
      intro K0
      rw [Nat.add_zero]
      exact leQ_add_nonneg_right _ _
    | succ d' ih =>
      intro K0
      rw [show K0 + (d' + 1) = (K0 + 1) + d' by omega]
      apply leQ_trans (ih (K0 + 1))
      rw [mpPartialQ_succ]
      apply leQ_trans (addQ_assoc_le _ _ _)
      apply addQ_le_addQ (leQ_refl _)
      exact leQ_trans (addQ_le_addQ (hterm_le K0) (leQ_refl _)) (mpArithGeoTail_step yp yq K0 hlt)
  rw [← show K + (K' - K) = K' by omega]
  exact hback (K' - K) K

/-!
### Certified `D6 = 10^6` Outward-Rounded Evaluator and Universal Root/Constant Brackets
-/

def artanhPartialLoD6 (zp zq J : Nat) : Nat :=
  match J with
  | 0 => 0
  | j + 1 =>
      artanhPartialLoD6 zp zq j +
      floorD6 (2 * zp ^ (2 * j + 1)) ((2 * j + 1) * zq ^ (2 * j + 1))

def artanhUpperHiD6Loop (zp zq : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
      artanhUpperHiD6Loop zp zq j +
      ceilD6 (2 * zp ^ (2 * j + 1)) ((2 * j + 1) * zq ^ (2 * j + 1))

def artanhUpperHiD6 (zp zq J : Nat) : Nat :=
  artanhUpperHiD6Loop zp zq J +
    ceilD6 (2 * zp ^ (2 * J + 1) * (zq * zq))
           ((2 * J + 1) * zq ^ (2 * J + 1) * (zq * zq - zp * zp))

theorem artanhPartialLoD6_sound (zp zq J : Nat) (hz : 1 ≤ zq) :
    leQ (qOfD6 (artanhPartialLoD6 zp zq J)) (artanhPartialQ zp zq J) := by
  induction J with
  | zero =>
    unfold artanhPartialLoD6 artanhPartialQ leQ
    rw [qOfD6_num, Nat.zero_mul]
    exact Nat.zero_le _
  | succ j ih =>
    unfold artanhPartialLoD6
    rw [artanhPartialQ_succ]
    apply leQ_trans (qOfD6_add _ _).1
    apply addQ_le_addQ ih
    have h := floorD6_sound (artanhTermQ zp zq j)
    rw [artanhTermQ_den zp zq j hz] at h
    exact h

theorem artanhUpperHiD6Loop_sound (zp zq J : Nat) (hz : 1 ≤ zq) :
    leQ (artanhPartialQ zp zq J) (qOfD6 (artanhUpperHiD6Loop zp zq J)) := by
  induction J with
  | zero =>
    unfold artanhUpperHiD6Loop artanhPartialQ leQ
    rw [mkQ_num, Nat.zero_mul]
    exact Nat.zero_le _
  | succ j ih =>
    unfold artanhUpperHiD6Loop
    rw [artanhPartialQ_succ]
    apply leQ_trans (addQ_le_addQ ih (by
      have h := ceilD6_sound (artanhTermQ zp zq j)
      rw [artanhTermQ_den zp zq j hz] at h
      exact h))
    exact (qOfD6_add _ _).2

theorem artanhUpperHiD6_sound (zp zq J J' : Nat) (hlt : zp < zq) (hJ : J ≤ J') :
    leQ (artanhPartialQ zp zq J') (qOfD6 (artanhUpperHiD6 zp zq J)) := by
  have hz : 1 ≤ zq := by omega
  apply leQ_trans (artanhPartialQ_le_tail zp zq J J' hlt hJ)
  unfold artanhUpperHiD6
  apply leQ_trans (addQ_le_addQ (artanhUpperHiD6Loop_sound zp zq J hz) (by
    have h := ceilD6_sound (artanhGeomTailQ zp zq J)
    rw [artanhGeomTailQ_den zp zq J hlt] at h
    exact h))
  exact (qOfD6_add _ _).2

def logNatLoD6 (k J : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 0
  | m + 2 => logNatLoD6 (m + 1) J + artanhPartialLoD6 1 (2 * (m + 1) + 1) J

def logNatHiD6 (k J : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 0
  | m + 2 => logNatHiD6 (m + 1) J + artanhUpperHiD6 1 (2 * (m + 1) + 1) J

theorem logNatLoD6_sound (k J : Nat) :
    leQ (qOfD6 (logNatLoD6 k J)) (logNatExactQ k J) := by
  induction k with
  | zero => unfold logNatLoD6 logNatExactQ leQ; rw [qOfD6_num, Nat.zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    cases n with
    | zero => unfold logNatLoD6 logNatExactQ leQ; rw [qOfD6_num, Nat.zero_mul]; exact Nat.zero_le _
    | succ m =>
      unfold logNatLoD6 logNatExactQ
      apply leQ_trans (qOfD6_add _ _).1
      exact addQ_le_addQ ih (artanhPartialLoD6_sound 1 (2 * (m + 1) + 1) J (by omega))

theorem logNatHiD6_sound (k J J' : Nat) (hJ : J ≤ J') :
    leQ (logNatExactQ k J') (qOfD6 (logNatHiD6 k J)) := by
  induction k with
  | zero => unfold logNatHiD6 logNatExactQ leQ; rw [mkQ_num, Nat.zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    cases n with
    | zero => unfold logNatHiD6 logNatExactQ leQ; rw [mkQ_num, Nat.zero_mul]; exact Nat.zero_le _
    | succ m =>
      unfold logNatHiD6 logNatExactQ
      apply leQ_trans (addQ_le_addQ ih (artanhUpperHiD6_sound 1 (2 * (m + 1) + 1) J J' (by omega) hJ))
      exact (qOfD6_add _ _).2

def akLoD6 (k J : Nat) : Nat :=
  (logNatLoD6 k J + (k + 1) * artanhPartialLoD6 1 (2 * k + 1) J) - D6

def akHiD6 (k J : Nat) : Nat :=
  (logNatHiD6 k J + (k + 1) * artanhUpperHiD6 1 (2 * k + 1) J) - D6

theorem subQ_one_ge_d6 {q : QNN} {n : Nat} (h : leQ (qOfD6 n) q) :
    leQ (qOfD6 (n - D6)) (subQ q (mkQ 1 1)) := by
  by_cases hbig : D6 ≤ n
  · unfold leQ at *
    rw [qOfD6_num, qOfD6_den] at h
    rw [qOfD6_num, qOfD6_den, subQ_num, subQ_den, mkQ_num, mkQ_den 1 1 (by omega)]
    rw [Nat.mul_one, Nat.one_mul, Nat.mul_one, Nat.sub_mul]
    have hsub : n * q.den - D6 * q.den ≤ q.num * D6 - D6 * q.den :=
      Nat.sub_le_sub_right h (D6 * q.den)
    have hr : q.num * D6 - D6 * q.den = (q.num - q.den) * D6 := by
      rw [Nat.sub_mul, Nat.mul_comm q.den D6]
    rw [← hr]
    exact hsub
  · have hz : n - D6 = 0 := by omega
    rw [hz]
    unfold leQ
    rw [qOfD6_num, Nat.zero_mul]
    exact Nat.zero_le _

theorem subQ_one_le_d6 {q : QNN} {n : Nat} (h : leQ q (qOfD6 n)) :
    leQ (subQ q (mkQ 1 1)) (qOfD6 (n - D6)) := by
  unfold leQ at *
  rw [qOfD6_num, qOfD6_den] at h
  rw [subQ_num, subQ_den, mkQ_num, mkQ_den 1 1 (by omega), qOfD6_num, qOfD6_den]
  rw [Nat.mul_one, Nat.one_mul, Nat.mul_one, Nat.sub_mul, Nat.sub_mul]
  rw [Nat.mul_comm D6 q.den]
  exact Nat.sub_le_sub_right h (q.den * D6)

theorem akLoD6_sound (k J : Nat) :
    leQ (qOfD6 (akLoD6 k J)) (akExactQ k J) := by
  unfold akExactQ akLoD6
  apply subQ_one_ge_d6
  unfold akPosPartQ
  apply leQ_trans (qOfD6_add _ _).1
  apply addQ_le_addQ (logNatLoD6_sound k J)
  apply leQ_trans _ (mulQ_le_mulQ (leQ_refl (mkQ (k + 1) 1)) (artanhPartialLoD6_sound 1 (2 * k + 1) J (by omega)))
  unfold leQ
  rw [qOfD6_num, qOfD6_den, mulQ_num, mulQ_den, mkQ_num, mkQ_den (k + 1) 1 (by omega),
      qOfD6_num, qOfD6_den, Nat.one_mul]
  exact Nat.le_refl _

theorem akHiD6_sound (k J J' : Nat) (hk : 1 ≤ k) (hJ : J ≤ J') :
    leQ (akExactQ k J') (qOfD6 (akHiD6 k J)) := by
  unfold akExactQ akHiD6
  apply subQ_one_le_d6
  unfold akPosPartQ
  apply leQ_trans (addQ_le_addQ (logNatHiD6_sound k J J' hJ)
    (mulQ_le_mulQ (leQ_refl (mkQ (k + 1) 1)) (artanhUpperHiD6_sound 1 (2 * k + 1) J J' (by omega) hJ)))
  apply leQ_trans _ (qOfD6_add _ _).2
  apply addQ_le_addQ (leQ_refl _)
  unfold leQ
  rw [mulQ_num, mulQ_den, mkQ_num, mkQ_den (k + 1) 1 (by omega), qOfD6_num, qOfD6_den,
      qOfD6_num, qOfD6_den, Nat.one_mul]
  exact Nat.le_refl _

def mpPartialLoD6 (yp yq K J : Nat) : Nat :=
  match K with
  | 0 => 0
  | k + 1 =>
      mpPartialLoD6 yp yq k J +
      (akLoD6 (k + 1) J * yp ^ (k + 1)) / (yq ^ (k + 1))

def mpUpperHiD6Loop (yp yq J : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      mpUpperHiD6Loop yp yq J k +
      (akHiD6 (k + 1) J * yp ^ (k + 1) + yq ^ (k + 1) - 1) / (yq ^ (k + 1))

def mpUpperHiD6 (yp yq K J : Nat) : Nat :=
  mpUpperHiD6Loop yp yq J K +
    ceilD6 (yp ^ (K + 1) * ((K + 1) * (yq - yp) + yp))
           (yq ^ K * ((yq - yp) * (yq - yp)))

theorem mpPartialLoD6_sound (yp yq K J : Nat) (hy : 1 ≤ yq) :
    leQ (qOfD6 (mpPartialLoD6 yp yq K J)) (mpPartialQ yp yq K J) := by
  induction K with
  | zero =>
    unfold mpPartialLoD6 mpPartialQ leQ
    rw [qOfD6_num, Nat.zero_mul]
    exact Nat.zero_le _
  | succ k ih =>
    unfold mpPartialLoD6
    rw [mpPartialQ_succ]
    apply leQ_trans (qOfD6_add _ _).1
    apply addQ_le_addQ ih
    unfold mpTermQ
    apply leQ_trans _ (mulQ_le_mulQ (akLoD6_sound (k + 1) J) (leQ_refl _))
    unfold leQ
    rw [qOfD6_num, qOfD6_den, mulQ_num, mulQ_den, qOfD6_num, qOfD6_den,
        mkQ_num, mkQ_den _ _ (Nat.pow_pos hy)]
    let Qk := yq ^ (k + 1)
    let Nk := akLoD6 (k + 1) J * yp ^ (k + 1)
    change (Nk / Qk) * (D6 * Qk) ≤ Nk * D6
    rw [Nat.mul_comm D6 Qk, ← Nat.mul_assoc (Nk / Qk) Qk D6]
    exact Nat.mul_le_mul_right D6 (Nat.div_mul_le_self Nk Qk)

theorem mpUpperHiD6Loop_sound (yp yq K J J' : Nat) (hy : 1 ≤ yq) (hJ : J ≤ J') :
    leQ (mpPartialQ yp yq K J') (qOfD6 (mpUpperHiD6Loop yp yq J K)) := by
  induction K with
  | zero =>
    unfold mpUpperHiD6Loop mpPartialQ leQ
    rw [mkQ_num, Nat.zero_mul]
    exact Nat.zero_le _
  | succ k ih =>
    unfold mpUpperHiD6Loop
    rw [mpPartialQ_succ]
    apply leQ_trans _ (qOfD6_add _ _).2
    apply addQ_le_addQ ih
    unfold mpTermQ
    apply leQ_trans (mulQ_le_mulQ (akHiD6_sound (k + 1) J J' (by omega) hJ) (leQ_refl _))
    unfold leQ
    rw [mulQ_num, mulQ_den, qOfD6_num, qOfD6_den, mkQ_num, mkQ_den _ _ (Nat.pow_pos hy),
        qOfD6_num, qOfD6_den]
    have hM_pos : 0 < yq ^ (k + 1) := Nat.pow_pos hy
    have hceil : akHiD6 (k + 1) J * yp ^ (k + 1) ≤
        ((akHiD6 (k + 1) J * yp ^ (k + 1) + yq ^ (k + 1) - 1) / yq ^ (k + 1)) * yq ^ (k + 1) := by
      generalize akHiD6 (k + 1) J * yp ^ (k + 1) = N
      generalize hMeq : yq ^ (k + 1) = M at hM_pos ⊢
      have hdm := Nat.div_add_mod (N + M - 1) M
      have hlt := Nat.mod_lt (N + M - 1) hM_pos
      rw [Nat.mul_comm ((N + M - 1) / M) M]
      omega
    calc (akHiD6 (k + 1) J * yp ^ (k + 1)) * D6
      _ ≤ (((akHiD6 (k + 1) J * yp ^ (k + 1) + yq ^ (k + 1) - 1) / yq ^ (k + 1)) * yq ^ (k + 1)) * D6 :=
            Nat.mul_le_mul_right D6 hceil
      _ = ((akHiD6 (k + 1) J * yp ^ (k + 1) + yq ^ (k + 1) - 1) / yq ^ (k + 1)) * (D6 * yq ^ (k + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (yq ^ (k + 1)) D6]

theorem mpUpperHiD6_sound (yp yq K K' J J' : Nat)
    (hlt : yp < yq) (hK : K ≤ K') (hJ : J ≤ J') :
    leQ (mpPartialQ yp yq K' J') (qOfD6 (mpUpperHiD6 yp yq K J)) := by
  have hy : 1 ≤ yq := by omega
  apply leQ_trans (mpPartialQ_le_tail yp yq K K' J' hlt hK)
  unfold mpUpperHiD6
  apply leQ_trans (addQ_le_addQ (mpUpperHiD6Loop_sound yp yq K J J' hy hJ) (by
    have h := ceilD6_sound (mpArithGeoTailQ yp yq K)
    rw [mpArithGeoTailQ_den yp yq K hlt] at h
    exact h))
  exact (qOfD6_add _ _).2

/-- Universal upper bound at `y = 1/2`: `F_{K', J'}(1/2) < 1` for ALL `K' ≥ 14, J' ≥ 5`. -/
theorem maier_pomerance_F_half_lt_one (K' J' : Nat) (hK : 14 ≤ K') (hJ : 5 ≤ J') :
    ltQ (mpPartialQ 1 2 K' J') (mkQ 1 1) := by
  apply ltQ_of_leQ_of_ltQ (mpUpperHiD6_sound 1 2 14 K' 5 J' (by omega) hK hJ)
  unfold ltQ
  rw [qOfD6_num, qOfD6_den, mkQ_num, mkQ_den 1 1 (by omega)]
  decide

/-- Universal upper bound at `y = 27/50`: `F_{K', J'}(27/50) < 1` for ALL `K' ≥ 14, J' ≥ 5`. -/
theorem maier_pomerance_F_27_50_lt_one (K' J' : Nat) (hK : 14 ≤ K') (hJ : 5 ≤ J') :
    ltQ (mpPartialQ 27 50 K' J') (mkQ 1 1) := by
  apply ltQ_of_leQ_of_ltQ (mpUpperHiD6_sound 27 50 14 K' 5 J' (by omega) hK hJ)
  unfold ltQ
  rw [qOfD6_num, qOfD6_den, mkQ_num, mkQ_den 1 1 (by omega)]
  decide

/-- Universal lower bound at `y = 6/11`: `1 < F_{K', J'}(6/11)` for ALL `K' ≥ 14, J' ≥ 5`. -/
theorem maier_pomerance_one_lt_F_6_11 (K' J' : Nat) (hK : 14 ≤ K') (hJ : 5 ≤ J') :
    ltQ (mkQ 1 1) (mpPartialQ 6 11 K' J') := by
  have h1 : leQ (qOfD6 (mpPartialLoD6 6 11 14 5)) (mpPartialQ 6 11 14 5) :=
    mpPartialLoD6_sound 6 11 14 5 (by omega)
  have h2 : leQ (mpPartialQ 6 11 14 5) (mpPartialQ 6 11 14 J') :=
    mpPartialQ_mono_J 6 11 14 hJ
  have h3 : leQ (mpPartialQ 6 11 14 J') (mpPartialQ 6 11 K' J') :=
    mpPartialQ_mono_K 6 11 J' hK
  apply ltQ_of_ltQ_of_leQ _ (leQ_trans h1 (leQ_trans h2 h3))
  unfold ltQ
  rw [mkQ_num, mkQ_den 1 1 (by omega), qOfD6_num, qOfD6_den]
  decide

/-- Universal root enclosure: any rational `ρ` order-compatible with `F_{K', J'}` (`K' ≥ 14, J' ≥ 5`)
    at value `1` satisfies `1/2 < 27/50 < ρ < 6/11 < 1`! -/
theorem maier_pomerance_rho_enclosure (rho : QNN) (K' J' : Nat)
    (hK : 14 ≤ K') (hJ : 5 ≤ J')
    (h_root_ge : leQ (mkQ 1 1) (mpPartialQ rho.num rho.den K' J'))
    (h_root_le : leQ (mpPartialQ rho.num rho.den K' J') (mkQ 1 1)) :
    ltQ (mkQ 1 2) (mkQ 27 50) ∧
    ltQ (mkQ 27 50) rho ∧
    ltQ rho (mkQ 6 11) ∧
    ltQ (mkQ 6 11) (mkQ 1 1) := by
  have hrho_den : 1 ≤ rho.den := rho.den_pos
  have h_half_lt : ltQ (mkQ 1 2) (mkQ 27 50) := by
    unfold ltQ; rw [mkQ_num, mkQ_num, mkQ_den 1 2 (by omega), mkQ_den 27 50 (by omega)]; decide
  have h_lt_one : ltQ (mkQ 6 11) (mkQ 1 1) := by
    unfold ltQ; rw [mkQ_num, mkQ_num, mkQ_den 6 11 (by omega), mkQ_den 1 1 (by omega)]; decide
  have h_gt_27_50 : ltQ (mkQ 27 50) rho := by
    by_cases hle : rho.num * 50 ≤ 27 * rho.den
    · exfalso
      have hmono := mpPartialQ_mono_y hrho_den (by omega : 1 ≤ 50) hle K' J'
      have hlt1 := ltQ_of_leQ_of_ltQ hmono (maier_pomerance_F_27_50_lt_one K' J' hK hJ)
      have hc := ltQ_of_ltQ_of_leQ hlt1 h_root_ge
      unfold ltQ at hc
      omega
    · unfold ltQ
      rw [mkQ_num, mkQ_den 27 50 (by omega)]
      omega
  have h_lt_6_11 : ltQ rho (mkQ 6 11) := by
    by_cases hge : 6 * rho.den ≤ rho.num * 11
    · exfalso
      have hmono := mpPartialQ_mono_y (by omega : 1 ≤ 11) hrho_den hge K' J'
      have hgt1 := ltQ_of_ltQ_of_leQ (maier_pomerance_one_lt_F_6_11 K' J' hK hJ) hmono
      have hc := ltQ_of_leQ_of_ltQ h_root_le hgt1
      unfold ltQ at hc
      omega
    · unfold ltQ
      rw [mkQ_num, mkQ_den 6 11 (by omega)]
      omega
  exact ⟨h_half_lt, h_gt_27_50, h_lt_6_11, h_lt_one⟩

/-- Universal logarithm bounds on `[27/50, 6/11]`:
    for ALL `J' ≥ 5`, `3/5 < log_{J'}(11/6)` and `log_{J'}(50/27) < 5/8`.
    (Note `(11 - 6)/(11 + 6) = 5/17` and `(50 - 27)/(50 + 27) = 23/77`.) -/
theorem maier_pomerance_log_inv_rho_bounds (J' : Nat) (hJ : 5 ≤ J') :
    ltQ (mkQ 3 5) (artanhPartialQ 5 17 J') ∧
    ltQ (artanhPartialQ 23 77 J') (mkQ 5 8) := by
  constructor
  · have h1 : leQ (qOfD6 (artanhPartialLoD6 5 17 5)) (artanhPartialQ 5 17 5) :=
      artanhPartialLoD6_sound 5 17 5 (by omega)
    have h2 : leQ (artanhPartialQ 5 17 5) (artanhPartialQ 5 17 J') :=
      artanhPartialQ_mono 5 17 hJ
    apply ltQ_of_ltQ_of_leQ _ (leQ_trans h1 h2)
    unfold ltQ
    rw [mkQ_num, mkQ_den 3 5 (by omega), qOfD6_num, qOfD6_den]
    decide
  · apply ltQ_of_leQ_of_ltQ (artanhUpperHiD6_sound 23 77 5 J' (by omega) hJ)
    unfold ltQ
    rw [qOfD6_num, qOfD6_den, mkQ_num, mkQ_den 5 8 (by omega)]
    decide

/-- Universal Maier-Pomerance constant enclosure: for any `L = log(1/ρ)` satisfying
    `3/5 < L < 5/8` (as certified above on `ρ ∈ [27/50, 6/11]`), the constant
    `C_1 = 1 / (2 * L)` satisfies `0 < 4/5 < C_1 < 5/6`! -/
theorem maier_pomerance_C1_in_four_fifths_five_sixths (L : QNN)
    (hL_lo : ltQ (mkQ 3 5) L) (hL_hi : ltQ L (mkQ 5 8)) :
    have hL_pos : 1 ≤ 2 * L.num := by
      unfold ltQ at hL_lo
      rw [mkQ_num, mkQ_den 3 5 (by omega)] at hL_lo
      omega
    let C1 := mkQ L.den (2 * L.num)
    ltQ (mkQ 0 1) C1 ∧ ltQ (mkQ 4 5) C1 ∧ ltQ C1 (mkQ 5 6) := by
  intro hL_pos C1
  have hC1_den : C1.den = 2 * L.num := mkQ_den L.den (2 * L.num) hL_pos
  unfold ltQ at hL_lo hL_hi
  rw [mkQ_num, mkQ_den 3 5 (by omega)] at hL_lo
  rw [mkQ_num, mkQ_den 5 8 (by omega)] at hL_hi
  have hL_den_pos : 0 < L.den := L.den_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold ltQ
    rw [mkQ_num, mkQ_den 0 1 (by omega), hC1_den]
    change 0 * (2 * L.num) < L.den * 1
    omega
  · unfold ltQ
    rw [mkQ_num, mkQ_den 4 5 (by omega), hC1_den]
    change 4 * (2 * L.num) < L.den * 5
    omega
  · unfold ltQ
    rw [mkQ_num, mkQ_den 5 6 (by omega), hC1_den]
    change L.den * 6 < 5 * (2 * L.num)
    omega

/-!
## Section 4: Exact Asymptotic Reduction (Ford 1998 `Θ`-Formula `⟹` Maier-Pomerance 1988 `o(1)` Formula)
-/

/-- Abstract ordered field equipped with reciprocal-inverse `expR`/`logR` operations, capturing
    `ℝ` with `Real.exp` and `Real.log` without Mathlib imports. -/
structure OrderedExpLogField (R : Type) where
  zero : R
  one : R
  two : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  div : R → R → R
  absR : R → R
  lt : R → R → Prop
  le : R → R → Prop
  expR : R → R
  logR : R → R
  -- Ordered commutative ring & field laws needed for the reduction
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  le_of_lt : ∀ {a b}, lt a b → le a b
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  zero_lt_one : lt zero one
  zero_lt_two : lt zero two
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  two_eq : two = add one one
  div_mul_cancel : ∀ a b, lt zero b → mul (div a b) b = a
  mul_div_cancel : ∀ a b, lt zero b → div (mul a b) b = a
  add_div : ∀ a b c, lt zero c → div (add a b) c = add (div a c) (div b c)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  div_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (div a b)
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  add_lt_add : ∀ {a b c d}, lt a b → lt c d → lt (add a c) (add b d)
  sub_le_sub_right : ∀ {a b}, le a b → ∀ c, le (sub a c) (sub b c)
  div_le_div_right : ∀ {a b c}, le a b → lt zero c → le (div a c) (div b c)
  mul_le_mul_right : ∀ {a b c}, le a b → lt zero c → le (mul a c) (mul b c)
  abs_bound_of_sandwich : ∀ {x lo hi bound},
    le (neg bound) lo → le lo x → le x hi → le hi bound → le (absR x) bound
  abs_sub_triangle : ∀ a b, le (absR (sub a b)) (add (absR a) (absR b))
  abs_nonneg : ∀ a, le zero (absR a)
  eq_of_abs_sub_lt_all : ∀ {a b}, (∀ eps, lt zero eps → lt (absR (sub a b)) eps) → a = b
  -- Exponential and logarithm laws
  exp_pos : ∀ t, lt zero (expR t)
  exp_log : ∀ {u}, lt zero u → expR (logR u) = u
  log_exp : ∀ t, logR (expR t) = t
  log_mul : ∀ {u v}, lt zero u → lt zero v → logR (mul u v) = add (logR u) (logR v)
  log_le_log : ∀ {u v}, lt zero u → le u v → le (logR u) (logR v)

/-- Ford's normalized exponent `(C_1 (L_3 - L_4)^2 + C_2 L_3 - C_3 L_4)` decomposed into
    `(C_1 + err(L_3, L_4)) * L_3^2`. -/
def fordExponent {R : Type} (F : OrderedExpLogField R) (C1 C2 C3 L3 L4 : R) : R :=
  F.sub (F.add (F.mul C1 (F.mul (F.sub L3 L4) (F.sub L3 L4))) (F.mul C2 L3)) (F.mul C3 L4)

def fordErrorTerm {R : Type} (F : OrderedExpLogField R) (C1 C2 C3 L3 L4 : R) : R :=
  let L3_sq := F.mul L3 L3
  F.sub (F.div (fordExponent F C1 C2 C3 L3 L4) L3_sq) C1

theorem add_sub_cancel_field {R : Type} (F : OrderedExpLogField R) (a b : R) :
    F.add a (F.sub b a) = b := by
  rw [F.sub_eq_add_neg, F.add_comm b (F.neg a), ← F.add_assoc, F.add_neg, F.add_comm, F.add_zero]

/-- Exact algebraic decomposition: `(C_1 + fordErrorTerm) * L_3^2 = fordExponent`. -/
theorem ford_exponent_decomposition {R : Type} (F : OrderedExpLogField R)
    (C1 C2 C3 L3 L4 : R) (hL3 : F.lt F.zero L3) :
    F.mul (F.add C1 (fordErrorTerm F C1 C2 C3 L3 L4)) (F.mul L3 L3) =
      fordExponent F C1 C2 C3 L3 L4 := by
  unfold fordErrorTerm
  have hsq : F.lt F.zero (F.mul L3 L3) := F.mul_pos hL3 hL3
  rw [add_sub_cancel_field F C1 (F.div (fordExponent F C1 C2 C3 L3 L4) (F.mul L3 L3))]
  exact F.div_mul_cancel (fordExponent F C1 C2 C3 L3 L4) (F.mul L3 L3) hsq

/-- Explicit Maier-Pomerance error witness `f(x)` constructed from `V(x)`:
    `f(x) = log(V(x) / (x / log x)) / (log_3 x)^2 - C_1`. -/
def maierPomeranceWitness {R : Type} (F : OrderedExpLogField R)
    (C1 : R) (V xOverLogx L3 : Nat → R) (n : Nat) : R :=
  F.sub (F.div (F.logR (F.div (V n) (xOverLogx n))) (F.mul (L3 n) (L3 n))) C1

/-- Exact reduction from Ford's `Θ`-asymptotic (`c_lo * G(x) ≤ V(x) ≤ c_hi * G(x)`)
    to Maier-Pomerance's formula `V(x) = (x / log x) * exp((C_1 + f(x)) * L_3(x)^2)` with `f(x) → 0`. -/
theorem ford_theta_implies_maier_pomerance {R : Type} (F : OrderedExpLogField R)
    (C1 C2 C3 cLo cHi : R)
    (V xOverLogx L3 L4 : Nat → R)
    (N0 : Nat)
    (hC1 : F.lt F.zero C1)
    (hcLo : F.lt F.zero cLo)
    (hcHi : F.lt F.zero cHi)
    (hx_pos : ∀ n, N0 ≤ n → F.lt F.zero (xOverLogx n))
    (hL3_pos : ∀ n, N0 ≤ n → F.lt F.zero (L3 n))
    (hFord_lo : ∀ n, N0 ≤ n →
      F.le (F.mul cLo (F.mul (xOverLogx n) (F.expR (fordExponent F C1 C2 C3 (L3 n) (L4 n))))) (V n))
    (hFord_hi : ∀ n, N0 ≤ n →
      F.le (V n) (F.mul cHi (F.mul (xOverLogx n) (F.expR (fordExponent F C1 C2 C3 (L3 n) (L4 n))))))
    (h_err_o1 : ∀ eps, F.lt F.zero eps →
      ∃ N1, N0 ≤ N1 ∧ ∀ n, N1 ≤ n →
        ∃ B, F.lt B eps ∧
          F.le (F.neg B) (F.add (F.div (F.logR cLo) (F.mul (L3 n) (L3 n)))
                                (fordErrorTerm F C1 C2 C3 (L3 n) (L4 n))) ∧
          F.le (F.add (F.div (F.logR cHi) (F.mul (L3 n) (L3 n)))
                      (fordErrorTerm F C1 C2 C3 (L3 n) (L4 n))) B) :
    F.lt F.zero C1 ∧
    ∃ f : Nat → R,
      (∀ eps, F.lt F.zero eps → ∃ N1, N0 ≤ N1 ∧ ∀ n, N1 ≤ n → F.lt (F.absR (f n)) eps) ∧
      (∀ n, N0 ≤ n →
        V n = F.mul (xOverLogx n)
                    (F.expR (F.mul (F.add C1 (f n)) (F.mul (L3 n) (L3 n))))) := by
  refine ⟨hC1, maierPomeranceWitness F C1 V xOverLogx L3, ?_, ?_⟩
  · -- Part 1: `f(n) → 0` (`f = o(1)`) via two-sided logarithmic squeeze
    intro eps heps
    rcases h_err_o1 eps heps with ⟨N1, hN01, hB_all⟩
    refine ⟨N1, hN01, ?_⟩
    intro n hn1
    have hn0 : N0 ≤ n := Nat.le_trans hN01 hn1
    rcases hB_all n hn1 with ⟨B, hBeps, hBlo, hBhi⟩
    have hx := hx_pos n hn0
    have hL := hL3_pos n hn0
    have hLsq : F.lt F.zero (F.mul (L3 n) (L3 n)) := F.mul_pos hL hL
    let E := fordExponent F C1 C2 C3 (L3 n) (L4 n)
    have hexp_pos : F.lt F.zero (F.expR E) := F.exp_pos E
    have hlo_div : F.le (F.mul cLo (F.expR E)) (F.div (V n) (xOverLogx n)) := by
      have h1 := F.div_le_div_right (hFord_lo n hn0) hx
      have hrew : F.div (F.mul cLo (F.mul (xOverLogx n) (F.expR E))) (xOverLogx n) =
          F.mul cLo (F.expR E) := by
        rw [F.mul_comm (xOverLogx n) (F.expR E), ← F.mul_assoc cLo (F.expR E) (xOverLogx n)]
        exact F.mul_div_cancel (F.mul cLo (F.expR E)) (xOverLogx n) hx
      rw [hrew] at h1
      exact h1
    have hhi_div : F.le (F.div (V n) (xOverLogx n)) (F.mul cHi (F.expR E)) := by
      have h1 := F.div_le_div_right (hFord_hi n hn0) hx
      have hrew : F.div (F.mul cHi (F.mul (xOverLogx n) (F.expR E))) (xOverLogx n) =
          F.mul cHi (F.expR E) := by
        rw [F.mul_comm (xOverLogx n) (F.expR E), ← F.mul_assoc cHi (F.expR E) (xOverLogx n)]
        exact F.mul_div_cancel (F.mul cHi (F.expR E)) (xOverLogx n) hx
      rw [hrew] at h1
      exact h1
    have hcLo_exp_pos : F.lt F.zero (F.mul cLo (F.expR E)) := F.mul_pos hcLo hexp_pos
    have hVdiv_pos : F.lt F.zero (F.div (V n) (xOverLogx n)) :=
      F.lt_of_lt_of_le hcLo_exp_pos hlo_div
    have hlog_lo : F.le (F.add (F.logR cLo) E) (F.logR (F.div (V n) (xOverLogx n))) := by
      have h := F.log_le_log hcLo_exp_pos hlo_div
      rw [F.log_mul hcLo hexp_pos, F.log_exp] at h
      exact h
    have hlog_hi : F.le (F.logR (F.div (V n) (xOverLogx n))) (F.add (F.logR cHi) E) := by
      have h := F.log_le_log hVdiv_pos hhi_div
      rw [F.log_mul hcHi hexp_pos, F.log_exp] at h
      exact h
    have hdiv_lo := F.sub_le_sub_right (F.div_le_div_right hlog_lo hLsq) C1
    have hdiv_hi := F.sub_le_sub_right (F.div_le_div_right hlog_hi hLsq) C1
    rw [F.add_div _ _ _ hLsq] at hdiv_lo hdiv_hi
    have hsub_assoc : ∀ u v w, F.sub (F.add u v) w = F.add u (F.sub v w) := by
      intro u v w
      rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.add_assoc]
    rw [hsub_assoc] at hdiv_lo hdiv_hi
    have habs_le : F.le (F.absR (maierPomeranceWitness F C1 V xOverLogx L3 n)) B :=
      F.abs_bound_of_sandwich hBlo hdiv_lo hdiv_hi hBhi
    exact F.lt_of_le_of_lt habs_le hBeps
  · -- Part 2: Exact pointwise Maier-Pomerance identity for all `n ≥ N0`
    intro n hn0
    unfold maierPomeranceWitness
    have hx := hx_pos n hn0
    have hL := hL3_pos n hn0
    have hLsq : F.lt F.zero (F.mul (L3 n) (L3 n)) := F.mul_pos hL hL
    let E := fordExponent F C1 C2 C3 (L3 n) (L4 n)
    have hV_pos : F.lt F.zero (V n) := by
      have h1 : F.lt F.zero (F.mul cLo (F.mul (xOverLogx n) (F.expR E))) :=
        F.mul_pos hcLo (F.mul_pos hx (F.exp_pos E))
      exact F.lt_of_lt_of_le h1 (hFord_lo n hn0)
    have hVdiv_pos : F.lt F.zero (F.div (V n) (xOverLogx n)) := F.div_pos hV_pos hx
    rw [add_sub_cancel_field F C1 _]
    rw [F.div_mul_cancel _ _ hLsq]
    rw [F.exp_log hVdiv_pos]
    rw [F.mul_comm (xOverLogx n) (F.div (V n) (xOverLogx n))]
    exact (F.div_mul_cancel (V n) (xOverLogx n) hx).symm

/-- Uniqueness of the Maier-Pomerance constant: if `V(n)` satisfies Maier-Pomerance's
    representation with constant `C_a` and `o(1)` error `f_a`, AND with constant `C_b` and
    `o(1)` error `f_b` along an unbounded sequence where `xOverLogx n > 0` and `L_3(n) > 0`,
    then `C_a = C_b`. -/
theorem maier_pomerance_constant_unique {R : Type} (F : OrderedExpLogField R)
    (Ca Cb : R) (fa fb V xOverLogx L3 : Nat → R) (N0 : Nat)
    (hx_pos : ∀ n, N0 ≤ n → F.lt F.zero (xOverLogx n))
    (hL3_pos : ∀ n, N0 ≤ n → F.lt F.zero (L3 n))
    (hRep_a : ∀ n, N0 ≤ n →
      V n = F.mul (xOverLogx n) (F.expR (F.mul (F.add Ca (fa n)) (F.mul (L3 n) (L3 n)))))
    (hRep_b : ∀ n, N0 ≤ n →
      V n = F.mul (xOverLogx n) (F.expR (F.mul (F.add Cb (fb n)) (F.mul (L3 n) (L3 n)))))
    (hfa : ∀ eps, F.lt F.zero eps → ∃ N1, N0 ≤ N1 ∧ ∀ n, N1 ≤ n → F.lt (F.absR (fa n)) eps)
    (hfb : ∀ eps, F.lt F.zero eps → ∃ N1, N0 ≤ N1 ∧ ∀ n, N1 ≤ n → F.lt (F.absR (fb n)) eps) :
    Ca = Cb := by
  apply F.eq_of_abs_sub_lt_all
  intro eps heps
  have hhalf : F.lt F.zero (F.div eps F.two) := F.div_pos heps F.zero_lt_two
  rcases hfa (F.div eps F.two) hhalf with ⟨Na, hN0a, hfa_lt⟩
  rcases hfb (F.div eps F.two) hhalf with ⟨Nb, _hN0b, hfb_lt⟩
  let n := Na + Nb
  have hna : Na ≤ n := Nat.le_add_right Na Nb
  have hnb : Nb ≤ n := Nat.le_add_left Nb Na
  have hn0 : N0 ≤ n := Nat.le_trans hN0a hna
  have hx := hx_pos n hn0
  have hL := hL3_pos n hn0
  have hLsq : F.lt F.zero (F.mul (L3 n) (L3 n)) := F.mul_pos hL hL
  have heq_V :
      F.mul (xOverLogx n) (F.expR (F.mul (F.add Ca (fa n)) (F.mul (L3 n) (L3 n)))) =
      F.mul (xOverLogx n) (F.expR (F.mul (F.add Cb (fb n)) (F.mul (L3 n) (L3 n)))) := by
    rw [← hRep_a n hn0, hRep_b n hn0]
  have heq_exp :
      F.expR (F.mul (F.add Ca (fa n)) (F.mul (L3 n) (L3 n))) =
      F.expR (F.mul (F.add Cb (fb n)) (F.mul (L3 n) (L3 n))) := by
    have hd :
        F.div (F.mul (F.expR (F.mul (F.add Ca (fa n)) (F.mul (L3 n) (L3 n)))) (xOverLogx n)) (xOverLogx n) =
        F.div (F.mul (F.expR (F.mul (F.add Cb (fb n)) (F.mul (L3 n) (L3 n)))) (xOverLogx n)) (xOverLogx n) := by
      rw [F.mul_comm _ (xOverLogx n), heq_V, F.mul_comm (xOverLogx n) _]
    rw [F.mul_div_cancel _ _ hx, F.mul_div_cancel _ _ hx] at hd
    exact hd
  have heq_mul :
      F.mul (F.add Ca (fa n)) (F.mul (L3 n) (L3 n)) =
      F.mul (F.add Cb (fb n)) (F.mul (L3 n) (L3 n)) := by
    have hl := congrArg F.logR heq_exp
    rw [F.log_exp, F.log_exp] at hl
    exact hl
  have heq_add : F.add Ca (fa n) = F.add Cb (fb n) := by
    have hd : F.div (F.mul (F.add Ca (fa n)) (F.mul (L3 n) (L3 n))) (F.mul (L3 n) (L3 n)) =
        F.div (F.mul (F.add Cb (fb n)) (F.mul (L3 n) (L3 n))) (F.mul (L3 n) (L3 n)) :=
      congrArg (fun z => F.div z (F.mul (L3 n) (L3 n))) heq_mul
    rw [F.mul_div_cancel _ _ hLsq, F.mul_div_cancel _ _ hLsq] at hd
    exact hd
  -- `Ca - Cb = fb n - fa n`, so `|Ca - Cb| ≤ |fb n| + |fa n| < eps/2 + eps/2 = eps`!
  have hdiff_eq : F.sub Ca Cb = F.sub (fb n) (fa n) := by
    calc F.sub Ca Cb
      _ = F.sub (F.add (F.add Ca (fa n)) (F.neg (fa n))) Cb := by
            rw [F.add_assoc Ca (fa n) (F.neg (fa n)), F.add_neg, F.add_zero]
      _ = F.sub (F.add (F.add Cb (fb n)) (F.neg (fa n))) Cb := by rw [heq_add]
      _ = F.add (F.neg Cb) (F.add Cb (F.add (fb n) (F.neg (fa n)))) := by
            rw [F.sub_eq_add_neg, F.add_comm _ (F.neg Cb), F.add_assoc Cb (fb n) (F.neg (fa n))]
      _ = F.sub (fb n) (fa n) := by
            rw [← F.add_assoc (F.neg Cb) Cb _, F.add_comm (F.neg Cb) Cb, F.add_neg,
                F.add_comm F.zero _, F.add_zero, ← F.sub_eq_add_neg]
  rw [hdiff_eq]
  have htri : F.le (F.absR (F.sub (fb n) (fa n))) (F.add (F.absR (fb n)) (F.absR (fa n))) :=
    F.abs_sub_triangle (fb n) (fa n)
  have hsum_lt : F.lt (F.add (F.absR (fb n)) (F.absR (fa n)))
                      (F.add (F.div eps F.two) (F.div eps F.two)) :=
    F.add_lt_add (hfb_lt n hnb) (hfa_lt n hna)
  have htwo_half : F.add (F.div eps F.two) (F.div eps F.two) = eps := by
    calc F.add (F.div eps F.two) (F.div eps F.two)
      _ = F.add (F.mul (F.div eps F.two) F.one) (F.mul (F.div eps F.two) F.one) := by
            rw [F.mul_one]
      _ = F.mul (F.div eps F.two) F.two := by
            rw [← F.mul_add, ← F.two_eq]
      _ = eps := F.div_mul_cancel eps F.two F.zero_lt_two
  rw [htwo_half] at hsum_lt
  exact F.lt_of_le_of_lt htri hsum_lt

end Erdos416TotientValuesCore
