/-
Copyright 2026 Left to Solve Outside-Audit Pipeline (Wave 4 Problem C).
Zero-Mathlib (`Init`-only) Formal Core for `OeisA247824.conjecture_2`:
Zhi-Wei Sun's 2014 Conjecture on OEIS A247824 and Khai-Hoan Nguyen-Dang's
Oct 30, 2026 Counterexample at `n = 1322164`.
-/

namespace OeisA247824CounterexampleCore

/-!
## Section 1: Primality, Euclid's Lemma, Fermat's Little Theorem & Lucas `(n - 1)` Primality
-/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ (d ∣ p)

def noDivSq (n d : Nat) : Nat → Bool
  | 0 => decide (n < d * d)
  | k + 1 =>
    if n < d * d then true
    else (n % d != 0) && noDivSq n (d + 1) k

def isPrimeSmall (p : Nat) : Bool :=
  decide (2 ≤ p) && noDivSq p 2 128

theorem noDivSq_sound {n d fuel : Nat} (h : noDivSq n d fuel = true) :
    ∀ x : Nat, d ≤ x → x * x ≤ n → ¬ (x ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    unfold noDivSq at h
    have hlt : n < d * d := of_decide_eq_true h
    intro x hdx hxx
    have hdd : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
    omega
  | succ fuel' ih =>
    unfold noDivSq at h
    by_cases hlt : n < d * d
    · intro x hdx hxx
      have hdd : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · simp [hlt] at h
      intro x hdx hxx ⟨q, hq⟩
      by_cases hxd : x = d
      · subst hxd
        have hmod : n % x = 0 := by rw [hq, Nat.mul_mod_right]
        exact h.1 hmod
      · exact ih h.2 x (by omega) hxx ⟨q, hq⟩

theorem isPrime_of_small {p : Nat} (h : isPrimeSmall p = true) : IsPrime p := by
  unfold isPrimeSmall at h
  cases h1 : decide (2 ≤ p)
  · rw [h1] at h; contradiction
  · have hp2 : 2 ≤ p := of_decide_eq_true h1
    rw [h1] at h
    have hnd : noDivSq p 2 128 = true := h
    refine ⟨hp2, ?_⟩
    intro d hd2 hdp ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero => rw [Nat.mul_one] at hq; omega
        | succ _ => omega
    by_cases hdq : d ≤ q
    · have hdd : d * d ≤ p := by
        have := Nat.mul_le_mul_left d hdq
        omega
      exact noDivSq_sound hnd d hd2 hdd ⟨q, hq⟩
    · have hqq : q * q ≤ p := by
        have := Nat.mul_le_mul_left q (show q ≤ d by omega)
        have hqp : p = q * d := by rw [Nat.mul_comm]; exact hq
        omega
      exact noDivSq_sound hnd q hq2 hqq ⟨d, by rw [Nat.mul_comm]; exact hq⟩

theorem prime_gt_two_odd {p : Nat} (hp : IsPrime p) (hgt : 2 < p) : p % 2 = 1 := by
  by_cases hodd : p % 2 = 1
  · exact hodd
  · exfalso
    have hev : p % 2 = 0 := by omega
    exact hp.2 2 (by decide) hgt (Nat.dvd_of_mod_eq_zero hev)

theorem not_isPrime_of_proper_div {n d : Nat} (hd1 : 1 < d) (hdlt : d < n)
    (hrem : n % d = 0) : ¬ IsPrime n := by
  intro hp
  exact hp.2 d (by omega) hdlt (Nat.dvd_of_mod_eq_zero hrem)

theorem prime_coprime_or_dvd {p a : Nat} (hp : IsPrime p) : p.Coprime a ∨ p ∣ a := by
  have hdvd : p.gcd a ∣ p := Nat.gcd_dvd_left p a
  have hpos : 0 < p.gcd a := Nat.gcd_pos_of_pos_left a (by have := hp.1; omega)
  by_cases hg1 : p.gcd a = 1
  · exact Or.inl hg1
  · by_cases hgp : p.gcd a = p
    · right; have : p.gcd a ∣ a := Nat.gcd_dvd_right p a; rwa [hgp] at this
    · have hlt : p.gcd a ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hdvd
      exfalso; exact hp.2 (p.gcd a) (by omega) (by omega) hdvd

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases prime_coprime_or_dvd hp (a := a) with hcop | hdvd
  · exact Or.inr (hcop.dvd_of_dvd_mul_left h)
  · exact Or.inl hdvd

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem choose_gt_zero : ∀ n k : Nat, n < k → chooseNat n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    unfold chooseNat
    rw [choose_gt_zero n k (by omega), choose_gt_zero n (k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, chooseNat n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold chooseNat
    rw [choose_self n, choose_gt_zero n (n + 1) (by omega)]

theorem succ_mul_choose_succ : ∀ n k : Nat,
    (k + 1) * chooseNat (n + 1) (k + 1) = (n + 1) * chooseNat n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, chooseNat m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
        show chooseNat m' 0 + chooseNat m' 1 = m' + 1
        have hz : chooseNat m' 0 = 1 := by cases m' <;> rfl
        omega
    show 1 * (chooseNat (n + 1) 0 + chooseNat (n + 1) 1) = (n + 2) * chooseNat (n + 1) 0
    have hz : chooseNat (n + 1) 0 = 1 := rfl
    rw [hz, h1 (n + 1)]
    omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose_succ n k
    have ih2 := succ_mul_choose_succ n (k + 1)
    show (k + 2) * (chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 2)) =
      (n + 2) * (chooseNat n k + chooseNat n (k + 1))
    rw [Nat.mul_add (k + 2), ih2]
    have hsplit_k : (k + 2) * chooseNat (n + 1) (k + 1) =
        (k + 1) * chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 1) := by
      have : k + 2 = (k + 1) + 1 := rfl
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [hsplit_k, ih1]
    have hsplit_n : (n + 2) * (chooseNat n k + chooseNat n (k + 1)) =
        (n + 1) * chooseNat n k + (n + 1) * chooseNat n (k + 1) + chooseNat (n + 1) (k + 1) := by
      have hdef : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
      rw [hdef]
      have hn2 : n + 2 = (n + 1) + 1 := rfl
      rw [hn2, Nat.add_mul, Nat.one_mul, Nat.mul_add (n + 1)]
    rw [hsplit_n]
    omega

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ chooseNat p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have hid := succ_mul_choose_succ p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * chooseNat (p' + 1) (k' + 1) := by
        rw [hid]; exact ⟨chooseNat p' k', rfl⟩
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · exact h2

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange f k + f k

theorem sumRange_add (f g : Nat → Nat) : ∀ m : Nat,
    sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m
  | 0 => rfl
  | m + 1 => by unfold sumRange; rw [sumRange_add f g m]; omega

theorem sumRange_mul_right (f : Nat → Nat) (c : Nat) : ∀ m : Nat,
    sumRange f m * c = sumRange (fun i => f i * c) m
  | 0 => by simp [sumRange]
  | m + 1 => by unfold sumRange; rw [Nat.add_mul, sumRange_mul_right f c m]

theorem sumRange_succ_shift (f : Nat → Nat) : ∀ m : Nat,
    sumRange f (m + 1) = f 0 + sumRange (fun i => f (i + 1)) m
  | 0 => by simp [sumRange]
  | m + 1 => by
    show sumRange f (m + 1) + f (m + 1) = f 0 + (sumRange (fun i => f (i + 1)) m + f (m + 1))
    rw [sumRange_succ_shift f m]; omega

theorem binom_expand (a : Nat) : ∀ n : Nat,
    (a + 1) ^ n = sumRange (fun k => chooseNat n k * a ^ k) (n + 1)
  | 0 => by simp [sumRange, chooseNat]
  | n + 1 => by
    rw [Nat.pow_succ, binom_expand a n, Nat.mul_add, Nat.mul_one]
    rw [sumRange_mul_right]
    have hpow : (fun i => chooseNat n i * a ^ i * a) = (fun i => chooseNat n i * a ^ (i + 1)) := by
      funext i; rw [Nat.mul_assoc, ← Nat.pow_succ]
    rw [hpow]
    rw [sumRange_succ_shift (fun k => chooseNat (n + 1) k * a ^ k) (n + 1)]
    have h0 : chooseNat (n + 1) 0 * a ^ 0 = 1 := rfl
    rw [h0]
    have hstep : sumRange (fun i => chooseNat (n + 1) (i + 1) * a ^ (i + 1)) (n + 1) =
        sumRange (fun i => chooseNat n i * a ^ (i + 1)) (n + 1) +
        sumRange (fun i => chooseNat n (i + 1) * a ^ (i + 1)) (n + 1) := by
      rw [← sumRange_add]
      have hfn : (fun i => chooseNat (n + 1) (i + 1) * a ^ (i + 1)) =
          (fun i => chooseNat n i * a ^ (i + 1) + chooseNat n (i + 1) * a ^ (i + 1)) := by
        funext i
        show (chooseNat n i + chooseNat n (i + 1)) * a ^ (i + 1) = _
        rw [Nat.add_mul]
      rw [hfn]
    rw [hstep]
    rw [sumRange_succ_shift (fun k => chooseNat n k * a ^ k) n]
    have h0' : chooseNat n 0 * a ^ 0 = 1 := by cases n <;> rfl
    rw [h0']
    have hlast : sumRange (fun i => chooseNat n (i + 1) * a ^ (i + 1)) (n + 1) =
        sumRange (fun i => chooseNat n (i + 1) * a ^ (i + 1)) n := by
      show sumRange (fun i => chooseNat n (i + 1) * a ^ (i + 1)) n +
          chooseNat n (n + 1) * a ^ (n + 1) = _
      rw [choose_gt_zero n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    rw [hlast]
    omega

theorem sumRange_mod_zero {p : Nat} (f : Nat → Nat) : ∀ m : Nat,
    (∀ i : Nat, i < m → p ∣ f i) → p ∣ sumRange f m
  | 0, _ => ⟨0, by simp [sumRange]⟩
  | m + 1, h => by
    unfold sumRange
    rcases sumRange_mod_zero f m (fun i hi => h i (by omega)) with ⟨q1, hq1⟩
    rcases h m (by omega) with ⟨q2, hq2⟩
    exact ⟨q1 + q2, by rw [hq1, hq2, ← Nat.mul_add]⟩

theorem freshman_dream {p a : Nat} (hp : IsPrime p) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [binom_expand a p]
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    let q := p' + 1
    change sumRange (fun k => chooseNat q k * a ^ k) (p' + 2) % q = (a ^ q + 1) % q
    have htop : sumRange (fun k => chooseNat q k * a ^ k) (p' + 2) =
        sumRange (fun k => chooseNat q k * a ^ k) (p' + 1) + chooseNat q q * a ^ q := rfl
    rw [htop, choose_self q, Nat.one_mul]
    rw [sumRange_succ_shift (fun k => chooseNat q k * a ^ k) p']
    have h0 : chooseNat q 0 * a ^ 0 = 1 := rfl
    rw [h0]
    have hmid : q ∣ sumRange (fun i => chooseNat q (i + 1) * a ^ (i + 1)) p' := by
      apply sumRange_mod_zero
      intro i hi
      rcases prime_dvd_choose hp (k := i + 1) (by omega) (by omega) with ⟨c, hc⟩
      exact ⟨c * a ^ (i + 1), by rw [hc, Nat.mul_assoc]⟩
    rcases hmid with ⟨m, hm⟩
    rw [hm]
    have hrew : 1 + q * m + a ^ q = (a ^ q + 1) + m * q := by
      rw [Nat.mul_comm q m]; omega
    rw [hrew, Nat.add_mul_mod_self_right]

theorem fermat_pow_mod {p : Nat} (hp : IsPrime p) : ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
    cases p with
    | zero => have := hp.1; omega
    | succ p' => simp [Nat.zero_pow (by omega : 0 < p' + 1)]
  | a + 1 => by
    rw [freshman_dream hp, Nat.add_mod, fermat_pow_mod hp a, ← Nat.add_mod]

theorem fermat_little {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have hpow : a ^ p = a * a ^ (p - 1) := by
    cases p with
    | zero => omega
    | succ p' =>
      show a ^ (p' + 1) = a * a ^ p'
      rw [Nat.pow_succ, Nat.mul_comm]
  have hmod := fermat_pow_mod hp a
  have hapos : 1 ≤ a ^ (p - 1) := by
    have ha0 : 0 < a := by
      cases a with
      | zero => exfalso; exact hnd ⟨0, by simp⟩
      | succ a' => omega
    exact Nat.one_le_pow (p - 1) a ha0
  have hdiff : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hdvd_diff : p ∣ (a ^ p - a) := by
    have h1 := Nat.mod_add_div (a ^ p) p
    have h2 := Nat.mod_add_div a p
    have hle : a ≤ a ^ p := by
      rw [hpow]
      exact Nat.le_mul_of_pos_right a hapos
    have hdiv_le : a / p ≤ a ^ p / p := Nat.div_le_div_right hle
    refine ⟨a ^ p / p - a / p, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hdiff] at hdvd_diff
  rcases prime_dvd_mul hp hdvd_diff with h1 | h2
  · exfalso; exact hnd h1
  · rcases h2 with ⟨q, hq⟩
    have hrew : a ^ (p - 1) = 1 + q * p := by rw [Nat.mul_comm q p]; omega
    rw [hrew, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hp2

def powModFuel (a e m : Nat) : Nat → Nat
  | 0 => if e == 0 then 1 % m else a ^ e % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := powModFuel a (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (a % m)) % m else sq

theorem powModFuel_eq (a e m : Nat) : ∀ fuel : Nat, powModFuel a e m fuel = a ^ e % m
  | 0 => by
    unfold powModFuel
    by_cases he : e = 0
    · subst he; simp
    · have hne : (e == 0) = false := beq_false_of_ne he
      rw [hne]; rfl
  | fuel + 1 => by
    unfold powModFuel
    by_cases he : e = 0
    · subst he; simp
    · have hne : (e == 0) = false := beq_false_of_ne he
      rw [hne]
      dsimp only
      rw [powModFuel_eq a (e / 2) m fuel]
      have hdiv : 2 * (e / 2) + e % 2 = e := by
        have := Nat.mod_add_div e 2
        omega
      by_cases hodd : e % 2 = 1
      · have hb : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [hb]
        have heq : e = (e / 2) + (e / 2) + 1 := by omega
        conv => rhs; rw [heq]
        rw [Nat.pow_succ, Nat.pow_add]
        rw [Nat.mul_mod ((a ^ (e / 2)) * (a ^ (e / 2))) a m]
        rw [Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m]; simp
      · have hev : e % 2 = 0 := by omega
        have hb : (e % 2 == 1) = false := beq_false_of_ne (by omega)
        rw [hb]
        have heq : e = (e / 2) + (e / 2) := by omega
        conv => rhs; rw [heq]
        rw [Nat.pow_add, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m]; simp

def powMod (a e m : Nat) : Nat := powModFuel a e m 64

theorem powMod_eq (a e m : Nat) : powMod a e m = a ^ e % m :=
  powModFuel_eq a e m 64

def gcdFuel : Nat → Nat → Nat → Nat
  | 0, x, y => Nat.gcd x y
  | fuel + 1, x, y => if y == 0 then x else gcdFuel fuel y (x % y)

theorem gcdFuel_eq : ∀ fuel x y : Nat, gcdFuel fuel x y = Nat.gcd x y
  | 0, x, y => rfl
  | fuel + 1, x, y => by
    unfold gcdFuel
    by_cases hy : y = 0
    · subst hy; simp
    · have hb : (y == 0) = false := beq_false_of_ne hy
      rw [hb]; simp
      rw [gcdFuel_eq fuel y (x % y)]
      have hrec : Nat.gcd y x = Nat.gcd (x % y) y := Nat.gcd_rec y x
      rw [Nat.gcd_comm x y, hrec, Nat.gcd_comm]

def fastGcd (x y : Nat) : Nat := gcdFuel 128 x y

theorem fastGcd_eq (x y : Nat) : fastGcd x y = Nat.gcd x y := gcdFuel_eq 128 x y

def minFacAux (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 => if n % d == 0 then d else minFacAux n (d + 1) fuel

theorem minFacAux_spec {n d fuel : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) (hcov : n ≤ d + fuel)
    (hno : ∀ x : Nat, 2 ≤ x → x < d → ¬ (x ∣ n)) :
    2 ≤ minFacAux n d fuel ∧ minFacAux n d fuel ∣ n ∧
    (∀ x : Nat, 2 ≤ x → x < minFacAux n d fuel → ¬ (x ∣ n)) := by
  induction fuel generalizing d with
  | zero =>
    unfold minFacAux
    refine ⟨hn, Nat.dvd_refl n, ?_⟩
    intro x hx2 hxn
    exact hno x hx2 (by omega)
  | succ fuel' ih =>
    unfold minFacAux
    by_cases hrem : n % d = 0
    · have hb : (n % d == 0) = true := beq_iff_eq.mpr hrem
      rw [hb]; simp
      exact ⟨hd, Nat.dvd_of_mod_eq_zero hrem, hno⟩
    · have hb : (n % d == 0) = false := beq_false_of_ne hrem
      rw [hb]; simp
      apply ih (d := d + 1) (by omega) (by omega)
      intro x hx2 hxd1
      by_cases hxd : x = d
      · subst hxd; intro ⟨q, hq⟩; apply hrem; rw [hq, Nat.mul_mod_right]
      · exact hno x hx2 (by omega)

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  have hspec := minFacAux_spec (n := n) (d := 2) (fuel := n) hn (by omega) (by omega)
    (fun x hx2 hlt => by omega)
  refine ⟨minFacAux n 2 n, ⟨hspec.1, ?_⟩, hspec.2.1⟩
  intro d hd2 hlt hdvd
  exact hspec.2.2 d hd2 hlt (Nat.dvd_trans hdvd hspec.2.1)

def prodPrimePows : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: rest => (q ^ e) * prodPrimePows rest

theorem prime_dvd_pow {p q : Nat} (hp : IsPrime p) : ∀ e : Nat, p ∣ q ^ e → p ∣ q
  | 0, h => by
    change p ∣ 1 at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | e + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact prime_dvd_pow hp e h1
    · exact h2

theorem prime_eq_of_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  have hle : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) h
  by_cases heq : p = q
  · exact heq
  · exfalso; exact hq.2 p hp.1 (by omega) h

theorem prime_mem_of_dvd_prodPrimePows {r : Nat} (hr : IsPrime r) :
    ∀ fs : List (Nat × Nat), (∀ qe ∈ fs, IsPrime qe.1) → r ∣ prodPrimePows fs →
      ∃ qe ∈ fs, r = qe.1
  | [], _, hdvd => by
    unfold prodPrimePows at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    have := hr.1; omega
  | (q, e) :: rest, hall, hdvd => by
    unfold prodPrimePows at hdvd
    rcases prime_dvd_mul hr hdvd with h1 | h2
    · have hqp : IsPrime q := hall (q, e) List.mem_cons_self
      have hrq : r = q := prime_eq_of_dvd_prime hr hqp (prime_dvd_pow hr e h1)
      exact ⟨(q, e), List.mem_cons_self, hrq⟩
    · rcases prime_mem_of_dvd_prodPrimePows hr rest
        (fun qe hmem => hall qe (List.mem_cons_of_mem _ hmem)) h2 with ⟨qe, hmem, heq⟩
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

def findOrderAux (a p d : Nat) : Nat → Nat
  | 0 => d
  | fuel + 1 => if a ^ d % p == 1 then d else findOrderAux a p (d + 1) fuel

theorem findOrderAux_spec {a p d fuel : Nat} (hd : 1 ≤ d) (hend : a ^ (d + fuel) % p = 1)
    (hno : ∀ x : Nat, 1 ≤ x → x < d → a ^ x % p ≠ 1) :
    1 ≤ findOrderAux a p d fuel ∧
    a ^ (findOrderAux a p d fuel) % p = 1 ∧
    (∀ x : Nat, 1 ≤ x → x < findOrderAux a p d fuel → a ^ x % p ≠ 1) := by
  induction fuel generalizing d with
  | zero =>
    unfold findOrderAux
    rw [Nat.add_zero] at hend
    exact ⟨hd, hend, hno⟩
  | succ fuel' ih =>
    unfold findOrderAux
    by_cases h1 : a ^ d % p = 1
    · have hb : (a ^ d % p == 1) = true := beq_iff_eq.mpr h1
      rw [hb]; simp
      exact ⟨hd, h1, hno⟩
    · have hb : (a ^ d % p == 1) = false := beq_false_of_ne h1
      rw [hb]; simp
      apply ih (by omega) (by rwa [show d + 1 + fuel' = d + (fuel' + 1) by omega])
      intro x hx1 hxd1
      by_cases hxd : x = d
      · subst hxd; exact h1
      · exact hno x hx1 (by omega)

theorem pow_mul_one_mod {a d p : Nat} (hp : 2 ≤ p) (hd : a ^ d % p = 1) :
    ∀ q : Nat, a ^ (d * q) % p = 1
  | 0 => by rw [Nat.mul_zero]; exact Nat.mod_eq_of_lt hp
  | q + 1 => by
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, pow_mul_one_mod hp hd q, hd]
    simp [Nat.mod_eq_of_lt hp]

theorem order_dvd_of_pow_eq_one {a p d k : Nat} (hp : 2 ≤ p) (hd1 : 1 ≤ d)
    (hdmod : a ^ d % p = 1) (hmin : ∀ x : Nat, 1 ≤ x → x < d → a ^ x % p ≠ 1)
    (hkmod : a ^ k % p = 1) : d ∣ k := by
  have hdiv : k = d * (k / d) + k % d := by
    have := Nat.mod_add_div k d; omega
  have hrem_lt : k % d < d := Nat.mod_lt k (by omega)
  by_cases hrem0 : k % d = 0
  · exact Nat.dvd_of_mod_eq_zero hrem0
  · exfalso
    have h1 : a ^ k % p = (a ^ (d * (k / d)) % p * (a ^ (k % d) % p)) % p := by
      conv => lhs; rw [hdiv]
      rw [Nat.pow_add, Nat.mul_mod]
    rw [pow_mul_one_mod hp hdmod (k / d), Nat.one_mul, Nat.mod_mod] at h1
    rw [hkmod] at h1
    exact hmin (k % d) (by omega) hrem_lt h1.symm

theorem mul_comm_mid (p c w : Nat) : (p * c) * w = (c * w) * p := by
  rw [Nat.mul_comm p c, Nat.mul_assoc, Nat.mul_comm p w, ← Nat.mul_assoc]

theorem mod_of_dvd_mod_one {x n p : Nat} (hp : 2 ≤ p) (hdvd : p ∣ n) (h : x % n = 1) :
    x % p = 1 := by
  have h1 := Nat.mod_add_div x n
  rw [h] at h1
  rcases hdvd with ⟨c, hc⟩
  have hmid : n * (x / n) = (c * (x / n)) * p := by
    conv => lhs; arg 1; rw [hc]
    exact mul_comm_mid p c (x / n)
  have hrew : x = 1 + (c * (x / n)) * p := by omega
  rw [hrew, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hp

theorem lucas_primality {n a : Nat} (fs : List (Nat × Nat))
    (hn3 : 3 ≤ n)
    (hfac : prodPrimePows fs = n - 1)
    (hprimes : ∀ qe ∈ fs, IsPrime qe.1)
    (hfermat : powMod a (n - 1) n = 1)
    (hord : ∀ qe ∈ fs, fastGcd (powMod a ((n - 1) / qe.1) n + (n - 1)) n = 1) :
    IsPrime n := by
  rcases exists_prime_dvd (by omega : 2 ≤ n) with ⟨p, hp, hpn⟩
  have hp2 : 2 ≤ p := hp.1
  have han1 : a ^ (n - 1) % n = 1 := by rw [← powMod_eq]; exact hfermat
  have hap1 : a ^ (n - 1) % p = 1 := mod_of_dvd_mod_one hp2 hpn han1
  have hnotdvd : ¬ (p ∣ a) := by
    intro ⟨c, hc⟩
    have hpow : a ^ (n - 1) = a * a ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hdvd_pow : p ∣ a ^ (n - 1) := ⟨c * a ^ (n - 2), by rw [hpow, hc, Nat.mul_assoc]⟩
    rcases hdvd_pow with ⟨t, ht⟩
    rw [ht, Nat.mul_mod_right] at hap1
    omega
  have hspec := findOrderAux_spec (a := a) (p := p) (d := 1) (fuel := n - 2) (by omega)
    (by rwa [show 1 + (n - 2) = n - 1 by omega])
    (fun x hx1 hlt => by omega)
  let d := findOrderAux a p 1 (n - 2)
  have hd1 : 1 ≤ d := hspec.1
  have hdpow : a ^ d % p = 1 := hspec.2.1
  have hdmin : ∀ x : Nat, 1 ≤ x → x < d → a ^ x % p ≠ 1 := hspec.2.2
  have hdn1 : d ∣ (n - 1) := order_dvd_of_pow_eq_one hp2 hd1 hdpow hdmin hap1
  have hd_eq : d = n - 1 := by
    have hle : d ≤ n - 1 := Nat.le_of_dvd (by omega) hdn1
    by_cases heq : d = n - 1
    · exact heq
    · exfalso
      rcases hdn1 with ⟨m, hm⟩
      have hm2 : 2 ≤ m := by
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => rw [Nat.mul_one] at hm; omega
          | succ m'' => omega
      rcases exists_prime_dvd hm2 with ⟨r, hr, hrm⟩
      have hrn1 : r ∣ (n - 1) := by
        rcases hrm with ⟨u, hu⟩
        exact ⟨d * u, by rw [hm, hu, ← Nat.mul_assoc, Nat.mul_comm d r, Nat.mul_assoc]⟩
      rw [← hfac] at hrn1
      rcases prime_mem_of_dvd_prodPrimePows hr fs hprimes hrn1 with ⟨qe, hmem, hrqe⟩
      subst hrqe
      have hdd : d ∣ ((n - 1) / qe.1) := by
        rcases hrm with ⟨u, hu⟩
        have hrew : n - 1 = qe.1 * (d * u) := by
          rw [hm, hu, ← Nat.mul_assoc, Nat.mul_comm d qe.1, Nat.mul_assoc]
        rw [hrew, Nat.mul_div_right _ (by have := hr.1; omega)]
        exact ⟨u, rfl⟩
      rcases hdd with ⟨u, hu⟩
      have hpow_sub : a ^ ((n - 1) / qe.1) % p = 1 := by
        rw [hu]; exact pow_mul_one_mod hp2 hdpow u
      let rem := powMod a ((n - 1) / qe.1) n
      have hrem_eq : rem = a ^ ((n - 1) / qe.1) % n := powMod_eq _ _ _
      have hrem_p : rem % p = 1 := by
        have h1 := Nat.mod_add_div (a ^ ((n - 1) / qe.1)) n
        rcases hpn with ⟨cn, hcn⟩
        have hmid : n * (a ^ ((n - 1) / qe.1) / n) = (cn * (a ^ ((n - 1) / qe.1) / n)) * p := by
          conv => lhs; arg 1; rw [hcn]
          exact mul_comm_mid p cn (a ^ ((n - 1) / qe.1) / n)
        have h2 : a ^ ((n - 1) / qe.1) = rem + (cn * (a ^ ((n - 1) / qe.1) / n)) * p := by
          rw [← hrem_eq] at h1; omega
        rw [h2, Nat.add_mul_mod_self_right] at hpow_sub
        exact hpow_sub
      have hpdvd_arg : p ∣ (rem + (n - 1)) := by
        have h1 := Nat.mod_add_div rem p
        rw [hrem_p] at h1
        rcases hpn with ⟨cn, hcn⟩
        have hrew : rem + (n - 1) = p * ((rem / p) + cn) := by
          rw [Nat.mul_add]
          omega
        exact ⟨(rem / p) + cn, hrew⟩
      have hpdvd_gcd : p ∣ Nat.gcd (rem + (n - 1)) n := Nat.dvd_gcd hpdvd_arg hpn
      have hg1 : Nat.gcd (rem + (n - 1)) n = 1 := by
        rw [← fastGcd_eq]; exact hord qe hmem
      rw [hg1] at hpdvd_gcd
      have := Nat.le_of_dvd (by decide) hpdvd_gcd
      omega
  have hflt : a ^ (p - 1) % p = 1 := fermat_little hp hnotdvd
  have hdp1 : d ∣ (p - 1) := order_dvd_of_pow_eq_one hp2 hd1 hdpow hdmin hflt
  have hd_le_p1 : d ≤ p - 1 := Nat.le_of_dvd (by omega) hdp1
  have hn_le_p : n ≤ p := by omega
  have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hpn
  have hpeq : p = n := by omega
  rwa [← hpeq]

/-!
## Section 2: Totalized `sInf` Least-Witness Architecture & Nonemptiness Necessity
-/

def leastWitnessUpTo (P : Nat → Bool) (cap : Nat) : Nat :=
  let rec go (m fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 => if P m then m else go (m + 1) fuel'
  go 0 (cap + 1)

theorem leastWitnessUpTo_go_none (P : Nat → Bool) :
    ∀ m fuel : Nat, (∀ x : Nat, m ≤ x → x < m + fuel → P x = false) →
      leastWitnessUpTo.go P m fuel = 0
  | _, 0, _ => rfl
  | m, fuel' + 1, hnone => by
    unfold leastWitnessUpTo.go
    have hm : P m = false := hnone m (by omega) (by omega)
    rw [hm]; simp
    exact leastWitnessUpTo_go_none P (m + 1) fuel' (fun x hx1 hx2 => hnone x (by omega) (by omega))

theorem leastWitnessUpTo_go_hit (P : Nat → Bool) :
    ∀ m fuel w : Nat, m ≤ w → w < m + fuel → P w = true →
      (∀ x : Nat, m ≤ x → x < w → P x = false) →
      leastWitnessUpTo.go P m fuel = w
  | _, 0, _, hmw, hlt, _, _ => by omega
  | m, fuel' + 1, w, hmw, hlt, hpw, hmin => by
    unfold leastWitnessUpTo.go
    by_cases hmw_eq : m = w
    · subst hmw_eq; rw [hpw]; simp
    · have hpm : P m = false := hmin m (by omega) (by omega)
      rw [hpm]; simp
      exact leastWitnessUpTo_go_hit P (m + 1) fuel' w (by omega) (by omega) hpw
        (fun x hx1 hx2 => hmin x (by omega) hx2)

theorem leastWitnessUpTo_go_ge_of_witness (P : Nat → Bool) :
    ∀ m fuel w B : Nat, m ≤ w → w < m + fuel → P w = true →
      (∀ x : Nat, m ≤ x → x < B → P x = false) →
      B ≤ leastWitnessUpTo.go P m fuel
  | _, 0, _, _, hmw, hlt, _, _ => by omega
  | m, fuel' + 1, w, B, hmw, hlt, hpw, hno => by
    unfold leastWitnessUpTo.go
    cases hpm : P m
    · simp
      by_cases hmw_eq : m = w
      · subst hmw_eq; rw [hpw] at hpm; contradiction
      · exact leastWitnessUpTo_go_ge_of_witness P (m + 1) fuel' w B (by omega) (by omega) hpw
          (fun x hx1 hx2 => hno x (by omega) hx2)
    · simp
      by_cases hmB : m < B
      · have := hno m (by omega) hmB
        rw [this] at hpm; contradiction
      · omega

theorem sInf_empty_eq_zero_trap (cap n : Nat) (hn : 2 < n) :
    leastWitnessUpTo (fun _ => false) cap = 0 ∧
    leastWitnessUpTo (fun _ => false) cap < n * (n - 1) := by
  have hz : leastWitnessUpTo (fun _ => false) cap = 0 :=
    leastWitnessUpTo_go_none (fun _ => false) 0 (cap + 1) (fun _ _ _ => rfl)
  refine ⟨hz, ?_⟩
  rw [hz]
  have h1 : 2 ≤ n - 1 := by omega
  have h2 : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) h1
  omega

theorem disproof_via_csInf_mem {S : Nat → Prop} {sInfS w B : Nat}
    (hcsInf : (∃ x : Nat, S x) → S sInfS)
    (hw : S w)
    (hexcl : ∀ m : Nat, m < B → ¬ S m) :
    ¬ (sInfS < B) := by
  intro hlt
  have hmem : S sInfS := hcsInf ⟨w, hw⟩
  exact hexcl sInfS hlt hmem

/-!
## Section 3: Exact Finite OEIS A247824 Values (`a(1)..a(16)`) & Indexing Falsification Controls
-/

def first100Primes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]

def nthPrime0 (k : Nat) : Nat := first100Primes.getD k 0

def validA247824 (n m : Nat) : Bool :=
  decide (0 < m) && ((nthPrime0 (m - 1) + nthPrime0 (n - 1)) % (m + n) == 0)

def aFinite (n : Nat) : Nat :=
  if n == 0 then 0 else leastWitnessUpTo (validA247824 n) 45

set_option maxRecDepth 2048 in
theorem first100Primes_all_prime :
    ∀ p ∈ first100Primes, IsPrime p := by
  intro p hp
  have hb : isPrimeSmall p = true := by
    revert p hp
    decide
  exact isPrime_of_small hb

set_option maxRecDepth 2048 in
theorem oeis_a247824_values_1_to_16 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map aFinite =
    [1, 5, 5, 5, 2, 2, 38, 16, 40, 12, 13, 1, 11, 1, 11, 4] := by
  decide

set_option maxRecDepth 2048 in
theorem sun_bound_holds_3_to_16 :
    ∀ n ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
      aFinite n < n * (n - 1) := by
  decide

def buggyZeroIndexedA (n : Nat) : Nat :=
  leastWitnessUpTo (fun m => decide (0 < m) && ((nthPrime0 m + nthPrime0 n) % (m + n) == 0)) 45

theorem nc1_zero_indexed_shift_breaks_a3 :
    buggyZeroIndexedA 3 = 9 ∧ aFinite 3 = 5 ∧ buggyZeroIndexedA 3 ≠ aFinite 3 := by
  decide

def buggyAllowZeroM (n : Nat) : Nat :=
  leastWitnessUpTo (fun m => (nthPrime0 (m - 1) + nthPrime0 (n - 1)) % (m + n) == 0) 45

theorem nc2_allow_zero_m_collapses_n11_and_n71 :
    buggyAllowZeroM 11 = 0 ∧ aFinite 11 = 13 ∧
    buggyAllowZeroM 71 = 0 ∧ (nthPrime0 0 + nthPrime0 70) % 71 = 0 := by
  decide

theorem nc3_naive_parity_false_at_n2 :
    aFinite 2 = 5 ∧ (5 + 2) % 2 = 1 ∧ (nthPrime0 4 + nthPrime0 1) = 2 * (5 + 2) := by
  decide

theorem nc4_multiple_crossing_trap_at_n13_k3 :
    3 * (10 + 13) - nthPrime0 12 < nthPrime0 9 ∧
    3 * (11 + 13) - nthPrime0 12 = nthPrime0 10 ∧
    aFinite 13 = 11 := by
  decide

/-!
## Section 4: General Monotone Rank-Trap Iteration & Modular Sieve Obstruction Theorems
-/

def lowerStep (piLt : Nat → Nat) (cap t n pn a : Nat) : Nat :=
  Nat.max a (Nat.min cap (piLt (t * (a + n) - pn) + 1))

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => f (iterNat f j x)

theorem trap_lower_sound {nthP piLt : Nat → Nat} {cap k m t n pn : Nat}
    (hpos : 0 < m)
    (hslope : t ≤ k)
    (hadj : ∀ x : Nat, x ≤ nthP (m - 1) → piLt x + 1 ≤ m)
    (heqn : nthP (m - 1) + pn = k * (m + n)) :
    ∀ j : Nat, iterNat (lowerStep piLt cap t n pn) j 1 ≤ m
  | 0 => hpos
  | j + 1 => by
    unfold iterNat lowerStep
    have ih := trap_lower_sound (cap := cap) hpos hslope hadj heqn j
    have hmul : t * (iterNat (lowerStep piLt cap t n pn) j 1 + n) ≤ k * (m + n) :=
      Nat.mul_le_mul hslope (Nat.add_le_add_right ih n)
    have hsub : t * (iterNat (lowerStep piLt cap t n pn) j 1 + n) - pn ≤ nthP (m - 1) := by
      omega
    have hcnt : piLt (t * (iterNat (lowerStep piLt cap t n pn) j 1 + n) - pn) + 1 ≤ m :=
      hadj _ hsub
    have hmin : Nat.min cap (piLt (t * (iterNat (lowerStep piLt cap t n pn) j 1 + n) - pn) + 1) ≤ m :=
      Nat.le_trans (Nat.min_le_right cap _) hcnt
    exact Nat.max_le.mpr ⟨ih, hmin⟩

def upperStep (piLe : Nat → Nat) (t n pn b : Nat) : Nat :=
  Nat.min b (piLe (t * (b + n) - pn))

theorem trap_upper_sound {nthP piLe : Nat → Nat} {B k m t n pn : Nat}
    (hlim : m ≤ B)
    (hslope : k ≤ t)
    (hadj : ∀ y : Nat, nthP (m - 1) ≤ y → m ≤ piLe y)
    (heqn : nthP (m - 1) + pn = k * (m + n)) :
    ∀ j : Nat, m ≤ iterNat (upperStep piLe t n pn) j B
  | 0 => hlim
  | j + 1 => by
    unfold iterNat upperStep
    have ih := trap_upper_sound hlim hslope hadj heqn j
    have hmul : k * (m + n) ≤ t * (iterNat (upperStep piLe t n pn) j B + n) :=
      Nat.mul_le_mul hslope (Nat.add_le_add_right ih n)
    have hsub : nthP (m - 1) ≤ t * (iterNat (upperStep piLe t n pn) j B + n) - pn := by
      omega
    have hcnt : m ≤ piLe (t * (iterNat (upperStep piLe t n pn) j B + n) - pn) :=
      hadj _ hsub
    exact Nat.le_min.mpr ⟨ih, hcnt⟩

theorem odd_slope_parity_obstruction {pm pn k m n : Nat}
    (hk : k % 2 = 1) (hpm : pm % 2 = 1) (hpn : pn % 2 = 1)
    (heqn : pm + pn = k * (m + n)) :
    (m + n) % 2 = 0 := by
  have hlhs : (pm + pn) % 2 = 0 := by omega
  rw [heqn, Nat.mul_mod, hk] at hlhs
  omega

theorem odd_slope_forces_even_m {k m : Nat} (hk : k % 2 = 1)
    (hv : 2 < k * (m + 1322164) - 20868473)
    (hpr : IsPrime (k * (m + 1322164) - 20868473)) : m % 2 = 0 := by
  by_cases hev : m % 2 = 0
  · exact hev
  · exfalso
    have hks : (k * (m + 1322164)) % 2 = 1 := by
      rw [Nat.mul_mod, hk]
      omega
    have hmod : (k * (m + 1322164) - 20868473) % 2 = 0 := by omega
    exact hpr.2 2 (by decide) hv (Nat.dvd_of_mod_eq_zero hmod)

theorem mod3_obstruction_k_mod3_eq_1 {k m : Nat} (hk : k % 3 = 1) (hm : m % 3 = 1)
    (hv : 3 < k * (m + 1322164) - 20868473) :
    ¬ IsPrime (k * (m + 1322164) - 20868473) := by
  have hks : (k * (m + 1322164)) % 3 = 2 := by
    rw [Nat.mul_mod, hk]
    omega
  have hmod : (k * (m + 1322164) - 20868473) % 3 = 0 := by omega
  exact not_isPrime_of_proper_div (d := 3) (by decide) hv hmod

theorem mod3_obstruction_k_mod3_eq_2 {k m : Nat} (hk : k % 3 = 2) (hm : m % 3 = 0)
    (hv : 3 < k * (m + 1322164) - 20868473) :
    ¬ IsPrime (k * (m + 1322164) - 20868473) := by
  have hks : (k * (m + 1322164)) % 3 = 2 := by
    rw [Nat.mul_mod, hk]
    omega
  have hmod : (k * (m + 1322164) - 20868473) % 3 = 0 := by omega
  exact not_isPrime_of_proper_div (d := 3) (by decide) hv hmod

/-!
## Section 5: Kernel-Checked Nguyen-Dang Certificates at `n = 1322164`
-/

theorem prime_2 : IsPrime 2 := isPrime_of_small (by decide)
theorem prime_3 : IsPrime 3 := isPrime_of_small (by decide)
theorem prime_11 : IsPrime 11 := isPrime_of_small (by decide)
theorem prime_13 : IsPrime 13 := isPrime_of_small (by decide)
theorem prime_17 : IsPrime 17 := isPrime_of_small (by decide)
theorem prime_167 : IsPrime 167 := isPrime_of_small (by decide)
theorem prime_331 : IsPrime 331 := isPrime_of_small (by decide)
theorem prime_503 : IsPrime 503 := isPrime_of_small (by decide)

theorem prime_2593 : IsPrime 2593 := by
  apply lucas_primality (a := 7) [(2, 5), (3, 4)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl
    · exact prime_2
    · exact prime_3
  · decide
  · decide

theorem prime_2608559 : IsPrime 2608559 := by
  apply lucas_primality (a := 7) [(2, 1), (503, 1), (2593, 1)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl | rfl
    · exact prime_2
    · exact prime_503
    · exact prime_2593
  · decide
  · decide

theorem prime_20868473 : IsPrime 20868473 := by
  apply lucas_primality (a := 3) [(2, 3), (2608559, 1)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl
    · exact prime_2
    · exact prime_2608559
  · decide
  · decide

theorem prime_51637 : IsPrime 51637 := by
  apply lucas_primality (a := 5) [(2, 2), (3, 1), (13, 1), (331, 1)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_331
  · decide
  · decide

theorem prime_11969 : IsPrime 11969 := by
  apply lucas_primality (a := 3) [(2, 6), (11, 1), (17, 1)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17
  · decide
  · decide

theorem prime_1579909 : IsPrime 1579909 := by
  apply lucas_primality (a := 2) [(2, 2), (3, 1), (11, 1), (11969, 1)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11969
  · decide
  · decide

set_option maxRecDepth 2048 in
theorem prime_81744924555067 : IsPrime 81744924555067 := by
  apply lucas_primality (a := 2) [(2, 1), (3, 1), (167, 1), (51637, 1), (1579909, 1)] (by decide) (by decide)
  · intro qe hmem; simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_167
    · exact prime_51637
    · exact prime_1579909
  · decide
  · decide

theorem nguyen_dang_witness_arithmetic :
    1322164 * (1322164 - 1) = 1748116320732 ∧
    1748116320732 < 2636932401176 ∧
    81744924555067 + 20868473 = 31 * (2636932401176 + 1322164) ∧
    ¬ ((1 + 1322164) ∣ (2 + 20868473)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro ⟨k, hk⟩
  omega

theorem nc5_corrupted_divisor_rejected :
    (17 * (5439832 + 1322164) - 20868473) % 13 = 0 ∧
    (17 * (5439832 + 1322164) - 20868473) % 11 ≠ 0 := by
  decide

def survivorKeys : List Nat := [174075153,174075345,174075409,174076561,174076689,174076881,174076945,174078993,174080529,174081169,174081361,174081553,174081681,174082449,174083473,174083665,174084241,174084369,174085201,986922323,986923091,986923987,986924179,986924627,986924947,986926163,986926547,15152523830,15152524150,15152524246,15152524598,15152524630,15152524726,15152525174,15152525494,15152525558,15152526166,15152526326,15152526550,15152526838,15152527094,15152527606,15152528534,15152528566,15152528758,15152529206,15152529238,15152529590,38951803543,262101173401,262101173785,262101173849,262101174233,262101174425,262101175001,262101175129,262101176089,683254356346,683254356858,683254357210,683254357402,683254357498,683254357530,12239439846429,12239439847197,12239439848797,12239439849181,12239439850077,12239439850461,12239439851037,12239439851229,12239439852573,12239439853341,12239439854557,12239439855133,12239439855261,12239439855837,12239439857821,32117456688510,32117456688766,32117456688926,32117456689438]

theorem survivorKeys_length : survivorKeys.length = 82 := by
  decide

theorem mark_unit {k a m : Nat} (ds keys : List Nat)
    (cert : ∀ i : Fin ds.length,
      let t := a + i.val
      let v := k * (t + 1322164) - 20868473
      (1 < ds[i] ∧ ds[i] < v ∧ v % ds[i] = 0) ∨ 32 * t + k ∈ keys)
    (hlo : a ≤ m) (hhi : m < a + ds.length)
    (hpr : IsPrime (k * (m + 1322164) - 20868473)) :
    32 * m + k ∈ keys := by
  let idx : Fin ds.length := ⟨m - a, by omega⟩
  have htest := cert idx
  dsimp only at htest
  rw [show a + idx.val = m by dsimp [idx]; omega] at htest
  rcases htest with ⟨hgt, hlt, hrem⟩ | hhit
  · exfalso
    exact not_isPrime_of_proper_div hgt hlt hrem hpr
  · exact hhit

theorem mark_even {k a m : Nat} (ds keys : List Nat)
    (cert : ∀ i : Fin ds.length,
      let t := a + 2 * i.val
      let v := k * (t + 1322164) - 20868473
      (1 < ds[i] ∧ ds[i] < v ∧ v % ds[i] = 0) ∨ 32 * t + k ∈ keys)
    (ha : a % 2 = 0) (hlo : a ≤ m) (hhi : m < a + 2 * ds.length) (hm : m % 2 = 0)
    (hpr : IsPrime (k * (m + 1322164) - 20868473)) :
    32 * m + k ∈ keys := by
  let idx : Fin ds.length := ⟨(m - a) / 2, by omega⟩
  have htest := cert idx
  dsimp only at htest
  rw [show a + 2 * idx.val = m by dsimp [idx]; omega] at htest
  rcases htest with ⟨hgt, hlt, hrem⟩ | hhit
  · exfalso
    exact not_isPrime_of_proper_div hgt hlt hrem hpr
  · exact hhit

theorem window_16_survivors {m : Nat} (hlo : 1868322 ≤ m) (hhi : m ≤ 1868339)
    (hpr : IsPrime (16 * (m + 1322164) - 20868473)) : 32 * m + 16 ∈ survivorKeys := by
  exact mark_unit (k := 16) (a := 1868322) [7,3,5,317,3,13,31,3,587,5333,3,11,5,3,7,19,3,5] survivorKeys (by decide) (by omega) (by change m < 1868340; omega) hpr

theorem window_17_survivors {m : Nat} (hlo : 5439831 ≤ m) (hhi : m ≤ 5440172)
    (hpr : IsPrime (17 * (m + 1322164) - 20868473)) : 32 * m + 17 ∈ survivorKeys := by
  have hev : m % 2 = 0 := odd_slope_forces_even_m (k := 17) (by decide) (by omega) hpr
  by_cases hcut_0 : m < 5439880
  · exact mark_even (k := 17) (a := 5439832) [13,3,31,37,3,11,7,3,0,5,3,0,0,3,5,1483,3,2621,103,3,7,113,3,2521] survivorKeys (by decide) (by decide) (by omega) (by change m < 5439880; omega) hev hpr
  by_cases hcut_24 : m < 5439928
  · exact mark_even (k := 17) (a := 5439880) [5,3,13,7,3,5,0,3,0,31,3,0,0,3,11,5,3,7,59,3,5,7079,3,83] survivorKeys (by decide) (by decide) (by omega) (by change m < 5439928; omega) hev hpr
  by_cases hcut_48 : m < 5439976
  · exact mark_even (k := 17) (a := 5439928) [7,3,593,61,3,173,5,3,67,29,3,5,11,3,7,19,3,13,1621,3,0,5,3,11] survivorKeys (by decide) (by decide) (by omega) (by change m < 5439976; omega) hev hpr
  by_cases hcut_72 : m < 5440024
  · exact mark_even (k := 17) (a := 5439976) [41,3,5,23,3,37,13,3,1747,1021,3,7,5,3,29,107,3,5,7,3,0,11,3,31] survivorKeys (by decide) (by decide) (by omega) (by change m < 5440024; omega) hev hpr
  by_cases hcut_96 : m < 5440072
  · exact mark_even (k := 17) (a := 5440024) [137,3,23,5,3,19,0,3,5,0,3,541,0,3,0,7,3,41,5,3,379,13,3,5] survivorKeys (by decide) (by decide) (by omega) (by change m < 5440072; omega) hev hpr
  by_cases hcut_120 : m < 5440120
  · exact mark_even (k := 17) (a := 5440072) [19,3,0,67,3,7,11,3,983,5,3,7529,7,3,5,929,3,11,0,3,739,0,3,13] survivorKeys (by decide) (by decide) (by omega) (by change m < 5440120; omega) hev hpr
  by_cases hcut_144 : m < 5440168
  · exact mark_even (k := 17) (a := 5440120) [5,3,7,2237,3,5,0,3,0,7,3,937,13,3,19,5,3,1303,149,3,5,0,3,7] survivorKeys (by decide) (by decide) (by omega) (by change m < 5440168; omega) hev hpr
  exact mark_even (k := 17) (a := 5440168) [179,3,11] survivorKeys (by decide) (by decide) (by omega) (by change m < 5440174; omega) hev hpr

theorem window_19_survivors {m : Nat} (hlo : 30841311 ≤ m) (hhi : m ≤ 30841468)
    (hpr : IsPrime (19 * (m + 1322164) - 20868473)) : 32 * m + 19 ∈ survivorKeys := by
  have hev : m % 2 = 0 := odd_slope_forces_even_m (k := 19) (by decide) (by omega) hpr
  by_cases hcut_0 : m < 30841360
  · exact mark_even (k := 19) (a := 30841312) [3,13,61,3,149,0,3,7,5,3,5741,11,3,5,7,3,199,0,3,13229,2927,3,11,5] survivorKeys (by decide) (by decide) (by omega) (by change m < 30841360; omega) hev hpr
  by_cases hcut_24 : m < 30841408
  · exact mark_even (k := 19) (a := 30841360) [3,17,397,3,5,23,3,0,449,3,0,7,3,31,5,3,13,0,3,5,11,3,0,863] survivorKeys (by decide) (by decide) (by omega) (by change m < 30841408; omega) hev hpr
  by_cases hcut_48 : m < 30841456
  · exact mark_even (k := 19) (a := 30841408) [3,7,97,3,23,5,3,11,7,3,5,17,3,79,107,3,293,0,3,263,5,3,7,0] survivorKeys (by decide) (by decide) (by omega) (by change m < 30841456; omega) hev hpr
  exact mark_even (k := 19) (a := 30841456) [3,5,53,3,17,7,3] survivorKeys (by decide) (by decide) (by omega) (by change m < 30841470; omega) hev hpr

theorem window_22_survivors {m : Nat} (hlo : 473516362 ≤ m) (hhi : m ≤ 473516561)
    (hpr : IsPrime (22 * (m + 1322164) - 20868473)) : 32 * m + 22 ∈ survivorKeys := by
  by_cases hcut_0 : m < 473516386
  · exact mark_unit (k := 22) (a := 473516362) [3,83,7,3,617,29927,3,0,5,3,19,17,3,5,1093,3,7,0,3,20809,0,3,433,5] survivorKeys (by decide) (by omega) hcut_0 hpr
  by_cases hcut_24 : m < 473516410
  · exact mark_unit (k := 22) (a := 473516386) [3,8887,13,3,5,19,3,0,0,3,239,0,3,7,5,3,4339,23,3,5,7,3,131,157] survivorKeys (by decide) (by omega) hcut_24 hpr
  by_cases hcut_48 : m < 473516434
  · exact mark_unit (k := 22) (a := 473516410) [3,0,25087,3,13,5,3,59,2543,3,5,0,3,0,17,3,23,7,3,19,5,3,317,97] survivorKeys (by decide) (by omega) hcut_48 hpr
  by_cases hcut_72 : m < 473516458
  · exact mark_unit (k := 22) (a := 473516434) [3,5,7577,3,5179,103,3,7,0,3,503,5,3,0,7,3,5,37,3,13,0,3,4211,23131] survivorKeys (by decide) (by omega) hcut_72 hpr
  by_cases hcut_96 : m < 473516482
  · exact mark_unit (k := 22) (a := 473516458) [3,491,5,3,7,0,3,5,13,3,61,7,3,0,23,3,3559,5,3,2879,73,3,5,53] survivorKeys (by decide) (by omega) hcut_96 hpr
  by_cases hcut_120 : m < 473516506
  · exact mark_unit (k := 22) (a := 473516482) [3,7,47,3,19,0,3,523,5,3,13,13457,3,5,79,3,6151,421,3,29,283,3,7,5] survivorKeys (by decide) (by omega) hcut_120 hpr
  by_cases hcut_144 : m < 473516530
  · exact mark_unit (k := 22) (a := 473516506) [3,1697,673,3,5,7,3,349,181,3,0,0,3,89,5,3,821,0,3,5,17,3,31,61] survivorKeys (by decide) (by omega) hcut_144 hpr
  by_cases hcut_168 : m < 473516554
  · exact mark_unit (k := 22) (a := 473516530) [3,13,7,3,53,5,3,0,0,3,5,23,3,17,13,3,7,1117,3,0,5,3,41,7] survivorKeys (by decide) (by omega) hcut_168 hpr
  exact mark_unit (k := 22) (a := 473516554) [3,5,3259,3,90647,29,3,29921] survivorKeys (by decide) (by omega) (by change m < 473516562; omega) hpr

theorem window_23_survivors {m : Nat} (hlo : 1217243845 ≤ m) (hhi : m ≤ 1217243869)
    (hpr : IsPrime (23 * (m + 1322164) - 20868473)) : 32 * m + 23 ∈ survivorKeys := by
  have hev : m % 2 = 0 := odd_slope_forces_even_m (k := 23) (by decide) (by omega) hpr
  exact mark_even (k := 23) (a := 1217243846) [3089,1423,3,5,7,3,4561,0,3,229,17,3] survivorKeys (by decide) (by decide) (by omega) (by change m < 1217243870; omega) hev hpr

theorem window_24_survivors {m : Nat} (hlo : 3150831586 ≤ m) (hhi : m ≤ 3150831589)
    (hpr : IsPrime (24 * (m + 1322164) - 20868473)) : 32 * m + 24 ∈ survivorKeys := by
  exact mark_unit (k := 24) (a := 3150831586) [29,31,5,47] survivorKeys (by decide) (by omega) (by change m < 3150831590; omega) hpr

theorem window_25_survivors {m : Nat} (hlo : 8190661628 ≤ m) (hhi : m ≤ 8190661754)
    (hpr : IsPrime (25 * (m + 1322164) - 20868473)) : 32 * m + 25 ∈ survivorKeys := by
  have hev : m % 2 = 0 := odd_slope_forces_even_m (k := 25) (by decide) (by omega) hpr
  by_cases hcut_0 : m < 8190661676
  · exact mark_even (k := 25) (a := 8190661628) [7,3,11,13,3,593,53,3,61,257797,3,1171,19,3,7,149,3,17,27487,3,0,7,3,9619] survivorKeys (by decide) (by decide) (by omega) (by change m < 8190661676; omega) hev hpr
  by_cases hcut_24 : m < 8190661724
  · exact mark_even (k := 25) (a := 8190661676) [11,3,0,0,3,13,23,3,31,0,3,7,0,3,88223,59,3,67,7,3,6871,0,3,0] survivorKeys (by decide) (by decide) (by omega) (by change m < 8190661724; omega) hev hpr
  exact mark_even (k := 25) (a := 8190661724) [2633,3,19,17,3,23,41,3,7,11,3,53,47,3,0,7] survivorKeys (by decide) (by decide) (by omega) (by change m < 8190661756; omega) hev hpr

theorem window_26_survivors {m : Nat} (hlo : 21351698632 ≤ m) (hhi : m ≤ 21351698676)
    (hpr : IsPrime (26 * (m + 1322164) - 20868473)) : 32 * m + 26 ∈ survivorKeys := by
  by_cases hcut_0 : m < 21351698656
  · exact mark_unit (k := 26) (a := 21351698632) [7,47,3,0,107,3,761,5,3,9551,313331,3,5,197891,3,109,127,3,23,0,3,7,5,3] survivorKeys (by decide) (by omega) hcut_0 hpr
  exact mark_unit (k := 26) (a := 21351698656) [79979,37,3,5,7,3,0,83,3,11,1319,3,0,5,3,0,0,3,5,67,3] survivorKeys (by decide) (by omega) (by change m < 21351698677; omega) hpr

theorem window_28_survivors {m : Nat} (hlo : 145951135231 ≤ m) (hhi : m ≤ 145951135246)
    (hpr : IsPrime (28 * (m + 1322164) - 20868473)) : 32 * m + 28 ∈ survivorKeys := by
  exact mark_unit (k := 28) (a := 145951135231) [3,5,193,3,83,1087,3,71,41,3,13,5,3,19,23,3] survivorKeys (by decide) (by omega) (by change m < 145951135247; omega) hpr

theorem window_29_survivors {m : Nat} (hlo : 382482495192 ≤ m) (hhi : m ≤ 382482495585)
    (hpr : IsPrime (29 * (m + 1322164) - 20868473)) : 32 * m + 29 ∈ survivorKeys := by
  have hev : m % 2 = 0 := odd_slope_forces_even_m (k := 29) (by decide) (by omega) hpr
  by_cases hcut_0 : m < 382482495240
  · exact mark_even (k := 29) (a := 382482495192) [3,19,90059,3,0,17,3,13,5,3,7,11,3,5,67453,3,0,7,3,2503,13,3,11,5] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495240; omega) hev hpr
  by_cases hcut_24 : m < 382482495288
  · exact mark_even (k := 29) (a := 382482495240) [3,47,23,3,5,229,3,7,307,3,17909,173,3,6719,5,3,31,0,3,5,11,3,13,0] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495288; omega) hev hpr
  by_cases hcut_48 : m < 382482495336
  · exact mark_even (k := 29) (a := 382482495288) [3,23,41,3,7,5,3,11,17,3,5,7,3,0,53,3,1433,97,3,0,5,3,9397,31] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495336; omega) hev hpr
  by_cases hcut_72 : m < 382482495384
  · exact mark_even (k := 29) (a := 382482495336) [3,5,21803,3,0,11,3,0,7,3,59,5,3,13,3361,3,5,251,3,41,281,3,7,23] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495384; omega) hev hpr
  by_cases hcut_96 : m < 382482495432
  · exact mark_even (k := 29) (a := 382482495384) [3,3323,5,3,0,7,3,5,823,3,433,17,3,709,11,3,0,5,3,7,149,3,5,47] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495432; omega) hev hpr
  by_cases hcut_120 : m < 382482495480
  · exact mark_even (k := 29) (a := 382482495432) [3,11,7,3,13,67,3,70009,5,3,6961,0,3,5,19,3,7,13,3,61,0,3,0,5] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495480; omega) hev hpr
  by_cases hcut_144 : m < 382482495528
  · exact mark_even (k := 29) (a := 382482495480) [3,613,6481,3,5,6073,3,0,199,3,11,126857,3,7,5,3,2339,103,3,5,7,3,47,19813] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495528; omega) hev hpr
  by_cases hcut_168 : m < 382482495576
  · exact mark_even (k := 29) (a := 382482495528) [3,79,15809,3,19,5,3,17,11,3,5,43,3,3229,0,3,37,7,3,11,5,3,109,19] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495576; omega) hev hpr
  exact mark_even (k := 29) (a := 382482495576) [3,5,137,3,20789] survivorKeys (by decide) (by decide) (by omega) (by change m < 382482495586; omega) hev hpr

theorem window_30_survivors {m : Nat} (hlo : 1003670521498 ≤ m) (hhi : m ≤ 1003670521551)
    (hpr : IsPrime (30 * (m + 1322164) - 20868473)) : 32 * m + 30 ∈ survivorKeys := by
  by_cases hcut_0 : m < 1003670521522
  · exact mark_unit (k := 30) (a := 1003670521498) [7,523,107,2659,29,593,179,7,43,17,101,11,89,13,7,181283,19,0,31,67,37,7,11,197] survivorKeys (by decide) (by omega) hcut_0 hpr
  by_cases hcut_24 : m < 1003670521546
  · exact mark_unit (k := 30) (a := 1003670521522) [19259,0,13,19763,7,271,0,397,199,11,151,7,41,47,173,13,16547,2861,7,17,11,23,0,1993] survivorKeys (by decide) (by omega) hcut_24 hpr
  exact mark_unit (k := 30) (a := 1003670521546) [233,7,649123,43,13,103] survivorKeys (by decide) (by omega) (by change m < 1003670521552; omega) hpr

def InCrossingWindow (k m : Nat) : Prop :=
  match k with
  | 16 => 1868322 ≤ m ∧ m ≤ 1868339
  | 17 => 5439831 ≤ m ∧ m ≤ 5440172
  | 19 => 30841311 ≤ m ∧ m ≤ 30841468
  | 22 => 473516362 ≤ m ∧ m ≤ 473516561
  | 23 => 1217243845 ≤ m ∧ m ≤ 1217243869
  | 24 => 3150831586 ≤ m ∧ m ≤ 3150831589
  | 25 => 8190661628 ≤ m ∧ m ≤ 8190661754
  | 26 => 21351698632 ≤ m ∧ m ≤ 21351698676
  | 28 => 145951135231 ≤ m ∧ m ≤ 145951135246
  | 29 => 382482495192 ≤ m ∧ m ≤ 382482495585
  | 30 => 1003670521498 ≤ m ∧ m ≤ 1003670521551
  | _ => False

theorem all_crossing_windows_sieved {k m : Nat}
    (hk16 : 16 ≤ k) (hk30 : k ≤ 30)
    (hwin : InCrossingWindow k m)
    (hpr : IsPrime (k * (m + 1322164) - 20868473)) :
    32 * m + k ∈ survivorKeys := by
  by_cases h16 : k = 16
  · subst h16; exact window_16_survivors hwin.1 hwin.2 hpr
  by_cases h17 : k = 17
  · subst h17; exact window_17_survivors hwin.1 hwin.2 hpr
  by_cases h18 : k = 18
  · subst h18; exact False.elim hwin
  by_cases h19 : k = 19
  · subst h19; exact window_19_survivors hwin.1 hwin.2 hpr
  by_cases h20 : k = 20
  · subst h20; exact False.elim hwin
  by_cases h21 : k = 21
  · subst h21; exact False.elim hwin
  by_cases h22 : k = 22
  · subst h22; exact window_22_survivors hwin.1 hwin.2 hpr
  by_cases h23 : k = 23
  · subst h23; exact window_23_survivors hwin.1 hwin.2 hpr
  by_cases h24 : k = 24
  · subst h24; exact window_24_survivors hwin.1 hwin.2 hpr
  by_cases h25 : k = 25
  · subst h25; exact window_25_survivors hwin.1 hwin.2 hpr
  by_cases h26 : k = 26
  · subst h26; exact window_26_survivors hwin.1 hwin.2 hpr
  by_cases h27 : k = 27
  · subst h27; exact False.elim hwin
  by_cases h28 : k = 28
  · subst h28; exact window_28_survivors hwin.1 hwin.2 hpr
  by_cases h29 : k = 29
  · subst h29; exact window_29_survivors hwin.1 hwin.2 hpr
  have h30 : k = 30 := by omega
  subst h30; exact window_30_survivors hwin.1 hwin.2 hpr

theorem nguyen_dang_conjecture_2_disproof
    (nthP piLe aSeq : Nat → Nat)
    (hprime_nth : ∀ j : Nat, IsPrime (nthP j))
    (hcount_nth : ∀ m : Nat, 0 < m → piLe (nthP (m - 1)) = m)
    (ha_csInf :
      let S := fun m : Nat => 0 < m ∧ (m + 1322164) ∣ (nthP (m - 1) + nthP 1322163)
      (∃ w : Nat, S w) → S (aSeq 1322164))
    (h_p1322164 : nthP 1322163 = 20868473)
    (h_p2636932401176 : nthP 2636932401175 = 81744924555067)
    (h_window : ∀ k m : Nat, 0 < m → m < 1748116320732 →
      nthP (m - 1) + 20868473 = k * (m + 1322164) →
      16 ≤ k ∧ k ≤ 30 ∧ InCrossingWindow k m)
    (h_ranks : ∀ k m : Nat, 16 ≤ k → k ≤ 30 →
      32 * m + k ∈ survivorKeys → piLe (k * (m + 1322164) - 20868473) ≠ m) :
    ¬ (∀ n : Nat, 2 < n → aSeq n < n * (n - 1)) := by
  intro hall
  have hwit : 0 < 2636932401176 ∧
      (2636932401176 + 1322164) ∣ (nthP (2636932401176 - 1) + nthP 1322163) := by
    refine ⟨by decide, 31, ?_⟩
    change nthP 2636932401175 + nthP 1322163 = (2636932401176 + 1322164) * 31
    rw [h_p2636932401176, h_p1322164]
  rcases ha_csInf ⟨2636932401176, hwit⟩ with ⟨hpos, k, heqn⟩
  have hlt : aSeq 1322164 < 1748116320732 := by
    have := hall 1322164 (by decide)
    omega
  rw [h_p1322164, Nat.mul_comm (aSeq 1322164 + 1322164) k] at heqn
  rcases h_window k (aSeq 1322164) hpos hlt heqn with ⟨hk16, hk30, hwin⟩
  have hv_eq : nthP (aSeq 1322164 - 1) = k * (aSeq 1322164 + 1322164) - 20868473 := by
    omega
  have hv_pr : IsPrime (k * (aSeq 1322164 + 1322164) - 20868473) := by
    rw [← hv_eq]
    exact hprime_nth (aSeq 1322164 - 1)
  have hmem : 32 * aSeq 1322164 + k ∈ survivorKeys :=
    all_crossing_windows_sieved hk16 hk30 hwin hv_pr
  have hcnt : piLe (k * (aSeq 1322164 + 1322164) - 20868473) = aSeq 1322164 := by
    rw [← hv_eq]
    exact hcount_nth (aSeq 1322164) hpos
  exact h_ranks k (aSeq 1322164) hk16 hk30 hmem hcnt

end OeisA247824CounterexampleCore
