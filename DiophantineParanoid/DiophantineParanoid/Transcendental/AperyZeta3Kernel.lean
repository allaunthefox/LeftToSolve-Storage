import DiophantineParanoid.Transcendental.BombieriVaaler
import DiophantineParanoid.Transcendental.LeVequeU2
import DiophantineParanoid.Transcendental.PadeIndependence

/-!
# Sprint 18 (`DP-SPRINT18-APERY-ZETA3`): Apéry's Unconditional Irrationality of `ζ(3)`

Paranoid-grade, zero-`sorry`, zero-Mathlib Lean 4 formalization of Roger Apéry's (1978/1979)
theorem that `ζ(3) = ∑_{m=1}^∞ 1 / m^3` is irrational:
1. **Exact `p`-Adic Valuation `pVal`, Legendre's Factorial Formula & Beta-Binomial Denominator Law**:
   - `pVal p n`: Exact exponent `v_p(n)` satisfying `pPartNat p n = p ^ pVal p n` for `2 ≤ p`.
   - `dvd_of_forall_prime_pVal_le`: Local-to-global `Nat` divisibility from `Core/Places.lean`.
   - `pVal_factNat_eq_sum`: Legendre's identity `v_p(N!) = ∑_{j=1}^E ⌊N / p^j⌋` (`N < p^(E+1)`).
   - `mul_certBinom_dvd_lcmUpTo`: `m * C(k, m) ∣ lcm(1..k)` for `1 ≤ m ≤ k`, yielding
     `m^3 * C(k, m)^2 ∣ lcm(1..n)^3` for `1 ≤ m ≤ k ≤ n`.
2. **Sylvester–Hanson Period-42 Multinomial Bound (`lcmUpTo_cube_le_pow29`)**:
   - `lcmUpTo n ∣ hansonMultinomial n * lcmUpTo (n / 42)` via the period-42 floor inequality
     `1 ≤ m - m/2 - m/3 - m/7 - m/42` on `1 ≤ m < 42`.
   - Binomial product bound `hansonMultinomial n ≤ (n + 3)^3 * 42^41 * K₄₂^(n / 42)` with
     `K₄₂ = 42^42 / (21^21 · 14^14 · 6^6) = 49563846752342114304` and `7 * K₄₂^3 ≤ 29^41`,
     proving `(lcmUpTo n)^3 ≤ C₀ * 29^n` for all `n ∈ ℕ`.
3. **Apéry Primary & Secondary WZ Creative-Telescoping Certificates & Casorati Determinant**:
   - `aperyB_recurrence`: `(n + 1)^3 b_{n+1} - (34n^3 + 51n^2 + 27n + 5) b_n + n^3 b_{n-1} = 0`,
     with `5 * b_n ≤ b_{n+1}` (`∀ n`) and `30 * b_n ≤ b_{n+1}` (`∀ n ≥ 12`).
   - `apery_two_lcm_cube_integrality`: `2 * lcm(1..n)^3 * a_n ∈ ℤ` for all `n ∈ ℕ`.
   - `aperyA_recurrence` & `apery_casorati`: Secondary WZ telescoping and
     `a_{n+1} b_n - a_n b_{n+1} = 6 / (n + 1)^3`.
4. **Unconditional Irrationality of `ζ(3)` (`zeta3_irrational`) & Paranoid Negative Control**:
   - Combines `(29 / 30)^n → 0`, telescoping Casorati window bounds, and Sprint 14's
     `apery_dirichlet_irrationality_criterion` to prove `∀ r : Rat, ¬ SeqTendsToZero (zeta3Cauchy.seq · - r)`.
   - `control_apery_quadratic_lcm_fails`: Proves `lcm(1..4)^2 * a_4 = 11424695 / 2 ∉ ℤ`,
     certifying that cubic `lcm(1..n)^3` is indispensable.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-- Immediate `x ≠ 0` from `(0 : Rat) < x` without invoking `grind`. -/
theorem rat_ne_zero_of_pos {x : Rat} (hx : (0 : Rat) < x) : x ≠ 0 := by
  intro h
  rw [h] at hx
  exact absurd hx (by decide)

/-- Immediate `x ≤ y` from `x < y` on `Rat`. -/
theorem rat_le_of_lt {x y : Rat} (h : x < y) : x ≤ y := by
  grind

/-- Right-cancellation of a strictly positive rational multiplier. -/
theorem rat_eq_of_mul_eq_mul_right {x y c : Rat} (hc : (0 : Rat) < c) (h : x * c = y * c) :
    x = y := by
  have hi := Rat.mul_inv_cancel c (rat_ne_zero_of_pos hc)
  have hm := congrArg (fun z => z * c⁻¹) h
  simp only [Rat.mul_assoc, hi, Rat.mul_one] at hm
  exact hm

/-- Left-cancellation of a strictly positive rational multiplier. -/
theorem rat_eq_of_mul_eq_mul_left {x y c : Rat} (hc : (0 : Rat) < c) (h : c * x = c * y) :
    x = y := by
  have hi := Rat.inv_mul_cancel c (rat_ne_zero_of_pos hc)
  have hm := congrArg (fun z => c⁻¹ * z) h
  simp only [← Rat.mul_assoc, hi, Rat.one_mul] at hm
  exact hm

/-- Immediate `min a b = a` from `a ≤ b` on `Nat`. -/
theorem nat_min_eq_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  omega

/-! ### 1. Exact `p`-Adic Exponent `pVal`, Legendre's Formula & Local-to-Global Divisibility -/

/-- Finite sum `∑_{i=0}^{n-1} f(i)` over `Nat` for Apéry/Legendre indices. -/
def aperyNatSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => aperyNatSum n f + f n

/-- Congruence of `aperyNatSum`. -/
theorem aperyNatSum_congr (n : Nat) {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    aperyNatSum n f = aperyNatSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [aperyNatSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Pointwise `≤` monotonicity of `aperyNatSum`. -/
theorem aperyNatSum_le (n : Nat) {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    aperyNatSum n f ≤ aperyNatSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [aperyNatSum]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Additivity of `aperyNatSum`: `∑ (f + g) = ∑ f + ∑ g`. -/
theorem aperyNatSum_add (n : Nat) (f g : Nat → Nat) :
    aperyNatSum n (fun i => f i + g i) = aperyNatSum n f + aperyNatSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [aperyNatSum, ih]
    omega

/-- Left-peeled `aperyNatSum (E + 1) f = f 0 + aperyNatSum E (fun j => f (j + 1))`. -/
theorem aperyNatSum_succ_left :
    ∀ (E : Nat) (f : Nat → Nat),
      aperyNatSum (E + 1) f = f 0 + aperyNatSum E (fun j => f (j + 1))
  | 0, f => by simp [aperyNatSum]
  | E + 1, f => by
    have h1 : aperyNatSum (E + 2) f = aperyNatSum (E + 1) f + f (E + 1) := rfl
    have h2 : aperyNatSum (E + 1) (fun j => f (j + 1)) =
        aperyNatSum E (fun j => f (j + 1)) + f (E + 1) := rfl
    rw [h1, h2, aperyNatSum_succ_left E f]
    omega

/-- Fuel-bounded `p`-adic exponent extractor mirroring `pPartAux`. -/
def pValAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n =>
    if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then
      1 + pValAux fuel p (n / p)
    else
      0

/-- Exact relation `pPartAux fuel p n = p ^ pValAux fuel p n`. -/
theorem pPartAux_eq_pow_pValAux :
    ∀ (fuel p n : Nat), pPartAux fuel p n = p ^ pValAux fuel p n
  | 0, _, _ => rfl
  | fuel + 1, p, n => by
    unfold pPartAux pValAux
    split
    · rw [pPartAux_eq_pow_pValAux fuel p (n / p), Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_comm]
    · rfl

/-- Exact `p`-adic valuation `v_p(n)` (`0` when `n = 0` or `p < 2`). -/
def pVal (p n : Nat) : Nat :=
  pValAux n p n

/-- Fundamental bridge `pPartNat p n = p ^ pVal p n`. -/
theorem pPartNat_eq_pow_pVal (p n : Nat) : pPartNat p n = p ^ pVal p n :=
  pPartAux_eq_pow_pValAux n p n

/-- Strict monotonicity of `p ^ e` for `2 ≤ p`: `p ^ a ≤ p ^ b ↔ a ≤ b`. -/
theorem pow_le_pow_iff_of_two_le {p a b : Nat} (hp : 2 ≤ p) :
    p ^ a ≤ p ^ b ↔ a ≤ b := by
  constructor
  · intro hle
    by_cases hab : a ≤ b
    · exact hab
    · exfalso
      have hgt : b + 1 ≤ a := by omega
      have hm1 : p ^ (b + 1) ≤ p ^ a := nat_pow_mono_exp (by omega) hgt
      rw [Nat.pow_succ] at hm1
      have hpb_pos : 1 ≤ p ^ b := Nat.pow_pos (by omega)
      have hlt : p ^ b < p ^ b * p := by
        calc p ^ b = p ^ b * 1 := (Nat.mul_one _).symm
          _ < p ^ b * p := (Nat.mul_lt_mul_left hpb_pos).mpr (by omega)
      omega
  · exact nat_pow_mono_exp (by omega)

/-- Injectivity of `p ^ e` for `2 ≤ p`. -/
theorem pow_inj_of_two_le {p a b : Nat} (hp : 2 ≤ p) (h : p ^ a = p ^ b) : a = b := by
  have h1 : a ≤ b := (pow_le_pow_iff_of_two_le hp).mp (by omega)
  have h2 : b ≤ a := (pow_le_pow_iff_of_two_le hp).mp (by omega)
  omega

/-- Multiplicativity of `pVal` into addition for prime `p` and `a, b > 0`. -/
theorem pVal_mul {p a b : Nat} (hp : IsPrimeNat p) (ha : 0 < a) (hb : 0 < b) :
    pVal p (a * b) = pVal p a + pVal p b := by
  apply pow_inj_of_two_le hp.two_le
  rw [← pPartNat_eq_pow_pVal, pPartNat_mul hp ha hb,
      pPartNat_eq_pow_pVal, pPartNat_eq_pow_pVal, ← Nat.pow_add]

/-- Valuation of a natural power `a ^ k` (`0 < a`). -/
theorem pVal_pow {p a : Nat} (hp : IsPrimeNat p) (ha : 0 < a) :
    ∀ k : Nat, pVal p (a ^ k) = k * pVal p a
  | 0 => by
    apply pow_inj_of_two_le hp.two_le
    rw [← pPartNat_eq_pow_pVal, Nat.pow_zero, Nat.zero_mul, Nat.pow_zero]
    exact pPartNat_of_not_dvd (by intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
  | k + 1 => by
    rw [Nat.pow_succ, pVal_mul hp (Nat.pow_pos ha) ha, pVal_pow hp ha k]
    grind

/-- `pVal p p = 1` for prime `p`. -/
theorem pVal_self {p : Nat} (hp : IsPrimeNat p) : pVal p p = 1 := by
  apply pow_inj_of_two_le hp.two_le
  rw [← pPartNat_eq_pow_pVal, Nat.pow_one, pPartNat_of_dvd hp.two_le hp.pos (Nat.dvd_refl p),
      Nat.div_self hp.pos]
  have h1 : pPartNat p 1 = 1 :=
    pPartNat_of_not_dvd (by intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
  rw [h1, Nat.mul_one]

/-- `pVal p n = 0` when `¬ (p ∣ n)` and `2 ≤ p`. -/
theorem pVal_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) : pVal p n = 0 := by
  apply pow_inj_of_two_le hp
  rw [← pPartNat_eq_pow_pVal, pPartNat_of_not_dvd hnd, Nat.pow_zero]

/-- If `a ∣ b` and `0 < b`, then `pVal p a ≤ pVal p b` for every prime `p`. -/
theorem pVal_le_of_dvd {p a b : Nat} (hp : IsPrimeNat p) (hb : 0 < b) (hd : a ∣ b) :
    pVal p a ≤ pVal p b := by
  rcases hd with ⟨c, rfl⟩
  have ha : 0 < a := by cases a <;> simp_all
  have hc : 0 < c := by cases c <;> simp_all
  rw [pVal_mul hp ha hc]
  omega

/-- Product divisibility along a list of naturals. -/
theorem natListProd_dvd {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ∣ g x) :
    natListProd (xs.map f) ∣ natListProd (xs.map g) := by
  induction xs with
  | nil => exact Nat.dvd_refl 1
  | cons x rest ih =>
    simp only [List.map_cons, natListProd]
    exact Nat.mul_dvd_mul (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- **Local-to-Global Divisibility in `ℕ` (`dvd_of_forall_prime_pVal_le`)**:
For `0 < a` and `0 < b`, if `pVal p a ≤ pVal p b` for every prime `p`, then `a ∣ b`. -/
theorem dvd_of_forall_prime_pVal_le {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hval : ∀ p : Nat, IsPrimeNat p → pVal p a ≤ pVal p b) :
    a ∣ b := by
  let P := primeFactorsList (a * b)
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have ha_prod : natListProd (P.map (fun q => pPartNat q.1 a)) = a :=
    prod_pPartNat_eq_self ha P (primeFactorsList_nodup (a * b))
      (fun q hqa => mem_primeFactorsList_of_dvd hab q (Nat.dvd_mul_right_of_dvd hqa b))
  have hb_prod : natListProd (P.map (fun q => pPartNat q.1 b)) = b :=
    prod_pPartNat_eq_self hb P (primeFactorsList_nodup (a * b))
      (fun q hqb => mem_primeFactorsList_of_dvd hab q (Nat.dvd_mul_left_of_dvd hqb a))
  rw [← ha_prod, ← hb_prod]
  refine natListProd_dvd P _ _ ?_
  intro q _
  rw [pPartNat_eq_pow_pVal q.1 a, pPartNat_eq_pow_pVal q.1 b]
  have hle := hval q.1 q.2
  refine ⟨q.1 ^ (pVal q.1 b - pVal q.1 a), ?_⟩
  rw [← Nat.pow_add]
  have he : pVal q.1 a + (pVal q.1 b - pVal q.1 a) = pVal q.1 b := by omega
  rw [he]

/-- Least common multiple `lcm(1, 2, ..., n)` (`lcmUpTo 0 = 1`). -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

/-- `0 < lcmUpTo n` for all `n`. -/
theorem lcmUpTo_pos : ∀ n : Nat, 0 < lcmUpTo n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    unfold lcmUpTo
    have h1 := lcmUpTo_pos n
    have hprod := Nat.gcd_mul_lcm (lcmUpTo n) (n + 1)
    have hm_pos : 0 < lcmUpTo n * (n + 1) := Nat.mul_pos h1 (Nat.succ_pos n)
    cases h0 : Nat.lcm (lcmUpTo n) (n + 1) with
    | zero =>
      rw [h0, Nat.mul_zero] at hprod
      omega
    | succ k => exact Nat.succ_pos k

/-- Every `m` with `1 ≤ m ≤ n` divides `lcmUpTo n`. -/
theorem dvd_lcmUpTo {m n : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) : m ∣ lcmUpTo n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold lcmUpTo
    by_cases hmeq : m = k + 1
    · subst hmeq
      exact Nat.dvd_lcm_right (lcmUpTo k) (k + 1)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left (lcmUpTo k) (k + 1))

/-- Monotonicity of divisibility: `m ≤ n → lcmUpTo m ∣ lcmUpTo n`. -/
theorem lcmUpTo_dvd_mono {m n : Nat} (hmn : m ≤ n) : lcmUpTo m ∣ lcmUpTo n := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact Nat.dvd_refl 1
  | succ k ih =>
    by_cases hmeq : m = k + 1
    · subst hmeq; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left (lcmUpTo k) (k + 1))

/-- `lcmUpTo n` divides `factNat n` for all `n`. -/
theorem lcmUpTo_dvd_factNat (n : Nat) : lcmUpTo n ∣ factNat n := by
  induction n with
  | zero => exact Nat.dvd_refl 1
  | succ k ih =>
    unfold lcmUpTo
    apply Nat.lcm_dvd
    · rw [factNat_succ_eq]
      exact Nat.dvd_mul_left_of_dvd ih (k + 1)
    · rw [factNat_succ_eq]
      exact Nat.dvd_mul_right (k + 1) (factNat k)

/-- Exact prime valuation of `Nat.lcm a b` (`a, b > 0`): `pVal p (lcm a b) = max (pVal p a) (pVal p b)`. -/
theorem pVal_lcm {p a b : Nat} (hp : IsPrimeNat p) (ha : 0 < a) (hb : 0 < b) :
    pVal p (Nat.lcm a b) = max (pVal p a) (pVal p b) := by
  have hlcm_pos : 0 < Nat.lcm a b := by
    have hprod := Nat.gcd_mul_lcm a b
    have hab : 0 < a * b := Nat.mul_pos ha hb
    cases h0 : Nat.lcm a b with
    | zero => rw [h0, Nat.mul_zero] at hprod; omega
    | succ k => exact Nat.succ_pos k
  have hge_a : pVal p a ≤ pVal p (Nat.lcm a b) := pVal_le_of_dvd hp hlcm_pos (Nat.dvd_lcm_left a b)
  have hge_b : pVal p b ≤ pVal p (Nat.lcm a b) := pVal_le_of_dvd hp hlcm_pos (Nat.dvd_lcm_right a b)
  let M := max (pVal p a) (pVal p b)
  let qa := a / pPartNat p a
  let qb := b / pPartNat p b
  have hqa_dvd : pPartNat p a * qa = a := Nat.mul_div_cancel' (pPartNat_dvd p ha)
  have hqb_dvd : pPartNat p b * qb = b := Nat.mul_div_cancel' (pPartNat_dvd p hb)
  have hqa_pos : 0 < qa := by
    have h0 : a / pPartNat p a ≠ 0 := by
      intro hz
      have hd : pPartNat p a * (a / pPartNat p a) = a := hqa_dvd
      rw [hz, Nat.mul_zero] at hd
      omega
    exact Nat.pos_of_ne_zero h0
  have hqb_pos : 0 < qb := by
    have h0 : b / pPartNat p b ≠ 0 := by
      intro hz
      have hd : pPartNat p b * (b / pPartNat p b) = b := hqb_dvd
      rw [hz, Nat.mul_zero] at hd
      omega
    exact Nat.pos_of_ne_zero h0
  let K := p ^ M * (qa * qb)
  have hK_pos : 0 < K := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.mul_pos hqa_pos hqb_pos)
  have ha_dvd_K : a ∣ K := by
    rw [← hqa_dvd, pPartNat_eq_pow_pVal]
    have hle : pVal p a ≤ M := by unfold M; omega
    refine ⟨p ^ (M - pVal p a) * qb, ?_⟩
    have he : pVal p a + (M - pVal p a) = M := by omega
    calc p ^ M * (qa * qb)
        = (p ^ pVal p a * p ^ (M - pVal p a)) * (qa * qb) := by rw [← Nat.pow_add, he]
      _ = (p ^ pVal p a * qa) * (p ^ (M - pVal p a) * qb) := by grind
  have hb_dvd_K : b ∣ K := by
    rw [← hqb_dvd, pPartNat_eq_pow_pVal]
    have hle : pVal p b ≤ M := by unfold M; omega
    refine ⟨p ^ (M - pVal p b) * qa, ?_⟩
    have he : pVal p b + (M - pVal p b) = M := by omega
    calc p ^ M * (qa * qb)
        = (p ^ pVal p b * p ^ (M - pVal p b)) * (qa * qb) := by rw [← Nat.pow_add, he]
      _ = (p ^ pVal p b * qb) * (p ^ (M - pVal p b) * qa) := by grind
  have hlcm_dvd_K : Nat.lcm a b ∣ K := Nat.lcm_dvd ha_dvd_K hb_dvd_K
  have hval_K : pVal p K = M := by
    unfold K
    rw [pVal_mul hp (Nat.pow_pos hp.pos) (Nat.mul_pos hqa_pos hqb_pos),
        pVal_pow hp hp.pos M, pVal_self hp, Nat.mul_one,
        pVal_mul hp hqa_pos hqb_pos,
        pVal_of_not_dvd hp.two_le (not_dvd_div_pPartNat hp.two_le ha),
        pVal_of_not_dvd hp.two_le (not_dvd_div_pPartNat hp.two_le hb)]
    omega
  have hle_max : pVal p (Nat.lcm a b) ≤ max (pVal p a) (pVal p b) := by
    change pVal p (Nat.lcm a b) ≤ M
    rw [← hval_K]
    exact pVal_le_of_dvd hp hK_pos hlcm_dvd_K
  omega

/-- Prime-power characterization of `pVal p (lcmUpTo n)`:
`p ^ pVal p (lcmUpTo n) ≤ n` (for `n ≥ 1`) and `n < p ^ (pVal p (lcmUpTo n) + 1)` (for all `n`). -/
theorem pVal_lcmUpTo_bounds {p : Nat} (hp : IsPrimeNat p) :
    ∀ n : Nat, (1 ≤ n → p ^ pVal p (lcmUpTo n) ≤ n) ∧ n < p ^ (pVal p (lcmUpTo n) + 1)
  | 0 => by
    have hv0 : pVal p (lcmUpTo 0) = 0 := by
      change pVal p 1 = 0
      exact pVal_of_not_dvd hp.two_le
        (by intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
    rw [hv0]
    refine ⟨fun h => by omega, ?_⟩
    simp only [Nat.zero_add, Nat.pow_one]
    exact hp.pos
  | m + 1 => by
    rcases pVal_lcmUpTo_bounds hp m with ⟨ih_lo, ih_hi⟩
    have hv_eq : pVal p (lcmUpTo (m + 1)) = max (pVal p (lcmUpTo m)) (pVal p (m + 1)) :=
      pVal_lcm hp (lcmUpTo_pos m) (Nat.succ_pos m)
    have hpm1_le : p ^ pVal p (m + 1) ≤ m + 1 := by
      rw [← pPartNat_eq_pow_pVal]
      exact Nat.le_of_dvd (Nat.succ_pos m) (pPartNat_dvd p (Nat.succ_pos m))
    refine ⟨fun _ => ?_, ?_⟩
    · rw [hv_eq]
      by_cases hm0 : m = 0
      · subst hm0
        have hv1 : pVal p (lcmUpTo 0) = 0 := by
          change pVal p 1 = 0
          exact pVal_of_not_dvd hp.two_le
            (by intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
        have hmax0 : max (pVal p (lcmUpTo 0)) (pVal p (0 + 1)) = pVal p (0 + 1) := by omega
        rw [hmax0]
        exact hpm1_le
      · have h1 : p ^ pVal p (lcmUpTo m) ≤ m + 1 := Nat.le_trans (ih_lo (by omega)) (by omega)
        by_cases hcmp : pVal p (lcmUpTo m) ≤ pVal p (m + 1)
        · have hmr : max (pVal p (lcmUpTo m)) (pVal p (m + 1)) = pVal p (m + 1) := by omega
          rw [hmr]; exact hpm1_le
        · have hml : max (pVal p (lcmUpTo m)) (pVal p (m + 1)) = pVal p (lcmUpTo m) := by omega
          rw [hml]; exact h1
    · by_cases hlt : m + 1 < p ^ (pVal p (lcmUpTo m) + 1)
      · have hge : pVal p (lcmUpTo m) ≤ pVal p (lcmUpTo (m + 1)) := by omega
        exact Nat.lt_of_lt_of_le hlt (nat_pow_mono_exp hp.pos (by omega))
      · have heq_pow : m + 1 = p ^ (pVal p (lcmUpTo m) + 1) := by omega
        have hv_m1 : pVal p (m + 1) = pVal p (lcmUpTo m) + 1 := by
          rw [heq_pow, pVal_pow hp hp.pos, pVal_self hp, Nat.mul_one]
        have hv_tot : pVal p (lcmUpTo (m + 1)) = pVal p (lcmUpTo m) + 1 := by omega
        rw [hv_tot, heq_pow, Nat.pow_succ]
        have hpos_pow : 1 ≤ p ^ (pVal p (lcmUpTo m) + 1) := Nat.pow_pos hp.pos
        have h2 := hp.two_le
        calc p ^ (pVal p (lcmUpTo m) + 1)
            = p ^ (pVal p (lcmUpTo m) + 1) * 1 := (Nat.mul_one _).symm
          _ < p ^ (pVal p (lcmUpTo m) + 1) * p := (Nat.mul_lt_mul_left hpos_pow).mpr h2

/-- **Single-Step Legendre Factorial Identity (`pVal_factNat_step`)**:
For every prime `p` and `N : Nat`, `v_p(N!) = ⌊N / p⌋ + v_p(⌊N / p⌋!)`. -/
theorem pVal_factNat_step {p : Nat} (hp : IsPrimeNat p) :
    ∀ N : Nat, pVal p (factNat N) = N / p + pVal p (factNat (N / p))
  | 0 => by
    simp only [Nat.zero_div, Nat.zero_add]
  | N + 1 => by
    rw [factNat_succ_eq, pVal_mul hp (Nat.succ_pos N) (factNat_pos N), pVal_factNat_step hp N]
    by_cases hd : p ∣ (N + 1)
    · rcases hd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by cases q with | zero => omega | succ _ => omega
      have hdiv_succ : (N + 1) / p = q := by rw [hq, Nat.mul_div_right q hp.pos]
      have hN_eq : N = (p - 1) + (q - 1) * p := by
        have h1 : p * q = (q - 1) * p + p := by
          have hs : q = (q - 1) + 1 := by omega
          conv => lhs; rw [hs]
          grind
        have hp_pos := hp.pos
        omega
      have hdiv_N : N / p = q - 1 := by
        rw [hN_eq, Nat.add_mul_div_right _ _ hp.pos]
        have hlt : (p - 1) / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by have := hp.two_le; omega))
        omega
      have hval_succ : pVal p (N + 1) = 1 + pVal p q := by
        rw [hq, pVal_mul hp hp.pos hq_pos, pVal_self hp]
      have hfq : factNat q = q * factNat (q - 1) := by
        cases q with
        | zero => omega
        | succ r => rfl
      have hval_fq : pVal p (factNat q) = pVal p q + pVal p (factNat (q - 1)) := by
        rw [hfq, pVal_mul hp hq_pos (factNat_pos _)]
      rw [hdiv_succ, hdiv_N, hval_succ, hval_fq]
      omega
    · have hval0 : pVal p (N + 1) = 0 := pVal_of_not_dvd hp.two_le hd
      have hrem_pos : 1 ≤ (N + 1) % p := by
        by_cases hm0 : (N + 1) % p = 0
        · exact absurd (Nat.dvd_of_mod_eq_zero hm0) hd
        · omega
      have hN_eq : N = ((N + 1) % p - 1) + ((N + 1) / p) * p := by
        have hd_mod := Nat.div_add_mod (N + 1) p
        have hc : p * ((N + 1) / p) = ((N + 1) / p) * p := Nat.mul_comm _ _
        omega
      have hdiv_eq : N / p = (N + 1) / p := by
        conv => lhs; rw [hN_eq]
        rw [Nat.add_mul_div_right _ _ hp.pos]
        have hmod_lt : (N + 1) % p < p := Nat.mod_lt _ hp.pos
        have hsmall : ((N + 1) % p - 1) / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
        omega
      rw [hval0, hdiv_eq]
      omega

/-- **Legendre's Truncated Factorial Formula (`pVal_factNat_eq_sum`)**:
Whenever `N < p ^ (E + 1)`, `v_p(N!) = ∑_{j=0}^{E-1} ⌊N / p^(j+1)⌋`. -/
theorem pVal_factNat_eq_sum {p : Nat} (hp : IsPrimeNat p) :
    ∀ (E N : Nat), N < p ^ (E + 1) →
      pVal p (factNat N) = aperyNatSum E (fun j => N / p ^ (j + 1))
  | 0, N, hlt => by
    simp only [Nat.zero_add, Nat.pow_one] at hlt
    rw [pVal_factNat_step hp N]
    have h0 : N / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hlt)
    rw [h0]
    change 0 + pVal p 1 = 0
    rw [pVal_of_not_dvd hp.two_le (by intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)]
  | E + 1, N, hlt => by
    rw [pVal_factNat_step hp N, aperyNatSum_succ_left E]
    have hlt_div : N / p < p ^ (E + 1) := by
      have hm : N < p * p ^ (E + 1) := by rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt
      exact Nat.div_lt_of_lt_mul hm
    rw [pVal_factNat_eq_sum hp E (N / p) hlt_div]
    have hp1 : p ^ (0 + 1) = p := Nat.pow_one p
    rw [hp1]
    refine congrArg (fun z => N / p + z) (aperyNatSum_congr E ?_)
    intro j _
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- `certBinom n 0 = 1` for all `n : Nat`. -/
@[simp] theorem certBinom_zero_right (n : Nat) : certBinom n 0 = 1 := by
  cases n <;> rfl

/-- `certBinom n k = 0` whenever `n < k`. -/
theorem certBinom_of_gt :
    ∀ (n k : Nat), n < k → certBinom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold certBinom
    rw [certBinom_of_gt n k (by omega), certBinom_of_gt n (k + 1) (by omega)]

/-- `certBinom n n = 1` for all `n`. -/
theorem certBinom_self : ∀ n : Nat, certBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold certBinom
    rw [certBinom_self n, certBinom_of_gt n (n + 1) (Nat.lt_succ_self n)]

/-- `0 < certBinom n k` whenever `k ≤ n`. -/
theorem certBinom_pos : ∀ {n k : Nat}, k ≤ n → 0 < certBinom n k
  | n, 0, _ => by rw [certBinom_zero_right n]; exact Nat.zero_lt_one
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    unfold certBinom
    have h1 := certBinom_pos (n := n) (k := k) (by omega)
    omega

/-- Absorption law `(k + 1) * certBinom (n + 1) (k + 1) = (n + 1) * certBinom n k`. -/
theorem certBinom_succ_mul :
    ∀ (n k : Nat), (k + 1) * certBinom (n + 1) (k + 1) = (n + 1) * certBinom n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    have h1 : certBinom 1 (k + 2) = 0 := certBinom_of_gt 1 (k + 2) (by omega)
    have h2 : certBinom 0 (k + 1) = 0 := rfl
    rw [h1, h2]
    omega
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, certBinom m 1 = m := by
      intro m; induction m with
      | zero => rfl
      | succ r ih =>
        unfold certBinom
        rw [certBinom_zero_right r, ih]
        omega
    rw [h1 (n + 2), certBinom_zero_right (n + 1)]
    omega
  | n + 1, k + 1 => by
    conv => lhs; rw [show certBinom (n + 2) (k + 2) = certBinom (n + 1) (k + 1) + certBinom (n + 1) (k + 2) from rfl]
    rw [Nat.mul_add]
    have ih1 := certBinom_succ_mul n k
    have ih2 := certBinom_succ_mul n (k + 1)
    have split1 : (k + 2) * certBinom (n + 1) (k + 1) =
        (k + 1) * certBinom (n + 1) (k + 1) + certBinom (n + 1) (k + 1) := by grind
    rw [split1, ih1, ih2]
    have hc : certBinom (n + 1) (k + 1) = certBinom n k + certBinom n (k + 1) := rfl
    rw [hc]
    change (n + 1) * certBinom n k + (certBinom n k + certBinom n (k + 1)) +
        (n + 1) * certBinom n (k + 1) =
      (n + 2) * (certBinom n k + certBinom n (k + 1))
    grind

/-- Exact factorial relation `certBinom (a + b) a * factNat a * factNat b = factNat (a + b)`. -/
theorem certBinom_mul_fact :
    ∀ (a b : Nat), certBinom (a + b) a * factNat a * factNat b = factNat (a + b)
  | 0, b => by
    simp only [Nat.zero_add, certBinom_zero_right, factNat_zero_eq, Nat.mul_one, Nat.one_mul]
  | a + 1, b => by
    have hsum : a + 1 + b = (a + b) + 1 := by omega
    rw [hsum, factNat_succ_eq a, factNat_succ_eq (a + b)]
    have habs := certBinom_succ_mul (a + b) a
    have hassoc : certBinom (a + b + 1) (a + 1) * ((a + 1) * factNat a) * factNat b =
        ((a + 1) * certBinom (a + b + 1) (a + 1)) * factNat a * factNat b := by grind
    rw [hassoc, habs]
    calc (a + b + 1) * certBinom (a + b) a * factNat a * factNat b
        = (a + b + 1) * (certBinom (a + b) a * factNat a * factNat b) := by grind
      _ = (a + b + 1) * factNat (a + b) := by rw [certBinom_mul_fact a b]

/-- Subset-of-subset binomial identity: for `m ≤ k ≤ N`,
`certBinom N k * certBinom k m = certBinom N m * certBinom (N - m) (k - m)`. -/
theorem certBinom_mul_certBinom {m k N : Nat} (hmk : m ≤ k) (hkN : k ≤ N) :
    certBinom N k * certBinom k m = certBinom N m * certBinom (N - m) (k - m) := by
  let a := m
  let b := k - m
  let c := N - k
  have hk_eq : k = a + b := by omega
  have hN_eq : N = k + c := by omega
  have hNm_eq : N - m = b + c := by omega
  have hf1 : certBinom N k * factNat k * factNat c = factNat N := by
    conv => lhs; rw [hN_eq]
    rw [certBinom_mul_fact k c, ← hN_eq]
  have hf2 : certBinom k m * factNat a * factNat b = factNat k := by
    conv => lhs; rw [hk_eq]
    rw [certBinom_mul_fact a b, ← hk_eq]
  have hf3 : certBinom N m * factNat a * factNat (N - m) = factNat N := by
    have hN2 : N = a + (N - m) := by omega
    conv => lhs; arg 1; arg 1; arg 1; rw [hN2]
    rw [certBinom_mul_fact a (N - m), ← hN2]
  have hf4 : certBinom (N - m) (k - m) * factNat b * factNat c = factNat (N - m) := by
    have hb_eq : k - m = b := rfl
    rw [hNm_eq, hb_eq, certBinom_mul_fact b c]
  have hden_pos : 0 < factNat a * factNat b * factNat c :=
    Nat.mul_pos (Nat.mul_pos (factNat_pos a) (factNat_pos b)) (factNat_pos c)
  have hlhs : (certBinom N k * certBinom k m) * (factNat a * factNat b * factNat c) = factNat N := by
    calc (certBinom N k * certBinom k m) * (factNat a * factNat b * factNat c)
        = certBinom N k * (certBinom k m * factNat a * factNat b) * factNat c := by grind
      _ = certBinom N k * factNat k * factNat c := by rw [hf2]
      _ = factNat N := hf1
  have hrhs : (certBinom N m * certBinom (N - m) (k - m)) * (factNat a * factNat b * factNat c) = factNat N := by
    calc (certBinom N m * certBinom (N - m) (k - m)) * (factNat a * factNat b * factNat c)
        = certBinom N m * factNat a * (certBinom (N - m) (k - m) * factNat b * factNat c) := by grind
      _ = certBinom N m * factNat a * factNat (N - m) := by rw [hf4]
      _ = factNat N := hf3
  exact Nat.eq_of_mul_eq_mul_right hden_pos (hlhs.trans hrhs.symm)

/-- Symmetry `certBinom (a + b) a = certBinom (a + b) b`. -/
theorem certBinom_symm (a b : Nat) : certBinom (a + b) a = certBinom (a + b) b := by
  have h1 := certBinom_mul_fact a b
  have h2 := certBinom_mul_fact b a
  rw [Nat.add_comm b a] at h2
  have hpos : 0 < factNat a * factNat b := Nat.mul_pos (factNat_pos a) (factNat_pos b)
  have heq : certBinom (a + b) a * (factNat a * factNat b) =
      certBinom (a + b) b * (factNat a * factNat b) := by grind
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- Single-digit carry bound: `(a + b) / Q ≤ a / Q + b / Q + 1` and `a / Q + b / Q ≤ (a + b) / Q`
for every `0 < Q`. -/
theorem div_add_carry_bounds (a b : Nat) {Q : Nat} (hQ : 0 < Q) :
    a / Q + b / Q ≤ (a + b) / Q ∧ (a + b) / Q ≤ a / Q + b / Q + 1 := by
  have ha := Nat.div_add_mod a Q
  have hb := Nat.div_add_mod b Q
  have hra : a % Q < Q := Nat.mod_lt a hQ
  have hrb : b % Q < Q := Nat.mod_lt b hQ
  have hab : a + b = (a % Q + b % Q) + (a / Q + b / Q) * Q := by grind
  rw [hab, Nat.add_mul_div_right _ _ hQ]
  have hrem_le1 : (a % Q + b % Q) / Q ≤ 1 := by
    by_cases hlt : a % Q + b % Q < Q
    · rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt)]; omega
    · have hsub : a % Q + b % Q = (a % Q + b % Q - Q) + 1 * Q := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hQ]
      have h0 : (a % Q + b % Q - Q) / Q = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
      rw [h0]
      omega
  refine ⟨Nat.le_add_left _ _, ?_⟩
  rw [Nat.add_comm ((a % Q + b % Q) / Q)]
  exact Nat.add_le_add_left hrem_le1 _

/-- Growth bound `N < p ^ (N + 1)` for `2 ≤ p`. -/
theorem lt_pow_succ_of_two_le {p : Nat} (hp : 2 ≤ p) : ∀ N : Nat, N < p ^ (N + 1)
  | 0 => by simp only [Nat.zero_add, Nat.pow_one]; omega
  | N + 1 => by
    have ih := lt_pow_succ_of_two_le hp N
    rw [Nat.pow_succ]
    have hp1 : 1 ≤ p ^ (N + 1) := Nat.pow_pos (by omega)
    calc N + 1 ≤ p ^ (N + 1) := by omega
      _ < p ^ (N + 1) * p := by
        calc p ^ (N + 1) = p ^ (N + 1) * 1 := (Nat.mul_one _).symm
          _ < p ^ (N + 1) * p := (Nat.mul_lt_mul_left hp1).mpr hp

/-- Indicator sum upper bound on `[r, e)`: `∑_{j < M} [r ≤ j < e] ≤ min M e - min M r`. -/
theorem indicator_sum_le_min_sub (r e : Nat) (hr : r ≤ e) :
    ∀ M : Nat, aperyNatSum M (fun j => if r ≤ j ∧ j < e then 1 else 0) ≤ min M e - min M r
  | 0 => by simp [aperyNatSum]
  | s + 1 => by
    have ih := indicator_sum_le_min_sub r e hr s
    simp only [aperyNatSum]
    split <;> omega

/-- Indicator sum lower bound on `[e', e)`: `min M e - min M e' ≤ ∑_{j < M} [e' ≤ j < e]`. -/
theorem min_sub_le_indicator_sum (e' e : Nat) (hle : e' ≤ e) :
    ∀ M : Nat, min M e - min M e' ≤ aperyNatSum M (fun j => if e' ≤ j ∧ j < e then 1 else 0)
  | 0 => by simp [aperyNatSum]
  | s + 1 => by
    have ih := min_sub_le_indicator_sum e' e hle s
    simp only [aperyNatSum]
    split <;> omega

/-- **Beta-Binomial Denominator Theorem (`mul_certBinom_dvd_lcmUpTo`)**:
For every `1 ≤ m ≤ k`, `m * certBinom k m ∣ lcmUpTo k`. -/
theorem mul_certBinom_dvd_lcmUpTo {m k : Nat} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    m * certBinom k m ∣ lcmUpTo k := by
  apply dvd_of_forall_prime_pVal_le (Nat.mul_pos hm1 (certBinom_pos hmk)) (lcmUpTo_pos k)
  intro p hp
  let e := pVal p (lcmUpTo k)
  let r := pVal p m
  have hr_le_e : r ≤ e := pVal_le_of_dvd hp (lcmUpTo_pos k) (dvd_lcmUpTo hm1 hmk)
  rcases pVal_lcmUpTo_bounds hp k with ⟨_, hk_lt_pe⟩
  have hk_lt_pE : k < p ^ (k + 1) := lt_pow_succ_of_two_le hp.two_le k
  have hab : m + (k - m) = k := by omega
  have hfact_rel := certBinom_mul_fact m (k - m)
  rw [hab] at hfact_rel
  have hv_rel : pVal p (certBinom k m) + pVal p (factNat m) + pVal p (factNat (k - m)) =
      pVal p (factNat k) := by
    have h1 := congrArg (pVal p) hfact_rel
    rw [pVal_mul hp (Nat.mul_pos (certBinom_pos hmk) (factNat_pos m)) (factNat_pos (k - m)),
        pVal_mul hp (certBinom_pos hmk) (factNat_pos m)] at h1
    exact h1
  rw [pVal_factNat_eq_sum hp k k hk_lt_pE,
      pVal_factNat_eq_sum hp k m (Nat.lt_of_le_of_lt hmk hk_lt_pE),
      pVal_factNat_eq_sum hp k (k - m) (Nat.lt_of_le_of_lt (by omega) hk_lt_pE)] at hv_rel
  let carry : Nat → Nat := fun j =>
    k / p ^ (j + 1) - (m / p ^ (j + 1) + (k - m) / p ^ (j + 1))
  have hcarry_sum : pVal p (certBinom k m) = aperyNatSum k carry := by
    have hpt : aperyNatSum k carry + (aperyNatSum k (fun j => m / p ^ (j + 1)) +
        aperyNatSum k (fun j => (k - m) / p ^ (j + 1))) = aperyNatSum k (fun j => k / p ^ (j + 1)) := by
      rw [← aperyNatSum_add, ← aperyNatSum_add]
      refine aperyNatSum_congr k ?_
      intro j _
      unfold carry
      have hc := (div_add_carry_bounds m (k - m) (Nat.pow_pos hp.pos : 0 < p ^ (j + 1))).1
      rw [hab] at hc
      exact Nat.sub_add_cancel hc
    omega
  have hcarry_le : ∀ j, j < k → carry j ≤ (if r ≤ j ∧ j < e then 1 else 0) := by
    intro j _
    unfold carry
    have hQ_pos : 0 < p ^ (j + 1) := Nat.pow_pos hp.pos
    generalize hQ_eq : p ^ (j + 1) = Q at hQ_pos ⊢
    by_cases hlow : j < r
    · have hnr : ¬ (r ≤ j ∧ j < e) := by omega
      simp only [hnr, ↓reduceIte]
      have hpr_dvd_m : p ^ r ∣ m := by
        rw [← pPartNat_eq_pow_pVal]
        exact pPartNat_dvd p hm1
      have hQ_dvd_pr : Q ∣ p ^ r := by
        rw [← hQ_eq]
        refine ⟨p ^ (r - (j + 1)), ?_⟩
        rw [← Nat.pow_add]
        have heq : (j + 1) + (r - (j + 1)) = r := by omega
        rw [heq]
      rcases Nat.dvd_trans hQ_dvd_pr hpr_dvd_m with ⟨q, hq⟩
      have hmq : m = q * Q := by rw [hq, Nat.mul_comm]
      have hab_eq : k = (k - m) + q * Q := by omega
      have ha_div : m / Q = q := by rw [hmq, Nat.mul_div_left q hQ_pos]
      have hk_div : k / Q = (k - m) / Q + q := by
        conv => lhs; rw [hab_eq]
        exact Nat.add_mul_div_right (k - m) q hQ_pos
      rw [ha_div, hk_div, Nat.add_comm ((k - m) / Q) q, Nat.sub_self]
      exact Nat.le_refl 0
    · by_cases hhigh : j < e
      · have hmid : r ≤ j ∧ j < e := ⟨by omega, hhigh⟩
        simp only [hmid, and_self, ↓reduceIte]
        have hc := (div_add_carry_bounds m (k - m) hQ_pos).2
        rw [hab] at hc
        exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm 1]; exact hc)
      · have hnr : ¬ (r ≤ j ∧ j < e) := by omega
        simp only [hnr, ↓reduceIte]
        have hk_lt_Q : k < Q := by
          rw [← hQ_eq]
          exact Nat.lt_of_lt_of_le hk_lt_pe (nat_pow_mono_exp hp.pos (by omega))
        have hk0 : k / Q = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hk_lt_Q)
        rw [hk0, Nat.zero_sub]
        exact Nat.le_refl 0
  have hv_binom_le : pVal p (certBinom k m) ≤ e - r := by
    rw [hcarry_sum]
    have h1 := aperyNatSum_le k hcarry_le
    have h2 := indicator_sum_le_min_sub r e hr_le_e k
    omega
  rw [pVal_mul hp hm1 (certBinom_pos hmk)]
  change r + pVal p (certBinom k m) ≤ e
  omega

/-- Cubic Apéry denominator divisibility: for `1 ≤ m ≤ k ≤ n`,
`m ^ 3 * (certBinom k m) ^ 2 ∣ (lcmUpTo n) ^ 3`. -/
theorem cube_mul_sq_certBinom_dvd_lcmUpTo_cube {m k n : Nat}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n) :
    m ^ 3 * (certBinom k m) ^ 2 ∣ (lcmUpTo n) ^ 3 := by
  have hd1 : m * certBinom k m ∣ lcmUpTo n :=
    Nat.dvd_trans (mul_certBinom_dvd_lcmUpTo hm1 hmk) (lcmUpTo_dvd_mono hkn)
  have hd2 : m ∣ lcmUpTo n := dvd_lcmUpTo hm1 (Nat.le_trans hmk hkn)
  have hmul : (m * certBinom k m) * (m * certBinom k m) * m ∣
      lcmUpTo n * lcmUpTo n * lcmUpTo n :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul hd1 hd1) hd2
  have hlhs : (m * certBinom k m) * (m * certBinom k m) * m = m ^ 3 * (certBinom k m) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have hrhs : lcmUpTo n * lcmUpTo n * lcmUpTo n = (lcmUpTo n) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [← hlhs, ← hrhs]
  exact hmul

/-! ### 2. Sylvester–Hanson Period-42 Multinomial Bound `(lcmUpTo n)^3 ≤ C₀ * 29^n` -/

/-- Sylvester–Hanson period-42 remainder `m - ⌊m/2⌋ - ⌊m/3⌋ - ⌊m/7⌋ - ⌊m/42⌋`. -/
def hansonStep (m : Nat) : Nat :=
  m - (m / 2 + m / 3 + m / 7 + m / 42)

/-- Period-42 bounds on `hansonStep`:
1. `m / 2 + m / 3 + m / 7 + m / 42 ≤ m`,
2. `hansonStep m ≤ 3` for all `m`,
3. `1 ≤ hansonStep m` whenever `1 ≤ m < 42`. -/
theorem hansonStep_bounds (m : Nat) :
    m / 2 + m / 3 + m / 7 + m / 42 ≤ m ∧
    hansonStep m ≤ 3 ∧
    (1 ≤ m → m < 42 → 1 ≤ hansonStep m) := by
  unfold hansonStep
  omega

/-- Exact integer Sylvester–Hanson multinomial quotient
`M(n) = n! / (⌊n/2⌋! ⌊n/3⌋! ⌊n/7⌋! ⌊n/42⌋!)`, constructed directly in `Nat` without division. -/
def hansonMultinomial (n : Nat) : Nat :=
  let a := n / 2
  let b := n / 3
  let c := n / 7
  let d := n / 42
  let rem := hansonStep n
  factNat rem *
    certBinom (a + rem) rem *
    certBinom n (b + c + d) *
    certBinom (b + c + d) (c + d) *
    certBinom (c + d) d

/-- Exact factorial identity `M(n) * ⌊n/2⌋! * ⌊n/3⌋! * ⌊n/7⌋! * ⌊n/42⌋! = n!`. -/
theorem hansonMultinomial_mul_facts (n : Nat) :
    hansonMultinomial n *
      factNat (n / 2) * factNat (n / 3) * factNat (n / 7) * factNat (n / 42) =
    factNat n := by
  let a := n / 2
  let b := n / 3
  let c := n / 7
  let d := n / 42
  let rem := hansonStep n
  have hsum_le : a + b + c + d ≤ n := (hansonStep_bounds n).1
  have hn_eq : (b + c + d) + (a + rem) = n := by
    unfold rem hansonStep a b c d
    omega
  have hf1 : certBinom (c + d) d * factNat d * factNat c = factNat (c + d) := by
    rw [Nat.add_comm c d]
    exact certBinom_mul_fact d c
  have hf2 : certBinom (b + c + d) (c + d) * factNat (c + d) * factNat b = factNat (b + c + d) := by
    have hs : b + c + d = (c + d) + b := by omega
    rw [hs]
    exact certBinom_mul_fact (c + d) b
  have hf3 : certBinom (a + rem) rem * factNat rem * factNat a = factNat (a + rem) := by
    rw [Nat.add_comm a rem]
    exact certBinom_mul_fact rem a
  have hf4 : certBinom n (b + c + d) * factNat (b + c + d) * factNat (a + rem) = factNat n := by
    conv => lhs; arg 1; arg 1; arg 1; rw [← hn_eq]
    rw [certBinom_mul_fact (b + c + d) (a + rem), hn_eq]
  unfold hansonMultinomial
  change factNat rem * certBinom (a + rem) rem * certBinom n (b + c + d) *
      certBinom (b + c + d) (c + d) * certBinom (c + d) d *
      factNat a * factNat b * factNat c * factNat d = factNat n
  calc factNat rem * certBinom (a + rem) rem * certBinom n (b + c + d) *
        certBinom (b + c + d) (c + d) * certBinom (c + d) d *
        factNat a * factNat b * factNat c * factNat d
      = certBinom n (b + c + d) *
        (certBinom (b + c + d) (c + d) * (certBinom (c + d) d * factNat d * factNat c) * factNat b) *
        (certBinom (a + rem) rem * factNat rem * factNat a) := by grind
    _ = certBinom n (b + c + d) * factNat (b + c + d) * factNat (a + rem) := by rw [hf1, hf2, hf3]
    _ = factNat n := hf4

/-- `0 < hansonMultinomial n` for all `n`. -/
theorem hansonMultinomial_pos (n : Nat) : 0 < hansonMultinomial n := by
  have h := hansonMultinomial_mul_facts n
  have hfn : 0 < factNat n := factNat_pos n
  cases h0 : hansonMultinomial n with
  | zero =>
    rw [h0] at h
    simp only [Nat.zero_mul] at h
    omega
  | succ k => exact Nat.succ_pos k

/-- **Sylvester–Hanson `lcm` Divisibility (`lcmUpTo_dvd_hanson`)**:
For every `n : Nat`, `lcmUpTo n ∣ hansonMultinomial n * lcmUpTo (n / 42)`. -/
theorem lcmUpTo_dvd_hanson (n : Nat) :
    lcmUpTo n ∣ hansonMultinomial n * lcmUpTo (n / 42) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.one_dvd _
  · have hn1 : 1 ≤ n := by omega
    apply dvd_of_forall_prime_pVal_le (lcmUpTo_pos n)
      (Nat.mul_pos (hansonMultinomial_pos n) (lcmUpTo_pos (n / 42)))
    intro p hp
    rw [pVal_mul hp (hansonMultinomial_pos n) (lcmUpTo_pos (n / 42))]
    let e := pVal p (lcmUpTo n)
    let e' := pVal p (lcmUpTo (n / 42))
    by_cases he_le : e ≤ e'
    · change e ≤ pVal p (hansonMultinomial n) + e'
      omega
    · have hn_lt_pE : n < p ^ (n + 1) := lt_pow_succ_of_two_le hp.two_le n
      have hfm := congrArg (pVal p) (hansonMultinomial_mul_facts n)
      have hp1 : 0 < hansonMultinomial n * factNat (n / 2) :=
        Nat.mul_pos (hansonMultinomial_pos n) (factNat_pos _)
      have hp2 : 0 < hansonMultinomial n * factNat (n / 2) * factNat (n / 3) :=
        Nat.mul_pos hp1 (factNat_pos _)
      have hp3 : 0 < hansonMultinomial n * factNat (n / 2) * factNat (n / 3) * factNat (n / 7) :=
        Nat.mul_pos hp2 (factNat_pos _)
      rw [pVal_mul hp hp3 (factNat_pos _),
          pVal_mul hp hp2 (factNat_pos _),
          pVal_mul hp hp1 (factNat_pos _),
          pVal_mul hp (hansonMultinomial_pos n) (factNat_pos _)] at hfm
      rw [pVal_factNat_eq_sum hp n n hn_lt_pE,
          pVal_factNat_eq_sum hp n (n / 2) (Nat.lt_of_le_of_lt (Nat.div_le_self n 2) hn_lt_pE),
          pVal_factNat_eq_sum hp n (n / 3) (Nat.lt_of_le_of_lt (Nat.div_le_self n 3) hn_lt_pE),
          pVal_factNat_eq_sum hp n (n / 7) (Nat.lt_of_le_of_lt (Nat.div_le_self n 7) hn_lt_pE),
          pVal_factNat_eq_sum hp n (n / 42) (Nat.lt_of_le_of_lt (Nat.div_le_self n 42) hn_lt_pE)] at hfm
      have hv_M : pVal p (hansonMultinomial n) =
          aperyNatSum n (fun j => hansonStep (n / p ^ (j + 1))) := by
        have hpt : aperyNatSum n (fun j => hansonStep (n / p ^ (j + 1))) +
            (aperyNatSum n (fun j => (n / 2) / p ^ (j + 1)) +
             aperyNatSum n (fun j => (n / 3) / p ^ (j + 1)) +
             aperyNatSum n (fun j => (n / 7) / p ^ (j + 1)) +
             aperyNatSum n (fun j => (n / 42) / p ^ (j + 1))) =
            aperyNatSum n (fun j => n / p ^ (j + 1)) := by
          rw [← aperyNatSum_add, ← aperyNatSum_add, ← aperyNatSum_add, ← aperyNatSum_add]
          refine aperyNatSum_congr n ?_
          intro j _
          generalize p ^ (j + 1) = Q
          have hd2 : (n / 2) / Q = (n / Q) / 2 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd3 : (n / 3) / Q = (n / Q) / 3 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd7 : (n / 7) / Q = (n / Q) / 7 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd42 : (n / 42) / Q = (n / Q) / 42 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [hd2, hd3, hd7, hd42]
          have hle := (hansonStep_bounds (n / Q)).1
          unfold hansonStep
          exact Nat.sub_add_cancel hle
        omega
      rcases pVal_lcmUpTo_bounds hp n with ⟨hpe_le_n, _⟩
      rcases pVal_lcmUpTo_bounds hp (n / 42) with ⟨_, hn42_lt_pe'⟩
      have he_le_n : e ≤ n := by
        have hpe : p ^ e ≤ n := hpe_le_n hn1
        by_cases hgt : n < e
        · have h1 := lt_pow_succ_of_two_le hp.two_le n
          have h2 := nat_pow_mono_exp hp.pos (show n + 1 ≤ e by omega)
          omega
        · omega
      have hge_ind : ∀ j, j < n → (if e' ≤ j ∧ j < e then 1 else 0) ≤ hansonStep (n / p ^ (j + 1)) := by
        intro j _
        by_cases hc : e' ≤ j ∧ j < e
        · simp only [hc, and_self, ↓reduceIte]
          let Q := p ^ (j + 1)
          have hQ_pos : 0 < Q := Nat.pow_pos hp.pos
          have hQ_le_n : Q ≤ n :=
            Nat.le_trans (nat_pow_mono_exp hp.pos (show j + 1 ≤ e by omega)) (hpe_le_n hn1)
          have hm_ge1 : 1 ≤ n / Q := (Nat.le_div_iff_mul_le hQ_pos).mpr (by omega)
          have hn42_lt_Q : n / 42 < Q :=
            Nat.lt_of_lt_of_le hn42_lt_pe' (nat_pow_mono_exp hp.pos (show e' + 1 ≤ j + 1 by omega))
          have hm_lt42 : n / Q < 42 := by
            by_cases h42 : 42 ≤ n / Q
            · have hmul : 42 * Q ≤ n := by
                have h1 := Nat.div_mul_le_self n Q
                have h2 := Nat.mul_le_mul_right Q h42
                omega
              have hdiv42 : Q ≤ n / 42 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 42)).mpr (by rw [Nat.mul_comm]; exact hmul)
              omega
            · omega
          exact (hansonStep_bounds (n / Q)).2.2 hm_ge1 hm_lt42
        · simp [hc]
      have hcnt := min_sub_le_indicator_sum e' e (by omega) n
      have hsum_ge : e - e' ≤ pVal p (hansonMultinomial n) := by
        rw [hv_M]
        have hmin_eq : min n e - min n e' = e - e' := by omega
        rw [hmin_eq] at hcnt
        exact Nat.le_trans hcnt (aperyNatSum_le n hge_ind)
      change e ≤ pVal p (hansonMultinomial n) + e'
      omega

/-- Binomial single-term upper bound: for `j ≤ k`,
`certBinom k j * x ^ j * y ^ (k - j) ≤ (x + y) ^ k`. -/
theorem certBinom_term_le_add_pow (x y : Nat) :
    ∀ (k j : Nat), j ≤ k → certBinom k j * x ^ j * y ^ (k - j) ≤ (x + y) ^ k
  | 0, 0, _ => by simp [certBinom]
  | 0, _ + 1, h => by omega
  | k + 1, 0, _ => by
    simp only [certBinom_zero_right, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact Nat.pow_le_pow_left (by omega) (k + 1)
  | k + 1, j + 1, hjk => by
    by_cases hjeq : j = k
    · subst hjeq
      rw [certBinom_self (j + 1), Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact Nat.pow_le_pow_left (by omega) (j + 1)
    · have hj_le_k : j + 1 ≤ k := by omega
      have ih1 := certBinom_term_le_add_pow x y k j (by omega)
      have ih2 := certBinom_term_le_add_pow x y k (j + 1) hj_le_k
      have hsub1 : k + 1 - (j + 1) = k - j := by omega
      have hsub2 : k - j = (k - (j + 1)) + 1 := by omega
      have hpas : certBinom (k + 1) (j + 1) = certBinom k j + certBinom k (j + 1) := rfl
      rw [hpas, hsub1]
      have hsplit : (certBinom k j + certBinom k (j + 1)) * x ^ (j + 1) * y ^ (k - j) =
          x * (certBinom k j * x ^ j * y ^ (k - j)) +
          y * (certBinom k (j + 1) * x ^ (j + 1) * y ^ (k - (j + 1))) := by
        have hx_pow : x ^ (j + 1) = x ^ j * x := Nat.pow_succ x j
        have hy_pow : y ^ (k - j) = y ^ (k - (j + 1)) * y := by rw [hsub2, Nat.pow_succ]
        calc (certBinom k j + certBinom k (j + 1)) * x ^ (j + 1) * y ^ (k - j)
            = certBinom k j * (x ^ j * x) * y ^ (k - j) +
              certBinom k (j + 1) * x ^ (j + 1) * (y ^ (k - (j + 1)) * y) := by
              rw [Nat.add_mul, Nat.add_mul]
              conv => lhs; arg 1; arg 1; arg 2; rw [hx_pow]
              conv => lhs; arg 2; arg 2; rw [hy_pow]
          _ = x * (certBinom k j * x ^ j * y ^ (k - j)) +
              y * (certBinom k (j + 1) * x ^ (j + 1) * y ^ (k - (j + 1))) := by grind
      rw [hsplit, Nat.pow_succ (x + y) k, Nat.mul_comm ((x + y) ^ k) (x + y), Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left x ih1) (Nat.mul_le_mul_left y ih2)

/-- Small binomial polynomial bound `factNat rem * certBinom (a + rem) rem ≤ (a + 3) ^ 3`
for `rem ≤ 3`. -/
theorem hanson_rem_factor_le (a rem : Nat) (hrem : rem ≤ 3) :
    factNat rem * certBinom (a + rem) rem ≤ (a + 3) ^ 3 := by
  have hrec : ∀ (r m : Nat), factNat r * certBinom m r ≤ m ^ r := by
    intro r
    induction r with
    | zero => intro m; simp [factNat]
    | succ s ih =>
      intro m
      cases m with
      | zero => simp [certBinom]
      | succ t =>
        rw [factNat_succ_eq]
        have habs := certBinom_succ_mul t s
        have heq : (s + 1) * factNat s * certBinom (t + 1) (s + 1) =
            (t + 1) * (factNat s * certBinom t s) := by
          calc (s + 1) * factNat s * certBinom (t + 1) (s + 1)
              = factNat s * ((s + 1) * certBinom (t + 1) (s + 1)) := by grind
            _ = factNat s * ((t + 1) * certBinom t s) := by rw [habs]
            _ = (t + 1) * (factNat s * certBinom t s) := by grind
        rw [heq]
        have h1 : factNat s * certBinom t s ≤ t ^ s := ih t
        have h2 : t ^ s ≤ (t + 1) ^ s := Nat.pow_le_pow_left (by omega) s
        have h3 := Nat.mul_le_mul_left (t + 1) (Nat.le_trans h1 h2)
        rw [Nat.pow_succ, Nat.mul_comm ((t + 1) ^ s) (t + 1)]
        exact h3
  have h1 : factNat rem * certBinom (a + rem) rem ≤ (a + rem) ^ rem := hrec rem (a + rem)
  have h2 : (a + rem) ^ rem ≤ (a + 3) ^ rem := Nat.pow_le_pow_left (by omega) rem
  have h3 : (a + 3) ^ rem ≤ (a + 3) ^ 3 := nat_pow_mono_exp (by omega) hrem
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Exact period-42 base constant `K₄₂ = 42^42 / (21^21 * 14^14 * 6^6) = 49563846752342114304`. -/
def hansonK42 : Nat := 49563846752342114304

/-- Kernel verification `hansonK42 * (21^21 * 14^14 * 6^6) = 42^42` and `7 * hansonK42^3 ≤ 29^41`. -/
theorem hansonK42_spec :
    hansonK42 * (21 ^ 21 * 14 ^ 14 * 6 ^ 6) = 42 ^ 42 ∧
    7 * hansonK42 ^ 3 ≤ 29 ^ 41 := by
  exact ⟨by decide, by decide⟩

/-- Explicit upper bound on `hansonMultinomial n`:
`hansonMultinomial n ≤ (n + 3) ^ 3 * 42 ^ 41 * hansonK42 ^ (n / 42)`. -/
theorem hansonMultinomial_bound (n : Nat) :
    hansonMultinomial n ≤ (n + 3) ^ 3 * 42 ^ 41 * hansonK42 ^ (n / 42) := by
  let a := n / 2
  let b := n / 3
  let c := n / 7
  let d := n / 42
  let rem := hansonStep n
  have hsum_le : a + b + c + d ≤ n := (hansonStep_bounds n).1
  have hrem_le3 : rem ≤ 3 := (hansonStep_bounds n).2.1
  have hn_eq : (b + c + d) + (a + rem) = n := by
    unfold rem hansonStep a b c d; omega
  have hb1 : certBinom (c + d) d * 1 ^ d * 6 ^ c ≤ 7 ^ (c + d) := by
    have h := certBinom_term_le_add_pow 1 6 (c + d) d (by omega)
    have hsub : c + d - d = c := by omega
    rw [hsub] at h
    exact h
  simp only [Nat.one_pow, Nat.mul_one] at hb1
  have hb2 : certBinom (b + c + d) (c + d) * 7 ^ (c + d) * 14 ^ b ≤ 21 ^ (b + c + d) := by
    have h := certBinom_term_le_add_pow 7 14 (b + c + d) (c + d) (by omega)
    have hsub : b + c + d - (c + d) = b := by omega
    rw [hsub] at h
    exact h
  have hb3 : certBinom n (b + c + d) * 21 ^ (b + c + d) * 21 ^ (a + rem) ≤ 42 ^ n := by
    have h := certBinom_term_le_add_pow 21 21 n (b + c + d) (by omega)
    have hsub : n - (b + c + d) = a + rem := by omega
    rw [hsub] at h
    exact h
  have hb0 : factNat rem * certBinom (a + rem) rem ≤ (n + 3) ^ 3 :=
    Nat.le_trans (hanson_rem_factor_le a rem hrem_le3)
      (Nat.pow_le_pow_left (by have : a ≤ n := Nat.div_le_self n 2; omega) 3)
  have hchain : hansonMultinomial n * (21 ^ (a + rem) * 14 ^ b * 6 ^ c) ≤ (n + 3) ^ 3 * 42 ^ n := by
    unfold hansonMultinomial
    change factNat rem * certBinom (a + rem) rem * certBinom n (b + c + d) *
        certBinom (b + c + d) (c + d) * certBinom (c + d) d *
        (21 ^ (a + rem) * 14 ^ b * 6 ^ c) ≤ (n + 3) ^ 3 * 42 ^ n
    have hstep1 : certBinom (b + c + d) (c + d) * (certBinom (c + d) d * 6 ^ c) * 14 ^ b ≤
        21 ^ (b + c + d) :=
      Nat.le_trans (Nat.mul_le_mul_right (14 ^ b) (Nat.mul_le_mul_left _ hb1)) hb2
    have hstep2 : certBinom n (b + c + d) *
        (certBinom (b + c + d) (c + d) * (certBinom (c + d) d * 6 ^ c) * 14 ^ b) *
        21 ^ (a + rem) ≤ 42 ^ n :=
      Nat.le_trans (Nat.mul_le_mul_right (21 ^ (a + rem)) (Nat.mul_le_mul_left _ hstep1)) hb3
    have hrearr : factNat rem * certBinom (a + rem) rem * certBinom n (b + c + d) *
        certBinom (b + c + d) (c + d) * certBinom (c + d) d *
        (21 ^ (a + rem) * 14 ^ b * 6 ^ c) =
        (factNat rem * certBinom (a + rem) rem) *
        (certBinom n (b + c + d) *
          (certBinom (b + c + d) (c + d) * (certBinom (c + d) d * 6 ^ c) * 14 ^ b) *
          21 ^ (a + rem)) := by grind
    rw [hrearr]
    exact Nat.mul_le_mul hb0 hstep2
  let q := n / 42
  let r42 := n % 42
  have hn_div : n = 42 * q + r42 := by have := Nat.div_add_mod n 42; omega
  have hr42_le : r42 ≤ 41 := by have := Nat.mod_lt n (by decide : 0 < 42); omega
  have ha_ge : 21 * q ≤ a + rem := by unfold a q; omega
  have hb_ge : 14 * q ≤ b := by unfold b q; omega
  have hc_ge : 6 * q ≤ c := by unfold c q; omega
  let D42 := 21 ^ 21 * 14 ^ 14 * 6 ^ 6
  have hD42_pos : 0 < D42 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hD42q_pos : 0 < D42 ^ q := Nat.pow_pos hD42_pos
  have hD42q_le : D42 ^ q ≤ 21 ^ (a + rem) * 14 ^ b * 6 ^ c := by
    have hpow_mul : ∀ (u v m : Nat), (u * v) ^ m = u ^ m * v ^ m := by
      intro u v m; induction m with
      | zero => rfl
      | succ s ih => simp only [Nat.pow_succ, ih]; grind
    unfold D42
    rw [hpow_mul, hpow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (nat_pow_mono_exp (by decide) ha_ge) (nat_pow_mono_exp (by decide) hb_ge))
      (nat_pow_mono_exp (by decide) hc_ge)
  have h42n_le : 42 ^ n ≤ 42 ^ 41 * (42 ^ 42) ^ q := by
    rw [hn_div, Nat.pow_add, Nat.mul_comm (42 ^ (42 * q)), Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (nat_pow_mono_exp (by decide) hr42_le)
  have h42_split : (42 ^ 42) ^ q = hansonK42 ^ q * D42 ^ q := by
    rw [← hansonK42_spec.1]
    have hpow_mul : ∀ (u v m : Nat), (u * v) ^ m = u ^ m * v ^ m := by
      intro u v m; induction m with
      | zero => rfl
      | succ s ih => simp only [Nat.pow_succ, ih]; grind
    exact hpow_mul hansonK42 D42 q
  have hlhs_le : hansonMultinomial n * D42 ^ q ≤
      ((n + 3) ^ 3 * 42 ^ 41 * hansonK42 ^ q) * D42 ^ q := by
    calc hansonMultinomial n * D42 ^ q
        ≤ hansonMultinomial n * (21 ^ (a + rem) * 14 ^ b * 6 ^ c) :=
          Nat.mul_le_mul_left _ hD42q_le
      _ ≤ (n + 3) ^ 3 * 42 ^ n := hchain
      _ ≤ (n + 3) ^ 3 * (42 ^ 41 * (42 ^ 42) ^ q) := Nat.mul_le_mul_left _ h42n_le
      _ = ((n + 3) ^ 3 * 42 ^ 41 * hansonK42 ^ q) * D42 ^ q := by rw [h42_split]; grind
  exact Nat.le_of_mul_le_mul_right hlhs_le hD42q_pos

set_option exponentiation.threshold 512 in
/-- Polynomial-vs-exponential domination `(42 * q + 44)^9 * 42^123 ≤ 7^q` for all `q ≥ 280`. -/
theorem hanson_poly_le_seven_pow :
    ∀ q : Nat, 280 ≤ q → (42 * q + 44) ^ 9 * 42 ^ 123 ≤ 7 ^ q := by
  intro q hq
  let d := q - 280
  have hq_eq : q = 280 + d := by omega
  rw [hq_eq]
  induction d with
  | zero => decide
  | succ s ih =>
    have hlin : 5 * (42 * (280 + (s + 1)) + 44) ≤ 6 * (42 * (280 + s) + 44) := by omega
    have hpow9 : (5 * (42 * (280 + (s + 1)) + 44)) ^ 9 ≤
        (6 * (42 * (280 + s) + 44)) ^ 9 := Nat.pow_le_pow_left hlin 9
    have hpow_mul9 : ∀ u v : Nat, (u * v) ^ 9 = u ^ 9 * v ^ 9 := by
      intro u v
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      grind
    rw [hpow_mul9, hpow_mul9] at hpow9
    have h6_7 : 6 ^ 9 ≤ 7 * 5 ^ 9 := by decide
    have h7_step : 7 * 7 ^ (280 + s) = 7 ^ (280 + (s + 1)) := by
      have hs1 : 280 + (s + 1) = (280 + s) + 1 := by omega
      rw [hs1, Nat.pow_succ, Nat.mul_comm]
    have hchain : 5 ^ 9 * ((42 * (280 + (s + 1)) + 44) ^ 9 * 42 ^ 123) ≤
        5 ^ 9 * (7 ^ (280 + (s + 1))) := by
      calc 5 ^ 9 * ((42 * (280 + (s + 1)) + 44) ^ 9 * 42 ^ 123)
          = (5 ^ 9 * (42 * (280 + (s + 1)) + 44) ^ 9) * 42 ^ 123 := by grind
        _ ≤ (6 ^ 9 * (42 * (280 + s) + 44) ^ 9) * 42 ^ 123 :=
          Nat.mul_le_mul_right _ hpow9
        _ ≤ ((7 * 5 ^ 9) * (42 * (280 + s) + 44) ^ 9) * 42 ^ 123 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h6_7)
        _ = 5 ^ 9 * (7 * ((42 * (280 + s) + 44) ^ 9 * 42 ^ 123)) := by grind
        _ ≤ 5 ^ 9 * (7 * 7 ^ (280 + s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 7 ih)
        _ = 5 ^ 9 * 7 ^ (280 + (s + 1)) := by rw [h7_step]
    exact Nat.le_of_mul_le_mul_left hchain (by decide : 0 < 5 ^ 9)

/-- **Sylvester–Hanson Cubic Exponential Bound (`lcmUpTo_cube_le_pow29`)**:
There exists an explicit positive integer `C₀ = (11760!)^3 ≥ 1` such that for **every** `n ∈ ℕ`,
`(lcmUpTo n)^3 ≤ C₀ * 29^n` (`29 < 30 < (√2 + 1)^4`). -/
theorem lcmUpTo_cube_le_pow29 :
    ∃ C₀ : Nat, 1 ≤ C₀ ∧ ∀ n : Nat, (lcmUpTo n) ^ 3 ≤ C₀ * 29 ^ n := by
  let C₀ := (factNat 11760) ^ 3
  have hC₀_pos : 1 ≤ C₀ := Nat.pow_pos (factNat_pos 11760)
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : n < 11760
    · have hl_le_fn : lcmUpTo n ≤ factNat n :=
        Nat.le_of_dvd (factNat_pos n) (lcmUpTo_dvd_factNat n)
      have hfn_mono : ∀ a b : Nat, a ≤ b → factNat a ≤ factNat b := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact Nat.le_refl _
        | succ s ihb =>
          by_cases haeq : a = s + 1
          · subst haeq; exact Nat.le_refl _
          · rw [factNat_succ_eq]
            have h1 := ihb (by omega)
            calc factNat a ≤ 1 * factNat s := by rw [Nat.one_mul]; exact h1
              _ ≤ (s + 1) * factNat s := Nat.mul_le_mul_right _ (Nat.succ_pos s)
      have hl_le_base : lcmUpTo n ≤ factNat 11760 :=
        Nat.le_trans hl_le_fn (hfn_mono n 11760 (by omega))
      have hcube : (lcmUpTo n) ^ 3 ≤ C₀ := Nat.pow_le_pow_left hl_le_base 3
      calc (lcmUpTo n) ^ 3 ≤ C₀ * 1 := by rw [Nat.mul_one]; exact hcube
        _ ≤ C₀ * 29 ^ n := Nat.mul_le_mul_left C₀ (Nat.pow_pos (by decide))
    · let q := n / 42
      have hq_ge : 280 ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 42)).mpr (by omega)
      have hq_lt_n : q < n := Nat.div_lt_self (by omega) (by decide)
      have ih_q : (lcmUpTo q) ^ 3 ≤ C₀ * 29 ^ q := ih q hq_lt_n
      have hl_le : lcmUpTo n ≤ hansonMultinomial n * lcmUpTo q :=
        Nat.le_of_dvd (Nat.mul_pos (hansonMultinomial_pos n) (lcmUpTo_pos q)) (lcmUpTo_dvd_hanson n)
      have hpow_mul3 : ∀ u v : Nat, (u * v) ^ 3 = u ^ 3 * v ^ 3 := by
        intro u v; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      have hM_le := hansonMultinomial_bound n
      have hn3_le : n + 3 ≤ 42 * q + 44 := by
        have hd := Nat.div_add_mod n 42
        have hr := Nat.mod_lt n (by decide : 0 < 42)
        unfold q; omega
      have hM3_le : (hansonMultinomial n) ^ 3 ≤
          (42 * q + 44) ^ 9 * 42 ^ 123 * (hansonK42 ^ 3) ^ q := by
        have h1 : (hansonMultinomial n) ^ 3 ≤
            ((42 * q + 44) ^ 3 * 42 ^ 41 * hansonK42 ^ q) ^ 3 :=
          Nat.pow_le_pow_left
            (Nat.le_trans hM_le
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn3_le 3)))) 3
        rw [hpow_mul3, hpow_mul3, ← Nat.pow_mul, ← Nat.pow_mul,
            ← Nat.pow_mul hansonK42 q 3, Nat.mul_comm q 3, Nat.pow_mul hansonK42 3 q] at h1
        exact h1
      have hpoly7 := hanson_poly_le_seven_pow q hq_ge
      have h7K : (7 * hansonK42 ^ 3) ^ q ≤ (29 ^ 41) ^ q :=
        Nat.pow_le_pow_left hansonK42_spec.2 q
      have hpow_mul_q : ∀ u v m : Nat, (u * v) ^ m = u ^ m * v ^ m := by
        intro u v m; induction m with
        | zero => rfl
        | succ s ihs => simp only [Nat.pow_succ, ihs]; grind
      rw [hpow_mul_q 7 (hansonK42 ^ 3) q, ← Nat.pow_mul 29 41 q] at h7K
      have h42q_le_n : 42 * q ≤ n := by
        have hd := Nat.div_mul_le_self n 42
        unfold q; omega
      calc (lcmUpTo n) ^ 3
          ≤ (hansonMultinomial n * lcmUpTo q) ^ 3 := Nat.pow_le_pow_left hl_le 3
        _ = (hansonMultinomial n) ^ 3 * (lcmUpTo q) ^ 3 := hpow_mul3 _ _
        _ ≤ ((42 * q + 44) ^ 9 * 42 ^ 123 * (hansonK42 ^ 3) ^ q) * (C₀ * 29 ^ q) :=
          Nat.mul_le_mul hM3_le ih_q
        _ = C₀ * (((42 * q + 44) ^ 9 * 42 ^ 123) * (hansonK42 ^ 3) ^ q * 29 ^ q) := by grind
        _ ≤ C₀ * ((7 ^ q * (hansonK42 ^ 3) ^ q) * 29 ^ q) :=
          Nat.mul_le_mul_left C₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly7))
        _ ≤ C₀ * (29 ^ (41 * q) * 29 ^ q) :=
          Nat.mul_le_mul_left C₀ (Nat.mul_le_mul_right _ h7K)
        _ = C₀ * 29 ^ (42 * q) := by
          rw [← Nat.pow_add]
          have h42 : 41 * q + q = 42 * q := by omega
          rw [h42]
        _ ≤ C₀ * 29 ^ n := Nat.mul_le_mul_left C₀ (nat_pow_mono_exp (by decide) h42q_le_n)

/-! ### 3. Apéry Primary & Secondary WZ Certificates, `2 L_n^3 a_n ∈ ℤ` & Casorati Determinant -/

/-- Half-factor `B_{n, k} = C(n, k) * C(n + k, k)` of Apéry's binomial summand `c_{n, k} = B_{n, k}^2`. -/
def aperyHalfTerm (n k : Nat) : Nat :=
  certBinom n k * certBinom (n + k) k

/-- Apéry summand `c_{n, k} = C(n, k)^2 * C(n + k, k)^2`. -/
def aperyTerm (n k : Nat) : Nat :=
  aperyHalfTerm n k * aperyHalfTerm n k

/-- `aperyTerm m 0 = 1` for all `m : Nat`. -/
@[simp] theorem aperyTerm_zero (m : Nat) : aperyTerm m 0 = 1 := by
  unfold aperyTerm aperyHalfTerm
  simp

/-- Apéry primary sequence `b_n = ∑_{k=0}^n C(n, k)^2 C(n + k, k)^2`. -/
def aperyB (n : Nat) : Nat :=
  aperyNatSum (n + 1) (fun k => aperyTerm n k)

/-- `1 ≤ aperyB n` for all `n` (since `c_{n, 0} = 1`). -/
theorem aperyB_pos (n : Nat) : 1 ≤ aperyB n := by
  unfold aperyB
  rw [aperyNatSum_succ_left n]
  have h0 : aperyTerm n 0 = 1 := aperyTerm_zero n
  omega

/-- Universal `Int` step identity `(j + 1) * C(M, j + 1) = (M - j) * C(M, j)` across all `M, j : Nat`. -/
theorem certBinom_int_step_j (M j : Nat) :
    ((j + 1 : Nat) : Int) * ((certBinom M (j + 1) : Nat) : Int) =
      ((M : Int) - (j : Int)) * ((certBinom M j : Nat) : Int) := by
  by_cases hjlt : j < M
  · let a := j
    let b := M - (j + 1)
    have hM_eq : M = (a + 1) + b := by omega
    have hf1 := certBinom_mul_fact (a + 1) b
    rw [← hM_eq] at hf1
    have hf2 : certBinom M a * factNat a * factNat (b + 1) = factNat M := by
      have hM2 : M = a + (b + 1) := by omega
      conv => lhs; arg 1; arg 1; arg 1; rw [hM2]
      rw [certBinom_mul_fact a (b + 1), ← hM2]
    rw [factNat_succ_eq a] at hf1
    rw [factNat_succ_eq b] at hf2
    have hden_pos : 0 < factNat a * factNat b := Nat.mul_pos (factNat_pos a) (factNat_pos b)
    have heq_mul : ((a + 1) * certBinom M (a + 1)) * (factNat a * factNat b) =
        ((b + 1) * certBinom M a) * (factNat a * factNat b) := by
      have h1 : ((a + 1) * certBinom M (a + 1)) * (factNat a * factNat b) =
          certBinom M (a + 1) * ((a + 1) * factNat a) * factNat b := by grind
      have h2 : ((b + 1) * certBinom M a) * (factNat a * factNat b) =
          certBinom M a * factNat a * ((b + 1) * factNat b) := by grind
      rw [h1, h2, hf1, hf2]
    have hnat := Nat.eq_of_mul_eq_mul_right hden_pos heq_mul
    have hb1_int : (((b + 1 : Nat) : Int)) = (M : Int) - (j : Int) := by unfold b; omega
    have hcast := congrArg (fun x : Nat => (x : Int)) hnat
    rw [Int.natCast_mul, Int.natCast_mul, hb1_int] at hcast
    exact hcast
  · by_cases hjeq : j = M
    · subst hjeq
      rw [certBinom_of_gt j (j + 1) (Nat.lt_succ_self j)]
      omega
    · rw [certBinom_of_gt M (j + 1) (by omega), certBinom_of_gt M j (by omega)]
      omega

/-- Universal `Int` upper-index step `((M + 1) - k) * C(M + 1, k) = (M + 1) * C(M, k)`. -/
theorem certBinom_int_step_M (M k : Nat) :
    (((M + 1 : Nat) : Int) - (k : Int)) * ((certBinom (M + 1) k : Nat) : Int) =
      ((M + 1 : Nat) : Int) * ((certBinom M k : Nat) : Int) := by
  cases k with
  | zero =>
    rw [certBinom_zero_right (M + 1), certBinom_zero_right M]
    omega
  | succ j =>
    have hpas : ((certBinom (M + 1) (j + 1) : Nat) : Int) =
        ((certBinom M j : Nat) : Int) + ((certBinom M (j + 1) : Nat) : Int) := by
      change (((certBinom M j + certBinom M (j + 1) : Nat) : Int)) = _
      exact Int.natCast_add _ _
    have hj_M := certBinom_int_step_j M j
    calc (((M + 1 : Nat) : Int) - ((j + 1 : Nat) : Int)) * ((certBinom (M + 1) (j + 1) : Nat) : Int)
        = ((M : Int) - (j : Int)) * ((certBinom M j : Nat) : Int) +
          ((M : Int) - (j : Int)) * ((certBinom M (j + 1) : Nat) : Int) := by rw [hpas]; grind
      _ = ((j + 1 : Nat) : Int) * ((certBinom M (j + 1) : Nat) : Int) +
          ((M : Int) - (j : Int)) * ((certBinom M (j + 1) : Nat) : Int) := by rw [hj_M]
      _ = ((M + 1 : Nat) : Int) * ((certBinom M (j + 1) : Nat) : Int) := by grind

/-- Three simultaneous polynomial reductions of `B(n, j+1)`, `B(n+1, j+1)`, and `B(n-1, j+1)`
to `B(n, j)` for any `n ≥ 1` and `j : Nat`. -/
theorem aperyHalfTerm_int_reductions {n : Nat} (hn : 1 ≤ n) (j : Nat) :
    (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) * ((aperyHalfTerm n (j + 1) : Nat) : Int) =
      ((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1) * ((aperyHalfTerm n j : Nat) : Int) ∧
    (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Int) =
      ((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2) * ((aperyHalfTerm n j : Nat) : Int) ∧
    (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) * ((aperyHalfTerm (n - 1) (j + 1) : Nat) : Int) =
      ((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int)) * ((aperyHalfTerm n j : Nat) : Int) := by
  have hb_def : ∀ a b : Nat, ((aperyHalfTerm a b : Nat) : Int) =
      ((certBinom a b : Nat) : Int) * ((certBinom (a + b) b : Nat) : Int) :=
    fun _ _ => Int.natCast_mul _ _
  have h1a := certBinom_int_step_j n j
  have h1_sum : n + (j + 1) = n + j + 1 := by omega
  have h1c := congrArg (fun x : Nat => (x : Int)) (certBinom_succ_mul (n + j) j)
  rw [Int.natCast_mul, Int.natCast_mul] at h1c
  have eq1 : (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) * ((aperyHalfTerm n (j + 1) : Nat) : Int) =
      ((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1) * ((aperyHalfTerm n j : Nat) : Int) := by
    rw [hb_def n (j + 1), hb_def n j, h1_sum]
    have hc : (((n + j + 1 : Nat) : Int)) = (n : Int) + (j : Int) + 1 := by omega
    calc (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) *
          (((certBinom n (j + 1) : Nat) : Int) * ((certBinom (n + j + 1) (j + 1) : Nat) : Int))
        = (((j + 1 : Nat) : Int) * ((certBinom n (j + 1) : Nat) : Int)) *
          (((j + 1 : Nat) : Int) * ((certBinom (n + j + 1) (j + 1) : Nat) : Int)) := by grind
      _ = (((n : Int) - (j : Int)) * ((certBinom n j : Nat) : Int)) *
          (((n + j + 1 : Nat) : Int) * ((certBinom (n + j) j : Nat) : Int)) := by rw [h1a, h1c]
      _ = ((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1) *
          (((certBinom n j : Nat) : Int) * ((certBinom (n + j) j : Nat) : Int)) := by rw [hc]; grind
  have h2a := congrArg (fun x : Nat => (x : Int)) (certBinom_succ_mul n j)
  rw [Int.natCast_mul, Int.natCast_mul] at h2a
  have h2b := congrArg (fun x : Nat => (x : Int)) (certBinom_succ_mul (n + 1 + j) j)
  rw [Int.natCast_mul, Int.natCast_mul] at h2b
  have h2c := certBinom_int_step_M (n + j) j
  have h2_sum : (n + 1) + (j + 1) = (n + 1 + j) + 1 := by omega
  have h2_idx : n + 1 + j = (n + j) + 1 := by omega
  have eq2 : (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Int) =
      ((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2) * ((aperyHalfTerm n j : Nat) : Int) := by
    rw [hb_def (n + 1) (j + 1), hb_def n j, h2_sum]
    have hstep_cancel : (((n + 1 : Nat) : Int)) * ((certBinom (n + 1 + j) j : Nat) : Int) =
        (((n + j + 1 : Nat) : Int)) * ((certBinom (n + j) j : Nat) : Int) := by
      have hd : (((n + j + 1 : Nat) : Int) - (j : Int)) = ((n + 1 : Nat) : Int) := by omega
      rw [h2_idx]
      have h2c' := h2c
      rw [hd] at h2c'
      exact h2c'
    have hc1 : (((n + j + 1 : Nat) : Int)) = (n : Int) + (j : Int) + 1 := by omega
    have hc2 : (((n + 1 + j + 1 : Nat) : Int)) = (n : Int) + (j : Int) + 2 := by omega
    calc (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) *
          (((certBinom (n + 1) (j + 1) : Nat) : Int) * ((certBinom (n + 1 + j + 1) (j + 1) : Nat) : Int))
        = (((j + 1 : Nat) : Int) * ((certBinom (n + 1) (j + 1) : Nat) : Int)) *
          (((j + 1 : Nat) : Int) * ((certBinom (n + 1 + j + 1) (j + 1) : Nat) : Int)) := by grind
      _ = (((n + 1 : Nat) : Int) * ((certBinom n j : Nat) : Int)) *
          (((n + 1 + j + 1 : Nat) : Int) * ((certBinom (n + 1 + j) j : Nat) : Int)) := by rw [h2a, h2b]
      _ = ((certBinom n j : Nat) : Int) * (((n + 1 + j + 1 : Nat) : Int)) *
          ((((n + 1 : Nat) : Int)) * ((certBinom (n + 1 + j) j : Nat) : Int)) := by grind
      _ = ((certBinom n j : Nat) : Int) * (((n + 1 + j + 1 : Nat) : Int)) *
          ((((n + j + 1 : Nat) : Int)) * ((certBinom (n + j) j : Nat) : Int)) := by rw [hstep_cancel]
      _ = ((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2) *
          (((certBinom n j : Nat) : Int) * ((certBinom (n + j) j : Nat) : Int)) := by rw [hc1, hc2]; grind
  let m := n - 1
  have hm_eq : m + 1 = n := by omega
  have h3a := certBinom_int_step_j m j
  have h3_sum : m + (j + 1) = n + j := by omega
  have h3c := certBinom_int_step_j (n + j) j
  have h3d := certBinom_int_step_M m j
  rw [hm_eq] at h3d
  have eq3 : (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) * ((aperyHalfTerm m (j + 1) : Nat) : Int) =
      ((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int)) * ((aperyHalfTerm n j : Nat) : Int) := by
    rw [hb_def m (j + 1), hb_def n j, h3_sum]
    have hd_nj : (((n + j : Nat) : Int) - (j : Int)) = (n : Int) := by omega
    rw [hd_nj] at h3c
    have hd_mj : ((m : Int) - (j : Int)) = (n : Int) - 1 - (j : Int) := by omega
    calc (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) *
          (((certBinom m (j + 1) : Nat) : Int) * ((certBinom (n + j) (j + 1) : Nat) : Int))
        = (((j + 1 : Nat) : Int) * ((certBinom m (j + 1) : Nat) : Int)) *
          (((j + 1 : Nat) : Int) * ((certBinom (n + j) (j + 1) : Nat) : Int)) := by grind
      _ = (((m : Int) - (j : Int)) * ((certBinom m j : Nat) : Int)) *
          ((n : Int) * ((certBinom (n + j) j : Nat) : Int)) := by rw [h3a, h3c]
      _ = ((m : Int) - (j : Int)) * ((n : Int) * ((certBinom m j : Nat) : Int)) *
          ((certBinom (n + j) j : Nat) : Int) := by grind
      _ = ((m : Int) - (j : Int)) * ((((n : Int) - (j : Int)) * ((certBinom n j : Nat) : Int))) *
          ((certBinom (n + j) j : Nat) : Int) := by rw [← h3d]
      _ = ((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int)) *
          (((certBinom n j : Nat) : Int) * ((certBinom (n + j) j : Nat) : Int)) := by rw [hd_mj]; grind
  exact ⟨eq1, eq2, eq3⟩

/-- Apéry's cubic recurrence polynomial `P(n) = 34 n^3 + 51 n^2 + 27 n + 5`. -/
def aperyRecPoly (n : Nat) : Int :=
  34 * (n : Int) * (n : Int) * (n : Int) + 51 * (n : Int) * (n : Int) + 27 * (n : Int) + 5

/-- Apéry's integer WZ telescoping certificate `G(n, k)` for `c_{n, k}`. -/
def aperyWZ_G (n : Nat) : Nat → Int
  | 0 => 0
  | j + 1 =>
    4 * (2 * (n : Int) + 1) *
      ((j : Int) * (2 * (j : Int) + 1) - (2 * (n : Int) + 1) * (2 * (n : Int) + 1)) *
      ((aperyTerm n j : Nat) : Int)

/-- Pure 2-variable integer polynomial kernel underlying Apéry's primary WZ certificate. -/
theorem apery_primary_wz_poly_id (ni ji : Int) :
    ((ni + 1) * (ni + 1) * (ni + 1)) *
        (((ni + ji + 1) * (ni + ji + 2)) * ((ni + ji + 1) * (ni + ji + 2))) -
      (34 * ni * ni * ni + 51 * ni * ni + 27 * ni + 5) *
        (((ni - ji) * (ni + ji + 1)) * ((ni - ji) * (ni + ji + 1))) +
      (ni * ni * ni) *
        (((ni - 1 - ji) * (ni - ji)) * ((ni - 1 - ji) * (ni - ji))) =
    4 * (2 * ni + 1) * ((ji + 1) * (2 * (ji + 1) + 1) - (2 * ni + 1) * (2 * ni + 1)) *
        (((ni - ji) * (ni + ji + 1)) * ((ni - ji) * (ni + ji + 1))) -
      (((ji + 1) * (ji + 1)) * ((ji + 1) * (ji + 1))) *
        (4 * (2 * ni + 1) * (ji * (2 * ji + 1) - (2 * ni + 1) * (2 * ni + 1))) := by
  grind

/-- **Exact Integer WZ Creative-Telescoping Identity (`apery_primary_wz_step`)**:
For every `n ≥ 1` and every `k : Nat`,
`(n + 1)^3 c_{n+1, k} - P(n) c_{n, k} + n^3 c_{n-1, k} = G(n, k + 1) - G(n, k)`. -/
theorem apery_primary_wz_step {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    (((n + 1 : Nat) : Int) ^ 3) * ((aperyTerm (n + 1) k : Nat) : Int) -
      aperyRecPoly n * ((aperyTerm n k : Nat) : Int) +
      ((n : Int) ^ 3) * ((aperyTerm (n - 1) k : Nat) : Int) =
    aperyWZ_G n (k + 1) - aperyWZ_G n k := by
  have hpow3 : ∀ z : Int, z ^ 3 = z * z * z := by
    intro z; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  cases k with
  | zero =>
    rw [aperyTerm_zero (n + 1), aperyTerm_zero n, aperyTerm_zero (n - 1), hpow3, hpow3]
    simp only [aperyWZ_G, aperyRecPoly, aperyTerm_zero]
    have hni : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hni]
    grind
  | succ j =>
    rcases aperyHalfTerm_int_reductions hn j with ⟨eq1, eq2, eq3⟩
    let J2 : Int := ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)
    let J4 : Int := J2 * J2
    have hJ4_ne : J4 ≠ 0 := by
      unfold J4 J2
      have hj_pos : (0 : Int) < ((j + 1 : Nat) : Int) := by omega
      intro h0
      have hpos : (0 : Int) < (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) *
          (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) :=
        Int.mul_pos (Int.mul_pos hj_pos hj_pos) (Int.mul_pos hj_pos hj_pos)
      omega
    have hsq_term : ∀ m s : Nat, ((aperyTerm m s : Nat) : Int) =
        ((aperyHalfTerm m s : Nat) : Int) * ((aperyHalfTerm m s : Nat) : Int) :=
      fun _ _ => Int.natCast_mul _ _
    have h1_sq : J4 * ((aperyTerm n (j + 1) : Nat) : Int) =
        (((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1)) *
        (((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1)) *
        ((aperyTerm n j : Nat) : Int) := by
      rw [hsq_term n (j + 1), hsq_term n j]
      calc J4 * (((aperyHalfTerm n (j + 1) : Nat) : Int) * ((aperyHalfTerm n (j + 1) : Nat) : Int))
          = (J2 * ((aperyHalfTerm n (j + 1) : Nat) : Int)) *
            (J2 * ((aperyHalfTerm n (j + 1) : Nat) : Int)) := by unfold J4; grind
        _ = (((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1) * ((aperyHalfTerm n j : Nat) : Int)) *
            (((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1) * ((aperyHalfTerm n j : Nat) : Int)) := by
            rw [eq1]
        _ = _ := by grind
    have h2_sq : J4 * ((aperyTerm (n + 1) (j + 1) : Nat) : Int) =
        (((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2)) *
        (((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2)) *
        ((aperyTerm n j : Nat) : Int) := by
      rw [hsq_term (n + 1) (j + 1), hsq_term n j]
      calc J4 * (((aperyHalfTerm (n + 1) (j + 1) : Nat) : Int) *
                 ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Int))
          = (J2 * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Int)) *
            (J2 * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Int)) := by unfold J4; grind
        _ = (((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2) * ((aperyHalfTerm n j : Nat) : Int)) *
            (((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2) * ((aperyHalfTerm n j : Nat) : Int)) := by
            rw [eq2]
        _ = _ := by grind
    have h3_sq : J4 * ((aperyTerm (n - 1) (j + 1) : Nat) : Int) =
        (((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int))) *
        (((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int))) *
        ((aperyTerm n j : Nat) : Int) := by
      rw [hsq_term (n - 1) (j + 1), hsq_term n j]
      calc J4 * (((aperyHalfTerm (n - 1) (j + 1) : Nat) : Int) *
                 ((aperyHalfTerm (n - 1) (j + 1) : Nat) : Int))
          = (J2 * ((aperyHalfTerm (n - 1) (j + 1) : Nat) : Int)) *
            (J2 * ((aperyHalfTerm (n - 1) (j + 1) : Nat) : Int)) := by unfold J4; grind
        _ = (((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int)) * ((aperyHalfTerm n j : Nat) : Int)) *
            (((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int)) * ((aperyHalfTerm n j : Nat) : Int)) := by
            rw [eq3]
        _ = _ := by grind
    have hj_idx : j + 1 + 1 = j + 2 := rfl
    rw [hj_idx]
    suffices hmul :
        J4 * ((((n + 1 : Nat) : Int) ^ 3) * ((aperyTerm (n + 1) (j + 1) : Nat) : Int) -
          aperyRecPoly n * ((aperyTerm n (j + 1) : Nat) : Int) +
          ((n : Int) ^ 3) * ((aperyTerm (n - 1) (j + 1) : Nat) : Int)) =
        J4 * (aperyWZ_G n (j + 2) - aperyWZ_G n (j + 1)) by
      have hsub0 : J4 * (((((n + 1 : Nat) : Int) ^ 3) * ((aperyTerm (n + 1) (j + 1) : Nat) : Int) -
          aperyRecPoly n * ((aperyTerm n (j + 1) : Nat) : Int) +
          ((n : Int) ^ 3) * ((aperyTerm (n - 1) (j + 1) : Nat) : Int)) -
          (aperyWZ_G n (j + 2) - aperyWZ_G n (j + 1))) = 0 := by
        rw [Int.mul_sub, hmul, Int.sub_self]
      cases Int.mul_eq_zero.mp hsub0 with
      | inl hbad => exact absurd hbad hJ4_ne
      | inr hok => omega
    rw [hpow3, hpow3]
    unfold aperyWZ_G aperyRecPoly
    have hlhs_expand :
        J4 * ((((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) *
            ((aperyTerm (n + 1) (j + 1) : Nat) : Int) -
          (34 * (n : Int) * (n : Int) * (n : Int) + 51 * (n : Int) * (n : Int) + 27 * (n : Int) + 5) *
            ((aperyTerm n (j + 1) : Nat) : Int) +
          ((n : Int) * (n : Int) * (n : Int)) * ((aperyTerm (n - 1) (j + 1) : Nat) : Int)) =
        ((((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) *
            (J4 * ((aperyTerm (n + 1) (j + 1) : Nat) : Int)) -
          (34 * (n : Int) * (n : Int) * (n : Int) + 51 * (n : Int) * (n : Int) + 27 * (n : Int) + 5) *
            (J4 * ((aperyTerm n (j + 1) : Nat) : Int)) +
          ((n : Int) * (n : Int) * (n : Int)) * (J4 * ((aperyTerm (n - 1) (j + 1) : Nat) : Int))) := by
      have hdist : ∀ (J A B C X Y Z : Int),
          J * (A * X - B * Y + C * Z) = A * (J * X) - B * (J * Y) + C * (J * Z) := by
        intros; grind
      exact hdist J4 _ _ _ _ _ _
    have hrhs_expand :
        J4 * (4 * (2 * (n : Int) + 1) *
            (((j + 1 : Nat) : Int) * (2 * ((j + 1 : Nat) : Int) + 1) -
              (2 * (n : Int) + 1) * (2 * (n : Int) + 1)) *
            ((aperyTerm n (j + 1) : Nat) : Int) -
          4 * (2 * (n : Int) + 1) *
            ((j : Int) * (2 * (j : Int) + 1) - (2 * (n : Int) + 1) * (2 * (n : Int) + 1)) *
            ((aperyTerm n j : Nat) : Int)) =
        4 * (2 * (n : Int) + 1) *
          (((j + 1 : Nat) : Int) * (2 * ((j + 1 : Nat) : Int) + 1) -
            (2 * (n : Int) + 1) * (2 * (n : Int) + 1)) *
          (J4 * ((aperyTerm n (j + 1) : Nat) : Int)) -
        J4 * (4 * (2 * (n : Int) + 1) *
          ((j : Int) * (2 * (j : Int) + 1) - (2 * (n : Int) + 1) * (2 * (n : Int) + 1))) *
          ((aperyTerm n j : Nat) : Int) := by
      have hdist : ∀ (J A X B Y : Int),
          J * (A * X - B * Y) = A * (J * X) - (J * B) * Y := by
        intros; grind
      exact hdist J4 _ _ _ _
    rw [hlhs_expand, hrhs_expand, h1_sq, h2_sq, h3_sq]
    unfold J4 J2
    have hni : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    have hji : (((j + 1 : Nat) : Int)) = (j : Int) + 1 := by omega
    rw [hni, hji]
    have hpoly := apery_primary_wz_poly_id (n : Int) (j : Int)
    have hfactor : ∀ (A B C D E F G H T : Int),
        A * (B * T) - C * (D * T) + E * (F * T) = (A * B - C * D + E * F) * T ∧
        G * (D * T) - H * T = (G * D - H) * T := by
      intro A B C D E F G H T
      exact ⟨by grind, by grind⟩
    rcases hfactor
      (((n : Int) + 1) * ((n : Int) + 1) * ((n : Int) + 1))
      ((((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2)) *
        (((n : Int) + (j : Int) + 1) * ((n : Int) + (j : Int) + 2)))
      (34 * (n : Int) * (n : Int) * (n : Int) + 51 * (n : Int) * (n : Int) + 27 * (n : Int) + 5)
      ((((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1)) *
        (((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1)))
      ((n : Int) * (n : Int) * (n : Int))
      ((((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int))) *
        (((n : Int) - 1 - (j : Int)) * ((n : Int) - (j : Int))))
      (4 * (2 * (n : Int) + 1) *
        (((j : Int) + 1) * (2 * ((j : Int) + 1) + 1) - (2 * (n : Int) + 1) * (2 * (n : Int) + 1)))
      ((((j : Int) + 1) * ((j : Int) + 1)) * (((j : Int) + 1) * ((j : Int) + 1)) *
        (4 * (2 * (n : Int) + 1) *
          ((j : Int) * (2 * (j : Int) + 1) - (2 * (n : Int) + 1) * (2 * (n : Int) + 1))))
      ((aperyTerm n j : Nat) : Int) with ⟨hfL, hfR⟩
    rw [hfL, hfR, hpoly]

/-- Cast of `aperyNatSum` to `Int` equals `intFinSum` of cast values. -/
theorem aperyNatSum_cast_int (m : Nat) (f : Nat → Nat) :
    ((aperyNatSum m f : Nat) : Int) = intFinSum m (fun k => ((f k : Nat) : Int)) := by
  induction m with
  | zero => rfl
  | succ s ih =>
    simp only [aperyNatSum, intFinSum_succ, Int.natCast_add, ih]

/-- Telescoping sum `intFinSum m (fun k => g (k + 1) - g k) = g m - g 0`. -/
theorem intFinSum_telescope (m : Nat) (g : Nat → Int) :
    intFinSum m (fun k => g (k + 1) - g k) = g m - g 0 := by
  induction m with
  | zero => simp [intFinSum]
  | succ s ih =>
    rw [intFinSum_succ, ih]
    omega

/-- **Apéry Primary 3-Term Recurrence (`aperyB_recurrence`)**:
For every `n ≥ 1`,
`(n + 1)^3 b_{n+1} - (34 n^3 + 51 n^2 + 27 n + 5) b_n + n^3 b_{n-1} = 0`. -/
theorem aperyB_recurrence {n : Nat} (hn : 1 ≤ n) :
    (((n + 1 : Nat) : Int) ^ 3) * ((aperyB (n + 1) : Nat) : Int) -
      aperyRecPoly n * ((aperyB n : Nat) : Int) +
      ((n : Int) ^ 3) * ((aperyB (n - 1) : Nat) : Int) = 0 := by
  have hterm_zero : ∀ m k : Nat, m < k → aperyTerm m k = 0 := by
    intro m k hmk
    unfold aperyTerm aperyHalfTerm
    rw [certBinom_of_gt m k hmk]
    simp
  have hext : ∀ m d : Nat, aperyNatSum (m + 1 + d) (fun k => aperyTerm m k) = aperyB m := by
    intro m d
    induction d with
    | zero => rfl
    | succ s ih =>
      have hs : (m + 1) + (s + 1) = ((m + 1) + s) + 1 := by omega
      rw [hs]
      simp only [aperyNatSum]
      rw [ih, hterm_zero m ((m + 1) + s) (by omega), Nat.add_zero]
  have he1 : aperyB (n + 1) = aperyNatSum (n + 2) (fun k => aperyTerm (n + 1) k) :=
    (hext (n + 1) 0).symm
  have he2 : aperyB n = aperyNatSum (n + 2) (fun k => aperyTerm n k) := by
    have h := (hext n 1).symm
    have hs : n + 1 + 1 = n + 2 := rfl
    rw [hs] at h; exact h
  have he3 : aperyB (n - 1) = aperyNatSum (n + 2) (fun k => aperyTerm (n - 1) k) := by
    have h := (hext (n - 1) 2).symm
    have hs : (n - 1) + 1 + 2 = n + 2 := by omega
    rw [hs] at h; exact h
  rw [he1, he2, he3, aperyNatSum_cast_int, aperyNatSum_cast_int, aperyNatSum_cast_int]
  have hsub_sum : ∀ (L : Nat) (f g : Nat → Int),
      intFinSum L f - intFinSum L g = intFinSum L (fun k => f k - g k) := by
    intro L f g
    induction L with
    | zero => rfl
    | succ s ih => simp only [intFinSum_succ, ← ih]; omega
  rw [← intFinSum_const_mul, ← intFinSum_const_mul, ← intFinSum_const_mul, hsub_sum, ← intFinSum_add]
  have hcong : intFinSum (n + 2) (fun k =>
      (((n + 1 : Nat) : Int) ^ 3) * ((aperyTerm (n + 1) k : Nat) : Int) -
        aperyRecPoly n * ((aperyTerm n k : Nat) : Int) +
        ((n : Int) ^ 3) * ((aperyTerm (n - 1) k : Nat) : Int)) =
      intFinSum (n + 2) (fun k => aperyWZ_G n (k + 1) - aperyWZ_G n k) :=
    intFinSum_congr (n + 2) (fun k _ => apery_primary_wz_step hn k)
  rw [hcong, intFinSum_telescope (n + 2) (aperyWZ_G n)]
  have hG0 : aperyWZ_G n 0 = 0 := rfl
  have hG_top : aperyWZ_G n (n + 2) = 0 := by
    simp only [aperyWZ_G, hterm_zero n (n + 1) (Nat.lt_succ_self n)]
    omega
  rw [hG_top, hG0]
  rfl

/-- Uniform global growth `5 * aperyB n ≤ aperyB (n + 1)` for all `n : Nat`. -/
theorem aperyB_ge_five : ∀ n : Nat, 5 * aperyB n ≤ aperyB (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := aperyB_ge_five n
    have hrec := aperyB_recurrence (n := n + 1) (Nat.succ_pos n)
    have hm1 : n + 1 - 1 = n := rfl
    rw [hm1] at hrec
    have hpoly_ge : 25 * (((n + 2 : Nat) : Int) ^ 3) ≤
        5 * aperyRecPoly (n + 1) - (((n + 1 : Nat) : Int) ^ 3) := by
      unfold aperyRecPoly
      have hp3 : ∀ z : Int, z ^ 3 = z * z * z := by
        intro z; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hp3, hp3]
      have hn1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
      have hn2 : (((n + 2 : Nat) : Int)) = (n : Int) + 2 := by omega
      rw [hn1, hn2]
      have hexp : (5 * (34 * ((n : Int) + 1) * ((n : Int) + 1) * ((n : Int) + 1) +
            51 * ((n : Int) + 1) * ((n : Int) + 1) + 27 * ((n : Int) + 1) + 5) -
          (((n : Int) + 1) * ((n : Int) + 1) * ((n : Int) + 1))) -
          25 * (((n : Int) + 2) * ((n : Int) + 2) * ((n : Int) + 2)) =
          144 * (n : Int) * (n : Int) * (n : Int) + 612 * (n : Int) * (n : Int) +
            852 * (n : Int) + 384 := by grind
      have hnn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
      have hterm1 : (0 : Int) ≤ 144 * (n : Int) * (n : Int) * (n : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hnn) hnn) hnn
      have hterm2 : (0 : Int) ≤ 612 * (n : Int) * (n : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) hnn) hnn
      have hpos_rhs : (0 : Int) ≤ 144 * (n : Int) * (n : Int) * (n : Int) +
          612 * (n : Int) * (n : Int) + 852 * (n : Int) + 384 := by omega
      rw [← hexp] at hpos_rhs
      omega
    have ih_int : (5 : Int) * ((aperyB n : Nat) : Int) ≤ ((aperyB (n + 1) : Nat) : Int) := by
      have h := Int.ofNat_le.mpr ih
      rw [Int.natCast_mul] at h; exact h
    have hc1_nn : (0 : Int) ≤ (((n + 1 : Nat) : Int) ^ 3) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hp : (0 : Int) ≤ ((n + 1 : Nat) : Int) := Int.natCast_nonneg _
      exact Int.mul_nonneg (Int.mul_nonneg hp hp) hp
    have hstep1 : (((n + 1 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB n : Nat) : Int)) ≤
        (((n + 1 : Nat) : Int) ^ 3) * ((aperyB (n + 1) : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left ih_int hc1_nn
    have hstep2 : (25 * (((n + 2 : Nat) : Int) ^ 3)) * ((aperyB (n + 1) : Nat) : Int) ≤
        (5 * aperyRecPoly (n + 1) - (((n + 1 : Nat) : Int) ^ 3)) *
          ((aperyB (n + 1) : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hpoly_ge (Int.natCast_nonneg _)
    have hc2_pos : (0 : Int) < (((n + 2 : Nat) : Int) ^ 3) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hp : (0 : Int) < ((n + 2 : Nat) : Int) := by omega
      exact Int.mul_pos (Int.mul_pos hp hp) hp
    have hidx_n2 : n + 1 + 1 = n + 2 := rfl
    rw [hidx_n2] at hrec
    have h5rec : (5 : Int) * ((((n + 2 : Nat) : Int) ^ 3) * ((aperyB (n + 2) : Nat) : Int)) =
        5 * aperyRecPoly (n + 1) * ((aperyB (n + 1) : Nat) : Int) -
        (((n + 1 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB n : Nat) : Int)) := by
      have hr : (((n + 2 : Nat) : Int) ^ 3) * ((aperyB (n + 2) : Nat) : Int) =
          aperyRecPoly (n + 1) * ((aperyB (n + 1) : Nat) : Int) -
          (((n + 1 : Nat) : Int) ^ 3) * ((aperyB n : Nat) : Int) := by omega
      rw [hr]; grind
    have hstep2' : (5 : Int) * ((((n + 2 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB (n + 1) : Nat) : Int))) ≤
        5 * aperyRecPoly (n + 1) * ((aperyB (n + 1) : Nat) : Int) -
          (((n + 1 : Nat) : Int) ^ 3) * ((aperyB (n + 1) : Nat) : Int) := by
      have hl : (25 * (((n + 2 : Nat) : Int) ^ 3)) * ((aperyB (n + 1) : Nat) : Int) =
          (5 : Int) * ((((n + 2 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB (n + 1) : Nat) : Int))) := by grind
      have hr : (5 * aperyRecPoly (n + 1) - (((n + 1 : Nat) : Int) ^ 3)) * ((aperyB (n + 1) : Nat) : Int) =
          5 * aperyRecPoly (n + 1) * ((aperyB (n + 1) : Nat) : Int) -
            (((n + 1 : Nat) : Int) ^ 3) * ((aperyB (n + 1) : Nat) : Int) := by grind
      rw [← hl, ← hr]
      exact hstep2
    have hdiv5 : (5 : Int) * ((((n + 2 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB (n + 1) : Nat) : Int))) ≤
        (5 : Int) * ((((n + 2 : Nat) : Int) ^ 3) * ((aperyB (n + 2) : Nat) : Int)) := by
      omega
    have hmul_ge : (((n + 2 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB (n + 1) : Nat) : Int)) ≤
        (((n + 2 : Nat) : Int) ^ 3) * ((aperyB (n + 2) : Nat) : Int) := by omega
    have hint : (5 : Int) * ((aperyB (n + 1) : Nat) : Int) ≤ ((aperyB (n + 2) : Nat) : Int) := by
      by_cases hle : (5 : Int) * ((aperyB (n + 1) : Nat) : Int) ≤ ((aperyB (n + 2) : Nat) : Int)
      · exact hle
      · exfalso
        have hgt : (0 : Int) < (5 : Int) * ((aperyB (n + 1) : Nat) : Int) - ((aperyB (n + 2) : Nat) : Int) := by omega
        have hp := Int.mul_pos hc2_pos hgt
        have hsub : (((n + 2 : Nat) : Int) ^ 3) *
            ((5 : Int) * ((aperyB (n + 1) : Nat) : Int) - ((aperyB (n + 2) : Nat) : Int)) ≤ 0 := by
          have hd : (((n + 2 : Nat) : Int) ^ 3) *
              ((5 : Int) * ((aperyB (n + 1) : Nat) : Int) - ((aperyB (n + 2) : Nat) : Int)) =
            (((n + 2 : Nat) : Int) ^ 3) * ((5 : Int) * ((aperyB (n + 1) : Nat) : Int)) -
              (((n + 2 : Nat) : Int) ^ 3) * ((aperyB (n + 2) : Nat) : Int) := by grind
          omega
        omega
    have hnat_cast : ((5 * aperyB (n + 1) : Nat) : Int) ≤ ((aperyB (n + 2) : Nat) : Int) := by
      rw [Int.natCast_mul]; exact hint
    exact Int.ofNat_le.mp hnat_cast

/-- High-rate asymptotic growth `30 * aperyB n ≤ aperyB (n + 1)` for all `n ≥ 12`
(beating Sylvester–Hanson's base `29 < 30 < (√2 + 1)^4 ≈ 33.97056`). -/
theorem aperyB_ge_thirty :
    ∀ n : Nat, 12 ≤ n → 30 * aperyB n ≤ aperyB (n + 1) := by
  intro n hn
  let d := n - 12
  have hn_eq : n = 12 + d := by omega
  rw [hn_eq]
  induction d with
  | zero => decide
  | succ s ih =>
    let m := 12 + s
    have hrec := aperyB_recurrence (n := m + 1) (by unfold m; omega)
    have hm1 : m + 1 - 1 = m := rfl
    have hm2_idx : m + 1 + 1 = m + 2 := rfl
    rw [hm1, hm2_idx] at hrec
    have ih_int : (30 : Int) * ((aperyB m : Nat) : Int) ≤ ((aperyB (m + 1) : Nat) : Int) := by
      have h := Int.ofNat_le.mpr ih
      rw [Int.natCast_mul] at h; exact h
    have hpoly_ge : 900 * (((m + 2 : Nat) : Int) ^ 3) ≤
        30 * aperyRecPoly (m + 1) - (((m + 1 : Nat) : Int) ^ 3) := by
      unfold aperyRecPoly
      have hp3 : ∀ z : Int, z ^ 3 = z * z * z := by
        intro z; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hp3, hp3]
      have hm1_eq : (((m + 1 : Nat) : Int)) = (s : Int) + 13 := by unfold m; omega
      have hm2_eq : (((m + 2 : Nat) : Int)) = (s : Int) + 14 := by unfold m; omega
      rw [hm1_eq, hm2_eq]
      have hexp : (30 * (34 * ((s : Int) + 13) * ((s : Int) + 13) * ((s : Int) + 13) +
            51 * ((s : Int) + 13) * ((s : Int) + 13) + 27 * ((s : Int) + 13) + 5) -
          (((s : Int) + 13) * ((s : Int) + 13) * ((s : Int) + 13))) -
          900 * (((s : Int) + 14) * ((s : Int) + 14) * ((s : Int) + 14)) =
          119 * (s : Int) * (s : Int) * (s : Int) + 3471 * (s : Int) * (s : Int) +
            28023 * (s : Int) + 38393 := by grind
      have hr_nn : (0 : Int) ≤ (s : Int) := Int.natCast_nonneg s
      have ht1 : (0 : Int) ≤ 119 * (s : Int) * (s : Int) * (s : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hr_nn) hr_nn) hr_nn
      have ht2 : (0 : Int) ≤ 3471 * (s : Int) * (s : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) hr_nn) hr_nn
      have hpos_rhs : (0 : Int) ≤ 119 * (s : Int) * (s : Int) * (s : Int) +
          3471 * (s : Int) * (s : Int) + 28023 * (s : Int) + 38393 := by omega
      rw [← hexp] at hpos_rhs
      omega
    have hc1_nn : (0 : Int) ≤ (((m + 1 : Nat) : Int) ^ 3) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hp : (0 : Int) ≤ ((m + 1 : Nat) : Int) := Int.natCast_nonneg _
      exact Int.mul_nonneg (Int.mul_nonneg hp hp) hp
    have hstep1 : (((m + 1 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB m : Nat) : Int)) ≤
        (((m + 1 : Nat) : Int) ^ 3) * ((aperyB (m + 1) : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left ih_int hc1_nn
    have hstep2 : (900 * (((m + 2 : Nat) : Int) ^ 3)) * ((aperyB (m + 1) : Nat) : Int) ≤
        (30 * aperyRecPoly (m + 1) - (((m + 1 : Nat) : Int) ^ 3)) *
          ((aperyB (m + 1) : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hpoly_ge (Int.natCast_nonneg _)
    have hc2_pos : (0 : Int) < (((m + 2 : Nat) : Int) ^ 3) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hp : (0 : Int) < ((m + 2 : Nat) : Int) := by omega
      exact Int.mul_pos (Int.mul_pos hp hp) hp
    have h30rec : (30 : Int) * ((((m + 2 : Nat) : Int) ^ 3) * ((aperyB (m + 2) : Nat) : Int)) =
        30 * aperyRecPoly (m + 1) * ((aperyB (m + 1) : Nat) : Int) -
        (((m + 1 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB m : Nat) : Int)) := by
      have hr : (((m + 2 : Nat) : Int) ^ 3) * ((aperyB (m + 2) : Nat) : Int) =
          aperyRecPoly (m + 1) * ((aperyB (m + 1) : Nat) : Int) -
          (((m + 1 : Nat) : Int) ^ 3) * ((aperyB m : Nat) : Int) := by omega
      rw [hr]; grind
    have hstep2' : (30 : Int) * ((((m + 2 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB (m + 1) : Nat) : Int))) ≤
        30 * aperyRecPoly (m + 1) * ((aperyB (m + 1) : Nat) : Int) -
          (((m + 1 : Nat) : Int) ^ 3) * ((aperyB (m + 1) : Nat) : Int) := by
      have hl : (900 * (((m + 2 : Nat) : Int) ^ 3)) * ((aperyB (m + 1) : Nat) : Int) =
          (30 : Int) * ((((m + 2 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB (m + 1) : Nat) : Int))) := by grind
      have hr : (30 * aperyRecPoly (m + 1) - (((m + 1 : Nat) : Int) ^ 3)) * ((aperyB (m + 1) : Nat) : Int) =
          30 * aperyRecPoly (m + 1) * ((aperyB (m + 1) : Nat) : Int) -
            (((m + 1 : Nat) : Int) ^ 3) * ((aperyB (m + 1) : Nat) : Int) := by grind
      rw [← hl, ← hr]
      exact hstep2
    have h900 : (30 : Int) * ((((m + 2 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB (m + 1) : Nat) : Int))) ≤
        (30 : Int) * ((((m + 2 : Nat) : Int) ^ 3) * ((aperyB (m + 2) : Nat) : Int)) := by
      omega
    have hmul_ge : (((m + 2 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB (m + 1) : Nat) : Int)) ≤
        (((m + 2 : Nat) : Int) ^ 3) * ((aperyB (m + 2) : Nat) : Int) := by omega
    have hint : (30 : Int) * ((aperyB (m + 1) : Nat) : Int) ≤ ((aperyB (m + 2) : Nat) : Int) := by
      by_cases hle : (30 : Int) * ((aperyB (m + 1) : Nat) : Int) ≤ ((aperyB (m + 2) : Nat) : Int)
      · exact hle
      · exfalso
        have hgt : (0 : Int) < (30 : Int) * ((aperyB (m + 1) : Nat) : Int) - ((aperyB (m + 2) : Nat) : Int) := by omega
        have hp := Int.mul_pos hc2_pos hgt
        have hsub : (((m + 2 : Nat) : Int) ^ 3) *
            ((30 : Int) * ((aperyB (m + 1) : Nat) : Int) - ((aperyB (m + 2) : Nat) : Int)) ≤ 0 := by
          have hd : (((m + 2 : Nat) : Int) ^ 3) *
              ((30 : Int) * ((aperyB (m + 1) : Nat) : Int) - ((aperyB (m + 2) : Nat) : Int)) =
            (((m + 2 : Nat) : Int) ^ 3) * ((30 : Int) * ((aperyB (m + 1) : Nat) : Int)) -
              (((m + 2 : Nat) : Int) ^ 3) * ((aperyB (m + 2) : Nat) : Int) := by grind
          omega
        omega
    have hnat_cast : ((30 * aperyB (m + 1) : Nat) : Int) ≤ ((aperyB (m + 2) : Nat) : Int) := by
      rw [Int.natCast_mul]; exact hint
    have hnat_m : 30 * aperyB (m + 1) ≤ aperyB (m + 2) := Int.ofNat_le.mp hnat_cast
    have hidx1 : 12 + (s + 1) = m + 1 := by unfold m; omega
    rw [hidx1]
    exact hnat_m

/-- Iterated exponential lower bound `30 ^ (n - 12) ≤ aperyB n` for all `n ≥ 12`. -/
theorem aperyB_ge_pow30 {n : Nat} (hn : 12 ≤ n) :
    30 ^ (n - 12) ≤ aperyB n := by
  let d := n - 12
  have hn_eq : n = 12 + d := by omega
  have hd_eq : n - 12 = d := rfl
  rw [hd_eq, hn_eq]
  induction d with
  | zero =>
    simp only [Nat.pow_zero, Nat.add_zero]
    exact aperyB_pos 12
  | succ s ih =>
    have hs : 12 + (s + 1) = (12 + s) + 1 := by omega
    rw [hs, Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 30 ih) (aperyB_ge_thirty (12 + s) (by omega))

/-- Partial harmonic sum `H_3(n) = ∑_{m=1}^n 1 / m^3`. -/
def zeta3Partial (n : Nat) : Rat :=
  finSum n (fun j => (1 : Rat) / ((((j + 1) ^ 3 : Nat) : Rat)))

/-- Telescoping tail bound `0 ≤ zeta3Partial M - zeta3Partial N ≤ 1 / N` for `1 ≤ N ≤ M`. -/
theorem zeta3Partial_tail_bound {N M : Nat} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (0 : Rat) ≤ zeta3Partial M - zeta3Partial N ∧
    zeta3Partial M - zeta3Partial N ≤ (1 : Rat) / ((N : Nat) : Rat) := by
  let d := M - N
  have hM_eq : M = N + d := by omega
  rw [hM_eq]
  suffices hstrong : ∀ s : Nat,
      (0 : Rat) ≤ zeta3Partial (N + s) - zeta3Partial N ∧
      zeta3Partial (N + s) - zeta3Partial N ≤
        (1 : Rat) / ((N : Nat) : Rat) - (1 : Rat) / (((N + s : Nat) : Rat)) by
    rcases hstrong d with ⟨h1, h2⟩
    have hpos : (0 : Rat) < (1 : Rat) / (((N + d : Nat) : Rat)) := by
      rw [Rat.div_def]
      exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (by omega)))
    exact ⟨h1, by grind⟩
  intro s
  induction s with
  | zero =>
    simp only [Nat.add_zero]
    refine ⟨by grind, by grind⟩
  | succ r ih =>
    rcases ih with ⟨ih1, ih2⟩
    let K := N + r
    have hK1 : 1 ≤ K := by unfold K; omega
    have hstep_eq : zeta3Partial (N + (r + 1)) =
        zeta3Partial K + (1 : Rat) / ((((K + 1) ^ 3 : Nat) : Rat)) := by
      have hs : N + (r + 1) = K + 1 := by unfold K; omega
      rw [hs]
      unfold zeta3Partial
      exact finSum_succ K _
    have hK_pos : (0 : Rat) < ((K : Nat) : Rat) := rat_natCast_pos hK1
    have hK1_pos : (0 : Rat) < ((K + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos K)
    have hK3_pos : (0 : Rat) < ((((K + 1) ^ 3 : Nat) : Rat)) :=
      rat_natCast_pos (Nat.pow_pos (Nat.succ_pos K))
    have hterm_pos : (0 : Rat) < (1 : Rat) / ((((K + 1) ^ 3 : Nat) : Rat)) := by
      rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos hK3_pos)
    have hnat_le : K * (K + 1) ≤ (K + 1) ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : K ≤ (K + 1) * (K + 1) := by
        calc K ≤ K + 1 := Nat.le_succ K
          _ ≤ (K + 1) * (K + 1) := by
            have := Nat.mul_le_mul_left (K + 1) (Nat.succ_pos K)
            rw [Nat.mul_one] at this; exact this
      exact Nat.mul_le_mul_right (K + 1) h1
    have hterm_le : (1 : Rat) / ((((K + 1) ^ 3 : Nat) : Rat)) ≤
        (1 : Rat) / ((K : Nat) : Rat) - (1 : Rat) / ((K + 1 : Nat) : Rat) := by
      have hdiff_eq : (1 : Rat) / ((K : Nat) : Rat) - (1 : Rat) / ((K + 1 : Nat) : Rat) =
          (1 : Rat) / (((K * (K + 1) : Nat) : Rat)) := by
        rw [Rat.natCast_mul]
        simp only [Rat.div_def]
        rw [rat_inv_mul_distrib (rat_ne_zero_of_pos hK_pos) (rat_ne_zero_of_pos hK1_pos)
              (rat_ne_zero_of_pos (rat_mul_pos hK_pos hK1_pos))]
        have hcK := Rat.mul_inv_cancel ((K : Nat) : Rat) (rat_ne_zero_of_pos hK_pos)
        have hcK1 := Rat.mul_inv_cancel ((K + 1 : Nat) : Rat) (rat_ne_zero_of_pos hK1_pos)
        have hc_add : ((K + 1 : Nat) : Rat) = ((K : Nat) : Rat) + 1 := by
          rw [Rat.natCast_add]; rfl
        calc 1 * (((K : Nat) : Rat))⁻¹ - 1 * (((K + 1 : Nat) : Rat))⁻¹
            = (((K + 1 : Nat) : Rat) * (((K + 1 : Nat) : Rat))⁻¹) * (((K : Nat) : Rat))⁻¹ -
              (((K : Nat) : Rat) * (((K : Nat) : Rat))⁻¹) * (((K + 1 : Nat) : Rat))⁻¹ := by
              rw [hcK1, hcK]
          _ = (((K + 1 : Nat) : Rat) - ((K : Nat) : Rat)) *
              ((((K : Nat) : Rat))⁻¹ * (((K + 1 : Nat) : Rat))⁻¹) := by grind
          _ = 1 * ((((K : Nat) : Rat))⁻¹ * (((K + 1 : Nat) : Rat))⁻¹) := by rw [hc_add]; grind
      rw [hdiff_eq]
      apply rat_div_le_of_le_mul hK3_pos
      rw [Rat.div_def]
      have hKK1_pos : (0 : Rat) < ((K * (K + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.mul_pos hK1 (Nat.succ_pos K))
      have hm := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hnat_le)
        (show (0 : Rat) ≤ 1 * (((K * (K + 1) : Nat) : Rat))⁻¹ by
          have := rat_inv_pos hKK1_pos; grind)
      have hcan : 1 * (((K * (K + 1) : Nat) : Rat))⁻¹ * ((K * (K + 1) : Nat) : Rat) = 1 := by
        rw [Rat.one_mul, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hKK1_pos)]
      rw [hcan] at hm
      exact hm
    rw [hstep_eq]
    have hidx : N + (r + 1) = K + 1 := by unfold K; omega
    rw [hidx]
    exact ⟨by grind, by grind⟩

/-- Constructive `CauchyReal` representing Apéry's constant `ζ(3) = ∑_{m=1}^∞ 1 / m^3`. -/
def zeta3Cauchy : CauchyReal where
  seq := fun k => zeta3Partial (k + 1)
  is_cauchy := fun m n => by
    have hm_pos : (0 : Rat) < (1 : Rat) / ((m + 1 : Nat) : Rat) := by
      rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (Nat.succ_pos m)))
    have hn_pos : (0 : Rat) < (1 : Rat) / ((n + 1 : Nat) : Rat) := by
      rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (Nat.succ_pos n)))
    by_cases hmn : m ≤ n
    · rcases zeta3Partial_tail_bound (Nat.succ_pos m) (Nat.succ_le_succ hmn) with ⟨hlo, hhi⟩
      have hneg : zeta3Partial (m + 1) - zeta3Partial (n + 1) =
          -(zeta3Partial (n + 1) - zeta3Partial (m + 1)) := by grind
      rw [hneg, ratAbs_neg, ratAbs_of_nonneg hlo]
      grind
    · rcases zeta3Partial_tail_bound (Nat.succ_pos n) (Nat.succ_le_succ (by omega : n ≤ m)) with ⟨hlo, hhi⟩
      rw [ratAbs_of_nonneg hlo]
      grind

/-- Apéry's secondary inner factor `u_{n, k} = H_3(n) + ∑_{m=1}^{min(k, n)} (-1)^(m-1) / (2 m^3 B_{n, m})`. -/
def aperyU (n k : Nat) : Rat :=
  zeta3Partial n +
    finSum (min k n) (fun j =>
      ((altSign j : Int) : Rat) /
        (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))

/-- Apéry's secondary rational sequence `a_n = ∑_{k=0}^n c_{n, k} u_{n, k}`. -/
def aperyA (n : Nat) : Rat :=
  finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat) * aperyU n k)

/-- **Apéry's `2 * lcm(1..n)^3 * a_n ∈ ℤ` Integrality Theorem (`apery_two_lcm_cube_integrality`)**:
For every `n : Nat`, there exists an exact integer `P : Int` such that
`(2 * (lcmUpTo n)^3) * a_n = P`. -/
theorem apery_two_lcm_cube_integrality (n : Nat) :
    ∃ P : Int, (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * aperyA n = (P : Rat) := by
  have hfinSum_int : ∀ (M : Nat) (f : Nat → Rat),
      (∀ i, i < M → ∃ z : Int, f i = (z : Rat)) →
      ∃ Z : Int, finSum M f = (Z : Rat) := by
    intro M f hf
    induction M with
    | zero => exact ⟨0, rfl⟩
    | succ s ih =>
      rcases ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) with ⟨Z₁, hZ₁⟩
      rcases hf s (Nat.lt_succ_self s) with ⟨Z₂, hZ₂⟩
      refine ⟨Z₁ + Z₂, ?_⟩
      rw [finSum_succ, hZ₁, hZ₂, Rat.intCast_add]
  unfold aperyA
  rw [← finSum_const_mul]
  refine hfinSum_int (n + 1) _ ?_
  intro k hk_lt
  have hkn : k ≤ n := by omega
  unfold aperyU zeta3Partial
  have hdist : (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) *
      (((aperyTerm n k : Nat) : Rat) *
        (finSum n (fun j => (1 : Rat) / ((((j + 1) ^ 3 : Nat) : Rat))) +
         finSum (min k n) (fun j =>
           ((altSign j : Int) : Rat) /
             (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat))))) =
      finSum n (fun j =>
        (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
          ((1 : Rat) / ((((j + 1) ^ 3 : Nat) : Rat)))) +
      finSum (min k n) (fun j =>
        (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
          (((altSign j : Int) : Rat) /
            (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))) := by
    have hm1 := finSum_const_mul n (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat) * ((aperyTerm n k : Nat) : Rat))
      (fun j => (1 : Rat) / ((((j + 1) ^ 3 : Nat) : Rat)))
    have hm2 := finSum_const_mul (min k n)
      (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat) * ((aperyTerm n k : Nat) : Rat))
      (fun j => ((altSign j : Int) : Rat) /
        (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))
    rw [hm1, hm2]
    grind
  rw [hdist]
  have hpart1 : ∃ Z₁ : Int,
      finSum n (fun j =>
        (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
          ((1 : Rat) / ((((j + 1) ^ 3 : Nat) : Rat)))) = (Z₁ : Rat) := by
    refine hfinSum_int n _ ?_
    intro j hj
    let m := j + 1
    have hd_single : m ∣ lcmUpTo n := dvd_lcmUpTo (Nat.succ_pos j) (by omega)
    have hm_dvd : m ^ 3 ∣ (lcmUpTo n) ^ 3 := by
      have hp : ∀ u : Nat, u ^ 3 = u * u * u := fun u => by simp [Nat.pow_succ, Nat.pow_zero]
      rw [hp m, hp (lcmUpTo n)]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hd_single hd_single) hd_single
    rcases hm_dvd with ⟨q, hq⟩
    refine ⟨((2 * q * aperyTerm n k : Nat) : Int), ?_⟩
    have hm3_pos : (0 : Rat) < (((m ^ 3 : Nat) : Rat)) :=
      rat_natCast_pos (Nat.pow_pos (Nat.succ_pos j))
    have hcan := Rat.mul_inv_cancel (((m ^ 3 : Nat) : Rat)) (rat_ne_zero_of_pos hm3_pos)
    have hnum_eq : 2 * (lcmUpTo n) ^ 3 = (2 * q) * m ^ 3 := by rw [hq]; grind
    change (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
        ((1 : Rat) / (((m ^ 3 : Nat) : Rat))) = (((2 * q * aperyTerm n k : Nat) : Int) : Rat)
    rw [hnum_eq, Rat.natCast_mul (2 * q) (m ^ 3), Rat.div_def]
    have hcast_eq : ((((2 * q * aperyTerm n k : Nat) : Int) : Rat)) =
        ((2 * q : Nat) : Rat) * ((aperyTerm n k : Nat) : Rat) := by
      change (((2 * q * aperyTerm n k : Nat) : Rat)) = _
      exact Rat.natCast_mul _ _
    rw [hcast_eq]
    calc (((2 * q : Nat) : Rat) * ((m ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
          (1 * (((m ^ 3 : Nat) : Rat))⁻¹)
        = ((2 * q : Nat) : Rat) * ((aperyTerm n k : Nat) : Rat) *
          (((m ^ 3 : Nat) : Rat) * (((m ^ 3 : Nat) : Rat))⁻¹) := by grind
      _ = ((2 * q : Nat) : Rat) * ((aperyTerm n k : Nat) : Rat) := by rw [hcan]; grind
  have hmin_eq : min k n = k := nat_min_eq_left hkn
  rw [hmin_eq]
  have hpart2 : ∃ Z₂ : Int,
      finSum k (fun j =>
        (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
          (((altSign j : Int) : Rat) /
            (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))) = (Z₂ : Rat) := by
    refine hfinSum_int k _ ?_
    intro j hj
    let m := j + 1
    have hm1 : 1 ≤ m := Nat.succ_pos j
    have hmk : m ≤ k := by omega
    have hsub1 : certBinom n k * certBinom k m = certBinom n m * certBinom (n - m) (k - m) :=
      certBinom_mul_certBinom hmk hkn
    have hsub2 : certBinom (n + k) k * certBinom k m =
        certBinom (n + m) m * certBinom (n + k) (k - m) := by
      have ht := certBinom_mul_certBinom (m := n) (k := n + m) (N := n + k) (by omega) (by omega)
      have hsym1 : certBinom (n + k) n = certBinom (n + k) k := certBinom_symm n k
      have hsym2 : certBinom (n + m) n = certBinom (n + m) m := certBinom_symm n m
      have hsym3 : certBinom (n + k) (n + m) = certBinom (n + k) (k - m) := by
        have hsum : (n + m) + (k - m) = n + k := by omega
        have hs := certBinom_symm (n + m) (k - m)
        rw [hsum] at hs; exact hs
      have hd1 : (n + k) - n = k := by omega
      have hd2 : (n + m) - n = m := by omega
      rw [hd1, hd2, hsym1, hsym2, hsym3] at ht
      grind
    have hB_rel : aperyTerm n k * (certBinom k m) ^ 2 =
        aperyHalfTerm n m *
          (aperyHalfTerm n k * certBinom (n - m) (k - m) * certBinom (n + k) (k - m)) := by
      unfold aperyTerm aperyHalfTerm
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc (certBinom n k * certBinom (n + k) k) *
            (certBinom n k * certBinom (n + k) k) * (certBinom k m * certBinom k m)
          = (certBinom n k * certBinom (n + k) k) *
            (certBinom n k * certBinom k m) * (certBinom (n + k) k * certBinom k m) := by grind
        _ = (certBinom n k * certBinom (n + k) k) *
            (certBinom n m * certBinom (n - m) (k - m)) *
            (certBinom (n + m) m * certBinom (n + k) (k - m)) := by rw [hsub1, hsub2]
        _ = _ := by grind
    rcases cube_mul_sq_certBinom_dvd_lcmUpTo_cube hm1 hmk hkn with ⟨q, hq⟩
    let Q_nat := q * (aperyHalfTerm n k * certBinom (n - m) (k - m) * certBinom (n + k) (k - m))
    refine ⟨altSign j * (Q_nat : Int), ?_⟩
    have hckm_pos : 0 < (certBinom k m) ^ 2 := Nat.pow_pos (certBinom_pos hmk)
    have hnat_id : (2 * m ^ 3 * aperyHalfTerm n m) * Q_nat = 2 * (lcmUpTo n) ^ 3 * aperyTerm n k := by
      apply Nat.eq_of_mul_eq_mul_right hckm_pos
      calc (2 * m ^ 3 * aperyHalfTerm n m) * Q_nat * (certBinom k m) ^ 2
          = 2 * ((m ^ 3 * (certBinom k m) ^ 2) * q) *
            (aperyHalfTerm n m *
              (aperyHalfTerm n k * certBinom (n - m) (k - m) * certBinom (n + k) (k - m))) := by
            unfold Q_nat; grind
        _ = 2 * (lcmUpTo n) ^ 3 * (aperyTerm n k * (certBinom k m) ^ 2) := by
            rw [← hq, ← hB_rel]
        _ = (2 * (lcmUpTo n) ^ 3 * aperyTerm n k) * (certBinom k m) ^ 2 := by grind
    let D_nat := 2 * m ^ 3 * aperyHalfTerm n m
    have hD_pos_nat : 0 < D_nat :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm1))
        (Nat.mul_pos (certBinom_pos (Nat.le_trans hmk hkn)) (certBinom_pos (by omega)))
    have hD_rpos : (0 : Rat) < ((D_nat : Nat) : Rat) := rat_natCast_pos hD_pos_nat
    have hcan := Rat.mul_inv_cancel ((D_nat : Nat) : Rat) (rat_ne_zero_of_pos hD_rpos)
    change (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) *
        (((altSign j : Int) : Rat) / ((D_nat : Nat) : Rat)) =
      (((altSign j * (Q_nat : Int) : Int) : Rat))
    have hnum_rat : (((2 * (lcmUpTo n) ^ 3 : Nat) : Rat)) * ((aperyTerm n k : Nat) : Rat) =
        ((D_nat : Nat) : Rat) * ((Q_nat : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← hnat_id, Rat.natCast_mul]
    rw [hnum_rat, Rat.div_def, Rat.intCast_mul]
    have hQ_cast : (((Q_nat : Int) : Rat)) = ((Q_nat : Nat) : Rat) := rfl
    rw [hQ_cast]
    calc (((D_nat : Nat) : Rat) * ((Q_nat : Nat) : Rat)) *
          (((altSign j : Int) : Rat) * (((D_nat : Nat) : Rat))⁻¹)
        = ((altSign j : Int) : Rat) * ((Q_nat : Nat) : Rat) *
          (((D_nat : Nat) : Rat) * (((D_nat : Nat) : Rat))⁻¹) := by grind
      _ = ((altSign j : Int) : Rat) * ((Q_nat : Nat) : Rat) := by rw [hcan]; grind
  rcases hpart1 with ⟨Z₁, hZ₁⟩
  rcases hpart2 with ⟨Z₂, hZ₂⟩
  refine ⟨Z₁ + Z₂, ?_⟩
  rw [hZ₁, hZ₂, Rat.intCast_add]

/-- Inner harmonic-binomial telescoping identity for `0 ≤ k ≤ n`:
`aperyU (n + 1) k - aperyU n k = (-1)^k / ((n + 1)^3 * C(n, k) * C(n + 1 + k, k))`. -/
theorem aperyU_step_n (n : Nat) :
    ∀ k : Nat, k ≤ n →
      aperyU (n + 1) k - aperyU n k =
        ((altSign k : Int) : Rat) /
          ((((n + 1) ^ 3 * certBinom n k * certBinom (n + 1 + k) k : Nat) : Rat))
  | 0, _ => by
    unfold aperyU
    have hm1 : min 0 (n + 1) = 0 := rfl
    have hm2 : min 0 n = 0 := rfl
    rw [hm1, hm2]
    simp only [finSum_zero]
    unfold zeta3Partial
    rw [finSum_succ n]
    have hcb : (n + 1) ^ 3 * certBinom n 0 * certBinom (n + 1 + 0) 0 = (n + 1) ^ 3 := by
      simp
    rw [hcb]
    have ha0 : ((altSign 0 : Int) : Rat) = 1 := rfl
    rw [ha0]
    grind
  | j + 1, hjn => by
    have ih := aperyU_step_n n j (by omega)
    have hstep_k : ∀ M : Nat, j + 1 ≤ M →
        aperyU M (j + 1) = aperyU M j +
          ((altSign j : Int) : Rat) /
            (((2 * (j + 1) ^ 3 * aperyHalfTerm M (j + 1) : Nat) : Rat)) := by
      intro M hM
      unfold aperyU
      rw [nat_min_eq_left hM, nat_min_eq_left (by omega : j ≤ M), finSum_succ j]
      grind
    rw [hstep_k (n + 1) (by omega), hstep_k n hjn]
    have hsplit : (aperyU (n + 1) j +
          ((altSign j : Int) : Rat) / (((2 * (j + 1) ^ 3 * aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat))) -
        (aperyU n j +
          ((altSign j : Int) : Rat) / (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat))) =
        (aperyU (n + 1) j - aperyU n j) +
          (((altSign j : Int) : Rat) / (((2 * (j + 1) ^ 3 * aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat)) -
           ((altSign j : Int) : Rat) / (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat))) := by
      grind
    rw [hsplit, ih]
    let d0 := (n + 1) ^ 3 * certBinom n j * certBinom (n + 1 + j) j
    let d1 := 2 * (j + 1) ^ 3 * aperyHalfTerm (n + 1) (j + 1)
    let d2 := 2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1)
    let d3 := (n + 1) ^ 3 * certBinom n (j + 1) * certBinom (n + 1 + (j + 1)) (j + 1)
    have hd0_pos : (0 : Rat) < ((d0 : Nat) : Rat) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
        (certBinom_pos (by omega))) (certBinom_pos (by omega)))
    have hd1_pos : (0 : Rat) < ((d1 : Nat) : Rat) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos j)))
        (Nat.mul_pos (certBinom_pos (by omega)) (certBinom_pos (by omega))))
    have hd2_pos : (0 : Rat) < ((d2 : Nat) : Rat) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos j)))
        (Nat.mul_pos (certBinom_pos hjn) (certBinom_pos (by omega))))
    have hd3_pos : (0 : Rat) < ((d3 : Nat) : Rat) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
        (certBinom_pos hjn)) (certBinom_pos (by omega)))
    let K := certBinom n j * certBinom (n + 1 + j) j
    have hB1 : ((j + 1) * (j + 1)) * aperyHalfTerm (n + 1) (j + 1) = (n + 1) * (n + j + 2) * K := by
      unfold aperyHalfTerm K
      have ha := certBinom_succ_mul n j
      have hb := certBinom_succ_mul (n + 1 + j) j
      have hs : (n + 1) + (j + 1) = (n + 1 + j) + 1 := by omega
      have hs2 : n + 1 + j + 1 = n + j + 2 := by omega
      rw [hs]
      calc ((j + 1) * (j + 1)) * (certBinom (n + 1) (j + 1) * certBinom (n + 1 + j + 1) (j + 1))
          = ((j + 1) * certBinom (n + 1) (j + 1)) *
            ((j + 1) * certBinom (n + 1 + j + 1) (j + 1)) := by grind
        _ = ((n + 1) * certBinom n j) * ((n + 1 + j + 1) * certBinom (n + 1 + j) j) := by rw [ha, hb]
        _ = (n + 1) * (n + j + 2) * (certBinom n j * certBinom (n + 1 + j) j) := by rw [hs2]; grind
    have hB2 : ((j + 1) * (j + 1)) * aperyHalfTerm n (j + 1) = (n - j) * (n + 1) * K := by
      unfold aperyHalfTerm K
      have ha := certBinom_int_step_j n j
      have hb := certBinom_succ_mul (n + j) j
      have hc := certBinom_int_step_M (n + j) j
      have hs : n + (j + 1) = (n + j) + 1 := by omega
      have hnj_sub : ((n : Int) - (j : Int)) = (((n - j : Nat) : Int)) := by omega
      rw [hnj_sub, ← Int.natCast_mul] at ha
      have ha_nat : (j + 1) * certBinom n (j + 1) = (n - j) * certBinom n j := Int.ofNat.inj ha
      have hM_sub : (((n + j + 1 : Nat) : Int) - (j : Int)) = (((n + 1 : Nat) : Int)) := by omega
      rw [hM_sub, ← Int.natCast_mul, ← Int.natCast_mul] at hc
      have hc_nat : (n + 1) * certBinom (n + j + 1) j = (n + j + 1) * certBinom (n + j) j :=
        Int.ofNat.inj hc
      have hs1 : n + 1 + j = n + j + 1 := by omega
      rw [hs, hs1]
      calc ((j + 1) * (j + 1)) * (certBinom n (j + 1) * certBinom (n + j + 1) (j + 1))
          = ((j + 1) * certBinom n (j + 1)) * ((j + 1) * certBinom (n + j + 1) (j + 1)) := by grind
        _ = ((n - j) * certBinom n j) * ((n + j + 1) * certBinom (n + j) j) := by rw [ha_nat, hb]
        _ = (n - j) * certBinom n j * ((n + 1) * certBinom (n + j + 1) j) := by rw [← hc_nat]
        _ = (n - j) * (n + 1) * (certBinom n j * certBinom (n + j + 1) j) := by grind
    have hB3 : ((j + 1) * (j + 1)) * (certBinom n (j + 1) * certBinom (n + 1 + (j + 1)) (j + 1)) =
        (n - j) * (n + j + 2) * K := by
      unfold K
      have ha := certBinom_int_step_j n j
      have hnj_sub : ((n : Int) - (j : Int)) = (((n - j : Nat) : Int)) := by omega
      rw [hnj_sub, ← Int.natCast_mul] at ha
      have ha_nat : (j + 1) * certBinom n (j + 1) = (n - j) * certBinom n j := Int.ofNat.inj ha
      have hb := certBinom_succ_mul (n + 1 + j) j
      have hs : n + 1 + (j + 1) = (n + 1 + j) + 1 := by omega
      have hs2 : n + 1 + j + 1 = n + j + 2 := by omega
      rw [hs]
      calc ((j + 1) * (j + 1)) * (certBinom n (j + 1) * certBinom (n + 1 + j + 1) (j + 1))
          = ((j + 1) * certBinom n (j + 1)) * ((j + 1) * certBinom (n + 1 + j + 1) (j + 1)) := by grind
        _ = ((n - j) * certBinom n j) * ((n + 1 + j + 1) * certBinom (n + 1 + j) j) := by rw [ha_nat, hb]
        _ = (n - j) * (n + j + 2) * (certBinom n j * certBinom (n + 1 + j) j) := by rw [hs2]; grind
    change ((altSign j : Int) : Rat) / ((d0 : Nat) : Rat) +
        (((altSign j : Int) : Rat) / ((d1 : Nat) : Rat) -
         ((altSign j : Int) : Rat) / ((d2 : Nat) : Rat)) =
      ((altSign (j + 1) : Int) : Rat) / ((d3 : Nat) : Rat)
    have halt : ((altSign (j + 1) : Int) : Rat) = -((altSign j : Int) : Rat) := by
      rw [altSign_succ, Rat.intCast_neg]
    rw [halt]
    have hd1_mul : (j + 1) * (j + 1) * d1 = 2 * (j + 1) ^ 3 * ((n + 1) * (n + j + 2) * K) := by
      unfold d1
      calc (j + 1) * (j + 1) * (2 * (j + 1) ^ 3 * aperyHalfTerm (n + 1) (j + 1))
          = 2 * (j + 1) ^ 3 * (((j + 1) * (j + 1)) * aperyHalfTerm (n + 1) (j + 1)) := by grind
        _ = 2 * (j + 1) ^ 3 * ((n + 1) * (n + j + 2) * K) := by rw [hB1]
    have hd2_mul : (j + 1) * (j + 1) * d2 = 2 * (j + 1) ^ 3 * ((n - j) * (n + 1) * K) := by
      unfold d2
      calc (j + 1) * (j + 1) * (2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1))
          = 2 * (j + 1) ^ 3 * (((j + 1) * (j + 1)) * aperyHalfTerm n (j + 1)) := by grind
        _ = 2 * (j + 1) ^ 3 * ((n - j) * (n + 1) * K) := by rw [hB2]
    have hd3_mul : (j + 1) * (j + 1) * d3 = (n + 1) ^ 3 * ((n - j) * (n + j + 2) * K) := by
      unfold d3
      calc (j + 1) * (j + 1) * ((n + 1) ^ 3 * certBinom n (j + 1) * certBinom (n + 1 + (j + 1)) (j + 1))
          = (n + 1) ^ 3 * (((j + 1) * (j + 1)) *
              (certBinom n (j + 1) * certBinom (n + 1 + (j + 1)) (j + 1))) := by grind
        _ = (n + 1) ^ 3 * ((n - j) * (n + j + 2) * K) := by rw [hB3]
    have hint_eq :
        ((d1 : Int) * (d2 : Int) * (d3 : Int) +
         (d0 : Int) * (d2 : Int) * (d3 : Int) -
         (d0 : Int) * (d1 : Int) * (d3 : Int)) =
        -((d0 : Int) * (d1 : Int) * (d2 : Int)) := by
      let S : Nat := (j + 1) * (j + 1)
      have hS3_ne : ((S : Int) * (S : Int) * (S : Int)) ≠ 0 := by
        have hSp : (0 : Int) < (S : Int) := by
          unfold S
          have : 0 < (j + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j)
          omega
        have hp := Int.mul_pos (Int.mul_pos hSp hSp) hSp
        omega
      have hc0 : (d0 : Int) = (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * (K : Int) := by
        unfold d0 K
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul]
        grind
      have hc1 : (S : Int) * (d1 : Int) =
          2 * (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) *
            (((n + 1 : Nat) : Int) * ((n + j + 2 : Nat) : Int) * (K : Int)) := by
        have h := congrArg (fun x : Nat => (x : Int)) hd1_mul
        unfold S
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul] at h ⊢
        grind
      have hc2 : (S : Int) * (d2 : Int) =
          2 * (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) *
            (((n - j : Nat) : Int) * ((n + 1 : Nat) : Int) * (K : Int)) := by
        have h := congrArg (fun x : Nat => (x : Int)) hd2_mul
        unfold S
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul] at h ⊢
        grind
      have hc3 : (S : Int) * (d3 : Int) =
          (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) *
            (((n - j : Nat) : Int) * ((n + j + 2 : Nat) : Int) * (K : Int)) := by
        have h := congrArg (fun x : Nat => (x : Int)) hd3_mul
        unfold S
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul] at h ⊢
        grind
      have hmul0 : ((S : Int) * (S : Int) * (S : Int)) *
          (((d1 : Int) * (d2 : Int) * (d3 : Int) +
            (d0 : Int) * (d2 : Int) * (d3 : Int) -
            (d0 : Int) * (d1 : Int) * (d3 : Int)) +
           ((d0 : Int) * (d1 : Int) * (d2 : Int))) = 0 := by
        have hexp :
            ((S : Int) * (S : Int) * (S : Int)) *
              (((d1 : Int) * (d2 : Int) * (d3 : Int) +
                (d0 : Int) * (d2 : Int) * (d3 : Int) -
                (d0 : Int) * (d1 : Int) * (d3 : Int)) +
               ((d0 : Int) * (d1 : Int) * (d2 : Int))) =
            ((S : Int) * (d1 : Int)) * ((S : Int) * (d2 : Int)) * ((S : Int) * (d3 : Int)) +
            (S : Int) * (d0 : Int) * ((S : Int) * (d2 : Int)) * ((S : Int) * (d3 : Int)) -
            (S : Int) * (d0 : Int) * ((S : Int) * (d1 : Int)) * ((S : Int) * (d3 : Int)) +
            (S : Int) * (d0 : Int) * ((S : Int) * (d1 : Int)) * ((S : Int) * (d2 : Int)) := by grind
        rw [hexp, hc1, hc2, hc3, hc0]
        have hS_def : (S : Int) = ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) := by
          unfold S; exact Int.natCast_mul _ _
        rw [hS_def]
        have hnj : (((n - j : Nat) : Int)) = (n : Int) - (j : Int) := by omega
        have hn1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
        have hnj2 : (((n + j + 2 : Nat) : Int)) = (n : Int) + (j : Int) + 2 := by omega
        have hj1 : (((j + 1 : Nat) : Int)) = (j : Int) + 1 := by omega
        rw [hnj, hn1, hnj2, hj1]
        grind
      cases Int.mul_eq_zero.mp hmul0 with
      | inl hbad => exact absurd hbad hS3_ne
      | inr hok => omega
    have hrat_eq := congrArg (fun z : Int => (z : Rat)) hint_eq
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_mul] at hrat_eq
    have hc0 : (((d0 : Int) : Rat)) = ((d0 : Nat) : Rat) := rfl
    have hc1 : (((d1 : Int) : Rat)) = ((d1 : Nat) : Rat) := rfl
    have hc2 : (((d2 : Int) : Rat)) = ((d2 : Nat) : Rat) := rfl
    have hc3 : (((d3 : Int) : Rat)) = ((d3 : Nat) : Rat) := rfl
    rw [hc0, hc1, hc2, hc3] at hrat_eq
    have hinv0 := Rat.inv_mul_cancel ((d0 : Nat) : Rat) (rat_ne_zero_of_pos hd0_pos)
    have hinv1 := Rat.inv_mul_cancel ((d1 : Nat) : Rat) (rat_ne_zero_of_pos hd1_pos)
    have hinv2 := Rat.inv_mul_cancel ((d2 : Nat) : Rat) (rat_ne_zero_of_pos hd2_pos)
    have hinv3 := Rat.inv_mul_cancel ((d3 : Nat) : Rat) (rat_ne_zero_of_pos hd3_pos)
    simp only [Rat.div_def]
    have hprod_pos : (0 : Rat) < ((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) *
        ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat) :=
      rat_mul_pos (rat_mul_pos (rat_mul_pos hd0_pos hd1_pos) hd2_pos) hd3_pos
    apply rat_eq_of_mul_eq_mul_right hprod_pos
    have hlhs :
        (((altSign j : Int) : Rat) * (((d0 : Nat) : Rat))⁻¹ +
         (((altSign j : Int) : Rat) * (((d1 : Nat) : Rat))⁻¹ -
          ((altSign j : Int) : Rat) * (((d2 : Nat) : Rat))⁻¹)) *
        (((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat)) =
        ((altSign j : Int) : Rat) *
          (((d1 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat) +
           ((d0 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat) -
           ((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d3 : Nat) : Rat)) := by
      calc (((altSign j : Int) : Rat) * (((d0 : Nat) : Rat))⁻¹ +
             (((altSign j : Int) : Rat) * (((d1 : Nat) : Rat))⁻¹ -
              ((altSign j : Int) : Rat) * (((d2 : Nat) : Rat))⁻¹)) *
            (((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat))
          = ((altSign j : Int) : Rat) *
            (((((d0 : Nat) : Rat))⁻¹ * ((d0 : Nat) : Rat)) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat) +
             ((d0 : Nat) : Rat) * ((((d1 : Nat) : Rat))⁻¹ * ((d1 : Nat) : Rat)) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat) -
             ((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((((d2 : Nat) : Rat))⁻¹ * ((d2 : Nat) : Rat)) * ((d3 : Nat) : Rat)) := by grind
        _ = _ := by rw [hinv0, hinv1, hinv2]; grind
    have hrhs :
        ((-(altSign j : Int) : Rat) * (((d3 : Nat) : Rat))⁻¹) *
        (((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat)) =
        ((altSign j : Int) : Rat) * (-(((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat))) := by
      calc ((-(altSign j : Int) : Rat) * (((d3 : Nat) : Rat))⁻¹) *
            (((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat) * ((d3 : Nat) : Rat))
          = (-(altSign j : Int) : Rat) * (((d0 : Nat) : Rat) * ((d1 : Nat) : Rat) * ((d2 : Nat) : Rat)) *
            ((((d3 : Nat) : Rat))⁻¹ * ((d3 : Nat) : Rat)) := by grind
        _ = _ := by rw [hinv3]; grind
    rw [hlhs, hrat_eq, ← hrhs]

/-- Secondary rational WZ certificate `H_a(n, k)` for `a_n = ∑_{k=0}^n c_{n, k} u_{n, k}`. -/
def aperyWZ_Ha (n : Nat) : Nat → Rat
  | 0 => 0
  | j + 1 =>
    ((aperyWZ_G n (j + 1) : Int) : Rat) * aperyU n j -
      (((5 * (2 * (n : Int) + 1) * (j : Int) * altSign j *
          ((aperyHalfTerm n j : Nat) : Int) : Int) : Rat)) /
        (((n * (n + 1) : Nat) : Rat))

/-- Pure 2-variable rational polynomial kernel underlying Apéry's secondary WZ certificate. -/
theorem apery_secondary_wz_poly_id (nr jr : Rat) :
    ((2 * (jr + 1) * (nr + 1) * (nr + jr + 1) * ((nr + jr + 2) * (nr + jr + 2)) +
        ((nr + 1) * (nr + 1) * (nr + 1)) * (nr + jr + 1) * (nr + jr + 2)) -
      (34 * nr * nr * nr + 51 * nr * nr + 27 * nr + 5) * ((nr - jr) * (nr + jr + 1)) +
      ((nr * nr * nr) * (nr - 1 - jr) * (nr - jr) -
        2 * (jr + 1) * nr * ((nr - 1 - jr) * (nr - 1 - jr)) * (nr - jr))) *
      (nr * (nr + 1)) =
    (4 * (2 * nr + 1) * ((jr + 1) * (2 * (jr + 1) + 1) - (2 * nr + 1) * (2 * nr + 1)) *
        ((nr - jr) * (nr + jr + 1))) * (nr * (nr + 1)) +
      5 * (2 * nr + 1) * 2 * (((jr + 1) * (jr + 1)) * ((jr + 1) * (jr + 1))) *
        (nr - jr) * (nr + jr + 1) +
      5 * (2 * nr + 1) * jr * 2 * (jr + 1) * (((jr + 1) * (jr + 1)) * ((jr + 1) * (jr + 1))) := by
  grind

/-- **Apéry Secondary WZ Creative-Telescoping Step (`apery_secondary_wz_step`)**:
For every `n ≥ 1` and `0 ≤ k ≤ n + 1`,
`(n + 1)^3 c_{n+1, k} u_{n+1, k} - P(n) c_{n, k} u_{n, k} + n^3 c_{n-1, k} u_{n-1, k} = H_a(n, k+1) - H_a(n, k)`. -/
theorem apery_secondary_wz_step {n : Nat} (hn : 1 ≤ n) {k : Nat} (hkn : k ≤ n + 1) :
    ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) k : Nat) : Rat) * aperyU (n + 1) k -
      ((aperyRecPoly n : Int) : Rat) * ((aperyTerm n k : Nat) : Rat) * aperyU n k +
      (((n ^ 3 : Nat) : Rat)) * ((aperyTerm (n - 1) k : Nat) : Rat) * aperyU (n - 1) k =
    aperyWZ_Ha n (k + 1) - aperyWZ_Ha n k := by
  have hpz := congrArg (fun z : Int => (z : Rat)) (apery_primary_wz_step hn k)
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hpz
  have hc_p3 : ∀ m : Nat, ((((m : Int) ^ 3 : Int) : Rat)) = (((m ^ 3 : Nat) : Rat)) := by
    intro m
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
               Rat.intCast_mul, Rat.natCast_mul]
    rfl
  rw [hc_p3 (n + 1), hc_p3 n] at hpz
  have htc : ∀ a b : Nat, ((((aperyTerm a b : Nat) : Int) : Rat)) = ((aperyTerm a b : Nat) : Rat) :=
    fun _ _ => rfl
  rw [htc, htc, htc] at hpz
  cases k with
  | zero =>
    rw [aperyTerm_zero (n + 1), aperyTerm_zero n, aperyTerm_zero (n - 1)] at hpz ⊢
    have hu_up : aperyU (n + 1) 0 = aperyU n 0 + (1 : Rat) / ((((n + 1) ^ 3 : Nat) : Rat)) := by
      have hs := aperyU_step_n n 0 (Nat.zero_le n)
      have hcb : (n + 1) ^ 3 * certBinom n 0 * certBinom (n + 1 + 0) 0 = (n + 1) ^ 3 := by simp
      rw [hcb] at hs
      have ha0 : ((altSign 0 : Int) : Rat) = 1 := rfl
      rw [ha0] at hs
      grind
    have hu_dn : aperyU (n - 1) 0 = aperyU n 0 - (1 : Rat) / (((n ^ 3 : Nat) : Rat)) := by
      have hs := aperyU_step_n (n - 1) 0 (Nat.zero_le _)
      have hm1 : n - 1 + 1 = n := by omega
      rw [hm1] at hs
      have hcb : n ^ 3 * certBinom (n - 1) 0 * certBinom n 0 = n ^ 3 := by simp
      rw [hcb] at hs
      have ha0 : ((altSign 0 : Int) : Rat) = 1 := rfl
      rw [ha0] at hs
      grind
    have hc1 := Rat.mul_inv_cancel ((((n + 1) ^ 3 : Nat) : Rat))
      (rat_ne_zero_of_pos (rat_natCast_pos (Nat.pow_pos (Nat.succ_pos n))))
    have hc2 := Rat.mul_inv_cancel (((n ^ 3 : Nat) : Rat))
      (rat_ne_zero_of_pos (rat_natCast_pos (Nat.pow_pos hn)))
    simp only [aperyWZ_Ha]
    have hR0 : (((5 * (2 * (n : Int) + 1) * ((0 : Nat) : Int) * altSign 0 *
        ((aperyHalfTerm n 0 : Nat) : Int) : Int) : Rat)) / (((n * (n + 1) : Nat) : Rat)) = 0 := by
      have hz : (5 * (2 * (n : Int) + 1) * ((0 : Nat) : Int) * altSign 0 *
          ((aperyHalfTerm n 0 : Nat) : Int) : Int) = 0 := by omega
      rw [hz]
      change (0 : Rat) / _ = 0
      rw [Rat.div_def]; grind
    rw [hR0, hu_up, hu_dn]
    have hG0 : ((aperyWZ_G n 0 : Int) : Rat) = 0 := rfl
    rw [hG0] at hpz
    have h1_rat : (((1 : Nat) : Rat)) = 1 := rfl
    rw [h1_rat] at hpz ⊢
    simp only [Rat.div_def]
    calc ((((n + 1) ^ 3 : Nat) : Rat)) * 1 * (aperyU n 0 + 1 * (((((n + 1) ^ 3 : Nat) : Rat)))⁻¹) -
          ((aperyRecPoly n : Int) : Rat) * 1 * aperyU n 0 +
          (((n ^ 3 : Nat) : Rat)) * 1 * (aperyU n 0 - 1 * ((((n ^ 3 : Nat) : Rat)))⁻¹)
        = (((((n + 1) ^ 3 : Nat) : Rat)) * 1 - ((aperyRecPoly n : Int) : Rat) * 1 +
            (((n ^ 3 : Nat) : Rat)) * 1) * aperyU n 0 +
          ((((n + 1) ^ 3 : Nat) : Rat)) * (((((n + 1) ^ 3 : Nat) : Rat)))⁻¹ -
          (((n ^ 3 : Nat) : Rat)) * ((((n ^ 3 : Nat) : Rat)))⁻¹ := by grind
      _ = (((aperyWZ_G n 1 : Int) : Rat) - 0) * aperyU n 0 + 1 - 1 := by rw [hpz, hc1, hc2]
      _ = ((aperyWZ_G n 1 : Int) : Rat) * aperyU n 0 - 0 - 0 := by grind
  | succ j =>
    have hjn : j ≤ n := by omega
    let baseFactor : Rat :=
      ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) /
        (((2 * (j + 1) ^ 5 : Nat) : Rat))
    rcases aperyHalfTerm_int_reductions hn j with ⟨eq1, eq2, eq3⟩
    have heq1_rat := congrArg (fun z : Int => (z : Rat)) eq1
    have heq2_rat := congrArg (fun z : Int => (z : Rat)) eq2
    have heq3_rat := congrArg (fun z : Int => (z : Rat)) eq3
    simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub] at heq1_rat heq2_rat heq3_rat
    have hBhc : ∀ a b : Nat, ((((aperyHalfTerm a b : Nat) : Int) : Rat)) = ((aperyHalfTerm a b : Nat) : Rat) :=
      fun _ _ => rfl
    rw [hBhc, hBhc] at heq1_rat heq2_rat heq3_rat
    have hjc : ((((j + 1 : Nat) : Int) : Rat)) = ((j + 1 : Nat) : Rat) := rfl
    have h1i : (((1 : Int) : Rat)) = 1 := rfl
    have h2i : (((2 : Int) : Rat)) = 2 := rfl
    rw [hjc, h1i] at heq1_rat
    rw [hjc, h1i, h2i] at heq2_rat
    rw [hjc, h1i] at heq3_rat
    have hterm_sq_rat : ∀ a b : Nat, ((aperyTerm a b : Nat) : Rat) =
        ((aperyHalfTerm a b : Nat) : Rat) * ((aperyHalfTerm a b : Nat) : Rat) :=
      fun _ _ => Rat.natCast_mul _ _
    have h2j5_pos : (0 : Rat) < (((2 * (j + 1) ^ 5 : Nat) : Rat)) :=
      rat_natCast_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos j)))
    have h2j5_split : (((2 * (j + 1) ^ 5 : Nat) : Rat)) =
        (2 : Rat) * (((((j + 1) ^ 3 : Nat) : Rat)) * (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) := by
      have hp5 : 2 * (j + 1) ^ 5 = 2 * ((j + 1) ^ 3 * ((j + 1) * (j + 1))) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [hp5, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
      rfl
    have ht2_id : ((aperyTerm n (j + 1) : Nat) : Rat) * (aperyU n (j + 1) - aperyU n j) =
        baseFactor * (((n : Int) : Rat) - ((j : Int) : Rat)) *
          (((n : Int) : Rat) + ((j : Int) : Rat) + 1) := by
      by_cases hjeq : j = n
      · subst hjeq
        have hc0 : aperyTerm j (j + 1) = 0 := by
          unfold aperyTerm aperyHalfTerm
          rw [certBinom_of_gt j (j + 1) (Nat.lt_succ_self j)]; simp
        rw [hc0]
        change (0 : Rat) * _ = _
        grind
      · have hjlt : j + 1 ≤ n := by omega
        have hdu : aperyU n (j + 1) - aperyU n j =
            ((altSign j : Int) : Rat) / (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)) := by
          unfold aperyU
          rw [nat_min_eq_left hjlt, nat_min_eq_left hjn, finSum_succ j]
          grind
        have hB_pos : (0 : Rat) < ((aperyHalfTerm n (j + 1) : Nat) : Rat) :=
          rat_natCast_pos (Nat.mul_pos (certBinom_pos hjlt) (certBinom_pos (by omega)))
        have hB_can := Rat.mul_inv_cancel ((aperyHalfTerm n (j + 1) : Nat) : Rat) (rat_ne_zero_of_pos hB_pos)
        have hden_split : (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)) =
            (2 : Rat) * ((((j + 1) ^ 3 : Nat) : Rat)) * ((aperyHalfTerm n (j + 1) : Nat) : Rat) := by
          rw [Rat.natCast_mul, Rat.natCast_mul]; rfl
        rw [hdu, hterm_sq_rat n (j + 1), hden_split]
        unfold baseFactor
        rw [h2j5_split]
        simp only [Rat.div_def]
        have h2_pos : (0 : Rat) < (2 : Rat) := by decide
        have hj3_pos : (0 : Rat) < ((((j + 1) ^ 3 : Nat) : Rat)) :=
          rat_natCast_pos (Nat.pow_pos (Nat.succ_pos j))
        have hj2_pos : (0 : Rat) < ((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat) :=
          rat_mul_pos (rat_natCast_pos (Nat.succ_pos j)) (rat_natCast_pos (Nat.succ_pos j))
        rw [rat_inv_mul_distrib (rat_ne_zero_of_pos (rat_mul_pos h2_pos hj3_pos))
              (rat_ne_zero_of_pos hB_pos)
              (rat_ne_zero_of_pos (rat_mul_pos (rat_mul_pos h2_pos hj3_pos) hB_pos)),
            rat_inv_mul_distrib (rat_ne_zero_of_pos h2_pos) (rat_ne_zero_of_pos hj3_pos)
              (rat_ne_zero_of_pos (rat_mul_pos h2_pos hj3_pos)),
            rat_inv_mul_distrib (rat_ne_zero_of_pos h2_pos)
              (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hj2_pos))
              (rat_ne_zero_of_pos (rat_mul_pos h2_pos (rat_mul_pos hj3_pos hj2_pos))),
            rat_inv_mul_distrib (rat_ne_zero_of_pos hj3_pos) (rat_ne_zero_of_pos hj2_pos)
              (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hj2_pos))]
        have hj2_can := Rat.inv_mul_cancel (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))
          (rat_ne_zero_of_pos hj2_pos)
        calc (((aperyHalfTerm n (j + 1) : Nat) : Rat) * ((aperyHalfTerm n (j + 1) : Nat) : Rat)) *
              (((altSign j : Int) : Rat) * (((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                (((aperyHalfTerm n (j + 1) : Nat) : Rat))⁻¹))
            = ((altSign j : Int) : Rat) * ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
              ((aperyHalfTerm n (j + 1) : Nat) : Rat) *
              (((aperyHalfTerm n (j + 1) : Nat) : Rat) * (((aperyHalfTerm n (j + 1) : Nat) : Rat))⁻¹) := by grind
          _ = ((altSign j : Int) : Rat) * ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
              ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))⁻¹ *
                ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
                  ((aperyHalfTerm n (j + 1) : Nat) : Rat))) := by
              rw [hB_can]
              calc ((altSign j : Int) : Rat) * ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                    ((aperyHalfTerm n (j + 1) : Nat) : Rat) * 1
                  = ((altSign j : Int) : Rat) * ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                    (1 * ((aperyHalfTerm n (j + 1) : Nat) : Rat)) := by grind
                _ = _ := by rw [← hj2_can]; grind
          _ = _ := by rw [heq1_rat]; grind
    have ht1_id : ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
        (aperyU (n + 1) (j + 1) - aperyU n j) =
        baseFactor *
          ((2 : Rat) * ((j + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) *
            (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
            ((((n : Int) : Rat) + ((j : Int) : Rat) + 2) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2)) +
           ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) *
            (((n : Int) : Rat) + ((j : Int) : Rat) + 1) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2)) := by
      have hdu1 := aperyU_step_n n j hjn
      have hdu2 : aperyU (n + 1) (j + 1) - aperyU (n + 1) j =
          ((altSign j : Int) : Rat) /
            (((2 * (j + 1) ^ 3 * aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat)) := by
        unfold aperyU
        rw [nat_min_eq_left (by omega : j + 1 ≤ n + 1), nat_min_eq_left (by omega : j ≤ n + 1), finSum_succ j]
        grind
      have hsplit_u : aperyU (n + 1) (j + 1) - aperyU n j =
          (aperyU (n + 1) j - aperyU n j) + (aperyU (n + 1) (j + 1) - aperyU (n + 1) j) := by grind
      rw [hsplit_u, hdu1, hdu2]
      have hstepM := certBinom_int_step_M (n + j) j
      have hm_sub : (((n + j + 1 : Nat) : Int) - (j : Int)) = ((n + 1 : Nat) : Int) := by omega
      have hidx_M : (n + j) + 1 = n + 1 + j := by omega
      rw [hm_sub, hidx_M, ← Int.natCast_mul, ← Int.natCast_mul] at hstepM
      have hM_nat' : (n + 1) * certBinom (n + 1 + j) j = (n + 1 + j) * certBinom (n + j) j :=
        Int.ofNat.inj hstepM
      have hM_nat : (n + 1) * certBinom (n + 1 + j) j = (n + j + 1) * certBinom (n + j) j := by
        rw [← hidx_M] at hM_nat'
        rw [hidx_M] at hM_nat' ⊢
        omega
      have hK_rel : (n + 1) * (certBinom n j * certBinom (n + 1 + j) j) =
          (n + j + 1) * aperyHalfTerm n j := by
        unfold aperyHalfTerm
        calc (n + 1) * (certBinom n j * certBinom (n + 1 + j) j)
            = certBinom n j * ((n + 1) * certBinom (n + 1 + j) j) := by grind
          _ = certBinom n j * ((n + j + 1) * certBinom (n + j) j) := by rw [hM_nat]
          _ = (n + j + 1) * (certBinom n j * certBinom (n + j) j) := by grind
      let D_a := (n + 1) ^ 3 * certBinom n j * certBinom (n + 1 + j) j
      let D_b := 2 * (j + 1) ^ 3 * aperyHalfTerm (n + 1) (j + 1)
      have hDa_pos : (0 : Rat) < ((D_a : Nat) : Rat) :=
        rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
          (certBinom_pos hjn)) (certBinom_pos (by omega)))
      have hDb_pos : (0 : Rat) < ((D_b : Nat) : Rat) :=
        rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos j)))
          (Nat.mul_pos (certBinom_pos (by omega)) (certBinom_pos (by omega))))
      have hj2_pos : (0 : Rat) < ((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat) :=
        rat_mul_pos (rat_natCast_pos (Nat.succ_pos j)) (rat_natCast_pos (Nat.succ_pos j))
      have hpieceA :
          ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
            (((altSign j : Int) : Rat) / ((D_a : Nat) : Rat)) =
          baseFactor * ((2 : Rat) * ((j + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) *
            (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
            ((((n : Int) : Rat) + ((j : Int) : Rat) + 2) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2))) := by
        have hDa_rel : (n + 1) * D_a = (n + 1) ^ 3 * (n + j + 1) * aperyHalfTerm n j := by
          unfold D_a
          calc (n + 1) * ((n + 1) ^ 3 * certBinom n j * certBinom (n + 1 + j) j)
              = (n + 1) ^ 3 * ((n + 1) * (certBinom n j * certBinom (n + 1 + j) j)) := by grind
            _ = (n + 1) ^ 3 * ((n + j + 1) * aperyHalfTerm n j) := by rw [hK_rel]
            _ = (n + 1) ^ 3 * (n + j + 1) * aperyHalfTerm n j := by grind
        have hDa_rat := congrArg (fun x : Nat => (x : Rat)) hDa_rel
        simp only [Rat.natCast_mul] at hDa_rat
        have hcan_Da := Rat.mul_inv_cancel ((D_a : Nat) : Rat) (rat_ne_zero_of_pos hDa_pos)
        have hcan_2j5 := Rat.mul_inv_cancel (((2 * (j + 1) ^ 5 : Nat) : Rat)) (rat_ne_zero_of_pos h2j5_pos)
        have hboth_pos : (0 : Rat) < ((D_a : Nat) : Rat) * (((2 * (j + 1) ^ 5 : Nat) : Rat)) :=
          rat_mul_pos hDa_pos h2j5_pos
        apply rat_eq_of_mul_eq_mul_right hboth_pos
        unfold baseFactor
        simp only [Rat.div_def]
        have h2j5_j4 : (((2 * (j + 1) ^ 5 : Nat) : Rat)) =
            (2 : Rat) * ((j + 1 : Nat) : Rat) *
              ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
               (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) := by
          have hp : 2 * (j + 1) ^ 5 = 2 * (j + 1) * (((j + 1) * (j + 1)) * ((j + 1) * (j + 1))) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
          rw [hp, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
          rfl
        have hnj1_cast : (((n + j + 1 : Nat) : Rat)) = ((n : Int) : Rat) + ((j : Int) : Rat) + 1 := by
          rw [Rat.natCast_add, Rat.natCast_add]; rfl
        rw [hnj1_cast] at hDa_rat
        calc (((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
                (((altSign j : Int) : Rat) * (((D_a : Nat) : Rat))⁻¹)) *
              (((D_a : Nat) : Rat) * (((2 * (j + 1) ^ 5 : Nat) : Rat)))
            = ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
              (((D_a : Nat) : Rat) * (((D_a : Nat) : Rat))⁻¹) *
              (((2 * (j + 1) ^ 5 : Nat) : Rat) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat)) := by grind
          _ = ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
              ((2 : Rat) * ((j + 1 : Nat) : Rat) *
                ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat)) *
                ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat))) := by
              rw [hcan_Da, h2j5_j4, hterm_sq_rat]; grind
          _ = ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
              ((2 : Rat) * ((j + 1 : Nat) : Rat) *
                ((((n : Int) : Rat) + ((j : Int) : Rat) + 1) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2) *
                  ((aperyHalfTerm n j : Nat) : Rat)) *
                ((((n : Int) : Rat) + ((j : Int) : Rat) + 1) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2) *
                  ((aperyHalfTerm n j : Nat) : Rat))) := by rw [heq2_rat]
          _ = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
              ((2 : Rat) * ((j + 1 : Nat) : Rat) *
                ((((n + 1 : Nat) ^ 3 : Nat) : Rat) * (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
                  ((aperyHalfTerm n j : Nat) : Rat)) *
                (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
                ((((n : Int) : Rat) + ((j : Int) : Rat) + 2) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2))) := by grind
          _ = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
              ((2 : Rat) * ((j + 1 : Nat) : Rat) * (((n + 1 : Nat) : Rat) * ((D_a : Nat) : Rat)) *
                (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
                ((((n : Int) : Rat) + ((j : Int) : Rat) + 2) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2))) := by
              rw [← hDa_rat]
          _ = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
              ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹) *
              ((2 : Rat) * ((j + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) *
                (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
                ((((n : Int) : Rat) + ((j : Int) : Rat) + 2) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2))) *
              ((D_a : Nat) : Rat) := by rw [hcan_2j5]; grind
          _ = (((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
                ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ *
                ((2 : Rat) * ((j + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) *
                  (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
                  ((((n : Int) : Rat) + ((j : Int) : Rat) + 2) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2)))) *
              (((D_a : Nat) : Rat) * (((2 * (j + 1) ^ 5 : Nat) : Rat))) := by
              have hassoc : ∀ (A Z Zinv P D : Rat),
                  A * (Z * Zinv) * P * D = (A * Zinv * P) * (D * Z) := by intros; grind
              exact hassoc _ _ _ _ _
      have hpieceB :
          ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
            (((altSign j : Int) : Rat) / ((D_b : Nat) : Rat)) =
          baseFactor * (((((n + 1 : Nat) ^ 3 : Nat) : Rat)) *
            (((n : Int) : Rat) + ((j : Int) : Rat) + 1) * (((n : Int) : Rat) + ((j : Int) : Rat) + 2)) := by
        have hB_pos : (0 : Rat) < ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) :=
          rat_natCast_pos (Nat.mul_pos (certBinom_pos (by omega)) (certBinom_pos (by omega)))
        have hB_can := Rat.mul_inv_cancel ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) (rat_ne_zero_of_pos hB_pos)
        have hDb_split : ((D_b : Nat) : Rat) =
            (2 : Rat) * ((((j + 1) ^ 3 : Nat) : Rat)) * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) := by
          unfold D_b; rw [Rat.natCast_mul, Rat.natCast_mul]; rfl
        rw [hterm_sq_rat (n + 1) (j + 1), hDb_split]
        unfold baseFactor
        rw [h2j5_split]
        simp only [Rat.div_def]
        have h2_pos : (0 : Rat) < (2 : Rat) := by decide
        have hj3_pos : (0 : Rat) < ((((j + 1) ^ 3 : Nat) : Rat)) :=
          rat_natCast_pos (Nat.pow_pos (Nat.succ_pos j))
        rw [rat_inv_mul_distrib (rat_ne_zero_of_pos (rat_mul_pos h2_pos hj3_pos))
              (rat_ne_zero_of_pos hB_pos)
              (rat_ne_zero_of_pos (rat_mul_pos (rat_mul_pos h2_pos hj3_pos) hB_pos)),
            rat_inv_mul_distrib (rat_ne_zero_of_pos h2_pos) (rat_ne_zero_of_pos hj3_pos)
              (rat_ne_zero_of_pos (rat_mul_pos h2_pos hj3_pos)),
            rat_inv_mul_distrib (rat_ne_zero_of_pos h2_pos)
              (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hj2_pos))
              (rat_ne_zero_of_pos (rat_mul_pos h2_pos (rat_mul_pos hj3_pos hj2_pos))),
            rat_inv_mul_distrib (rat_ne_zero_of_pos hj3_pos) (rat_ne_zero_of_pos hj2_pos)
              (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hj2_pos))]
        have hj2_can := Rat.inv_mul_cancel (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))
          (rat_ne_zero_of_pos hj2_pos)
        calc ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) *
              (((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat)) *
              (((altSign j : Int) : Rat) * (((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                (((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat))⁻¹))
            = ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
              ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
              ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) *
              (((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) *
                (((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat))⁻¹) := by grind
          _ = ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
              ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
              (((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)))⁻¹ *
                ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
                  ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat))) := by
              rw [hB_can]
              calc ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                    ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                    ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat) * 1
                  = ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                    ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                    (1 * ((aperyHalfTerm (n + 1) (j + 1) : Nat) : Rat)) := by grind
                _ = _ := by rw [← hj2_can]; grind
          _ = _ := by rw [heq2_rat]; grind
      change ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
          (((altSign j : Int) : Rat) / ((D_a : Nat) : Rat) +
           ((altSign j : Int) : Rat) / ((D_b : Nat) : Rat)) = _
      have hdist_ab :
          ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
            (((altSign j : Int) : Rat) / ((D_a : Nat) : Rat) +
             ((altSign j : Int) : Rat) / ((D_b : Nat) : Rat)) =
          ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
            (((altSign j : Int) : Rat) / ((D_a : Nat) : Rat)) +
          ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
            (((altSign j : Int) : Rat) / ((D_b : Nat) : Rat)) := by grind
      rw [hdist_ab, hpieceA, hpieceB]
      grind
    have ht3_id : (((n ^ 3 : Nat) : Rat)) * ((aperyTerm (n - 1) (j + 1) : Nat) : Rat) *
        (aperyU (n - 1) (j + 1) - aperyU n j) =
        baseFactor *
          ((((n ^ 3 : Nat) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat)) *
            (((n : Int) : Rat) - ((j : Int) : Rat)) -
           (2 : Rat) * ((j + 1 : Nat) : Rat) * ((n : Int) : Rat) *
            ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
            (((n : Int) : Rat) - ((j : Int) : Rat))) := by
      by_cases hjge : n - 1 < j + 1
      · have hc0 : aperyTerm (n - 1) (j + 1) = 0 := by
          unfold aperyTerm aperyHalfTerm
          rw [certBinom_of_gt (n - 1) (j + 1) hjge]; simp
        rw [hc0]
        have hpoly0 : (((n : Int) : Rat) - 1 - ((j : Int) : Rat)) *
            (((n : Int) : Rat) - ((j : Int) : Rat)) = 0 := by
          by_cases hjeq1 : j = n - 1
          · have h1 : ((n : Int) : Rat) - 1 - ((j : Int) : Rat) = 0 := by
              have hi : ((n : Int) - 1 - (j : Int)) = 0 := by omega
              have hr := congrArg (fun z : Int => (z : Rat)) hi
              simp only [Rat.intCast_sub] at hr
              exact hr
            rw [h1]; grind
          · have hjeqn : j = n := by omega
            subst hjeqn
            grind
        change (((n ^ 3 : Nat) : Rat)) * (0 : Rat) * _ = _
        have hrhs0 : ((((n ^ 3 : Nat) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat)) *
            (((n : Int) : Rat) - ((j : Int) : Rat)) -
           (2 : Rat) * ((j + 1 : Nat) : Rat) * ((n : Int) : Rat) *
            ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
            (((n : Int) : Rat) - ((j : Int) : Rat))) =
          ((((n ^ 3 : Nat) : Rat)) -
            (2 : Rat) * ((j + 1 : Nat) : Rat) * ((n : Int) : Rat) *
              (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
          ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) *
            (((n : Int) : Rat) - ((j : Int) : Rat))) := by grind
        rw [hrhs0, hpoly0]
        grind
      · have hjle_m : j + 1 ≤ n - 1 := by omega
        let m := n - 1
        have hm_succ : m + 1 = n := by unfold m; omega
        have hdu_m : aperyU m (j + 1) - aperyU m j =
            ((altSign j : Int) : Rat) / (((2 * (j + 1) ^ 3 * aperyHalfTerm m (j + 1) : Nat) : Rat)) := by
          unfold aperyU
          rw [nat_min_eq_left hjle_m, nat_min_eq_left (by omega : j ≤ m), finSum_succ j]
          grind
        have hdu_n : aperyU n j - aperyU m j =
            ((altSign j : Int) : Rat) /
              (((n ^ 3 * certBinom m j * certBinom (n + j) j : Nat) : Rat)) := by
          have hs := aperyU_step_n m j (by omega)
          rw [hm_succ] at hs
          exact hs
        have hsplit_u : aperyU m (j + 1) - aperyU n j =
            (aperyU m (j + 1) - aperyU m j) - (aperyU n j - aperyU m j) := by grind
        change (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
            (aperyU m (j + 1) - aperyU n j) = _
        rw [hsplit_u, hdu_m, hdu_n]
        let D_m1 := 2 * (j + 1) ^ 3 * aperyHalfTerm m (j + 1)
        let D_m2 := n ^ 3 * certBinom m j * certBinom (n + j) j
        have hDm1_pos : (0 : Rat) < ((D_m1 : Nat) : Rat) :=
          rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos j)))
            (Nat.mul_pos (certBinom_pos hjle_m) (certBinom_pos (by omega))))
        have hDm2_pos : (0 : Rat) < ((D_m2 : Nat) : Rat) :=
          rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hn)
            (certBinom_pos (by omega))) (certBinom_pos (by omega)))
        have hp3_part1 :
            (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
              (((altSign j : Int) : Rat) / ((D_m1 : Nat) : Rat)) =
            baseFactor * ((((n ^ 3 : Nat) : Rat)) *
              (((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat))) := by
          have hBm_pos : (0 : Rat) < ((aperyHalfTerm m (j + 1) : Nat) : Rat) :=
            rat_natCast_pos (Nat.mul_pos (certBinom_pos hjle_m) (certBinom_pos (by omega)))
          have hBm_can := Rat.mul_inv_cancel ((aperyHalfTerm m (j + 1) : Nat) : Rat) (rat_ne_zero_of_pos hBm_pos)
          have hDm1_split : ((D_m1 : Nat) : Rat) =
              (2 : Rat) * ((((j + 1) ^ 3 : Nat) : Rat)) * ((aperyHalfTerm m (j + 1) : Nat) : Rat) := by
            unfold D_m1; rw [Rat.natCast_mul, Rat.natCast_mul]; rfl
          rw [hterm_sq_rat m (j + 1), hDm1_split]
          unfold baseFactor
          rw [h2j5_split]
          simp only [Rat.div_def]
          have h2_pos : (0 : Rat) < (2 : Rat) := by decide
          have hj3_pos : (0 : Rat) < ((((j + 1) ^ 3 : Nat) : Rat)) :=
            rat_natCast_pos (Nat.pow_pos (Nat.succ_pos j))
          have hj2_pos : (0 : Rat) < ((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat) :=
            rat_mul_pos (rat_natCast_pos (Nat.succ_pos j)) (rat_natCast_pos (Nat.succ_pos j))
          rw [rat_inv_mul_distrib (rat_ne_zero_of_pos (rat_mul_pos h2_pos hj3_pos))
                (rat_ne_zero_of_pos hBm_pos)
                (rat_ne_zero_of_pos (rat_mul_pos (rat_mul_pos h2_pos hj3_pos) hBm_pos)),
              rat_inv_mul_distrib (rat_ne_zero_of_pos h2_pos) (rat_ne_zero_of_pos hj3_pos)
                (rat_ne_zero_of_pos (rat_mul_pos h2_pos hj3_pos)),
              rat_inv_mul_distrib (rat_ne_zero_of_pos h2_pos)
                (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hj2_pos))
                (rat_ne_zero_of_pos (rat_mul_pos h2_pos (rat_mul_pos hj3_pos hj2_pos))),
              rat_inv_mul_distrib (rat_ne_zero_of_pos hj3_pos) (rat_ne_zero_of_pos hj2_pos)
                (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hj2_pos))]
          have hj2_can := Rat.inv_mul_cancel (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))
            (rat_ne_zero_of_pos hj2_pos)
          calc (((n ^ 3 : Nat) : Rat)) *
                (((aperyHalfTerm m (j + 1) : Nat) : Rat) * ((aperyHalfTerm m (j + 1) : Nat) : Rat)) *
                (((altSign j : Int) : Rat) * (((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                  (((aperyHalfTerm m (j + 1) : Nat) : Rat))⁻¹))
              = (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                ((aperyHalfTerm m (j + 1) : Nat) : Rat) *
                (((aperyHalfTerm m (j + 1) : Nat) : Rat) *
                  (((aperyHalfTerm m (j + 1) : Nat) : Rat))⁻¹) := by grind
            _ = (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                (((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)))⁻¹ *
                  ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
                    ((aperyHalfTerm m (j + 1) : Nat) : Rat))) := by
                rw [hBm_can]
                calc (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                      ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                      ((aperyHalfTerm m (j + 1) : Nat) : Rat) * 1
                    = (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                      ((2 : Rat)⁻¹ * (((((j + 1) ^ 3 : Nat) : Rat))⁻¹)) *
                      (1 * ((aperyHalfTerm m (j + 1) : Nat) : Rat)) := by grind
                  _ = _ := by rw [← hj2_can]; grind
            _ = _ := by
                have heq3_m : (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
                    ((aperyHalfTerm m (j + 1) : Nat) : Rat) =
                    (((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat)) *
                      ((aperyHalfTerm n j : Nat) : Rat) := heq3_rat
                rw [heq3_m]; grind
        have hm_step := certBinom_int_step_M m j
        rw [hm_succ] at hm_step
        have hDm2_rel : ((n : Int) : Rat) * ((D_m2 : Nat) : Rat) =
            (((n ^ 3 : Nat) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat)) *
              ((aperyHalfTerm n j : Nat) : Rat) := by
          have hm_rat := congrArg (fun z : Int => (z : Rat)) hm_step
          simp only [Rat.intCast_mul, Rat.intCast_sub] at hm_rat
          unfold D_m2 aperyHalfTerm
          rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
          have hcm1 : ((((certBinom m j : Nat) : Int) : Rat)) = ((certBinom m j : Nat) : Rat) := rfl
          have hcm2 : ((((certBinom n j : Nat) : Int) : Rat)) = ((certBinom n j : Nat) : Rat) := rfl
          rw [hcm1, hcm2] at hm_rat
          calc ((n : Int) : Rat) *
                ((((n ^ 3 : Nat) : Rat)) * ((certBinom m j : Nat) : Rat) *
                  ((certBinom (n + j) j : Nat) : Rat))
              = (((n ^ 3 : Nat) : Rat)) *
                (((n : Int) : Rat) * ((certBinom m j : Nat) : Rat)) *
                ((certBinom (n + j) j : Nat) : Rat) := by grind
            _ = (((n ^ 3 : Nat) : Rat)) *
                ((((n : Int) : Rat) - ((j : Int) : Rat)) * ((certBinom n j : Nat) : Rat)) *
                ((certBinom (n + j) j : Nat) : Rat) := by rw [← hm_rat]
            _ = _ := by grind
        have hp3_part2 :
            (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
              (((altSign j : Int) : Rat) / ((D_m2 : Nat) : Rat)) =
            baseFactor * ((2 : Rat) * ((j + 1 : Nat) : Rat) * ((n : Int) : Rat) *
              ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
              (((n : Int) : Rat) - ((j : Int) : Rat))) := by
          have hcan_Dm2 := Rat.mul_inv_cancel ((D_m2 : Nat) : Rat) (rat_ne_zero_of_pos hDm2_pos)
          have hcan_2j5 := Rat.mul_inv_cancel (((2 * (j + 1) ^ 5 : Nat) : Rat)) (rat_ne_zero_of_pos h2j5_pos)
          apply rat_eq_of_mul_eq_mul_right (rat_mul_pos hDm2_pos h2j5_pos)
          unfold baseFactor
          simp only [Rat.div_def]
          have h2j5_j4 : (((2 * (j + 1) ^ 5 : Nat) : Rat)) =
              (2 : Rat) * ((j + 1 : Nat) : Rat) *
                ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
                 (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) := by
            have hp : 2 * (j + 1) ^ 5 = 2 * (j + 1) * (((j + 1) * (j + 1)) * ((j + 1) * (j + 1))) := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
            rw [hp, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
            rfl
          have heq3_m : (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
              ((aperyHalfTerm m (j + 1) : Nat) : Rat) =
              (((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat)) *
                ((aperyHalfTerm n j : Nat) : Rat) := heq3_rat
          calc ((((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
                  (((altSign j : Int) : Rat) * (((D_m2 : Nat) : Rat))⁻¹)) *
                (((D_m2 : Nat) : Rat) * (((2 * (j + 1) ^ 5 : Nat) : Rat)))
              = (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                (((D_m2 : Nat) : Rat) * (((D_m2 : Nat) : Rat))⁻¹) *
                (((2 * (j + 1) ^ 5 : Nat) : Rat) * ((aperyTerm m (j + 1) : Nat) : Rat)) := by grind
            _ = (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                ((2 : Rat) * ((j + 1 : Nat) : Rat) *
                  ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) * ((aperyHalfTerm m (j + 1) : Nat) : Rat)) *
                  ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) * ((aperyHalfTerm m (j + 1) : Nat) : Rat))) := by
                rw [hcan_Dm2, h2j5_j4, hterm_sq_rat]; grind
            _ = (((n ^ 3 : Nat) : Rat)) * ((altSign j : Int) : Rat) *
                ((2 : Rat) * ((j + 1 : Nat) : Rat) *
                  ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat)) *
                    ((aperyHalfTerm n j : Nat) : Rat)) *
                  ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat)) *
                    ((aperyHalfTerm n j : Nat) : Rat))) := by rw [heq3_m]
            _ = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
                ((2 : Rat) * ((j + 1 : Nat) : Rat) *
                  ((((n ^ 3 : Nat) : Rat)) * (((n : Int) : Rat) - ((j : Int) : Rat)) *
                    ((aperyHalfTerm n j : Nat) : Rat)) *
                  ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
                  (((n : Int) : Rat) - ((j : Int) : Rat))) := by grind
            _ = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
                ((2 : Rat) * ((j + 1 : Nat) : Rat) * (((n : Int) : Rat) * ((D_m2 : Nat) : Rat)) *
                  ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
                  (((n : Int) : Rat) - ((j : Int) : Rat))) := by rw [← hDm2_rel]
            _ = (((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
                  ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ *
                  ((2 : Rat) * ((j + 1 : Nat) : Rat) * ((n : Int) : Rat) *
                    ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
                    (((n : Int) : Rat) - ((j : Int) : Rat)))) *
                (((D_m2 : Nat) : Rat) * (((2 * (j + 1) ^ 5 : Nat) : Rat))) := by
                calc ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
                      ((2 : Rat) * ((j + 1 : Nat) : Rat) * (((n : Int) : Rat) * ((D_m2 : Nat) : Rat)) *
                        ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
                        (((n : Int) : Rat) - ((j : Int) : Rat)))
                    = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
                      ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹) *
                      ((2 : Rat) * ((j + 1 : Nat) : Rat) * (((n : Int) : Rat) * ((D_m2 : Nat) : Rat)) *
                        ((((n : Int) : Rat) - 1 - ((j : Int) : Rat)) * (((n : Int) : Rat) - 1 - ((j : Int) : Rat))) *
                        (((n : Int) : Rat) - ((j : Int) : Rat))) := by rw [hcan_2j5]; grind
                  _ = _ := by grind
        change (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
            (((altSign j : Int) : Rat) / ((D_m1 : Nat) : Rat) -
             ((altSign j : Int) : Rat) / ((D_m2 : Nat) : Rat)) = _
        have hdist_m :
            (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
              (((altSign j : Int) : Rat) / ((D_m1 : Nat) : Rat) -
               ((altSign j : Int) : Rat) / ((D_m2 : Nat) : Rat)) =
            (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
              (((altSign j : Int) : Rat) / ((D_m1 : Nat) : Rat)) -
            (((n ^ 3 : Nat) : Rat)) * ((aperyTerm m (j + 1) : Nat) : Rat) *
              (((altSign j : Int) : Rat) / ((D_m2 : Nat) : Rat)) := by grind
        rw [hdist_m, hp3_part1, hp3_part2]
        grind
    have hj_idx : j + 1 + 1 = j + 2 := rfl
    rw [hj_idx] at hpz ⊢
    have hlhs_decomp :
        ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) * aperyU (n + 1) (j + 1) -
          ((aperyRecPoly n : Int) : Rat) * ((aperyTerm n (j + 1) : Nat) : Rat) * aperyU n (j + 1) +
          (((n ^ 3 : Nat) : Rat)) * ((aperyTerm (n - 1) (j + 1) : Nat) : Rat) * aperyU (n - 1) (j + 1) =
        (((aperyWZ_G n (j + 2) : Int) : Rat) - ((aperyWZ_G n (j + 1) : Int) : Rat)) * aperyU n j +
          ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) (j + 1) : Nat) : Rat) *
            (aperyU (n + 1) (j + 1) - aperyU n j) -
          ((aperyRecPoly n : Int) : Rat) * (((aperyTerm n (j + 1) : Nat) : Rat) *
            (aperyU n (j + 1) - aperyU n j)) +
          (((n ^ 3 : Nat) : Rat)) * ((aperyTerm (n - 1) (j + 1) : Nat) : Rat) *
            (aperyU (n - 1) (j + 1) - aperyU n j) := by
      rw [← hpz]; grind
    rw [hlhs_decomp, ht1_id, ht2_id, ht3_id]
    have hG2_def : ((aperyWZ_G n (j + 2) : Int) : Rat) =
        (4 * (2 * ((n : Int) : Rat) + 1) *
          ((((j : Int) : Rat) + 1) * (2 * (((j : Int) : Rat) + 1) + 1) -
            (2 * ((n : Int) : Rat) + 1) * (2 * ((n : Int) : Rat) + 1))) *
        ((aperyTerm n (j + 1) : Nat) : Rat) := by
      unfold aperyWZ_G
      simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub]
      have hj1c : ((((j + 1 : Nat) : Int) : Rat)) = ((j : Int) : Rat) + 1 := by
        have h : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
        rw [h, Rat.intCast_add]; rfl
      rw [hj1c]
      rfl
    have hG2_diff : ((aperyWZ_G n (j + 2) : Int) : Rat) * (aperyU n (j + 1) - aperyU n j) =
        (4 * (2 * ((n : Int) : Rat) + 1) *
          ((((j : Int) : Rat) + 1) * (2 * (((j : Int) : Rat) + 1) + 1) -
            (2 * ((n : Int) : Rat) + 1) * (2 * ((n : Int) : Rat) + 1))) *
        (baseFactor * (((n : Int) : Rat) - ((j : Int) : Rat)) *
          (((n : Int) : Rat) + ((j : Int) : Rat) + 1)) := by
      calc ((aperyWZ_G n (j + 2) : Int) : Rat) * (aperyU n (j + 1) - aperyU n j)
          = (4 * (2 * ((n : Int) : Rat) + 1) *
              ((((j : Int) : Rat) + 1) * (2 * (((j : Int) : Rat) + 1) + 1) -
                (2 * ((n : Int) : Rat) + 1) * (2 * ((n : Int) : Rat) + 1))) *
            (((aperyTerm n (j + 1) : Nat) : Rat) * (aperyU n (j + 1) - aperyU n j)) := by
            rw [hG2_def]; grind
        _ = _ := by rw [ht2_id]
    have hrhs_decomp :
        aperyWZ_Ha n (j + 2) - aperyWZ_Ha n (j + 1) =
        (((aperyWZ_G n (j + 2) : Int) : Rat) - ((aperyWZ_G n (j + 1) : Int) : Rat)) * aperyU n j +
          ((aperyWZ_G n (j + 2) : Int) : Rat) * (aperyU n (j + 1) - aperyU n j) -
          (((5 * (2 * (n : Int) + 1) * ((j + 1 : Nat) : Int) * altSign (j + 1) *
              ((aperyHalfTerm n (j + 1) : Nat) : Int) : Int) : Rat)) / (((n * (n + 1) : Nat) : Rat)) +
          (((5 * (2 * (n : Int) + 1) * (j : Int) * altSign j *
              ((aperyHalfTerm n j : Nat) : Int) : Int) : Rat)) / (((n * (n + 1) : Nat) : Rat)) := by
      unfold aperyWZ_Ha; grind
    rw [hrhs_decomp, hG2_diff]
    let M_den : Rat := (((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat))
    have hnn1_pos : (0 : Rat) < (((n * (n + 1) : Nat) : Rat)) :=
      rat_natCast_pos (Nat.mul_pos hn (Nat.succ_pos n))
    have hM_pos : (0 : Rat) < M_den := rat_mul_pos h2j5_pos hnn1_pos
    apply rat_eq_of_mul_eq_mul_right hM_pos
    have htop_dist : ∀ (U A B C M : Rat),
        (U + A - B + C) * M = U * M + A * M - B * M + C * M := by
      intros; grind
    rw [htop_dist, htop_dist]
    unfold M_den baseFactor
    rw [altSign_succ]
    simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_neg, Rat.div_def]
    have hcan_2j5 := Rat.inv_mul_cancel (((2 * (j + 1) ^ 5 : Nat) : Rat)) (rat_ne_zero_of_pos h2j5_pos)
    have hcan_nn1 := Rat.inv_mul_cancel (((n * (n + 1) : Nat) : Rat)) (rat_ne_zero_of_pos hnn1_pos)
    have h2j5_exp : (((2 * (j + 1) ^ 5 : Nat) : Rat)) =
        (2 : Rat) * ((j + 1 : Nat) : Rat) *
          ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
           (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) := by
      have hnat : 2 * (j + 1) ^ 5 = 2 * (j + 1) * (((j + 1) * (j + 1)) * ((j + 1) * (j + 1))) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [hnat, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
      rfl
    have hR2_clean :
        ((j + 1 : Nat) : Rat) * ((aperyHalfTerm n (j + 1) : Nat) : Rat) *
          (((2 * (j + 1) ^ 5 : Nat) : Rat)) =
        (2 : Rat) * ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
          (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) *
          (((n : Int) : Rat) - ((j : Int) : Rat)) * (((n : Int) : Rat) + ((j : Int) : Rat) + 1) *
          ((aperyHalfTerm n j : Nat) : Rat) := by
      rw [h2j5_exp]
      calc ((j + 1 : Nat) : Rat) * ((aperyHalfTerm n (j + 1) : Nat) : Rat) *
            ((2 : Rat) * ((j + 1 : Nat) : Rat) *
              ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
               (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))))
          = (2 : Rat) * (((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
              ((aperyHalfTerm n (j + 1) : Nat) : Rat))) *
            ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
             (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) := by grind
        _ = (2 : Rat) * ((((n : Int) : Rat) - ((j : Int) : Rat)) *
              (((n : Int) : Rat) + ((j : Int) : Rat) + 1) * ((aperyHalfTerm n j : Nat) : Rat)) *
            ((((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)) *
             (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat))) := by rw [heq1_rat]
        _ = _ := by grind
    have hnn1_exp : (((n * (n + 1) : Nat) : Rat)) =
        ((n : Int) : Rat) * (((n : Int) : Rat) + 1) := by
      rw [Rat.natCast_mul, Rat.natCast_add]; rfl
    have hn1_exp : (((n + 1 : Nat) : Rat)) = ((n : Int) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    have hn3_exp : (((n ^ 3 : Nat) : Rat)) = ((n : Int) : Rat) * ((n : Int) : Rat) * ((n : Int) : Rat) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Rat.natCast_mul]; rfl
    have hnp1_3_exp : ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) =
        (((n : Int) : Rat) + 1) * (((n : Int) : Rat) + 1) * (((n : Int) : Rat) + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Rat.natCast_mul, hn1_exp]
    have hj1_exp : (((j + 1 : Nat) : Rat)) = ((j : Int) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    have hj1_int_exp : ((((j + 1 : Nat) : Int) : Rat)) = ((j + 1 : Nat) : Rat) := rfl
    rw [hj1_int_exp]
    have hcancel_base : ∀ X : Rat,
        (((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
          ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ * X) *
        ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat))) =
        ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) * X *
          (((n * (n + 1) : Nat) : Rat)) := by
      intro X
      calc (((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
              ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ * X) *
            ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat)))
          = ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) * X *
            (((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ * (((2 * (j + 1) ^ 5 : Nat) : Rat))) *
            (((n * (n + 1) : Nat) : Rat)) := by grind
        _ = _ := by rw [hcan_2j5]; grind
    have hcancel_nn1 : ∀ Y : Rat,
        (Y * ((((n * (n + 1) : Nat) : Rat)))⁻¹) *
        ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat))) =
        Y * (((2 * (j + 1) ^ 5 : Nat) : Rat)) := by
      intro Y
      calc (Y * ((((n * (n + 1) : Nat) : Rat)))⁻¹) *
            ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat)))
          = Y * (((2 * (j + 1) ^ 5 : Nat) : Rat)) *
            (((((n * (n + 1) : Nat) : Rat)))⁻¹ * (((n * (n + 1) : Nat) : Rat))) := by grind
        _ = _ := by rw [hcan_nn1]; grind
    have hmid_base2 : ∀ C X₁ X₂ : Rat,
        (C * ((((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
          ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ * X₁) * X₂)) *
        ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat))) =
        C * ((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) * (X₁ * X₂) *
          (((n * (n + 1) : Nat) : Rat)) := by
      intro C X₁ X₂
      calc (C * ((((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
              ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ * X₁) * X₂)) *
            ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat)))
          = C * ((((altSign j : Int) : Rat) * ((aperyHalfTerm n j : Nat) : Rat) *
              ((((2 * (j + 1) ^ 5 : Nat) : Rat)))⁻¹ * (X₁ * X₂)) *
            ((((2 * (j + 1) ^ 5 : Nat) : Rat)) * (((n * (n + 1) : Nat) : Rat)))) := by grind
        _ = _ := by rw [hcancel_base]; grind
    rw [hcancel_base, hcancel_base, hmid_base2, hmid_base2, hcancel_nn1, hcancel_nn1]
    unfold aperyRecPoly
    simp only [Rat.intCast_mul, Rat.intCast_add]
    have hB_cast1 : ((((aperyHalfTerm n (j + 1) : Nat) : Int) : Rat)) =
        ((aperyHalfTerm n (j + 1) : Nat) : Rat) := rfl
    have hB_cast0 : ((((aperyHalfTerm n j : Nat) : Int) : Rat)) =
        ((aperyHalfTerm n j : Nat) : Rat) := rfl
    rw [hB_cast1, hB_cast0]
    have hR2_rew :
        ((5 : Int) : Rat) * (((2 : Int) : Rat) * ((n : Int) : Rat) + ((1 : Int) : Rat)) *
          ((j + 1 : Nat) : Rat) * (-((altSign j : Int) : Rat)) *
          ((aperyHalfTerm n (j + 1) : Nat) : Rat) * (((2 * (j + 1) ^ 5 : Nat) : Rat)) =
        -((5 : Int) : Rat) * (((2 : Int) : Rat) * ((n : Int) : Rat) + ((1 : Int) : Rat)) *
          ((altSign j : Int) : Rat) *
          (((j + 1 : Nat) : Rat) * ((aperyHalfTerm n (j + 1) : Nat) : Rat) *
            (((2 * (j + 1) ^ 5 : Nat) : Rat))) := by grind
    rw [hR2_rew, hR2_clean, h2j5_exp, hnn1_exp, hn1_exp, hn3_exp, hnp1_3_exp, hj1_exp]
    have h5 : (((5 : Int) : Rat)) = 5 := rfl
    have h2 : (((2 : Int) : Rat)) = 2 := rfl
    have h1 : (((1 : Int) : Rat)) = 1 := rfl
    have h34 : (((34 : Int) : Rat)) = 34 := rfl
    have h51 : (((51 : Int) : Rat)) = 51 := rfl
    have h27 : (((27 : Int) : Rat)) = 27 := rfl
    rw [h5, h2, h1, h34, h51, h27]
    have hpoly2 := apery_secondary_wz_poly_id ((n : Int) : Rat) ((j : Int) : Rat)
    have hlhs_f : ∀ (U S B A P X C N : Rat),
        U + S * B * A * N - P * S * B * X * N + S * B * C * N =
          U + (S * B) * ((A - P * X + C) * N) := by intros; grind
    rw [hlhs_f, hpoly2]
    grind

/-- Telescoping sum for `finSum` over `Rat`. -/
theorem finSum_telescope (m : Nat) (g : Nat → Rat) :
    finSum m (fun k => g (k + 1) - g k) = g m - g 0 := by
  induction m with
  | zero => simp [finSum]; grind
  | succ s ih =>
    rw [finSum_succ, ih]
    grind

/-- **Apéry Secondary 3-Term Recurrence (`aperyA_recurrence`)**:
For every `n ≥ 1`,
`(n + 1)^3 a_{n+1} - (34 n^3 + 51 n^2 + 27 n + 5) a_n + n^3 a_{n-1} = 0`. -/
theorem aperyA_recurrence {n : Nat} (hn : 1 ≤ n) :
    ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * aperyA (n + 1) -
      ((aperyRecPoly n : Int) : Rat) * aperyA n +
      (((n ^ 3 : Nat) : Rat)) * aperyA (n - 1) = 0 := by
  have hterm_zero : ∀ m k : Nat, m < k → aperyTerm m k = 0 := by
    intro m k hmk; unfold aperyTerm aperyHalfTerm; rw [certBinom_of_gt m k hmk]; simp
  have hext : ∀ m d : Nat,
      finSum (m + 1 + d) (fun k => ((aperyTerm m k : Nat) : Rat) * aperyU m k) = aperyA m := by
    intro m d
    induction d with
    | zero => rfl
    | succ s ih =>
      have hs : (m + 1) + (s + 1) = ((m + 1) + s) + 1 := by omega
      rw [hs, finSum_succ, ih, hterm_zero m ((m + 1) + s) (by omega)]
      change aperyA m + (0 : Rat) * _ = aperyA m
      grind
  have he1 : aperyA (n + 1) = finSum (n + 2) (fun k => ((aperyTerm (n + 1) k : Nat) : Rat) * aperyU (n + 1) k) :=
    (hext (n + 1) 0).symm
  have he2 : aperyA n = finSum (n + 2) (fun k => ((aperyTerm n k : Nat) : Rat) * aperyU n k) := by
    have h := (hext n 1).symm
    have hs : n + 1 + 1 = n + 2 := rfl
    rw [hs] at h; exact h
  have he3 : aperyA (n - 1) = finSum (n + 2) (fun k => ((aperyTerm (n - 1) k : Nat) : Rat) * aperyU (n - 1) k) := by
    have h := (hext (n - 1) 2).symm
    have hs : (n - 1) + 1 + 2 = n + 2 := by omega
    rw [hs] at h; exact h
  rw [he1, he2, he3]
  have hsub_sum : ∀ (L : Nat) (f g : Nat → Rat),
      finSum L f - finSum L g = finSum L (fun k => f k - g k) := by
    intro L f g; induction L with
    | zero => simp [finSum]; grind
    | succ s ih => simp only [finSum_succ, ← ih]; grind
  rw [← finSum_const_mul, ← finSum_const_mul, ← finSum_const_mul, hsub_sum, ← finSum_add]
  have hcong : finSum (n + 2) (fun k =>
      ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * (((aperyTerm (n + 1) k : Nat) : Rat) * aperyU (n + 1) k) -
        ((aperyRecPoly n : Int) : Rat) * (((aperyTerm n k : Nat) : Rat) * aperyU n k) +
        (((n ^ 3 : Nat) : Rat)) * (((aperyTerm (n - 1) k : Nat) : Rat) * aperyU (n - 1) k)) =
      finSum (n + 2) (fun k => aperyWZ_Ha n (k + 1) - aperyWZ_Ha n k) := by
    refine finSum_congr (n + 2) ?_
    intro k hk
    have ha :
        ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * (((aperyTerm (n + 1) k : Nat) : Rat) * aperyU (n + 1) k) -
          ((aperyRecPoly n : Int) : Rat) * (((aperyTerm n k : Nat) : Rat) * aperyU n k) +
          (((n ^ 3 : Nat) : Rat)) * (((aperyTerm (n - 1) k : Nat) : Rat) * aperyU (n - 1) k) =
        ((((n + 1 : Nat) ^ 3 : Nat) : Rat)) * ((aperyTerm (n + 1) k : Nat) : Rat) * aperyU (n + 1) k -
          ((aperyRecPoly n : Int) : Rat) * ((aperyTerm n k : Nat) : Rat) * aperyU n k +
          (((n ^ 3 : Nat) : Rat)) * ((aperyTerm (n - 1) k : Nat) : Rat) * aperyU (n - 1) k := by grind
    rw [ha]
    exact apery_secondary_wz_step hn (by omega)
  rw [hcong, finSum_telescope (n + 2) (aperyWZ_Ha n)]
  have h0 : aperyWZ_Ha n 0 = 0 := rfl
  have htop : aperyWZ_Ha n (n + 2) = 0 := by
    simp only [aperyWZ_Ha, aperyWZ_G]
    rw [hterm_zero n (n + 1) (Nat.lt_succ_self n)]
    have hb0 : aperyHalfTerm n (n + 1) = 0 := by
      unfold aperyHalfTerm; rw [certBinom_of_gt n (n + 1) (Nat.lt_succ_self n)]; simp
    rw [hb0]
    have hz1 : (4 * (2 * (n : Int) + 1) *
        (((n + 1 : Nat) : Int) * (2 * ((n + 1 : Nat) : Int) + 1) - (2 * (n : Int) + 1) * (2 * (n : Int) + 1)) *
        ((0 : Nat) : Int) : Int) = 0 := by omega
    have hz2 : (5 * (2 * (n : Int) + 1) * ((n + 1 : Nat) : Int) * altSign (n + 1) * ((0 : Nat) : Int) : Int) = 0 := by
      omega
    rw [hz1, hz2]
    change (0 : Rat) * _ - (0 : Rat) / _ = 0
    rw [Rat.div_def]; grind
  rw [htop, h0]
  grind

/-- **Apéry Casorati Determinant Identity (`apery_casorati`)**:
For every `n : Nat`,
`a_{n+1} * b_n - a_n * b_{n+1} = 6 / (n + 1)^3`. -/
theorem apery_casorati :
    ∀ n : Nat,
      aperyA (n + 1) * ((aperyB n : Nat) : Rat) - aperyA n * ((aperyB (n + 1) : Nat) : Rat) =
        (6 : Rat) / ((((n + 1) ^ 3 : Nat) : Rat))
  | 0 => by
    have ha0 : aperyA 0 = 0 := by
      unfold aperyA aperyU zeta3Partial
      have hm0 : min 0 0 = 0 := rfl
      simp only [finSum, hm0]
      grind
    have hb0 : ((aperyB 0 : Nat) : Rat) = 1 := rfl
    have ha1 : aperyA 1 = 6 := by
      unfold aperyA aperyU zeta3Partial
      have hm01 : min 0 1 = 0 := rfl
      have hm11 : min 1 1 = 1 := rfl
      simp only [finSum, hm01, hm11, aperyTerm, aperyHalfTerm, certBinom, altSign]
      simp only [Rat.div_def]
      have hc1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
      have hc4 := Rat.mul_inv_cancel (4 : Rat) (by decide)
      grind
    rw [ha0, hb0, ha1]
    simp only [Nat.zero_add, Nat.one_pow, Rat.div_def]
    have hc1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
    grind
  | m + 1 => by
    have ih := apery_casorati m
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hrecA := aperyA_recurrence hn
    have hrecB_int := congrArg (fun z : Int => (z : Rat)) (aperyB_recurrence hn)
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hrecB_int
    have hc_p3 : ∀ k : Nat, (((((k : Nat) : Int) ^ 3 : Int) : Rat)) = (((k ^ 3 : Nat) : Rat)) := by
      intro k
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
                 Rat.intCast_mul, Rat.natCast_mul]
      rfl
    rw [hc_p3 (n + 1), hc_p3 n] at hrecB_int
    have hbc : ∀ k : Nat, ((((aperyB k : Nat) : Int) : Rat)) = ((aperyB k : Nat) : Rat) := fun _ => rfl
    rw [hbc, hbc, hbc] at hrecB_int
    have hnm1 : n - 1 = m := rfl
    rw [hnm1] at hrecA hrecB_int
    have hnp1_pos : (0 : Rat) < ((((n + 1) ^ 3 : Nat) : Rat)) :=
      rat_natCast_pos (Nat.pow_pos (Nat.succ_pos n))
    have hn3_pos : (0 : Rat) < (((n ^ 3 : Nat) : Rat)) :=
      rat_natCast_pos (Nat.pow_pos hn)
    have hcan_np1 := Rat.mul_inv_cancel ((((n + 1) ^ 3 : Nat) : Rat)) (rat_ne_zero_of_pos hnp1_pos)
    have hcan_n3 := Rat.mul_inv_cancel (((n ^ 3 : Nat) : Rat)) (rat_ne_zero_of_pos hn3_pos)
    apply rat_eq_of_mul_eq_mul_left hnp1_pos
    change ((((n + 1) ^ 3 : Nat) : Rat)) *
        (aperyA (n + 1) * ((aperyB n : Nat) : Rat) - aperyA n * ((aperyB (n + 1) : Nat) : Rat)) =
      ((((n + 1) ^ 3 : Nat) : Rat)) * ((6 : Rat) / ((((n + 1) ^ 3 : Nat) : Rat)))
    have hrhs6 : ((((n + 1) ^ 3 : Nat) : Rat)) * ((6 : Rat) / ((((n + 1) ^ 3 : Nat) : Rat))) = 6 := by
      rw [Rat.div_def]
      calc ((((n + 1) ^ 3 : Nat) : Rat)) * ((6 : Rat) * (((((n + 1) ^ 3 : Nat) : Rat)))⁻¹)
          = (6 : Rat) * (((((n + 1) ^ 3 : Nat) : Rat)) * (((((n + 1) ^ 3 : Nat) : Rat)))⁻¹) := by grind
        _ = 6 := by rw [hcan_np1]; grind
    have hih6 : (((n ^ 3 : Nat) : Rat)) *
        (aperyA n * ((aperyB m : Nat) : Rat) - aperyA m * ((aperyB n : Nat) : Rat)) = 6 := by
      change (((((m + 1) ^ 3 : Nat) : Rat))) * _ = 6
      rw [ih, Rat.div_def]
      calc (((((m + 1) ^ 3 : Nat) : Rat))) * ((6 : Rat) * ((((((m + 1) ^ 3 : Nat) : Rat))))⁻¹)
          = (6 : Rat) * ((((((m + 1) ^ 3 : Nat) : Rat))) * ((((((m + 1) ^ 3 : Nat) : Rat))))⁻¹) := by grind
        _ = 6 := by rw [hcan_n3]; grind
    have hwron :
        ((((n + 1) ^ 3 : Nat) : Rat)) *
          (aperyA (n + 1) * ((aperyB n : Nat) : Rat) - aperyA n * ((aperyB (n + 1) : Nat) : Rat)) =
        ((((((n + 1) ^ 3 : Nat) : Rat)) * aperyA (n + 1) - ((aperyRecPoly n : Int) : Rat) * aperyA n +
            (((n ^ 3 : Nat) : Rat)) * aperyA m) * ((aperyB n : Nat) : Rat)) -
        (aperyA n * ((((((n + 1) ^ 3 : Nat) : Rat)) * ((aperyB (n + 1) : Nat) : Rat) -
            ((aperyRecPoly n : Int) : Rat) * ((aperyB n : Nat) : Rat) +
            (((n ^ 3 : Nat) : Rat)) * ((aperyB m : Nat) : Rat)))) +
        (((n ^ 3 : Nat) : Rat)) *
          (aperyA n * ((aperyB m : Nat) : Rat) - aperyA m * ((aperyB n : Nat) : Rat)) := by grind
    rw [hwron, hrecA, hrecB_int, hih6, hrhs6]
    grind

/-- Harmonic proximity bound `|a_n / b_n - zeta3Partial n| ≤ 1 / n` for all `n ≥ 1`. -/
theorem apery_harmonic_approx {n : Nat} (hn : 1 ≤ n) :
    ratAbs (aperyA n / ((aperyB n : Nat) : Rat) - zeta3Partial n) ≤
      (1 : Rat) / ((n : Nat) : Rat) := by
  have hn_pos : (0 : Rat) < ((n : Nat) : Rat) := rat_natCast_pos hn
  have hbn_pos : (0 : Rat) < ((aperyB n : Nat) : Rat) := rat_natCast_pos (aperyB_pos n)
  have hbn_can := Rat.mul_inv_cancel ((aperyB n : Nat) : Rat) (rat_ne_zero_of_pos hbn_pos)
  have hu_bound : ∀ k : Nat, k ≤ n →
      ratAbs (aperyU n k - zeta3Partial n) ≤ (1 : Rat) / ((n : Nat) : Rat) := by
    intro k hkn
    unfold aperyU
    rw [nat_min_eq_left hkn]
    have hcancel_H : (zeta3Partial n +
        finSum k (fun j => ((altSign j : Int) : Rat) /
          (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))) -
        zeta3Partial n =
        finSum k (fun j => ((altSign j : Int) : Rat) /
          (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat))) := by grind
    rw [hcancel_H]
    have hterm_le : ∀ j : Nat, j < k →
        ratAbs (((altSign j : Int) : Rat) /
          (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat))) ≤
        (1 : Rat) / (((n * n : Nat) : Rat)) := by
      intro j hj
      let m := j + 1
      have h1 : n ≤ m * certBinom n m := by
        have hs : n = (n - 1) + 1 := by omega
        conv => rhs; arg 2; arg 1; rw [hs]
        change n ≤ (j + 1) * certBinom ((n - 1) + 1) (j + 1)
        rw [certBinom_succ_mul (n - 1) j, ← hs]
        have hc_pos : 1 ≤ certBinom (n - 1) j := certBinom_pos (by omega)
        have hm := Nat.mul_le_mul_left n hc_pos
        rw [Nat.mul_one] at hm; exact hm
      have h2 : n ≤ m * certBinom (n + m) m := by
        have hs : n + m = (n + j) + 1 := by unfold m; omega
        change n ≤ (j + 1) * certBinom (n + m) (j + 1)
        rw [hs, certBinom_succ_mul (n + j) j]
        have hc_pos : 1 ≤ certBinom (n + j) j := certBinom_pos (by omega)
        have hm := Nat.mul_le_mul_left (n + j + 1) hc_pos
        rw [Nat.mul_one] at hm
        omega
      have hnn_le : n * n ≤ 2 * m ^ 3 * aperyHalfTerm n m := by
        unfold aperyHalfTerm
        have hmul12 : n * n ≤ (m * certBinom n m) * (m * certBinom (n + m) m) :=
          Nat.mul_le_mul h1 h2
        have hm2_le : m * m ≤ 2 * m ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have hm1 : 1 ≤ 2 * m := by unfold m; omega
          have h := Nat.mul_le_mul_right (m * m) hm1
          grind
        calc n * n ≤ (m * certBinom n m) * (m * certBinom (n + m) m) := hmul12
          _ = (m * m) * (certBinom n m * certBinom (n + m) m) := by grind
          _ ≤ (2 * m ^ 3) * (certBinom n m * certBinom (n + m) m) := Nat.mul_le_mul_right _ hm2_le
      have halt_abs : ratAbs ((altSign j : Int) : Rat) = 1 := by
        unfold altSign
        by_cases hev : j % 2 = 0
        · simp only [hev]; unfold ratAbs; split <;> grind
        · have hod : j % 2 = 1 := by omega
          simp only [hod]; unfold ratAbs; split <;> grind
      let D := 2 * m ^ 3 * aperyHalfTerm n m
      have hD_pos : (0 : Rat) < ((D : Nat) : Rat) :=
        rat_natCast_pos (Nat.lt_of_lt_of_le (Nat.mul_pos hn hn) hnn_le)
      change ratAbs (((altSign j : Int) : Rat) / ((D : Nat) : Rat)) ≤ _
      rw [Rat.div_def, ratAbs_mul, halt_abs,
          ratAbs_of_nonneg (by have := rat_inv_pos hD_pos; grind)]
      rw [← Rat.div_def]
      apply rat_div_le_of_le_mul hD_pos
      rw [Rat.div_def]
      have hnn_rpos : (0 : Rat) < ((n * n : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos hn hn)
      have hm := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hnn_le)
        (show (0 : Rat) ≤ 1 * (((n * n : Nat) : Rat))⁻¹ by have := rat_inv_pos hnn_rpos; grind)
      have hcan : 1 * (((n * n : Nat) : Rat))⁻¹ * ((n * n : Nat) : Rat) = 1 := by
        rw [Rat.one_mul, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hnn_rpos)]
      rw [hcan] at hm
      exact hm
    have hsum_abs : ∀ r : Nat, r ≤ k →
        ratAbs (finSum r (fun j => ((altSign j : Int) : Rat) /
          (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))) ≤
        ((r : Nat) : Rat) / (((n * n : Nat) : Rat)) := by
      intro r hrk
      induction r with
      | zero =>
        simp only [finSum_zero]
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0]
        change (0 : Rat) ≤ (0 : Rat) / _
        rw [Rat.div_def]; grind
      | succ s ih =>
        rw [finSum_succ]
        have ht := ratAbs_add
          (finSum s (fun j => ((altSign j : Int) : Rat) /
            (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat))))
          (((altSign s : Int) : Rat) /
            (((2 * (s + 1) ^ 3 * aperyHalfTerm n (s + 1) : Nat) : Rat)))
        have ih_s := ih (by omega)
        have hlast := hterm_le s (by omega)
        have hcomb : ((s : Nat) : Rat) / (((n * n : Nat) : Rat)) +
            (1 : Rat) / (((n * n : Nat) : Rat)) =
            ((s + 1 : Nat) : Rat) / (((n * n : Nat) : Rat)) := by
          rw [Rat.natCast_add]
          simp only [Rat.div_def]
          grind
        grind
    have hk_le : ratAbs (finSum k (fun j => ((altSign j : Int) : Rat) /
        (((2 * (j + 1) ^ 3 * aperyHalfTerm n (j + 1) : Nat) : Rat)))) ≤
        ((k : Nat) : Rat) / (((n * n : Nat) : Rat)) := hsum_abs k (Nat.le_refl k)
    have hkn_div : ((k : Nat) : Rat) / (((n * n : Nat) : Rat)) ≤
        (1 : Rat) / ((n : Nat) : Rat) := by
      have hnn_rpos : (0 : Rat) < ((n * n : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos hn hn)
      apply rat_div_le_of_le_mul hnn_rpos
      rw [Rat.natCast_mul, Rat.div_def]
      have hcan := Rat.inv_mul_cancel ((n : Nat) : Rat) (rat_ne_zero_of_pos hn_pos)
      have hr : (1 * (((n : Nat) : Rat))⁻¹) * (((n : Nat) : Rat) * ((n : Nat) : Rat)) =
          ((n : Nat) : Rat) := by
        calc (1 * (((n : Nat) : Rat))⁻¹) * (((n : Nat) : Rat) * ((n : Nat) : Rat))
            = ((((n : Nat) : Rat))⁻¹ * ((n : Nat) : Rat)) * ((n : Nat) : Rat) := by grind
          _ = ((n : Nat) : Rat) := by rw [hcan]; grind
      rw [hr]
      exact Rat.natCast_le_natCast.mpr hkn
    exact Rat.le_trans hk_le hkn_div
  have hbn_sum : ((aperyB n : Nat) : Rat) =
      finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat)) := by
    unfold aperyB
    induction (n + 1) with
    | zero => rfl
    | succ s ih =>
      simp only [aperyNatSum, finSum_succ, Rat.natCast_add, ih]
  have hdiff_num : aperyA n - ((aperyB n : Nat) : Rat) * zeta3Partial n =
      finSum (n + 1) (fun k =>
        ((aperyTerm n k : Nat) : Rat) * (aperyU n k - zeta3Partial n)) := by
    unfold aperyA
    rw [hbn_sum]
    have hm : finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat)) * zeta3Partial n =
        finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat) * zeta3Partial n) := by
      have h := finSum_const_mul (n + 1) (zeta3Partial n) (fun k => ((aperyTerm n k : Nat) : Rat))
      calc finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat)) * zeta3Partial n
          = zeta3Partial n * finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat)) := by grind
        _ = finSum (n + 1) (fun k => zeta3Partial n * ((aperyTerm n k : Nat) : Rat)) := h.symm
        _ = finSum (n + 1) (fun k => ((aperyTerm n k : Nat) : Rat) * zeta3Partial n) :=
          finSum_congr (n + 1) (fun _ _ => by grind)
    rw [hm]
    have hsub : ∀ (L : Nat) (f g : Nat → Rat),
        finSum L f - finSum L g = finSum L (fun k => f k - g k) := by
      intro L f g; induction L with
      | zero => simp [finSum]; grind
      | succ s ih => simp only [finSum_succ, ← ih]; grind
    rw [hsub]
    refine finSum_congr (n + 1) (fun _ _ => by grind)
  have hw_sum : ∀ L : Nat, L ≤ n + 1 →
      ratAbs (finSum L (fun k =>
        ((aperyTerm n k : Nat) : Rat) * (aperyU n k - zeta3Partial n))) ≤
      finSum L (fun k => ((aperyTerm n k : Nat) : Rat)) * ((1 : Rat) / ((n : Nat) : Rat)) := by
    intro L hL
    induction L with
    | zero =>
      simp only [finSum_zero]
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0]; grind
    | succ s ih =>
      rw [finSum_succ, finSum_succ]
      have ht := ratAbs_add
        (finSum s (fun k => ((aperyTerm n k : Nat) : Rat) * (aperyU n k - zeta3Partial n)))
        (((aperyTerm n s : Nat) : Rat) * (aperyU n s - zeta3Partial n))
      have hc_nn : (0 : Rat) ≤ ((aperyTerm n s : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      rw [ratAbs_mul, ratAbs_of_nonneg hc_nn] at ht
      have ih_s := ih (by omega)
      have hs_le : ((aperyTerm n s : Nat) : Rat) * ratAbs (aperyU n s - zeta3Partial n) ≤
          ((aperyTerm n s : Nat) : Rat) * ((1 : Rat) / ((n : Nat) : Rat)) :=
        Rat.mul_le_mul_of_nonneg_left (hu_bound s (by omega)) hc_nn
      grind
  have hnum_bound : ratAbs (aperyA n - ((aperyB n : Nat) : Rat) * zeta3Partial n) ≤
      ((aperyB n : Nat) : Rat) * ((1 : Rat) / ((n : Nat) : Rat)) := by
    rw [hdiff_num, hbn_sum]
    exact hw_sum (n + 1) (Nat.le_refl _)
  have hquot_eq : aperyA n / ((aperyB n : Nat) : Rat) - zeta3Partial n =
      (aperyA n - ((aperyB n : Nat) : Rat) * zeta3Partial n) *
        ((((aperyB n : Nat) : Rat))⁻¹) := by
    rw [Rat.div_def]
    calc aperyA n * ((((aperyB n : Nat) : Rat))⁻¹) - zeta3Partial n
        = aperyA n * ((((aperyB n : Nat) : Rat))⁻¹) -
          ((((aperyB n : Nat) : Rat)) * ((((aperyB n : Nat) : Rat))⁻¹)) * zeta3Partial n := by
          rw [hbn_can]; grind
      _ = _ := by grind
  have hinv_nn : (0 : Rat) ≤ ((((aperyB n : Nat) : Rat))⁻¹) := rat_le_of_lt (rat_inv_pos hbn_pos)
  rw [hquot_eq, ratAbs_mul, ratAbs_of_nonneg hinv_nn]
  have hm := rat_mul_le_mul_of_nonneg_right hnum_bound hinv_nn
  have hr : ((aperyB n : Nat) : Rat) * ((1 : Rat) / ((n : Nat) : Rat)) *
      ((((aperyB n : Nat) : Rat))⁻¹) = (1 : Rat) / ((n : Nat) : Rat) := by
    calc ((aperyB n : Nat) : Rat) * ((1 : Rat) / ((n : Nat) : Rat)) *
          ((((aperyB n : Nat) : Rat))⁻¹)
        = ((1 : Rat) / ((n : Nat) : Rat)) *
          (((aperyB n : Nat) : Rat) * ((((aperyB n : Nat) : Rat))⁻¹)) := by grind
      _ = (1 : Rat) / ((n : Nat) : Rat) := by rw [hbn_can]; grind
  rw [hr] at hm
  exact hm

/-! ### 4. Telescoping Casorati Window, Unconditional `ζ(3) ∉ ℚ` & Negative Control -/

/-- Telescoping Casorati window for `N ≥ n + 1`:
`6 / ((n + 1)^3 * b_n * b_{n+1}) ≤ a_N / b_N - a_n / b_n ≤ 2 / b_n^2`. -/
theorem apery_casorati_window {n N : Nat} (hN : n + 1 ≤ N) :
    (6 : Rat) / (((((n + 1) ^ 3 * aperyB n * aperyB (n + 1) : Nat) : Rat))) ≤
      aperyA N / ((aperyB N : Nat) : Rat) - aperyA n / ((aperyB n : Nat) : Rat) ∧
    aperyA N / ((aperyB N : Nat) : Rat) - aperyA n / ((aperyB n : Nat) : Rat) ≤
      (2 : Rat) / (((aperyB n * aperyB n : Nat) : Rat)) := by
  have hstep_diff : ∀ j : Nat,
      aperyA (j + 1) / ((aperyB (j + 1) : Nat) : Rat) - aperyA j / ((aperyB j : Nat) : Rat) =
        (6 : Rat) / (((((j + 1) ^ 3 * aperyB j * aperyB (j + 1) : Nat) : Rat))) := by
    intro j
    have hcas := apery_casorati j
    have hbj_pos : (0 : Rat) < ((aperyB j : Nat) : Rat) := rat_natCast_pos (aperyB_pos j)
    have hbj1_pos : (0 : Rat) < ((aperyB (j + 1) : Nat) : Rat) := rat_natCast_pos (aperyB_pos (j + 1))
    have hj3_pos : (0 : Rat) < ((((j + 1) ^ 3 : Nat) : Rat)) :=
      rat_natCast_pos (Nat.pow_pos (Nat.succ_pos j))
    have hcan_j := Rat.mul_inv_cancel ((aperyB j : Nat) : Rat) (rat_ne_zero_of_pos hbj_pos)
    have hcan_j1 := Rat.mul_inv_cancel ((aperyB (j + 1) : Nat) : Rat) (rat_ne_zero_of_pos hbj1_pos)
    rw [Rat.natCast_mul, Rat.natCast_mul]
    simp only [Rat.div_def]
    rw [rat_inv_mul_distrib (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hbj_pos))
          (rat_ne_zero_of_pos hbj1_pos)
          (rat_ne_zero_of_pos (rat_mul_pos (rat_mul_pos hj3_pos hbj_pos) hbj1_pos)),
        rat_inv_mul_distrib (rat_ne_zero_of_pos hj3_pos) (rat_ne_zero_of_pos hbj_pos)
          (rat_ne_zero_of_pos (rat_mul_pos hj3_pos hbj_pos))]
    have hlhs : aperyA (j + 1) * ((((aperyB (j + 1) : Nat) : Rat))⁻¹) -
        aperyA j * ((((aperyB j : Nat) : Rat))⁻¹) =
        (aperyA (j + 1) * ((aperyB j : Nat) : Rat) - aperyA j * ((aperyB (j + 1) : Nat) : Rat)) *
          (((((aperyB j : Nat) : Rat))⁻¹) * ((((aperyB (j + 1) : Nat) : Rat))⁻¹)) := by
      calc aperyA (j + 1) * ((((aperyB (j + 1) : Nat) : Rat))⁻¹) -
            aperyA j * ((((aperyB j : Nat) : Rat))⁻¹)
          = aperyA (j + 1) * (((aperyB j : Nat) : Rat) * ((((aperyB j : Nat) : Rat))⁻¹)) *
              ((((aperyB (j + 1) : Nat) : Rat))⁻¹) -
            aperyA j * (((aperyB (j + 1) : Nat) : Rat) * ((((aperyB (j + 1) : Nat) : Rat))⁻¹)) *
              ((((aperyB j : Nat) : Rat))⁻¹) := by rw [hcan_j, hcan_j1]; grind
        _ = _ := by grind
    rw [hlhs, hcas, Rat.div_def]
    grind
  have hb_mono : ∀ j : Nat, n ≤ j → aperyB n ≤ aperyB j := by
    intro j hnj
    let d := j - n
    have hj_eq : j = n + d := by omega
    rw [hj_eq]
    induction d with
    | zero => exact Nat.le_refl _
    | succ s ih =>
      have hs_assoc : n + (s + 1) = (n + s) + 1 := by omega
      rw [hs_assoc]
      have h5 := aperyB_ge_five (n + s)
      omega
  let d := N - (n + 1)
  have hN_eq : N = n + 1 + d := by omega
  rw [hN_eq]
  have hbn_pos : (0 : Rat) < ((aperyB n : Nat) : Rat) := rat_natCast_pos (aperyB_pos n)
  suffices hstrong : ∀ s : Nat,
      (6 : Rat) / (((((n + 1) ^ 3 * aperyB n * aperyB (n + 1) : Nat) : Rat))) ≤
        aperyA (n + 1 + s) / ((aperyB (n + 1 + s) : Nat) : Rat) - aperyA n / ((aperyB n : Nat) : Rat) ∧
      aperyA (n + 1 + s) / ((aperyB (n + 1 + s) : Nat) : Rat) - aperyA n / ((aperyB n : Nat) : Rat) ≤
        ((2 : Rat) / ((aperyB n : Nat) : Rat)) *
          ((1 : Rat) / ((aperyB n : Nat) : Rat) - (1 : Rat) / ((aperyB (n + 1 + s) : Nat) : Rat)) by
    rcases hstrong d with ⟨hlo, hhi⟩
    refine ⟨hlo, ?_⟩
    have hbN_pos : (0 : Rat) < ((aperyB (n + 1 + d) : Nat) : Rat) := rat_natCast_pos (aperyB_pos _)
    have hinvN_pos : (0 : Rat) < (1 : Rat) / ((aperyB (n + 1 + d) : Nat) : Rat) := by
      rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos hbN_pos)
    have h2bn_nn : (0 : Rat) ≤ (2 : Rat) / ((aperyB n : Nat) : Rat) := by
      rw [Rat.div_def]; have := rat_inv_pos hbn_pos; grind
    have hm := Rat.mul_le_mul_of_nonneg_left
      (show (1 : Rat) / ((aperyB n : Nat) : Rat) - (1 : Rat) / ((aperyB (n + 1 + d) : Nat) : Rat) ≤
        (1 : Rat) / ((aperyB n : Nat) : Rat) by grind) h2bn_nn
    have hprod_eq : ((2 : Rat) / ((aperyB n : Nat) : Rat)) * ((1 : Rat) / ((aperyB n : Nat) : Rat)) =
        (2 : Rat) / (((aperyB n * aperyB n : Nat) : Rat)) := by
      rw [Rat.natCast_mul]
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (rat_ne_zero_of_pos hbn_pos) (rat_ne_zero_of_pos hbn_pos)
            (rat_ne_zero_of_pos (rat_mul_pos hbn_pos hbn_pos))]
      grind
    rw [hprod_eq] at hm
    exact Rat.le_trans hhi hm
  have hone_step : ∀ j : Nat, n ≤ j →
      (6 : Rat) / (((((j + 1) ^ 3 * aperyB j * aperyB (j + 1) : Nat) : Rat))) ≤
        ((2 : Rat) / ((aperyB n : Nat) : Rat)) *
          ((1 : Rat) / ((aperyB j : Nat) : Rat) - (1 : Rat) / ((aperyB (j + 1) : Nat) : Rat)) := by
    intro j hnj
    have hbj_ge : aperyB n ≤ aperyB j := hb_mono j hnj
    have h5j := aperyB_ge_five j
    have hj3_ge1 : 1 ≤ (j + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos j)
    have hnat_ineq : 6 * aperyB n ≤ 2 * (j + 1) ^ 3 * (aperyB (j + 1) - aperyB j) := by
      have hdiff_ge : 4 * aperyB n ≤ aperyB (j + 1) - aperyB j := by omega
      have hmul2 : 2 * (aperyB (j + 1) - aperyB j) ≤
          2 * (j + 1) ^ 3 * (aperyB (j + 1) - aperyB j) := by
        have hm := Nat.mul_le_mul_right (2 * (aperyB (j + 1) - aperyB j)) hj3_ge1
        grind
      omega
    have hbj_pos : (0 : Rat) < ((aperyB j : Nat) : Rat) := rat_natCast_pos (aperyB_pos j)
    have hbj1_pos : (0 : Rat) < ((aperyB (j + 1) : Nat) : Rat) := rat_natCast_pos (aperyB_pos (j + 1))
    have hden_pos : (0 : Rat) < (((((j + 1) ^ 3 * aperyB j * aperyB (j + 1) : Nat) : Rat))) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos hj3_ge1 (aperyB_pos j)) (aperyB_pos (j + 1)))
    have hrhs_eq :
        ((2 : Rat) / ((aperyB n : Nat) : Rat)) *
          ((1 : Rat) / ((aperyB j : Nat) : Rat) - (1 : Rat) / ((aperyB (j + 1) : Nat) : Rat)) =
        (((2 * (aperyB (j + 1) - aperyB j) : Nat) : Rat)) /
          (((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)) := by
      have hsub_cast : (((aperyB (j + 1) - aperyB j : Nat) : Rat)) =
          ((aperyB (j + 1) : Nat) : Rat) - ((aperyB j : Nat) : Rat) := by
        have hs : (aperyB (j + 1) - aperyB j) + aperyB j = aperyB (j + 1) := by omega
        have hc := congrArg (fun x : Nat => (x : Rat)) hs
        rw [Rat.natCast_add] at hc
        grind
      rw [Rat.natCast_mul 2, hsub_cast, Rat.natCast_mul, Rat.natCast_mul]
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (rat_ne_zero_of_pos (rat_mul_pos hbn_pos hbj_pos))
            (rat_ne_zero_of_pos hbj1_pos)
            (rat_ne_zero_of_pos (rat_mul_pos (rat_mul_pos hbn_pos hbj_pos) hbj1_pos)),
          rat_inv_mul_distrib (rat_ne_zero_of_pos hbn_pos) (rat_ne_zero_of_pos hbj_pos)
            (rat_ne_zero_of_pos (rat_mul_pos hbn_pos hbj_pos))]
      have hcj := Rat.mul_inv_cancel ((aperyB j : Nat) : Rat) (rat_ne_zero_of_pos hbj_pos)
      have hcj1 := Rat.mul_inv_cancel ((aperyB (j + 1) : Nat) : Rat) (rat_ne_zero_of_pos hbj1_pos)
      calc (2 * ((((aperyB n : Nat) : Rat))⁻¹)) *
            (1 * ((((aperyB j : Nat) : Rat))⁻¹) - 1 * ((((aperyB (j + 1) : Nat) : Rat))⁻¹))
          = (2 * ((((aperyB n : Nat) : Rat))⁻¹)) *
            ((((aperyB (j + 1) : Nat) : Rat) * ((((aperyB (j + 1) : Nat) : Rat))⁻¹)) *
              ((((aperyB j : Nat) : Rat))⁻¹) -
             (((aperyB j : Nat) : Rat) * ((((aperyB j : Nat) : Rat))⁻¹)) *
              ((((aperyB (j + 1) : Nat) : Rat))⁻¹)) := by rw [hcj, hcj1]
        _ = _ := by grind
    rw [hrhs_eq]
    apply rat_div_le_of_le_mul hden_pos
    have hden2_pos : (0 : Rat) < (((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (aperyB_pos n) (aperyB_pos j)) (aperyB_pos (j + 1)))
    rw [Rat.div_def]
    have hrat_ineq := Rat.natCast_le_natCast.mpr hnat_ineq
    have hm := Rat.mul_le_mul_of_nonneg_left hrat_ineq
      (show (0 : Rat) ≤ ((((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)))⁻¹ *
          (((aperyB j * aperyB (j + 1) : Nat) : Rat)) by
        have hi := rat_inv_pos hden2_pos
        have hp := rat_natCast_pos (Nat.mul_pos (aperyB_pos j) (aperyB_pos (j + 1)))
        exact Rat.mul_nonneg (by grind) (by grind))
    have hl : ((((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)))⁻¹ *
        (((aperyB j * aperyB (j + 1) : Nat) : Rat)) *
        (((6 * aperyB n : Nat) : Rat)) = 6 := by
      have heq_p : (aperyB j * aperyB (j + 1)) * aperyB n =
          aperyB n * aperyB j * aperyB (j + 1) := by grind
      rw [Rat.natCast_mul 6]
      have hcan := Rat.inv_mul_cancel (((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)) (rat_ne_zero_of_pos hden2_pos)
      calc ((((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)))⁻¹ *
            (((aperyB j * aperyB (j + 1) : Nat) : Rat)) *
            (((6 : Nat) : Rat) * ((aperyB n : Nat) : Rat))
          = (6 : Rat) * (((((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)))⁻¹ *
            ((((aperyB j * aperyB (j + 1)) * aperyB n : Nat) : Rat))) := by
            rw [Rat.natCast_mul]; grind
        _ = 6 := by rw [heq_p, hcan]; grind
    have hr : ((((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)))⁻¹ *
        (((aperyB j * aperyB (j + 1) : Nat) : Rat)) *
        (((2 * (j + 1) ^ 3 * (aperyB (j + 1) - aperyB j) : Nat) : Rat)) =
        (((2 * (aperyB (j + 1) - aperyB j) : Nat) : Rat)) *
          (((((aperyB n * aperyB j * aperyB (j + 1) : Nat) : Rat)))⁻¹) *
          (((((j + 1) ^ 3 * aperyB j * aperyB (j + 1) : Nat) : Rat))) := by
      have hp1 : 2 * (j + 1) ^ 3 * (aperyB (j + 1) - aperyB j) =
          (2 * (aperyB (j + 1) - aperyB j)) * (j + 1) ^ 3 := by grind
      have hp2 : (j + 1) ^ 3 * aperyB j * aperyB (j + 1) =
          (aperyB j * aperyB (j + 1)) * (j + 1) ^ 3 := by grind
      rw [hp1, hp2, Rat.natCast_mul, Rat.natCast_mul]
      grind
    rw [hl, hr] at hm
    exact hm
  intro s
  induction s with
  | zero =>
    have h0 : n + 1 + 0 = n + 1 := by omega
    rw [h0, hstep_diff n]
    exact ⟨by grind, hone_step n (Nat.le_refl n)⟩
  | succ r ih =>
    rcases ih with ⟨ih_lo, ih_hi⟩
    let K := n + 1 + r
    have hK_idx : n + 1 + (r + 1) = K + 1 := by unfold K; omega
    rw [hK_idx]
    have hsplit : aperyA (K + 1) / ((aperyB (K + 1) : Nat) : Rat) - aperyA n / ((aperyB n : Nat) : Rat) =
        (aperyA K / ((aperyB K : Nat) : Rat) - aperyA n / ((aperyB n : Nat) : Rat)) +
        (aperyA (K + 1) / ((aperyB (K + 1) : Nat) : Rat) - aperyA K / ((aperyB K : Nat) : Rat)) := by
      grind
    rw [hsplit, hstep_diff K]
    have hstep_pos : (0 : Rat) < (6 : Rat) / (((((K + 1) ^ 3 * aperyB K * aperyB (K + 1) : Nat) : Rat))) := by
      rw [Rat.div_def]
      exact rat_mul_pos (by decide)
        (rat_inv_pos (rat_natCast_pos
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos K)) (aperyB_pos K)) (aperyB_pos (K + 1)))))
    have hstep_hi := hone_step K (by unfold K; omega)
    exact ⟨by grind, by grind⟩

/-- Elementary Bernoulli decay `(d + 29) * 29 ^ d ≤ 29 * 30 ^ d` for all `d : Nat`. -/
theorem bernoulli_pow29_le_pow30 :
    ∀ d : Nat, (d + 29) * 29 ^ d ≤ 29 * 30 ^ d
  | 0 => by decide
  | d + 1 => by
    have ih := bernoulli_pow29_le_pow30 d
    rw [Nat.pow_succ 29 d, Nat.pow_succ 30 d]
    have h29_le_30 : 29 ^ d ≤ 30 ^ d := Nat.pow_le_pow_left (by decide) d
    calc (d + 1 + 29) * (29 ^ d * 29)
        = ((d + 29) * 29 ^ d) * 29 + 29 * 29 ^ d := by grind
      _ ≤ (29 * 30 ^ d) * 29 + 29 * 30 ^ d :=
          Nat.add_le_add (Nat.mul_le_mul_right 29 ih) (Nat.mul_le_mul_left 29 h29_le_30)
      _ = 29 * (30 ^ d * 30) := by grind

/-- **Apéry's Theorem (`zeta3_irrational`)**:
Apéry's constant `ζ(3) = ∑_{m=1}^∞ 1 / m^3` is unconditionally irrational:
no rational number `r ∈ ℚ` is the limit of `zeta3Cauchy.seq`. -/
theorem zeta3_irrational :
    ∀ r : Rat, ¬ SeqTendsToZero (fun k => zeta3Cauchy.seq k - r) := by
  apply apery_dirichlet_irrationality_criterion zeta3Cauchy
  intro ε hε
  rcases lcmUpTo_cube_le_pow29 with ⟨C₀, hC₀_pos, hL3_bound⟩
  let M_num : Nat := 5 * C₀ * 29 ^ 12 * 29
  have hM_num_pos : 1 ≤ M_num :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hC₀_pos) (Nat.pow_pos (by decide))) (by decide)
  let invε_ceil : Nat := ((1 : Rat) / ε).num.natAbs + 1
  let d : Nat := M_num * invε_ceil
  have hd_eps : ((M_num : Nat) : Rat) / (((d + 29 : Nat) : Rat)) ≤ ε := by
    have hd29_pos : (0 : Rat) < (((d + 29 : Nat) : Rat)) := rat_natCast_pos (by omega)
    apply rat_div_le_of_le_mul hd29_pos
    have hinv_le : (1 : Rat) / ε ≤ ((invε_ceil : Nat) : Rat) := by
      have h1 := rat_le_num_natAbs ((1 : Rat) / ε)
      have h2 : (((((1 : Rat) / ε).num.natAbs : Nat) : Rat)) ≤ ((invε_ceil : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by unfold invε_ceil; omega)
      exact Rat.le_trans h1 h2
    have hmul_ε := rat_mul_le_mul_of_nonneg_right hinv_le (show (0 : Rat) ≤ ε by grind)
    have hcan_ε : ((1 : Rat) / ε) * ε = 1 := by
      rw [Rat.div_def]
      have hc := Rat.inv_mul_cancel ε (rat_ne_zero_of_pos hε)
      grind
    rw [hcan_ε] at hmul_ε
    have hmM := Rat.mul_le_mul_of_nonneg_left hmul_ε
      (show (0 : Rat) ≤ ((M_num : Nat) : Rat) by
        exact Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    have hd_le : ((M_num : Nat) : Rat) * ((invε_ceil : Nat) : Rat) ≤ (((d + 29 : Nat) : Rat)) := by
      rw [← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr (by unfold d; omega)
    have hm_d := Rat.mul_le_mul_of_nonneg_left hd_le (show (0 : Rat) ≤ ε by grind)
    grind
  let n : Nat := 12 + d
  have hn12 : 12 ≤ n := by unfold n; omega
  let L3 : Nat := (lcmUpTo n) ^ 3
  have hL3_pos : 1 ≤ L3 := Nat.pow_pos (lcmUpTo_pos n)
  let bn : Nat := aperyB n
  let bnp1 : Nat := aperyB (n + 1)
  have hbn_pos : 1 ≤ bn := aperyB_pos n
  have hbnp1_pos : 1 ≤ bnp1 := aperyB_pos (n + 1)
  let Q : Nat := 2 * L3 * bn
  have hQ_pos : 1 ≤ Q := Nat.mul_pos (Nat.mul_pos (by decide) hL3_pos) hbn_pos
  rcases apery_two_lcm_cube_integrality n with ⟨P, hP_eq⟩
  let δ_den : Nat := (n + 1) ^ 3 * bnp1
  have hδ_den_pos : 1 ≤ δ_den := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) hbnp1_pos
  let δ : Rat := (((6 * L3 : Nat) : Rat)) / ((δ_den : Nat) : Rat)
  have hδ_pos : (0 : Rat) < δ := by
    unfold δ
    rw [Rat.div_def]
    exact rat_mul_pos (rat_natCast_pos (Nat.mul_pos (by decide) hL3_pos))
      (rat_inv_pos (rat_natCast_pos hδ_den_pos))
  let N₀ : Nat := (n + 1) + ((n + 1) ^ 3 * bn * bnp1) + (2 * bn * bn)
  refine ⟨Q, P, δ, N₀, hQ_pos, hδ_pos, ?_⟩
  intro k hk
  let N : Nat := k + 1
  have hN_ge_np1 : n + 1 ≤ N := by unfold N N₀ at *; omega
  have hN_ge_cas : (n + 1) ^ 3 * bn * bnp1 ≤ N := by unfold N N₀ at *; omega
  have hN_ge_2bn2 : 2 * bn * bn ≤ N := by unfold N N₀ at *; omega
  have hN_pos : 1 ≤ N := by omega
  have hbn_rpos : (0 : Rat) < ((bn : Nat) : Rat) := rat_natCast_pos hbn_pos
  have hbn_can := Rat.mul_inv_cancel ((bn : Nat) : Rat) (rat_ne_zero_of_pos hbn_rpos)
  have hQ_factor : ((Q : Nat) : Rat) * zeta3Cauchy.seq k - (P : Rat) =
      ((Q : Nat) : Rat) * (zeta3Partial N - aperyA n / ((bn : Nat) : Rat)) := by
    change ((Q : Nat) : Rat) * zeta3Partial N - (P : Rat) = _
    have hQ_cast : ((Q : Nat) : Rat) = (((2 * L3 : Nat) : Rat)) * ((bn : Nat) : Rat) := by
      unfold Q; exact Rat.natCast_mul _ _
    have hP_use : (P : Rat) = (((2 * L3 : Nat) : Rat)) * aperyA n := hP_eq.symm
    rw [hQ_cast, hP_use, Rat.div_def]
    calc ((((2 * L3 : Nat) : Rat)) * ((bn : Nat) : Rat)) * zeta3Partial N -
          (((2 * L3 : Nat) : Rat)) * aperyA n
        = ((((2 * L3 : Nat) : Rat)) * ((bn : Nat) : Rat)) * zeta3Partial N -
          (((2 * L3 : Nat) : Rat)) * (((bn : Nat) : Rat) * ((((bn : Nat) : Rat))⁻¹)) * aperyA n := by
          rw [hbn_can]; grind
      _ = _ := by grind
  rcases apery_casorati_window (n := n) (N := N) hN_ge_np1 with ⟨hcas_lo, hcas_hi⟩
  have hharm := apery_harmonic_approx (n := N) hN_pos
  have hharm_lo : -((1 : Rat) / ((N : Nat) : Rat)) ≤
      zeta3Partial N - aperyA N / ((aperyB N : Nat) : Rat) := by
    unfold ratAbs at hharm; split at hharm <;> grind
  have hharm_hi : zeta3Partial N - aperyA N / ((aperyB N : Nat) : Rat) ≤
      (1 : Rat) / ((N : Nat) : Rat) := by
    unfold ratAbs at hharm; split at hharm <;> grind
  have h1N_le_cas : (1 : Rat) / ((N : Nat) : Rat) ≤
      (3 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) := by
    have hden_pos : (0 : Rat) < (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) hbn_pos) hbnp1_pos)
    have hN_rpos : (0 : Rat) < ((N : Nat) : Rat) := rat_natCast_pos hN_pos
    apply rat_div_le_of_le_mul hN_rpos
    rw [Rat.div_def]
    have hle_nat : (n + 1) ^ 3 * bn * bnp1 ≤ 3 * N := by omega
    have hm := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hle_nat)
      (show (0 : Rat) ≤ ((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))⁻¹ by
        have := rat_inv_pos hden_pos; grind)
    have hl : ((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))⁻¹ *
        (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) = 1 :=
      Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hden_pos)
    rw [hl, Rat.natCast_mul 3 N] at hm
    have h3 : (((3 : Nat) : Rat)) = 3 := rfl
    rw [h3] at hm
    grind
  have h1N_le_2bn2 : (1 : Rat) / ((N : Nat) : Rat) ≤
      (1 : Rat) / (((2 * bn * bn : Nat) : Rat)) := by
    have hden_pos : (0 : Rat) < (((2 * bn * bn : Nat) : Rat)) :=
      rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) hbn_pos) hbn_pos)
    have hN_rpos : (0 : Rat) < ((N : Nat) : Rat) := rat_natCast_pos hN_pos
    apply rat_div_le_of_le_mul hN_rpos
    rw [Rat.div_def]
    have hm := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hN_ge_2bn2)
      (show (0 : Rat) ≤ ((((2 * bn * bn : Nat) : Rat)))⁻¹ by
        have := rat_inv_pos hden_pos; grind)
    rw [Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hden_pos)] at hm
    grind
  have hsplit_gap : zeta3Partial N - aperyA n / ((bn : Nat) : Rat) =
      (aperyA N / ((aperyB N : Nat) : Rat) - aperyA n / ((bn : Nat) : Rat)) +
      (zeta3Partial N - aperyA N / ((aperyB N : Nat) : Rat)) := by
    unfold bn; grind
  have hgap_lo : (3 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) ≤
      zeta3Partial N - aperyA n / ((bn : Nat) : Rat) := by
    have h6_sub_3 : (6 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) -
        (3 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) =
        (3 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) := by
      simp only [Rat.div_def]; grind
    have hcas_lo' : (6 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) ≤
        aperyA N / ((aperyB N : Nat) : Rat) - aperyA n / ((bn : Nat) : Rat) := hcas_lo
    grind
  have hgap_hi : zeta3Partial N - aperyA n / ((bn : Nat) : Rat) ≤
      (5 : Rat) / (((2 * bn * bn : Nat) : Rat)) := by
    have h2_add_half : (2 : Rat) / (((bn * bn : Nat) : Rat)) +
        (1 : Rat) / (((2 * bn * bn : Nat) : Rat)) =
        (5 : Rat) / (((2 * bn * bn : Nat) : Rat)) := by
      have h2m : 2 * bn * bn = 2 * (bn * bn) := Nat.mul_assoc 2 bn bn
      rw [h2m, Rat.natCast_mul 2 (bn * bn)]
      have h2 : (((2 : Nat) : Rat)) = 2 := rfl
      rw [h2]
      have hbnbn_pos : (0 : Rat) < (((bn * bn : Nat) : Rat)) :=
        rat_natCast_pos (Nat.mul_pos hbn_pos hbn_pos)
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (by decide) (rat_ne_zero_of_pos hbnbn_pos)
            (rat_ne_zero_of_pos (rat_mul_pos (by decide) hbnbn_pos))]
      have hc2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
      calc (2 : Rat) * ((((bn * bn : Nat) : Rat))⁻¹) +
            1 * ((2 : Rat)⁻¹ * ((((bn * bn : Nat) : Rat))⁻¹))
          = ((2 : Rat) * ((2 : Rat) * (2 : Rat)⁻¹) + 1 * (2 : Rat)⁻¹) *
            ((((bn * bn : Nat) : Rat))⁻¹) := by rw [hc2]; grind
        _ = (5 : Rat) * ((2 : Rat)⁻¹ * ((((bn * bn : Nat) : Rat))⁻¹)) := by grind
    have hcas_hi' : aperyA N / ((aperyB N : Nat) : Rat) - aperyA n / ((bn : Nat) : Rat) ≤
        (2 : Rat) / (((bn * bn : Nat) : Rat)) := hcas_hi
    grind
  have hgap_nn : (0 : Rat) ≤ zeta3Partial N - aperyA n / ((bn : Nat) : Rat) := by
    have hpos3 : (0 : Rat) < (3 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat))) := by
      rw [Rat.div_def]
      exact rat_mul_pos (by decide)
        (rat_inv_pos (rat_natCast_pos
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) hbn_pos) hbnp1_pos)))
    grind
  have hQ_nn : (0 : Rat) ≤ ((Q : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le Q)
  rw [hQ_factor, ratAbs_mul, ratAbs_of_nonneg hQ_nn, ratAbs_of_nonneg hgap_nn]
  have hlo_final : δ ≤ ((Q : Nat) : Rat) * (zeta3Partial N - aperyA n / ((bn : Nat) : Rat)) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hgap_lo hQ_nn
    have hδ_eq : ((Q : Nat) : Rat) * ((3 : Rat) / (((((n + 1) ^ 3 * bn * bnp1 : Nat) : Rat)))) = δ := by
      unfold Q δ δ_den
      have hnum_p : (2 * L3 * bn) * 3 = (6 * L3) * bn := by grind
      have hden_p : (n + 1) ^ 3 * bn * bnp1 = ((n + 1) ^ 3 * bnp1) * bn := by grind
      rw [hden_p, Rat.natCast_mul ((n + 1) ^ 3 * bnp1) bn]
      have hQ_p : ((2 * L3 * bn : Nat) : Rat) * 3 = (((6 * L3 : Nat) : Rat)) * ((bn : Nat) : Rat) := by
        have h3 : (3 : Rat) = ((3 : Nat) : Rat) := rfl
        rw [h3, ← Rat.natCast_mul, hnum_p, Rat.natCast_mul]
      have hδd_pos : (0 : Rat) < (((((n + 1) ^ 3 * bnp1 : Nat) : Rat))) := rat_natCast_pos hδ_den_pos
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (rat_ne_zero_of_pos hδd_pos) (rat_ne_zero_of_pos hbn_rpos)
            (rat_ne_zero_of_pos (rat_mul_pos hδd_pos hbn_rpos))]
      calc ((2 * L3 * bn : Nat) : Rat) *
            ((3 : Rat) * (((((((n + 1) ^ 3 * bnp1 : Nat) : Rat)))⁻¹) * ((((bn : Nat) : Rat))⁻¹)))
          = (((2 * L3 * bn : Nat) : Rat) * 3) * ((((bn : Nat) : Rat))⁻¹) *
            ((((((n + 1) ^ 3 * bnp1 : Nat) : Rat)))⁻¹) := by grind
        _ = (((6 * L3 : Nat) : Rat)) * (((bn : Nat) : Rat) * ((((bn : Nat) : Rat))⁻¹)) *
            ((((((n + 1) ^ 3 * bnp1 : Nat) : Rat)))⁻¹) := by rw [hQ_p]; grind
        _ = _ := by rw [hbn_can]; grind
    rw [hδ_eq] at hm
    exact hm
  have hhi_step1 : ((Q : Nat) : Rat) * (zeta3Partial N - aperyA n / ((bn : Nat) : Rat)) ≤
      (((5 * L3 : Nat) : Rat)) / ((bn : Nat) : Rat) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hgap_hi hQ_nn
    have hsimp : ((Q : Nat) : Rat) * ((5 : Rat) / (((2 * bn * bn : Nat) : Rat))) =
        (((5 * L3 : Nat) : Rat)) / ((bn : Nat) : Rat) := by
      unfold Q
      have hden_p : 2 * bn * bn = (2 * bn) * bn := by grind
      have hnum_p : ((2 * L3 * bn : Nat) : Rat) * 5 =
          (((5 * L3 : Nat) : Rat)) * (((2 * bn : Nat) : Rat)) := by
        have h5 : (5 : Rat) = ((5 : Nat) : Rat) := rfl
        rw [h5, ← Rat.natCast_mul, ← Rat.natCast_mul]
        have hn_eq : (2 * L3 * bn) * 5 = (5 * L3) * (2 * bn) := by grind
        rw [hn_eq]
      have h2bn_pos : (0 : Rat) < (((2 * bn : Nat) : Rat)) :=
        rat_natCast_pos (Nat.mul_pos (by decide) hbn_pos)
      have hc2bn := Rat.mul_inv_cancel (((2 * bn : Nat) : Rat)) (rat_ne_zero_of_pos h2bn_pos)
      rw [hden_p, Rat.natCast_mul (2 * bn) bn]
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (rat_ne_zero_of_pos h2bn_pos) (rat_ne_zero_of_pos hbn_rpos)
            (rat_ne_zero_of_pos (rat_mul_pos h2bn_pos hbn_rpos))]
      calc ((2 * L3 * bn : Nat) : Rat) *
            ((5 : Rat) * (((((2 * bn : Nat) : Rat))⁻¹) * ((((bn : Nat) : Rat))⁻¹)))
          = (((2 * L3 * bn : Nat) : Rat) * 5) * ((((2 * bn : Nat) : Rat))⁻¹) *
            ((((bn : Nat) : Rat))⁻¹) := by grind
        _ = (((5 * L3 : Nat) : Rat)) * ((((2 * bn : Nat) : Rat)) * ((((2 * bn : Nat) : Rat))⁻¹)) *
            ((((bn : Nat) : Rat))⁻¹) := by rw [hnum_p]; grind
        _ = _ := by rw [hc2bn]; grind
    rw [hsimp] at hm
    exact hm
  have hhi_step2 : (((5 * L3 : Nat) : Rat)) / ((bn : Nat) : Rat) ≤
      ((M_num : Nat) : Rat) / (((d + 29 : Nat) : Rat)) := by
    have hL_le : L3 ≤ C₀ * 29 ^ (12 + d) := hL3_bound n
    have hb_ge : 30 ^ d ≤ bn := by
      have h := aperyB_ge_pow30 hn12
      have hsub : n - 12 = d := by unfold n; omega
      rw [hsub] at h
      exact h
    have hbern := bernoulli_pow29_le_pow30 d
    have hcross_nat : (5 * L3) * (d + 29) ≤ M_num * bn := by
      unfold M_num
      rw [Nat.pow_add 29 12 d] at hL_le
      calc (5 * L3) * (d + 29)
          ≤ (5 * (C₀ * (29 ^ 12 * 29 ^ d))) * (d + 29) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hL_le)
        _ = (5 * C₀ * 29 ^ 12) * ((d + 29) * 29 ^ d) := by grind
        _ ≤ (5 * C₀ * 29 ^ 12) * (29 * 30 ^ d) := Nat.mul_le_mul_left _ hbern
        _ = (5 * C₀ * 29 ^ 12 * 29) * 30 ^ d := by grind
        _ ≤ (5 * C₀ * 29 ^ 12 * 29) * bn := Nat.mul_le_mul_left _ hb_ge
    have hd29_pos : (0 : Rat) < (((d + 29 : Nat) : Rat)) := rat_natCast_pos (by omega)
    apply rat_div_le_of_le_mul hbn_rpos
    rw [Rat.div_def]
    have hcross_rat := Rat.natCast_le_natCast.mpr hcross_nat
    rw [Rat.natCast_mul (5 * L3) (d + 29), Rat.natCast_mul M_num bn] at hcross_rat
    have hm := rat_mul_le_mul_of_nonneg_right hcross_rat
      (rat_le_of_lt (rat_inv_pos hd29_pos))
    have hl : (((5 * L3 : Nat) : Rat)) * (((d + 29 : Nat) : Rat)) *
        ((((d + 29 : Nat) : Rat)))⁻¹ = (((5 * L3 : Nat) : Rat)) := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hd29_pos)]; grind
    rw [hl] at hm
    grind
  exact ⟨hlo_final, Rat.le_trans hhi_step1 (Rat.le_trans hhi_step2 hd_eps)⟩

/-- Rational Cauchy predicate `IsRatCauchy ξ`: `ξ.seq` converges to some `r ∈ ℚ`. -/
def IsRatCauchy (ξ : CauchyReal) : Prop :=
  ∃ r : Rat, SeqTendsToZero (fun k => ξ.seq k - r)

/-- **Corollary (`zeta3_not_rat_cauchy`)**: `¬ IsRatCauchy zeta3Cauchy` (`ζ(3) ∉ ℚ`). -/
theorem zeta3_not_rat_cauchy : ¬ IsRatCauchy zeta3Cauchy := by
  rintro ⟨r, hr⟩
  exact zeta3_irrational r hr

/-- **Paranoid Negative Control (`user:math-conjecture-audit` Witness — Quadratic `lcm(1..n)^2` Failure)**:
Replacing cubic `2 * lcm(1..n)^3` by quadratic `lcm(1..n)^2` fails to clear the denominator of `a_n`
at `n = 4`: `lcm(1..4) = 12`, `a_4 = 11424695 / 288`, so `lcm(1..4)^2 * a_4 = 11424695 / 2 ∉ ℤ`! -/
theorem control_apery_quadratic_lcm_fails :
    lcmUpTo 4 = 12 ∧
    (((lcmUpTo 4 ^ 2 : Nat) : Rat)) * aperyA 4 = (11424695 : Rat) / 2 ∧
    (∀ z : Int, (((lcmUpTo 4 ^ 2 : Nat) : Rat)) * aperyA 4 ≠ (z : Rat)) := by
  have hl4 : lcmUpTo 4 = 12 := by decide
  have ha4 : (((lcmUpTo 4 ^ 2 : Nat) : Rat)) * aperyA 4 = (11424695 : Rat) / 2 := by
    rw [hl4]
    have h12_2 : (((12 ^ 2 : Nat) : Rat)) = 144 := rfl
    rw [h12_2]
    unfold aperyA aperyU zeta3Partial
    have hm0 : min 0 4 = 0 := rfl
    have hm1 : min 1 4 = 1 := rfl
    have hm2 : min 2 4 = 2 := rfl
    have hm3 : min 3 4 = 3 := rfl
    have hm4 : min 4 4 = 4 := rfl
    simp only [finSum, hm0, hm1, hm2, hm3, hm4, aperyTerm, aperyHalfTerm, certBinom, altSign]
    simp only [Rat.div_def]
    have hc1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
    have hc8 := Rat.mul_inv_cancel (8 : Rat) (by decide)
    have hc27 := Rat.mul_inv_cancel (27 : Rat) (by decide)
    have hc64 := Rat.mul_inv_cancel (64 : Rat) (by decide)
    have hc40 := Rat.mul_inv_cancel (40 : Rat) (by decide)
    have hc1440 := Rat.mul_inv_cancel (1440 : Rat) (by decide)
    have hc7560 := Rat.mul_inv_cancel (7560 : Rat) (by decide)
    have hc8960 := Rat.mul_inv_cancel (8960 : Rat) (by decide)
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by decide)
    grind
  refine ⟨hl4, ha4, ?_⟩
  intro z hz
  rw [ha4] at hz
  have hm := congrArg (fun x : Rat => x * 2) hz
  rw [Rat.div_def] at hm
  have hc2 := Rat.inv_mul_cancel (2 : Rat) (by decide)
  have hl : ((11424695 : Rat) * (2 : Rat)⁻¹) * 2 = ((11424695 : Int) : Rat) := by
    calc ((11424695 : Rat) * (2 : Rat)⁻¹) * 2 = (11424695 : Rat) * ((2 : Rat)⁻¹ * 2) := by grind
      _ = ((11424695 : Int) : Rat) := by rw [hc2]; grind
  have hr : (z : Rat) * 2 = (((z * 2 : Int) : Rat)) := by
    rw [Rat.intCast_mul]; rfl
  rw [hl, hr] at hm
  have hinj : (11424695 : Int) = z * 2 := congrArg Rat.num hm
  omega

end DiophantineParanoid.Transcendental
