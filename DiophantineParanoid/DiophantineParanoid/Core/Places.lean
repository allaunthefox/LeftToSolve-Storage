import DiophantineParanoid.Core.RatAlgebra

/-!
# Sprint 2 (`AG-00a`): Tier-0 Place System Contract & Unconditional Product Formula on `ℚ`

Paranoid-grade, zero-`sorry` formalization of:
1. **Tier-0 Unified `PlaceSystem K` Interface**:
   General number-field multiplicative place system with local degrees `d_v`, archimedean vs.
   ultrametric triangle factors `c_v ≥ 1`, finite support, and the global Product Formula
   `∏_{v ∈ S} ‖x‖_v^{d_v} = 1` for `x ≠ 0`.
2. **Exact Arithmetic of Prime Powers & `p`-adic Norms on `ℚ`**:
   Self-contained proof of Euclid's lemma, prime divisor existence (`2 ≤ n`), structural
   fuel-exact `p`-primary factor extraction `pPartNat p n = p^{v_p(n)}` (kernel-reducible by `rfl`),
   multiplicativity, fraction-representation invariance, and the strong ultrametric inequality
   `|x + y|_p ≤ max(|x|_p, |y|_p)`.
3. **Unconditional Product Formula on `ℚ` (`rat_product_formula` & `ratPlaceSystem`)**:
   `|x|_∞ * ∏_{p ∈ P} |x|_p = 1` for every `x ∈ ℚˣ` and duplicate-free prime support `P`,
   packaged as a concrete, axiom-free `PlaceSystem Rat`.
4. **Paranoid Controls**:
   Non-vacuity on `q = -12 / 35` across `{∞, 2, 3, 5, 7}` (`= 1`), support-omission falsification
   when `p = 5` is dropped (`1 / 5 ≠ 1`), and archimedean non-ultrametricity (`|1 + 1|_∞ = 2 > 1`).
-/

namespace DiophantineParanoid.Core

/-! ### 1. Tier-0 Abstract Number-Field Place System Contract -/

/-- Unified multiplicative place system on a field or ring `K` (e.g., a number field `K / ℚ`).
Normalized so that `∏_{v ∈ M_K} ‖x‖_v^{d_v} = 1` for every `x ≠ 0`, with triangle constant
`c_v = 1` at ultrametric finite places and `c_v = 2` at archimedean places. -/
structure PlaceSystem (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K] where
  /-- Type of places `v ∈ M_K`. -/
  Place : Type
  /-- Decidable equality on places for support tracking. -/
  decEqPlace : DecidableEq Place
  /-- Local normalized absolute value `‖x‖_v` valued in `ℚ` (or an ordered subfield). -/
  normAt : Place → K → Rat
  /-- Local degree weight `d_v = [K_v : ℚ_p] ≥ 1`. -/
  localDegree : Place → Nat
  /-- Local triangle inequality factor (`1` if ultrametric, `2` if archimedean). -/
  triangleFactor : Place → Rat
  /-- Local degrees are strictly positive. -/
  localDegree_pos : ∀ v, 0 < localDegree v
  /-- `‖0‖_v = 0`. -/
  normAt_zero : ∀ v, normAt v 0 = 0
  /-- `‖1‖_v = 1`. -/
  normAt_one : ∀ v, normAt v 1 = 1
  /-- `‖-x‖_v = ‖x‖_v`. -/
  normAt_neg : ∀ v x, normAt v (-x) = normAt v x
  /-- Non-negativity `0 ≤ ‖x‖_v`. -/
  normAt_nonneg : ∀ v x, (0 : Rat) ≤ normAt v x
  /-- Strict positivity `0 < ‖x‖_v` for `x ≠ 0`. -/
  normAt_pos : ∀ v {x : K}, x ≠ 0 → (0 : Rat) < normAt v x
  /-- Multiplicativity `‖x * y‖_v = ‖x‖_v * ‖y‖_v`. -/
  normAt_mul : ∀ v x y, normAt v (x * y) = normAt v x * normAt v y
  /-- Unified local max-triangle inequality `‖x + y‖_v ≤ c_v * max(‖x‖_v, ‖y‖_v)`. -/
  normAt_add_le_max : ∀ v x y,
    normAt v (x + y) ≤ triangleFactor v * ratMax (normAt v x) (normAt v y)
  /-- Triangle factors satisfy `1 ≤ c_v`. -/
  triangleFactor_ge_one : ∀ v, (1 : Rat) ≤ triangleFactor v
  /-- Finite support witness: every finite list of elements has a duplicate-free place list `S`
  outside which every nonzero element in the list has norm `1`, and containing all archimedean
  places where `triangleFactor v ≠ 1`. -/
  supportOf : List K → List Place
  /-- `supportOf xs` has no duplicate places. -/
  supportOf_nodup : ∀ xs, (supportOf xs).Nodup
  /-- Every nonzero `x ∈ xs` has `‖x‖_v = 1` outside `supportOf xs`. -/
  normAt_eq_one_of_not_mem_supportOf : ∀ {xs x v},
    x ∈ xs → x ≠ 0 → v ∉ supportOf xs → normAt v x = 1
  /-- Outside `supportOf xs`, every place is ultrametric (`triangleFactor v = 1`). -/
  triangleFactor_eq_one_of_not_mem_supportOf : ∀ {xs v},
    v ∉ supportOf xs → triangleFactor v = 1
  /-- **Global Product Formula**: For any `x ≠ 0` and any duplicate-free place list `S`
  containing all places where `‖x‖_v ≠ 1`, `∏_{v ∈ S} ‖x‖_v^{d_v} = 1`. -/
  product_formula : ∀ {x : K} {S : List Place},
    x ≠ 0 → S.Nodup → (∀ v, normAt v x ≠ 1 → v ∈ S) →
    listProd (S.map (fun v => ratPow (normAt v x) (localDegree v))) = 1

/-! ### 2. Elementary Prime Arithmetic & `p`-Primary Parts in `ℕ` -/

/-- Primality predicate on `ℕ`: `2 ≤ p` and `p` has only trivial divisors `1` and `p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Subtype of prime natural numbers. -/
abbrev PrimeNat : Type := { p : Nat // IsPrimeNat p }

/-- Every prime is `≥ 2`. -/
theorem IsPrimeNat.two_le {p : Nat} (hp : IsPrimeNat p) : 2 ≤ p := hp.1

/-- Every prime is strictly positive. -/
theorem IsPrimeNat.pos {p : Nat} (hp : IsPrimeNat p) : 0 < p := by
  have h2 := hp.1
  omega

/-- Decidable divisibility on `ℕ`. -/
instance instDecidableDvdNat (a b : Nat) : Decidable (a ∣ b) :=
  if h : b % a = 0 then
    isTrue (Nat.dvd_of_mod_eq_zero h)
  else
    isFalse (fun hd => h (Nat.mod_eq_zero_of_dvd hd))

/-- Bounded divisor check on `[1, p]` for decidable primality. -/
def allTrivialDivisorsUpTo (p : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    (if (d + 1) ∣ p then decide (d + 1 = 1 ∨ d + 1 = p) else true) &&
      allTrivialDivisorsUpTo p d

/-- Equivalence of `allTrivialDivisorsUpTo` with quantification over `1 ≤ d ≤ k`. -/
theorem allTrivialDivisorsUpTo_iff (p k : Nat) :
    allTrivialDivisorsUpTo p k = true ↔
      ∀ d, 1 ≤ d → d ≤ k → d ∣ p → d = 1 ∨ d = p := by
  induction k with
  | zero =>
    unfold allTrivialDivisorsUpTo
    constructor
    · intro _ d hd1 hd0 _
      omega
    · intro _
      rfl
  | succ m ih =>
    unfold allTrivialDivisorsUpTo
    constructor
    · intro h d hd1 hdm hdp
      have hand : (if (m + 1) ∣ p then decide (m + 1 = 1 ∨ m + 1 = p) else true) = true ∧
          allTrivialDivisorsUpTo p m = true := by
        cases hleft : (if (m + 1) ∣ p then decide (m + 1 = 1 ∨ m + 1 = p) else true) <;>
        cases hright : allTrivialDivisorsUpTo p m <;> simp_all
      by_cases hdeq : d = m + 1
      · subst hdeq
        have hif := hand.1
        simp only [hdp, ↓reduceIte, decide_eq_true_eq] at hif
        exact hif
      · exact ih.mp hand.2 d hd1 (by omega) hdp
    · intro hall
      have hleft : (if (m + 1) ∣ p then decide (m + 1 = 1 ∨ m + 1 = p) else true) = true := by
        by_cases hmp : (m + 1) ∣ p
        · simp only [hmp, ↓reduceIte, decide_eq_true_eq]
          exact hall (m + 1) (by omega) (by omega) hmp
        · simp [hmp]
      have hright : allTrivialDivisorsUpTo p m = true :=
        ih.mpr (fun d hd1 hdm hdp => hall d hd1 (by omega) hdp)
      rw [hleft, hright]
      rfl

/-- Decidable instance for `IsPrimeNat`. -/
instance instDecidableIsPrimeNat (p : Nat) : Decidable (IsPrimeNat p) :=
  if h2 : 2 ≤ p then
    if hall : allTrivialDivisorsUpTo p p = true then
      isTrue ⟨h2, fun d hd => by
        have hp_pos : 0 < p := by omega
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hp_pos
        have hd_le : d ≤ p := Nat.le_of_dvd hp_pos hd
        exact (allTrivialDivisorsUpTo_iff p p).mp hall d (by omega) hd_le hd⟩
    else
      isFalse (fun hp => hall ((allTrivialDivisorsUpTo_iff p p).mpr
        (fun d _ _ hdp => hp.2 d hdp)))
  else
    isFalse (fun hp => h2 hp.1)

/-- If `p` is prime and `¬ (p ∣ a)`, then `Nat.Coprime p a`. -/
theorem IsPrimeNat.coprime_of_not_dvd {p a : Nat} (hp : IsPrimeNat p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  cases hp.2 (Nat.gcd p a) hd with
  | inl h1 => exact h1
  | inr hp_eq =>
    exfalso
    have ha : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp_eq] at ha
    exact hnd ha

/-- **Euclid's Lemma**: If `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem IsPrimeNat.dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · exact Or.inr ((hp.coprime_of_not_dvd hpa).dvd_of_dvd_mul_left hd)

/-- Distinct primes do not divide one another. -/
theorem IsPrimeNat.not_dvd_of_ne {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hne : p ≠ q) : ¬ (p ∣ q) := by
  intro hd
  cases hq.2 p hd with
  | inl h1 =>
    have h2 := hp.1
    omega
  | inr heq => exact hne heq

/-- If `p` and `q` are distinct primes, `p` does not divide `q^e`. -/
theorem IsPrimeNat.not_dvd_pow_of_ne {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hne : p ≠ q) (e : Nat) : ¬ (p ∣ q ^ e) := by
  induction e with
  | zero =>
    intro hd
    have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) hd
    have h2 := hp.1
    omega
  | succ k ih =>
    intro hd
    rw [Nat.pow_succ] at hd
    cases hp.dvd_mul hd with
    | inl hrest => exact ih hrest
    | inr hqk => exact hp.not_dvd_of_ne hq hne hqk

/-- Every natural number `n ≥ 2` has at least one prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrimeNat p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpm : IsPrimeNat m
    · exact ⟨m, hpm, Nat.dvd_refl m⟩
    · have hnot : ¬ (∀ d, d ∣ m → d = 1 ∨ d = m) := by
        intro hall
        exact hpm ⟨hn, hall⟩
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hdm
        exact hno ⟨d, hd, fun h1 => hdm (Or.inl h1), fun hm => hdm (Or.inr hm)⟩
      rcases hex with ⟨d, hdm, hd1, hdm_ne⟩
      have hm_pos : 0 < m := by omega
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
      have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hdm
      have hd2 : 2 ≤ d := by omega
      have hd_lt : d < m := by omega
      rcases ih d hd_lt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdm⟩

/-- Constructive trial-division prime factor list of `n` (duplicate-free, complete for `n ≥ 1`). -/
def primeFactorsBetween (d : Nat) : Nat → Nat → List PrimeNat
  | 0, _ => []
  | fuel' + 1, n =>
    if d ≤ n then
      if hp : IsPrimeNat d then
        if d ∣ n then
          ⟨d, hp⟩ :: primeFactorsBetween (d + 1) fuel' n
        else
          primeFactorsBetween (d + 1) fuel' n
      else
        primeFactorsBetween (d + 1) fuel' n
    else
      []

/-- All entries emitted by `primeFactorsBetween d fuel n` have value `≥ d`. -/
theorem primeFactorsBetween_ge (d fuel n : Nat) :
    ∀ q ∈ primeFactorsBetween d fuel n, d ≤ q.1 := by
  induction fuel generalizing d with
  | zero =>
    intro q hq
    cases hq
  | succ fuel' ih =>
    intro q hq
    unfold primeFactorsBetween at hq
    split at hq
    · split at hq
      · split at hq
        · cases List.mem_cons.mp hq with
          | inl heq =>
            subst heq
            exact Nat.le_refl d
          | inr hrest =>
            have h1 := ih (d + 1) q hrest
            omega
        · have h1 := ih (d + 1) q hq
          omega
      · have h1 := ih (d + 1) q hq
        omega
    · cases hq

/-- `primeFactorsBetween d fuel n` is duplicate-free (`Nodup`). -/
theorem primeFactorsBetween_nodup (d fuel n : Nat) :
    (primeFactorsBetween d fuel n).Nodup := by
  induction fuel generalizing d with
  | zero =>
    simp [primeFactorsBetween]
  | succ fuel' ih =>
    unfold primeFactorsBetween
    split
    · split
      · rename_i hp
        split
        · refine List.nodup_cons.mpr ⟨?_, ih (d + 1)⟩
          intro hmem
          have hge : d + 1 ≤ d := primeFactorsBetween_ge (d + 1) fuel' n ⟨d, hp⟩ hmem
          omega
        · exact ih (d + 1)
      · exact ih (d + 1)
    · simp

/-- Completeness of `primeFactorsBetween`: every prime `q ∣ n` with `d ≤ q ≤ d + fuel - 1` is listed. -/
theorem mem_primeFactorsBetween {d fuel n : Nat} (q : PrimeNat)
    (hdq : d ≤ q.1) (hqn : q.1 ≤ n) (hfuel : n + 1 ≤ d + fuel) (hdvd : q.1 ∣ n) :
    q ∈ primeFactorsBetween d fuel n := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel' ih =>
    unfold primeFactorsBetween
    have hdn : d ≤ n := Nat.le_trans hdq hqn
    split
    · by_cases hdeq : d = q.1
      · split
        · rename_i hp
          split
          · have hqeq : (⟨d, hp⟩ : PrimeNat) = q := Subtype.ext hdeq
            rw [hqeq]
            exact List.mem_cons_self
          · rename_i hnd
            exfalso
            rw [hdeq] at hnd
            exact hnd hdvd
        · rename_i hnp
          exfalso
          rw [hdeq] at hnp
          exact hnp q.2
      · have hdlt : d + 1 ≤ q.1 := by omega
        have hfuel' : n + 1 ≤ (d + 1) + fuel' := by omega
        have hrec : q ∈ primeFactorsBetween (d + 1) fuel' n := ih hdlt hfuel'
        split
        · split
          · exact List.mem_cons_of_mem _ hrec
          · exact hrec
        · exact hrec
    · rename_i hnot
      exact absurd hdn hnot

/-- Duplicate-free list of all prime divisors of a natural number `n`. -/
def primeFactorsList (n : Nat) : List PrimeNat :=
  primeFactorsBetween 2 n n

/-- `primeFactorsList n` is always `Nodup`. -/
theorem primeFactorsList_nodup (n : Nat) : (primeFactorsList n).Nodup :=
  primeFactorsBetween_nodup 2 n n

/-- Every prime divisor of `n > 0` belongs to `primeFactorsList n`. -/
theorem mem_primeFactorsList_of_dvd {n : Nat} (hn : 0 < n) (q : PrimeNat) (hdvd : q.1 ∣ n) :
    q ∈ primeFactorsList n :=
  mem_primeFactorsBetween q q.2.1 (Nat.le_of_dvd hn hdvd) (by omega) hdvd

/-- Structural fuel-bounded `p`-primary extractor (kernel-reducible by `rfl`). -/
def pPartAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, p, n =>
    if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then
      p * pPartAux fuel p (n / p)
    else
      1

/-- Fuel stabilization of `pPartAux`: any fuel `≥ n` produces the same value. -/
theorem pPartAux_eq_of_le (p : Nat) :
    ∀ f₁ f₂ n, n ≤ f₁ → n ≤ f₂ → pPartAux f₁ p n = pPartAux f₂ p n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, hf1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [pPartAux]
  | _ + 1, 0, n, _, hf2 => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [pPartAux]
  | f₁ + 1, f₂ + 1, n, hf1, hf2 => by
    unfold pPartAux
    by_cases hc : 2 ≤ p ∧ 0 < n ∧ n % p = 0
    · simp only [hc, and_self, ↓reduceIte]
      have hlt : n / p < n := Nat.div_lt_self hc.2.1 hc.1
      rw [pPartAux_eq_of_le p f₁ f₂ (n / p) (by omega) (by omega)]
    · simp [hc]

/-- Exact `p`-primary part `p^{v_p(n)}` of `n` (`1` if `n = 0` or `p ∤ n`). -/
def pPartNat (p n : Nat) : Nat :=
  pPartAux n p n

/-- When `¬ (2 ≤ p ∧ 0 < n ∧ p ∣ n)`, `pPartNat p n = 1`. -/
theorem pPartNat_eq_one_of_not {p n : Nat} (h : ¬ (2 ≤ p ∧ 0 < n ∧ p ∣ n)) :
    pPartNat p n = 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold pPartNat pPartAux
    split
    · rename_i hc
      exfalso
      exact h ⟨hc.1, hc.2.1, Nat.dvd_of_mod_eq_zero hc.2.2⟩
    · rfl

/-- `pPartNat p n = 1` whenever `¬ (p ∣ n)`. -/
theorem pPartNat_of_not_dvd {p n : Nat} (hnd : ¬ (p ∣ n)) : pPartNat p n = 1 :=
  pPartNat_eq_one_of_not (fun hc => hnd hc.2.2)

/-- Unfolding step for `pPartNat p n` when `2 ≤ p`, `0 < n`, and `p ∣ n`. -/
theorem pPartNat_of_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    pPartNat p n = p * pPartNat p (n / p) := by
  cases n with
  | zero => omega
  | succ m =>
    have hlhs : pPartNat p (m + 1) =
        if 2 ≤ p ∧ 0 < m + 1 ∧ (m + 1) % p = 0 then
          p * pPartAux m p ((m + 1) / p)
        else 1 := rfl
    rw [hlhs]
    have hmod : (m + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have hpos : 0 < m + 1 := Nat.succ_pos m
    have hc : 2 ≤ p ∧ 0 < m + 1 ∧ (m + 1) % p = 0 := ⟨hp, hpos, hmod⟩
    split
    · have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self hpos hp
      rw [pPartAux_eq_of_le p m ((m + 1) / p) ((m + 1) / p) (by omega) (Nat.le_refl _)]
      rfl
    · rename_i hnot
      exact absurd hc hnot

/-- `pPartNat p n` is always strictly positive. -/
theorem pPartNat_pos (p n : Nat) : 0 < pPartNat p n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hc : 2 ≤ p ∧ 0 < m ∧ p ∣ m
    · rw [pPartNat_of_dvd hc.1 hc.2.1 hc.2.2]
      have hlt : m / p < m := Nat.div_lt_self hc.2.1 hc.1
      exact Nat.mul_pos (by omega) (ih (m / p) hlt)
    · rw [pPartNat_eq_one_of_not hc]
      decide

/-- `pPartNat p n` is always a power `p^e`. -/
theorem pPartNat_eq_pow (p n : Nat) : ∃ e : Nat, pPartNat p n = p ^ e := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hc : 2 ≤ p ∧ 0 < m ∧ p ∣ m
    · rw [pPartNat_of_dvd hc.1 hc.2.1 hc.2.2]
      have hlt : m / p < m := Nat.div_lt_self hc.2.1 hc.1
      rcases ih (m / p) hlt with ⟨e, he⟩
      refine ⟨e + 1, ?_⟩
      rw [he, Nat.pow_succ, Nat.mul_comm]
    · refine ⟨0, ?_⟩
      rw [pPartNat_eq_one_of_not hc, Nat.pow_zero]

/-- `pPartNat p n` divides `n` for every `0 < n`. -/
theorem pPartNat_dvd (p : Nat) {n : Nat} (hn : 0 < n) : pPartNat p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hc : 2 ≤ p ∧ p ∣ m
    · rw [pPartNat_of_dvd hc.1 hn hc.2]
      have hlt : m / p < m := Nat.div_lt_self hn hc.1
      rcases hc.2 with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        cases k with
        | zero => omega
        | succ _ => omega
      have hdiv : m / p = k := by rw [hk, Nat.mul_div_right k (by omega)]
      have hih : pPartNat p (m / p) ∣ (m / p) := by
        rw [hdiv]
        exact ih k (by rw [← hdiv]; exact hlt) hk_pos
      have hmul : p * pPartNat p (m / p) ∣ p * (m / p) := Nat.mul_dvd_mul_left p hih
      have heq : p * (m / p) = m := by rw [hdiv, ← hk]
      rw [heq] at hmul
      exact hmul
    · rw [pPartNat_eq_one_of_not (fun h => hc ⟨h.1, h.2.2⟩)]
      exact Nat.one_dvd m

/-- The cofactor `n / pPartNat p n` is not divisible by `p` when `2 ≤ p` and `0 < n`. -/
theorem not_dvd_div_pPartNat {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ∣ (n / pPartNat p n)) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hd : p ∣ m
    · rcases hd with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        cases k with
        | zero => omega
        | succ _ => omega
      have hdiv_p : m / p = k := by rw [hk, Nat.mul_div_right k (by omega)]
      have hlt : k < m := by
        rw [← hdiv_p]
        exact Nat.div_lt_self hn hp
      rw [pPartNat_of_dvd hp hn ⟨k, hk⟩, hdiv_p]
      have hrew : m / (p * pPartNat p k) = k / pPartNat p k := by
        rw [hk, Nat.mul_div_mul_left k (pPartNat p k) (by omega)]
      rw [hrew]
      exact ih k hlt hk_pos
    · rw [pPartNat_of_not_dvd hd, Nat.div_one]
      exact hd

/-- Multiplicativity of `pPartNat` for a prime `p` and `a, b > 0`:
`pPartNat p (a * b) = pPartNat p a * pPartNat p b`. -/
theorem pPartNat_mul {p a b : Nat} (hp : IsPrimeNat p) (ha : 0 < a) (hb : 0 < b) :
    pPartNat p (a * b) = pPartNat p a * pPartNat p b := by
  suffices h : ∀ s a b, a + b = s → 0 < a → 0 < b →
      pPartNat p (a * b) = pPartNat p a * pPartNat p b from
    h (a + b) a b rfl ha hb
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hs ha hb
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨a', ha'⟩
      have ha'_pos : 0 < a' := by
        cases a' with
        | zero => omega
        | succ _ => omega
      have hdiv_a : a / p = a' := by rw [ha', Nat.mul_div_right a' hp.pos]
      have hab_pos : 0 < a * b := Nat.mul_pos ha hb
      have hpab : p ∣ a * b := ⟨a' * b, by rw [ha', Nat.mul_assoc]⟩
      have hdiv_ab : (a * b) / p = a' * b := by
        have heq : a * b = p * (a' * b) := by rw [ha', Nat.mul_assoc]
        rw [heq, Nat.mul_div_right (a' * b) hp.pos]
      have ha'_lt : a' < a := by
        rw [← hdiv_a]
        exact Nat.div_lt_self ha hp.two_le
      rw [pPartNat_of_dvd hp.two_le hab_pos hpab, hdiv_ab,
          pPartNat_of_dvd hp.two_le ha ⟨a', ha'⟩, hdiv_a,
          ih (a' + b) (by omega) a' b rfl ha'_pos hb, Nat.mul_assoc]
    · by_cases hpb : p ∣ b
      · rcases hpb with ⟨b', hb'⟩
        have hb'_pos : 0 < b' := by
          cases b' with
          | zero => omega
          | succ _ => omega
        have hdiv_b : b / p = b' := by rw [hb', Nat.mul_div_right b' hp.pos]
        have hab_pos : 0 < a * b := Nat.mul_pos ha hb
        have hpab : p ∣ a * b := ⟨a * b', by rw [hb']; grind⟩
        have hdiv_ab : (a * b) / p = a * b' := by
          have heq : a * b = p * (a * b') := by rw [hb']; grind
          rw [heq, Nat.mul_div_right (a * b') hp.pos]
        have hb'_lt : b' < b := by
          rw [← hdiv_b]
          exact Nat.div_lt_self hb hp.two_le
        rw [pPartNat_of_dvd hp.two_le hab_pos hpab, hdiv_ab,
            pPartNat_of_not_dvd hpa,
            pPartNat_of_dvd hp.two_le hb ⟨b', hb'⟩, hdiv_b,
            ih (a + b') (by omega) a b' rfl ha hb'_pos,
            pPartNat_of_not_dvd hpa]
        simp [Nat.one_mul]
      · have hnpab : ¬ (p ∣ a * b) := by
          intro hd
          cases hp.dvd_mul hd with
          | inl h1 => exact hpa h1
          | inr h2 => exact hpb h2
        rw [pPartNat_of_not_dvd hnpab, pPartNat_of_not_dvd hpa, pPartNat_of_not_dvd hpb]

/-- Every prime power `p^e` dividing `n > 0` satisfies `p^e ≤ pPartNat p n`. -/
theorem pow_le_pPartNat_of_dvd {p n : Nat} (hp : IsPrimeNat p) (hn : 0 < n) :
    ∀ e, p ^ e ∣ n → p ^ e ≤ pPartNat p n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro e hdvd
    cases e with
    | zero =>
      have hpos := pPartNat_pos p m
      simp only [Nat.pow_zero]
      omega
    | succ k =>
      have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hdvd ⊢
      rcases hdvd with ⟨c, hc⟩
      have heq_m : m = p * (p ^ k * c) := by rw [hc, Nat.mul_assoc]
      have hpm : p ∣ m := ⟨p ^ k * c, heq_m⟩
      have hm_div : m / p = p ^ k * c := by
        rw [heq_m, Nat.mul_div_right (p ^ k * c) hp.pos]
      have hlt : m / p < m := Nat.div_lt_self hn hp.two_le
      have hdiv_pos : 0 < m / p := by
        rw [hm_div]
        cases h0 : p ^ k * c with
        | zero =>
          rw [h0, Nat.mul_zero] at heq_m
          omega
        | succ _ => omega
      have hk_dvd : p ^ k ∣ (m / p) := ⟨c, hm_div⟩
      rw [pPartNat_of_dvd hp.two_le hn hpm]
      exact Nat.mul_le_mul_left p (ih (m / p) hlt hdiv_pos k hk_dvd)

/-- Natural-number product of a list of `Nat`s. -/
def natListProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * natListProd xs

/-- Cast of `natListProd` to `Rat` equals `listProd` of mapped casts. -/
theorem natListProd_cast_rat {α : Type} (xs : List α) (f : α → Nat) :
    ((natListProd (xs.map f) : Nat) : Rat) = listProd (xs.map (fun a => ((f a : Nat) : Rat))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, natListProd, listProd_cons, ← ih]
    exact Rat.natCast_mul (f a) (natListProd (rest.map f))

/-- **Fundamental Prime-Power Factorization Identity**:
For any `n > 0` and any duplicate-free list `P` of primes containing all prime divisors of `n`,
`∏_{q ∈ P} pPartNat q.1 n = n`. -/
theorem prod_pPartNat_eq_self {n : Nat} (hn : 0 < n) (P : List PrimeNat)
    (hnodup : P.Nodup) (hcomplete : ∀ q : PrimeNat, q.1 ∣ n → q ∈ P) :
    natListProd (P.map (fun q => pPartNat q.1 n)) = n := by
  induction P generalizing n with
  | nil =>
    by_cases hn1 : n = 1
    · subst hn1
      rfl
    · exfalso
      have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨p, hp, hpd⟩
      have hmem := hcomplete ⟨p, hp⟩ hpd
      cases hmem
  | cons q rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hq_not_mem, hrest_nodup⟩
    let k := pPartNat q.1 n
    have hk_pos : 0 < k := pPartNat_pos q.1 n
    have hk_dvd : k ∣ n := pPartNat_dvd q.1 hn
    let m := n / k
    have hkm : k * m = n := Nat.mul_div_cancel' hk_dvd
    have hm_pos : 0 < m := by
      cases Nat.eq_zero_or_pos m with
      | inl hm0 =>
        rw [hm0, Nat.mul_zero] at hkm
        omega
      | inr hpos => exact hpos
    have hq_ndvd_m : ¬ (q.1 ∣ m) := not_dvd_div_pPartNat q.2.two_le hn
    have hrest_map : rest.map (fun r => pPartNat r.1 n) = rest.map (fun r => pPartNat r.1 m) := by
      refine List.map_congr_left ?_
      intro r hr
      have hr_ne_q : r.1 ≠ q.1 := by
        intro heq
        have hreq : r = q := Subtype.ext heq
        rw [hreq] at hr
        exact hq_not_mem hr
      rcases pPartNat_eq_pow q.1 n with ⟨e, he⟩
      have hr_ndvd_k : ¬ (r.1 ∣ k) := by
        change ¬ (r.1 ∣ pPartNat q.1 n)
        rw [he]
        exact r.2.not_dvd_pow_of_ne q.2 hr_ne_q e
      rw [← hkm, pPartNat_mul r.2 hk_pos hm_pos, pPartNat_of_not_dvd hr_ndvd_k, Nat.one_mul]
    have hrest_complete : ∀ r : PrimeNat, r.1 ∣ m → r ∈ rest := by
      intro r hrm
      have hrn : r.1 ∣ n := by
        rw [← hkm]
        exact Nat.dvd_mul_left_of_dvd hrm k
      cases List.mem_cons.mp (hcomplete r hrn) with
      | inl hreq =>
        subst hreq
        exact absurd hrm hq_ndvd_m
      | inr hmem => exact hmem
    simp only [List.map_cons, natListProd]
    rw [hrest_map, ih hm_pos hrest_nodup hrest_complete]
    exact hkm

/-! ### 3. Archimedean & `p`-adic Valuations on `ℚ` and the Product Formula -/

/-- Unified place of `ℚ`: either the single infinite archimedean place `∞` or a finite prime `p`. -/
inductive RatPlace where
  /-- Archimedean absolute value `|x|_∞`. -/
  | inf : RatPlace
  /-- Non-archimedean `p`-adic absolute value `|x|_p`. -/
  | padic : PrimeNat → RatPlace

/-- Equality on `PrimeNat` is decidable via underlying `Nat` equality. -/
instance instDecidableEqPrimeNat : DecidableEq PrimeNat :=
  fun a b =>
    if h : a.1 = b.1 then
      isTrue (Subtype.ext h)
    else
      isFalse (fun hab => h (congrArg Subtype.val hab))

/-- Decidable equality on `RatPlace`. -/
instance instDecidableEqRatPlace : DecidableEq RatPlace :=
  fun v w =>
    match v, w with
    | .inf, .inf => isTrue rfl
    | .inf, .padic _ => isFalse (fun h => by cases h)
    | .padic _, .inf => isFalse (fun h => by cases h)
    | .padic p, .padic q =>
      if h : p = q then isTrue (by rw [h]) else isFalse (fun hpq => by cases hpq; exact h rfl)

/-- Normalized `p`-adic absolute value `|x|_p = p^{v_p(den) - v_p(|num|)}` on `ℚ` (`0` at `0`). -/
def padicNormRat (p : PrimeNat) (x : Rat) : Rat :=
  if x = 0 then
    0
  else
    ((pPartNat p.1 x.den : Nat) : Rat) / ((pPartNat p.1 x.num.natAbs : Nat) : Rat)

/-- Nonzero rationals have nonzero numerators. -/
theorem rat_num_ne_zero {x : Rat} (hx : x ≠ 0) : x.num ≠ 0 := by
  intro h0
  apply hx
  apply Rat.eq_iff_mul_eq_mul.mpr
  simp [h0]

/-- Integer divisibility by `(d : Int)` iff `Nat` divisibility of `z.natAbs`. -/
theorem int_natCast_dvd_iff (d : Nat) (z : Int) :
    ((d : Nat) : Int) ∣ z ↔ d ∣ z.natAbs := by
  cases z with
  | ofNat m =>
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      rw [Int.natAbs_mul] at h1
      exact h1
    · rintro ⟨k, hk⟩
      refine ⟨(k : Int), ?_⟩
      have hm : m = d * k := hk
      rw [hm]
      exact (Int.natCast_mul d k).symm
  | negSucc m =>
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      rw [Int.natAbs_mul] at h1
      exact h1
    · rintro ⟨k, hk⟩
      refine ⟨-(k : Int), ?_⟩
      have hcast : ((m + 1 : Nat) : Int) = (d : Int) * (k : Int) := by
        change ((Int.negSucc m).natAbs : Int) = _
        rw [hk]
        exact (Int.natCast_mul d k).symm
      have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      rw [hneg, hcast]
      grind

/-- Canonical decomposition `x = (x.num : Rat) / (x.den : Rat)`. -/
theorem rat_eq_num_div_den (x : Rat) :
    x = (x.num : Rat) / ((x.den : Nat) : Rat) := by
  have h1 : Rat.divInt x.num (x.den : Int) = (x.num : Rat) / ((x.den : Int) : Rat) :=
    Rat.divInt_eq_div x.num (x.den : Int)
  have hcast : ((x.den : Int) : Rat) = ((x.den : Nat) : Rat) := rfl
  rw [hcast] at h1
  rw [← h1]
  apply Rat.eq_iff_mul_eq_mul.mpr
  let r := Rat.divInt x.num (x.den : Int)
  have hd_ne : (x.den : Int) ≠ 0 := by
    have hnz := x.den_nz
    omega
  cases hr_eq : Rat.divInt x.num (x.den : Int) with
  | mk' rn rd rz rr =>
    rcases Rat.divInt_num_den hd_ne hr_eq with ⟨m, _, hnum, hden⟩
    change x.num * (rd : Int) = rn * (x.den : Int)
    rw [hnum, hden]
    grind

/-- Archimedean absolute value on `ℚ` equals `(|x.num| : Rat) / (x.den : Rat)`. -/
theorem ratAbs_eq_natAbs_div_den (x : Rat) :
    ratAbs x = ((x.num.natAbs : Nat) : Rat) / ((x.den : Nat) : Rat) := by
  have hden_pos : (0 : Rat) < ((x.den : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero x.den_nz)
  have hden_nn : (0 : Rat) ≤ ((x.den : Nat) : Rat) := by grind
  have hden_ne : ((x.den : Nat) : Rat) ≠ 0 := by grind
  have hx : x * ((x.den : Nat) : Rat) = (x.num : Rat) := by
    calc x * ((x.den : Nat) : Rat)
        = ((x.num : Rat) / ((x.den : Nat) : Rat)) * ((x.den : Nat) : Rat) :=
          congrArg (fun z => z * ((x.den : Nat) : Rat)) (rat_eq_num_div_den x)
      _ = (x.num : Rat) * (((x.den : Nat) : Rat)⁻¹ * ((x.den : Nat) : Rat)) := by
          rw [Rat.div_def, Rat.mul_assoc]
      _ = (x.num : Rat) := by
          rw [Rat.inv_mul_cancel _ hden_ne]
          grind
  have habs_mul : ratAbs x * ((x.den : Nat) : Rat) = ratAbs (x.num : Rat) := by
    have h2 : ratAbs (x * ((x.den : Nat) : Rat)) = ratAbs x * ratAbs ((x.den : Nat) : Rat) :=
      ratAbs_mul x ((x.den : Nat) : Rat)
    rw [hx, ratAbs_of_nonneg hden_nn] at h2
    exact h2.symm
  have hnum_abs : ratAbs (x.num : Rat) = ((x.num.natAbs : Nat) : Rat) := by
    cases x.num with
    | ofNat k =>
      have hnn : (0 : Rat) ≤ (Int.ofNat k : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.zero_le k)
      rw [ratAbs_of_nonneg hnn]
      rfl
    | negSucc k =>
      have hneg : (Int.negSucc k : Rat) < 0 := by
        change -(((k + 1 : Nat) : Rat)) < 0
        have hp : (0 : Rat) < ((k + 1 : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (Nat.succ_pos k)
        grind
      rw [ratAbs_of_neg hneg]
      rfl
  rw [hnum_abs] at habs_mul
  rw [Rat.div_def, ← habs_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne]
  grind

/-- Unreduced fraction invariance of `padicNormRat`: if `x = a / b` with `a ≠ 0` and `b ≠ 0`,
`padicNormRat p x = pPartNat p b / pPartNat p |a|`. -/
theorem padicNormRat_divInt (p : PrimeNat) {a : Int} {b : Nat}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    padicNormRat p ((a : Rat) / ((b : Nat) : Rat)) =
      ((pPartNat p.1 b : Nat) : Rat) / ((pPartNat p.1 a.natAbs : Nat) : Rat) := by
  have hdiv : Rat.divInt a (b : Int) = (a : Rat) / ((b : Int) : Rat) :=
    Rat.divInt_eq_div a (b : Int)
  have hcast : ((b : Int) : Rat) = ((b : Nat) : Rat) := rfl
  rw [hcast] at hdiv
  generalize hq_gen : ((a : Rat) / ((b : Nat) : Rat)) = q
  rw [hq_gen] at hdiv
  have hb_int : (b : Int) ≠ 0 := by omega
  cases q with
  | mk' qn qd qz qr =>
    rcases Rat.divInt_num_den hb_int hdiv with ⟨m, hm_ne, ha_eq, hb_eq⟩
    have hq_ne : ({ num := qn, den := qd, den_nz := qz, reduced := qr } : Rat) ≠ 0 := by
      intro hq0
      have hnum0 : qn = 0 := congrArg Rat.num hq0
      rw [hnum0, Int.zero_mul] at ha_eq
      exact ha ha_eq
    unfold padicNormRat
    simp only [hq_ne, ↓reduceIte]
    have ha_abs : a.natAbs = qn.natAbs * m.natAbs := by
      rw [ha_eq, Int.natAbs_mul]
    have hb_abs : b = qd * m.natAbs := by
      have h1 := congrArg Int.natAbs hb_eq
      rw [Int.natAbs_mul] at h1
      exact h1
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
    have hqn_ne : qn ≠ 0 := fun h0 => ha (by rw [ha_eq, h0, Int.zero_mul])
    have hqnum_pos : 0 < qn.natAbs := Int.natAbs_pos.mpr hqn_ne
    have hqden_pos : 0 < qd := Nat.pos_of_ne_zero qz
    rw [ha_abs, hb_abs,
        pPartNat_mul p.2 hqden_pos hm_pos,
        pPartNat_mul p.2 hqnum_pos hm_pos,
        Rat.natCast_mul, Rat.natCast_mul]
    let A : Rat := ((pPartNat p.1 qd : Nat) : Rat)
    let B : Rat := ((pPartNat p.1 qn.natAbs : Nat) : Rat)
    let C : Rat := ((pPartNat p.1 m.natAbs : Nat) : Rat)
    have hB_pos : (0 : Rat) < B :=
      Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 qn.natAbs)
    have hC_pos : (0 : Rat) < C :=
      Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 m.natAbs)
    have hC_ne : C ≠ 0 := by grind
    have _ := hB_pos
    change A / B = (A * C) / (B * C)
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hinvC : C * C⁻¹ = 1 := Rat.mul_inv_cancel C hC_ne
    calc A * B⁻¹
        = A * (C * C⁻¹) * B⁻¹ := by rw [hinvC]; grind
      _ = A * C * (C⁻¹ * B⁻¹) := by grind

/-- `|0|_p = 0`. -/
theorem padicNormRat_zero (p : PrimeNat) : padicNormRat p 0 = 0 := rfl

/-- `|1|_p = 1`. -/
theorem padicNormRat_one (p : PrimeNat) : padicNormRat p 1 = 1 := by
  unfold padicNormRat
  have h1 : (1 : Rat) ≠ 0 := by decide
  simp only [h1, ↓reduceIte]
  have hd : (1 : Rat).den = 1 := rfl
  have hn : (1 : Rat).num.natAbs = 1 := rfl
  rw [hd, hn]
  have hp1 : pPartNat p.1 1 = 1 := by
    apply pPartNat_of_not_dvd
    intro hdvd
    have hle : p.1 ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    have h2 := p.2.1
    omega
  rw [hp1]
  grind

/-- `|-x|_p = |x|_p`. -/
theorem padicNormRat_neg (p : PrimeNat) (x : Rat) :
    padicNormRat p (-x) = padicNormRat p x := by
  by_cases hx : x = 0
  · subst hx
    rfl
  · have hrep : -x = ((-x.num : Int) : Rat) / ((x.den : Nat) : Rat) := by
      have h1 := rat_eq_num_div_den x
      have hcast : ((-x.num : Int) : Rat) = -(x.num : Rat) := Rat.intCast_neg x.num
      rw [hcast, Rat.div_def]
      have h1' : x = (x.num : Rat) * ((x.den : Nat) : Rat)⁻¹ := by
        rw [← Rat.div_def]
        exact h1
      grind
    have hneg_num : -x.num ≠ 0 := by
      have hxn := rat_num_ne_zero hx
      omega
    rw [hrep, padicNormRat_divInt p hneg_num x.den_nz, Int.natAbs_neg]
    unfold padicNormRat
    simp [hx]

/-- Strict positivity `0 < |x|_p` for `x ≠ 0`. -/
theorem padicNormRat_pos (p : PrimeNat) {x : Rat} (hx : x ≠ 0) :
    (0 : Rat) < padicNormRat p x := by
  unfold padicNormRat
  simp only [hx, ↓reduceIte]
  have hnum : (0 : Rat) < ((pPartNat p.1 x.num.natAbs : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 x.num.natAbs)
  have hden : (0 : Rat) < ((pPartNat p.1 x.den : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 x.den)
  rw [Rat.div_def]
  exact rat_mul_pos hden (rat_inv_pos hnum)

/-- Non-negativity `0 ≤ |x|_p`. -/
theorem padicNormRat_nonneg (p : PrimeNat) (x : Rat) : (0 : Rat) ≤ padicNormRat p x := by
  by_cases hx : x = 0
  · subst hx
    rw [padicNormRat_zero]
    decide
  · have hpos := padicNormRat_pos p hx
    grind

/-- Multiplicativity `|x * y|_p = |x|_p * |y|_p`. -/
theorem padicNormRat_mul (p : PrimeNat) (x y : Rat) :
    padicNormRat p (x * y) = padicNormRat p x * padicNormRat p y := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : Rat) * y = 0 := by grind
    rw [h0, padicNormRat_zero]
    grind
  · by_cases hy : y = 0
    · subst hy
      have h0 : x * (0 : Rat) = 0 := by grind
      rw [h0, padicNormRat_zero]
      grind
    · have hx_num_ne : x.num ≠ 0 := rat_num_ne_zero hx
      have hy_num_ne : y.num ≠ 0 := rat_num_ne_zero hy
      have hxy_num_ne : x.num * y.num ≠ 0 := Int.mul_ne_zero hx_num_ne hy_num_ne
      have hxy_den_ne : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
      have hdx_ne : ((x.den : Nat) : Rat) ≠ 0 := by
        have hp : (0 : Rat) < ((x.den : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero x.den_nz)
        grind
      have hdy_ne : ((y.den : Nat) : Rat) ≠ 0 := by
        have hp : (0 : Rat) < ((y.den : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero y.den_nz)
        grind
      have hrep : x * y = ((x.num * y.num : Int) : Rat) / ((x.den * y.den : Nat) : Rat) := by
        have hx_eq := rat_eq_num_div_den x
        have hy_eq := rat_eq_num_div_den y
        rw [Rat.intCast_mul, Rat.natCast_mul, Rat.div_def]
        rw [hx_eq, hy_eq, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
        grind
      rw [hrep, padicNormRat_divInt p hxy_num_ne hxy_den_ne]
      rw [Int.natAbs_mul,
          pPartNat_mul p.2 (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz),
          pPartNat_mul p.2 (Int.natAbs_pos.mpr hx_num_ne) (Int.natAbs_pos.mpr hy_num_ne),
          Rat.natCast_mul, Rat.natCast_mul]
      unfold padicNormRat
      simp only [hx, hy, ↓reduceIte]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      grind

/-- **Strong Ultrametric Triangle Inequality on `ℚ`**:
`|x + y|_p ≤ max(|x|_p, |y|_p)`. -/
theorem padicNormRat_add_le_max (p : PrimeNat) (x y : Rat) :
    padicNormRat p (x + y) ≤ ratMax (padicNormRat p x) (padicNormRat p y) := by
  have hmax_nn : (0 : Rat) ≤ ratMax (padicNormRat p x) (padicNormRat p y) :=
    Rat.le_trans (padicNormRat_nonneg p x) (le_ratMax_left _ _)
  by_cases hxy0 : x + y = 0
  · rw [hxy0, padicNormRat_zero]
    exact hmax_nn
  · by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : Rat) + y = y := by grind
      rw [h0]
      exact le_ratMax_right _ _
    · by_cases hy0 : y = 0
      · subst hy0
        have h0 : x + (0 : Rat) = x := by grind
        rw [h0]
        exact le_ratMax_left _ _
      · have hx_num_ne : x.num ≠ 0 := rat_num_ne_zero hx0
        have hy_num_ne : y.num ≠ 0 := rat_num_ne_zero hy0
        let s : Int := x.num * (y.den : Int) + y.num * (x.den : Int)
        let bd : Nat := x.den * y.den
        have hbd_ne : bd ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
        have hdx_pos : (0 : Rat) < ((x.den : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero x.den_nz)
        have hdy_pos : (0 : Rat) < ((y.den : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero y.den_nz)
        have hdx_ne : ((x.den : Nat) : Rat) ≠ 0 := by grind
        have hdy_ne : ((y.den : Nat) : Rat) ≠ 0 := by grind
        have hsum_rep : x + y = (s : Rat) / ((bd : Nat) : Rat) := by
          have hx_eq := rat_eq_num_div_den x
          have hy_eq := rat_eq_num_div_den y
          have hs_cast : (s : Rat) =
              (x.num : Rat) * ((y.den : Nat) : Rat) + (y.num : Rat) * ((x.den : Nat) : Rat) := by
            unfold s
            rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]
            rfl
          have hbd_cast : ((bd : Nat) : Rat) = ((x.den : Nat) : Rat) * ((y.den : Nat) : Rat) :=
            Rat.natCast_mul x.den y.den
          rw [hs_cast, hbd_cast, Rat.div_def, Rat.inv_mul_rev]
          have hinv_x : ((x.den : Nat) : Rat) * ((x.den : Nat) : Rat)⁻¹ = 1 :=
            Rat.mul_inv_cancel _ hdx_ne
          have hinv_y : ((y.den : Nat) : Rat) * ((y.den : Nat) : Rat)⁻¹ = 1 :=
            Rat.mul_inv_cancel _ hdy_ne
          have h1 : ((x.num : Rat) * ((y.den : Nat) : Rat) +
                     (y.num : Rat) * ((x.den : Nat) : Rat)) *
                    (((y.den : Nat) : Rat)⁻¹ * ((x.den : Nat) : Rat)⁻¹) =
                    (x.num : Rat) * ((x.den : Nat) : Rat)⁻¹ +
                    (y.num : Rat) * ((y.den : Nat) : Rat)⁻¹ := by
            calc ((x.num : Rat) * ((y.den : Nat) : Rat) +
                  (y.num : Rat) * ((x.den : Nat) : Rat)) *
                 (((y.den : Nat) : Rat)⁻¹ * ((x.den : Nat) : Rat)⁻¹)
                = (x.num : Rat) * (((y.den : Nat) : Rat) * ((y.den : Nat) : Rat)⁻¹) *
                    ((x.den : Nat) : Rat)⁻¹ +
                  (y.num : Rat) * (((x.den : Nat) : Rat) * ((x.den : Nat) : Rat)⁻¹) *
                    ((y.den : Nat) : Rat)⁻¹ := by grind
              _ = (x.num : Rat) * ((x.den : Nat) : Rat)⁻¹ +
                  (y.num : Rat) * ((y.den : Nat) : Rat)⁻¹ := by
                  rw [hinv_y, hinv_x]
                  grind
          rw [h1, ← Rat.div_def, ← Rat.div_def, ← hx_eq, ← hy_eq]
        have hs_ne : s ≠ 0 := by
          intro hs0
          rw [hsum_rep, hs0, Rat.div_def] at hxy0
          have hzero : ((0 : Int) : Rat) * ((bd : Nat) : Rat)⁻¹ = 0 := by
            change (0 : Rat) * ((bd : Nat) : Rat)⁻¹ = 0
            grind
          exact hxy0 hzero
        rw [hsum_rep, padicNormRat_divInt p hs_ne hbd_ne]
        unfold bd
        rw [pPartNat_mul p.2 (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)]
        let pa := pPartNat p.1 x.num.natAbs
        let pb := pPartNat p.1 x.den
        let pc := pPartNat p.1 y.num.natAbs
        let pd := pPartNat p.1 y.den
        let ps := pPartNat p.1 s.natAbs
        rcases pPartNat_eq_pow p.1 (x.num.natAbs * y.den) with ⟨e1, he1⟩
        rcases pPartNat_eq_pow p.1 (y.num.natAbs * x.den) with ⟨e2, he2⟩
        have h1_eq : pa * pd = p.1 ^ e1 := by
          rw [← he1]
          exact (pPartNat_mul p.2 (Int.natAbs_pos.mpr hx_num_ne) (Nat.pos_of_ne_zero y.den_nz)).symm
        have h2_eq : pc * pb = p.1 ^ e2 := by
          rw [← he2]
          exact (pPartNat_mul p.2 (Int.natAbs_pos.mpr hy_num_ne) (Nat.pos_of_ne_zero x.den_nz)).symm
        have hdvd1 : p.1 ^ e1 ∣ (x.num * (y.den : Int)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, ← he1]
          exact pPartNat_dvd p.1 (Nat.mul_pos (Int.natAbs_pos.mpr hx_num_ne) (Nat.pos_of_ne_zero y.den_nz))
        have hdvd2 : p.1 ^ e2 ∣ (y.num * (x.den : Int)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, ← he2]
          exact pPartNat_dvd p.1 (Nat.mul_pos (Int.natAbs_pos.mpr hy_num_ne) (Nat.pos_of_ne_zero x.den_nz))
        by_cases he : e1 ≤ e2
        · have hpow_dvd : p.1 ^ e1 ∣ p.1 ^ e2 := by
            refine ⟨p.1 ^ (e2 - e1), ?_⟩
            rw [← Nat.pow_add, Nat.add_sub_of_le he]
          have hdvd2' : p.1 ^ e1 ∣ (y.num * (x.den : Int)).natAbs := Nat.dvd_trans hpow_dvd hdvd2
          have hint1 : ((p.1 ^ e1 : Nat) : Int) ∣ (x.num * (y.den : Int)) :=
            (int_natCast_dvd_iff (p.1 ^ e1) _).mpr hdvd1
          have hint2 : ((p.1 ^ e1 : Nat) : Int) ∣ (y.num * (x.den : Int)) :=
            (int_natCast_dvd_iff (p.1 ^ e1) _).mpr hdvd2'
          have hints : ((p.1 ^ e1 : Nat) : Int) ∣ s := Int.dvd_add hint1 hint2
          have hdvds : p.1 ^ e1 ∣ s.natAbs := (int_natCast_dvd_iff (p.1 ^ e1) s).mp hints
          have hle_ps : pa * pd ≤ ps := by
            rw [h1_eq]
            exact pow_le_pPartNat_of_dvd p.2 (Int.natAbs_pos.mpr hs_ne) e1 hdvds
          have hbound : (((pb * pd : Nat) : Rat) / ((ps : Nat) : Rat)) ≤ padicNormRat p x := by
            unfold padicNormRat
            simp only [hx0, ↓reduceIte]
            change (((pb * pd : Nat) : Rat) / ((ps : Nat) : Rat)) ≤ ((pb : Nat) : Rat) / ((pa : Nat) : Rat)
            have hps_pos : (0 : Rat) < ((ps : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 s.natAbs)
            have hpa_pos : (0 : Rat) < ((pa : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 x.num.natAbs)
            have hpa_ne : ((pa : Nat) : Rat) ≠ 0 := by grind
            apply rat_div_le_of_le_mul hps_pos
            have hle_rat : ((pa * pd : Nat) : Rat) ≤ ((ps : Nat) : Rat) :=
              Rat.natCast_le_natCast.mpr hle_ps
            rw [Rat.natCast_mul] at hle_rat ⊢
            have hmul := Rat.mul_le_mul_of_nonneg_left hle_rat
              (show (0 : Rat) ≤ ((pb : Nat) : Rat) / ((pa : Nat) : Rat) by
                rw [Rat.div_def]
                exact Rat.mul_nonneg
                  (Rat.natCast_le_natCast.mpr (Nat.zero_le pb))
                  (by have hp := rat_inv_pos hpa_pos; grind))
            have hsimp : (((pb : Nat) : Rat) / ((pa : Nat) : Rat)) *
                (((pa : Nat) : Rat) * ((pd : Nat) : Rat)) =
                ((pb : Nat) : Rat) * ((pd : Nat) : Rat) := by
              rw [Rat.div_def]
              have hinv : ((pa : Nat) : Rat)⁻¹ * ((pa : Nat) : Rat) = 1 :=
                Rat.inv_mul_cancel _ hpa_ne
              calc (((pb : Nat) : Rat) * ((pa : Nat) : Rat)⁻¹) *
                   (((pa : Nat) : Rat) * ((pd : Nat) : Rat))
                  = ((pb : Nat) : Rat) * ((((pa : Nat) : Rat)⁻¹ * ((pa : Nat) : Rat)) *
                      ((pd : Nat) : Rat)) := by grind
                _ = ((pb : Nat) : Rat) * ((pd : Nat) : Rat) := by rw [hinv]; grind
            rw [hsimp] at hmul
            exact hmul
          exact Rat.le_trans hbound (le_ratMax_left _ _)
        · have he' : e2 ≤ e1 := by omega
          have hpow_dvd : p.1 ^ e2 ∣ p.1 ^ e1 := by
            refine ⟨p.1 ^ (e1 - e2), ?_⟩
            rw [← Nat.pow_add, Nat.add_sub_of_le he']
          have hdvd1' : p.1 ^ e2 ∣ (x.num * (y.den : Int)).natAbs := Nat.dvd_trans hpow_dvd hdvd1
          have hint1 : ((p.1 ^ e2 : Nat) : Int) ∣ (x.num * (y.den : Int)) :=
            (int_natCast_dvd_iff (p.1 ^ e2) _).mpr hdvd1'
          have hint2 : ((p.1 ^ e2 : Nat) : Int) ∣ (y.num * (x.den : Int)) :=
            (int_natCast_dvd_iff (p.1 ^ e2) _).mpr hdvd2
          have hints : ((p.1 ^ e2 : Nat) : Int) ∣ s := Int.dvd_add hint1 hint2
          have hdvds : p.1 ^ e2 ∣ s.natAbs := (int_natCast_dvd_iff (p.1 ^ e2) s).mp hints
          have hle_ps : pc * pb ≤ ps := by
            rw [h2_eq]
            exact pow_le_pPartNat_of_dvd p.2 (Int.natAbs_pos.mpr hs_ne) e2 hdvds
          have hbound : (((pb * pd : Nat) : Rat) / ((ps : Nat) : Rat)) ≤ padicNormRat p y := by
            unfold padicNormRat
            simp only [hy0, ↓reduceIte]
            change (((pb * pd : Nat) : Rat) / ((ps : Nat) : Rat)) ≤ ((pd : Nat) : Rat) / ((pc : Nat) : Rat)
            have hps_pos : (0 : Rat) < ((ps : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 s.natAbs)
            have hpc_pos : (0 : Rat) < ((pc : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 y.num.natAbs)
            have hpc_ne : ((pc : Nat) : Rat) ≠ 0 := by grind
            apply rat_div_le_of_le_mul hps_pos
            have hle_rat : ((pc * pb : Nat) : Rat) ≤ ((ps : Nat) : Rat) :=
              Rat.natCast_le_natCast.mpr hle_ps
            rw [Rat.natCast_mul] at hle_rat ⊢
            have hmul := Rat.mul_le_mul_of_nonneg_left hle_rat
              (show (0 : Rat) ≤ ((pd : Nat) : Rat) / ((pc : Nat) : Rat) by
                rw [Rat.div_def]
                exact Rat.mul_nonneg
                  (Rat.natCast_le_natCast.mpr (Nat.zero_le pd))
                  (by have hp := rat_inv_pos hpc_pos; grind))
            have hsimp : (((pd : Nat) : Rat) / ((pc : Nat) : Rat)) *
                (((pc : Nat) : Rat) * ((pb : Nat) : Rat)) =
                ((pb : Nat) : Rat) * ((pd : Nat) : Rat) := by
              rw [Rat.div_def]
              have hinv : ((pc : Nat) : Rat)⁻¹ * ((pc : Nat) : Rat) = 1 :=
                Rat.inv_mul_cancel _ hpc_ne
              calc (((pd : Nat) : Rat) * ((pc : Nat) : Rat)⁻¹) *
                   (((pc : Nat) : Rat) * ((pb : Nat) : Rat))
                  = ((pd : Nat) : Rat) * ((((pc : Nat) : Rat)⁻¹ * ((pc : Nat) : Rat)) *
                      ((pb : Nat) : Rat)) := by grind
                _ = ((pb : Nat) : Rat) * ((pd : Nat) : Rat) := by rw [hinv]; grind
            rw [hsimp] at hmul
            exact hmul
          exact Rat.le_trans hbound (le_ratMax_right _ _)

/-- Characterization of `|x|_p = 1` for `x ≠ 0`: `p` divides neither `|x.num|` nor `x.den`. -/
theorem padicNormRat_eq_one_of_not_dvd (p : PrimeNat) {x : Rat} (hx : x ≠ 0)
    (hnum : ¬ (p.1 ∣ x.num.natAbs)) (hden : ¬ (p.1 ∣ x.den)) :
    padicNormRat p x = 1 := by
  unfold padicNormRat
  simp only [hx, ↓reduceIte, pPartNat_of_not_dvd hden, pPartNat_of_not_dvd hnum]
  grind

/-- Converse: because `gcd(|x.num|, x.den) = 1`, if `p ∣ |x.num|` or `p ∣ x.den` (`x ≠ 0`),
then `padicNormRat p x ≠ 1`. -/
theorem padicNormRat_ne_one_of_dvd (p : PrimeNat) {x : Rat}
    (hx : x ≠ 0) (hdvd : p.1 ∣ x.num.natAbs ∨ p.1 ∣ x.den) :
    padicNormRat p x ≠ 1 := by
  intro heq
  unfold padicNormRat at heq
  simp only [hx, ↓reduceIte] at heq
  have hnum_pos : (0 : Rat) < ((pPartNat p.1 x.num.natAbs : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (pPartNat_pos p.1 x.num.natAbs)
  have hnum_ne : ((pPartNat p.1 x.num.natAbs : Nat) : Rat) ≠ 0 := by grind
  have hmul : (((pPartNat p.1 x.den : Nat) : Rat) / ((pPartNat p.1 x.num.natAbs : Nat) : Rat)) *
      ((pPartNat p.1 x.num.natAbs : Nat) : Rat) =
      1 * ((pPartNat p.1 x.num.natAbs : Nat) : Rat) := by rw [heq]
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hnum_ne] at hmul
  have hrat_eq : ((pPartNat p.1 x.den : Nat) : Rat) = ((pPartNat p.1 x.num.natAbs : Nat) : Rat) := by
    grind
  have hnat_eq : pPartNat p.1 x.den = pPartNat p.1 x.num.natAbs := by
    have hle1 : pPartNat p.1 x.den ≤ pPartNat p.1 x.num.natAbs :=
      Rat.natCast_le_natCast.mp (by rw [hrat_eq]; exact Rat.le_refl)
    have hle2 : pPartNat p.1 x.num.natAbs ≤ pPartNat p.1 x.den :=
      Rat.natCast_le_natCast.mp (by rw [hrat_eq]; exact Rat.le_refl)
    omega
  have hxnum_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr (rat_num_ne_zero hx)
  have hxden_pos : 0 < x.den := Nat.pos_of_ne_zero x.den_nz
  cases hdvd with
  | inl hd_num =>
    have hpd_num : p.1 ∣ pPartNat p.1 x.num.natAbs := by
      rw [pPartNat_of_dvd p.2.two_le hxnum_pos hd_num]
      exact Nat.dvd_mul_right p.1 _
    have hpd_den : p.1 ∣ x.den := by
      rw [← hnat_eq] at hpd_num
      exact Nat.dvd_trans hpd_num (pPartNat_dvd p.1 hxden_pos)
    have hpd_gcd : p.1 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hd_num hpd_den
    rw [x.reduced] at hpd_gcd
    have hp1 : p.1 ≤ 1 := Nat.le_of_dvd (by decide) hpd_gcd
    have h2 := p.2.1
    omega
  | inr hd_den =>
    have hpd_den : p.1 ∣ pPartNat p.1 x.den := by
      rw [pPartNat_of_dvd p.2.two_le hxden_pos hd_den]
      exact Nat.dvd_mul_right p.1 _
    have hpd_num : p.1 ∣ x.num.natAbs := by
      rw [hnat_eq] at hpd_den
      exact Nat.dvd_trans hpd_den (pPartNat_dvd p.1 hxnum_pos)
    have hpd_gcd : p.1 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hpd_num hd_den
    rw [x.reduced] at hpd_gcd
    have hp1 : p.1 ≤ 1 := Nat.le_of_dvd (by decide) hpd_gcd
    have h2 := p.2.1
    omega

/-- Product of nonzero mapped elements is nonzero. -/
theorem listProd_map_ne_zero {α : Type} (xs : List α) (g : α → Rat)
    (hg : ∀ a ∈ xs, g a ≠ 0) : listProd (xs.map g) ≠ 0 := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listProd_nil]
    decide
  | cons a rest ih =>
    simp only [List.map_cons, listProd_cons]
    intro hzero
    have ha0 : g a ≠ 0 := hg a List.mem_cons_self
    have hrest0 : listProd (rest.map g) ≠ 0 :=
      ih (fun b hb => hg b (List.mem_cons_of_mem a hb))
    have hinv := congrArg (fun z => (g a)⁻¹ * z) hzero
    simp only [← Rat.mul_assoc, Rat.inv_mul_cancel (g a) ha0] at hinv
    grind

/-- Product of `a_i / b_i` over a list equals `(∏ a_i) / (∏ b_i)` when denominators are nonzero. -/
theorem listProd_map_div {α : Type} (xs : List α) (f g : α → Rat)
    (hg : ∀ a ∈ xs, g a ≠ 0) :
    listProd (xs.map (fun a => f a / g a)) =
      listProd (xs.map f) / listProd (xs.map g) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listProd_nil]
    grind
  | cons a rest ih =>
    simp only [List.map_cons, listProd_cons]
    rw [ih (fun b hb => hg b (List.mem_cons_of_mem a hb))]
    have hga : g a ≠ 0 := hg a List.mem_cons_self
    have hgrest : listProd (rest.map g) ≠ 0 :=
      listProd_map_ne_zero rest g (fun b hb => hg b (List.mem_cons_of_mem a hb))
    have _ := hga
    have _ := hgrest
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind

/-- **Unconditional Product Formula on `ℚ` (Prime-List Form)**:
For every `x ≠ 0` in `ℚ` and every duplicate-free prime list `P` containing all prime divisors
of `|x.num|` and `x.den`,
`|x|_∞ * ∏_{p ∈ P} |x|_p = 1`. -/
theorem rat_product_formula {x : Rat} (hx : x ≠ 0) (P : List PrimeNat)
    (hnodup : P.Nodup)
    (hnum_supp : ∀ q : PrimeNat, q.1 ∣ x.num.natAbs → q ∈ P)
    (hden_supp : ∀ q : PrimeNat, q.1 ∣ x.den → q ∈ P) :
    ratAbs x * listProd (P.map (fun q => padicNormRat q x)) = 1 := by
  have hxnum_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr (rat_num_ne_zero hx)
  have hxden_pos : 0 < x.den := Nat.pos_of_ne_zero x.den_nz
  have hmap : P.map (fun q => padicNormRat q x) =
      P.map (fun q => ((pPartNat q.1 x.den : Nat) : Rat) /
                      ((pPartNat q.1 x.num.natAbs : Nat) : Rat)) := by
    refine List.map_congr_left ?_
    intro q _
    unfold padicNormRat
    simp [hx]
  rw [hmap, listProd_map_div P _ _ (fun q _ => by
    have hp : (0 : Rat) < ((pPartNat q.1 x.num.natAbs : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (pPartNat_pos q.1 x.num.natAbs)
    grind)]
  rw [← natListProd_cast_rat P (fun q => pPartNat q.1 x.den),
      ← natListProd_cast_rat P (fun q => pPartNat q.1 x.num.natAbs),
      prod_pPartNat_eq_self hxden_pos P hnodup hden_supp,
      prod_pPartNat_eq_self hxnum_pos P hnodup hnum_supp,
      ratAbs_eq_natAbs_div_den x]
  have hnum_rat_ne : ((x.num.natAbs : Nat) : Rat) ≠ 0 := by
    have hp : (0 : Rat) < ((x.num.natAbs : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hxnum_pos
    grind
  have hden_rat_ne : ((x.den : Nat) : Rat) ≠ 0 := by
    have hp : (0 : Rat) < ((x.den : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hxden_pos
    grind
  rw [Rat.div_def, Rat.div_def]
  have hinv_num : ((x.num.natAbs : Nat) : Rat) * ((x.num.natAbs : Nat) : Rat)⁻¹ = 1 :=
    Rat.mul_inv_cancel _ hnum_rat_ne
  have hinv_den : ((x.den : Nat) : Rat)⁻¹ * ((x.den : Nat) : Rat) = 1 :=
    Rat.inv_mul_cancel _ hden_rat_ne
  calc (((x.num.natAbs : Nat) : Rat) * ((x.den : Nat) : Rat)⁻¹) *
       (((x.den : Nat) : Rat) * ((x.num.natAbs : Nat) : Rat)⁻¹)
      = (((x.num.natAbs : Nat) : Rat) * ((x.num.natAbs : Nat) : Rat)⁻¹) *
        (((x.den : Nat) : Rat)⁻¹ * ((x.den : Nat) : Rat)) := by grind
    _ = 1 := by rw [hinv_num, hinv_den]; grind

/-! ### 4. Packaging `ratPlaceSystem : PlaceSystem Rat` -/

/-- Local norm at a place `v ∈ M_ℚ`. -/
def ratNormAt : RatPlace → Rat → Rat
  | .inf, x => ratAbs x
  | .padic p, x => padicNormRat p x

/-- Local triangle factor at `v ∈ M_ℚ` (`2` at `∞`, `1` at finite primes `p`). -/
def ratTriangleFactor : RatPlace → Rat
  | .inf => 2
  | .padic _ => 1

/-- Deduplication of a list under `DecidableEq`. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

/-- Membership invariance of `dedupList`. -/
theorem mem_dedupList_iff {α : Type} [DecidableEq α] (xs : List α) :
    ∀ a : α, a ∈ dedupList xs ↔ a ∈ xs := by
  induction xs with
  | nil =>
    intro a
    simp [dedupList]
  | cons x rest ih =>
    intro a
    unfold dedupList
    by_cases hx : x ∈ dedupList rest
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      have hx' : x ∈ rest := (ih x).mp hx
      constructor
      · intro h
        exact Or.inr h
      · intro h
        cases h with
        | inl heq => subst heq; exact hx'
        | inr hmem => exact hmem
    · simp only [hx, ↓reduceIte, List.mem_cons, ih]

/-- `dedupList xs` is always `Nodup`. -/
theorem dedupList_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => simp [dedupList]
  | cons x rest ih =>
    unfold dedupList
    by_cases hx : x ∈ dedupList rest
    · simp [hx, ih]
    · simp [hx, List.nodup_cons, ih]

/-- Injective map preserves `List.Nodup`. -/
theorem nodup_map_of_injective {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hrest⟩
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx : y = x := hinj y x hfy
    subst hyx
    exact hx_not hy

/-- Erasing an element from a `Nodup` list removes that element completely. -/
theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) (a : α) : a ∉ xs.erase a := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hrest⟩
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head]
      exact hx_not
    · have herase : (x :: rest).erase a = x :: rest.erase a := by
        rw [List.erase_cons_tail]
        intro hbeq
        exact hxa (eq_of_beq hbeq)
      rw [herase]
      intro hmem
      cases List.mem_cons.mp hmem with
      | inl h => exact hxa h.symm
      | inr h => exact ih hrest h

/-- Finite support generator for a list of rationals `xs`: includes `.inf` and all primes dividing
any numerator or denominator in `xs`. -/
def ratSupportOf (xs : List Rat) : List RatPlace :=
  RatPlace.inf ::
    (dedupList (xs.flatMap (fun x =>
      primeFactorsList x.num.natAbs ++ primeFactorsList x.den))).map RatPlace.padic

/-- `ratSupportOf xs` is duplicate-free (`Nodup`). -/
theorem ratSupportOf_nodup (xs : List Rat) : (ratSupportOf xs).Nodup := by
  unfold ratSupportOf
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
    cases heq
  · refine nodup_map_of_injective ?_ (dedupList_nodup _)
    intro p q hpq
    cases hpq
    rfl

/-- Extracting a member from a `Nodup` list product via `List.erase`. -/
theorem listProd_remove_elem {α : Type} [DecidableEq α] (xs : List α) (a : α)
    (hnodup : xs.Nodup) (ha : a ∈ xs) (f : α → Rat) :
    listProd (xs.map f) = f a * listProd ((xs.erase a).map f) := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨_, hrest_nodup⟩
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head]
    · have ha_rest : a ∈ rest := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      have herase : (x :: rest).erase a = x :: rest.erase a := by
        rw [List.erase_cons_tail]
        intro hbeq
        exact hxa (eq_of_beq hbeq)
      rw [herase]
      simp only [List.map_cons, listProd_cons, ih hrest_nodup ha_rest]
      grind

/-- Filtering a `RatPlace` list down to its `PrimeNat` entries. -/
def extractPrimes : List RatPlace → List PrimeNat
  | [] => []
  | .inf :: rest => extractPrimes rest
  | .padic p :: rest => p :: extractPrimes rest

/-- Membership in `extractPrimes S` iff `RatPlace.padic p ∈ S`. -/
theorem mem_extractPrimes_iff (S : List RatPlace) (p : PrimeNat) :
    p ∈ extractPrimes S ↔ RatPlace.padic p ∈ S := by
  induction S with
  | nil => simp [extractPrimes]
  | cons v rest ih =>
    cases v with
    | inf =>
      simp [extractPrimes, ih]
    | padic q =>
      simp only [extractPrimes, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq => subst heq; exact Or.inl rfl
        | inr hmem => exact Or.inr hmem
      · intro h
        cases h with
        | inl heq => cases heq; exact Or.inl rfl
        | inr hmem => exact Or.inr hmem

/-- `extractPrimes S` preserves `Nodup`. -/
theorem extractPrimes_nodup {S : List RatPlace} (h : S.Nodup) :
    (extractPrimes S).Nodup := by
  induction S with
  | nil => simp [extractPrimes]
  | cons v rest ih =>
    rcases List.nodup_cons.mp h with ⟨hv, hrest⟩
    cases v with
    | inf =>
      simp [extractPrimes, ih hrest]
    | padic q =>
      simp only [extractPrimes]
      refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
      intro hmem
      exact hv ((mem_extractPrimes_iff rest q).mp hmem)

/-- Product over `S : List RatPlace` containing NO `.inf` equals product over `extractPrimes S`. -/
theorem listProd_no_inf (S : List RatPlace) (hno : RatPlace.inf ∉ S) (x : Rat) :
    listProd (S.map (fun v => ratNormAt v x)) =
      listProd ((extractPrimes S).map (fun p => padicNormRat p x)) := by
  induction S with
  | nil => rfl
  | cons v rest ih =>
    cases v with
    | inf =>
      exfalso
      exact hno List.mem_cons_self
    | padic q =>
      have hno_rest : RatPlace.inf ∉ rest := fun h => hno (List.mem_cons_of_mem _ h)
      have hstep : listProd ((RatPlace.padic q :: rest).map (fun v => ratNormAt v x)) =
          padicNormRat q x * listProd (rest.map (fun v => ratNormAt v x)) := rfl
      rw [hstep, ih hno_rest]
      rfl

/-- **Canonical Tier-0 Place System on `ℚ` (`ratPlaceSystem`)**:
Satisfies all local norm axioms, finite support, ultrametric/archimedean triangle bounds,
and the unconditional global Product Formula with zero unproved hypotheses. -/
def ratPlaceSystem : PlaceSystem Rat where
  Place := RatPlace
  decEqPlace := instDecidableEqRatPlace
  normAt := ratNormAt
  localDegree := fun _ => 1
  triangleFactor := ratTriangleFactor
  localDegree_pos := fun _ => by decide
  normAt_zero := fun v => by
    cases v with
    | inf => simp [ratNormAt, ratAbs]
    | padic p => exact padicNormRat_zero p
  normAt_one := fun v => by
    cases v with
    | inf =>
      unfold ratNormAt ratAbs
      split <;> grind
    | padic p => exact padicNormRat_one p
  normAt_neg := fun v x => by
    cases v with
    | inf => exact ratAbs_neg x
    | padic p => exact padicNormRat_neg p x
  normAt_nonneg := fun v x => by
    cases v with
    | inf => exact ratAbs_nonneg x
    | padic p => exact padicNormRat_nonneg p x
  normAt_pos := fun v {x} hx => by
    cases v with
    | inf => exact ratAbs_pos_of_ne_zero hx
    | padic p => exact padicNormRat_pos p hx
  normAt_mul := fun v x y => by
    cases v with
    | inf => exact ratAbs_mul x y
    | padic p => exact padicNormRat_mul p x y
  normAt_add_le_max := fun v x y => by
    cases v with
    | inf =>
      unfold ratNormAt ratTriangleFactor
      have h1 : ratAbs (x + y) ≤ ratAbs x + ratAbs y := ratAbs_add x y
      have hx_le : ratAbs x ≤ ratMax (ratAbs x) (ratAbs y) := le_ratMax_left _ _
      have hy_le : ratAbs y ≤ ratMax (ratAbs x) (ratAbs y) := le_ratMax_right _ _
      grind
    | padic p =>
      unfold ratNormAt ratTriangleFactor
      have h1 := padicNormRat_add_le_max p x y
      grind
  triangleFactor_ge_one := fun v => by
    cases v <;> simp [ratTriangleFactor] <;> decide
  supportOf := ratSupportOf
  supportOf_nodup := ratSupportOf_nodup
  normAt_eq_one_of_not_mem_supportOf := by
    intro xs x v hx_mem hx_ne hv_not
    cases v with
    | inf =>
      exfalso
      apply hv_not
      unfold ratSupportOf
      exact List.mem_cons_self
    | padic p =>
      apply padicNormRat_eq_one_of_not_dvd p hx_ne
      · intro hd_num
        apply hv_not
        unfold ratSupportOf
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        refine ⟨p, (mem_dedupList_iff _ p).mpr ?_, rfl⟩
        apply List.mem_flatMap.mpr
        refine ⟨x, hx_mem, List.mem_append_left _ ?_⟩
        exact mem_primeFactorsList_of_dvd
          (Int.natAbs_pos.mpr (rat_num_ne_zero hx_ne)) p hd_num
      · intro hd_den
        apply hv_not
        unfold ratSupportOf
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        refine ⟨p, (mem_dedupList_iff _ p).mpr ?_, rfl⟩
        apply List.mem_flatMap.mpr
        refine ⟨x, hx_mem, List.mem_append_right _ ?_⟩
        exact mem_primeFactorsList_of_dvd (Nat.pos_of_ne_zero x.den_nz) p hd_den
  triangleFactor_eq_one_of_not_mem_supportOf := by
    intro xs v hv_not
    cases v with
    | inf =>
      exfalso
      apply hv_not
      unfold ratSupportOf
      exact List.mem_cons_self
    | padic _ => rfl
  product_formula := by
    intro x S hx hnodup hsupp
    have hpow1 : S.map (fun v => ratPow (ratNormAt v x) 1) = S.map (fun v => ratNormAt v x) := by
      refine List.map_congr_left ?_
      intro v _
      simp only [ratPow]
      grind
    rw [hpow1]
    have hnum_supp : ∀ q : PrimeNat, q.1 ∣ x.num.natAbs → q ∈ extractPrimes S := by
      intro q hqd
      exact (mem_extractPrimes_iff S q).mpr
        (hsupp (.padic q) (padicNormRat_ne_one_of_dvd q hx (Or.inl hqd)))
    have hden_supp : ∀ q : PrimeNat, q.1 ∣ x.den → q ∈ extractPrimes S := by
      intro q hqd
      exact (mem_extractPrimes_iff S q).mpr
        (hsupp (.padic q) (padicNormRat_ne_one_of_dvd q hx (Or.inr hqd)))
    by_cases hinf : RatPlace.inf ∈ S
    · rw [listProd_remove_elem S RatPlace.inf hnodup hinf (fun v => ratNormAt v x)]
      have hno_inf : RatPlace.inf ∉ S.erase RatPlace.inf :=
        not_mem_erase_of_nodup hnodup RatPlace.inf
      have herase_nodup : (S.erase RatPlace.inf).Nodup := hnodup.erase RatPlace.inf
      have hnum_erase : ∀ q : PrimeNat, q.1 ∣ x.num.natAbs →
          q ∈ extractPrimes (S.erase RatPlace.inf) := by
        intro q hqd
        apply (mem_extractPrimes_iff _ q).mpr
        have hmemS : RatPlace.padic q ∈ S := (mem_extractPrimes_iff S q).mp (hnum_supp q hqd)
        exact (List.mem_erase_of_ne (by intro h; cases h)).mpr hmemS
      have hden_erase : ∀ q : PrimeNat, q.1 ∣ x.den →
          q ∈ extractPrimes (S.erase RatPlace.inf) := by
        intro q hqd
        apply (mem_extractPrimes_iff _ q).mpr
        have hmemS : RatPlace.padic q ∈ S := (mem_extractPrimes_iff S q).mp (hden_supp q hqd)
        exact (List.mem_erase_of_ne (by intro h; cases h)).mpr hmemS
      rw [listProd_no_inf (S.erase RatPlace.inf) hno_inf x]
      exact rat_product_formula hx (extractPrimes (S.erase RatPlace.inf))
        (extractPrimes_nodup herase_nodup) hnum_erase hden_erase
    · have habs1 : ratAbs x = 1 := by
        apply Classical.byContradiction
        intro hne1
        exact hinf (hsupp RatPlace.inf hne1)
      rw [listProd_no_inf S hinf x]
      have hpf := rat_product_formula hx (extractPrimes S)
        (extractPrimes_nodup hnodup) hnum_supp hden_supp
      rw [habs1] at hpf
      grind

/-! ### 5. Paranoid Controls: Concrete Witness & Support-Omission Falsification -/

/-- Prime `2` witness. -/
def prime2 : PrimeNat := ⟨2, by decide⟩
/-- Prime `3` witness. -/
def prime3 : PrimeNat := ⟨3, by decide⟩
/-- Prime `5` witness. -/
def prime5 : PrimeNat := ⟨5, by decide⟩
/-- Prime `7` witness. -/
def prime7 : PrimeNat := ⟨7, by decide⟩

/-- **Positive Non-Vacuity Control 1**: On `q = -12 / 35`, all five nontrivial places
`{∞, 2, 3, 5, 7}` evaluate to `12/35, 1/4, 1/3, 5, 7`, whose product is `1`. -/
theorem control_product_formula_minus_12_div_35 :
    let q : Rat := (-12 : Rat) / (35 : Rat)
    ratAbs q = (12 : Rat) / (35 : Rat) ∧
    padicNormRat prime2 q = (1 : Rat) / (4 : Rat) ∧
    padicNormRat prime3 q = (1 : Rat) / (3 : Rat) ∧
    padicNormRat prime5 q = 5 ∧
    padicNormRat prime7 q = 7 ∧
    ratAbs q * listProd ([prime2, prime3, prime5, prime7].map (fun p => padicNormRat p q)) = 1 := by
  have h2 := padicNormRat_divInt prime2 (a := -12) (b := 35) (by decide) (by decide)
  have h3 := padicNormRat_divInt prime3 (a := -12) (b := 35) (by decide) (by decide)
  have h5 := padicNormRat_divInt prime5 (a := -12) (b := 35) (by decide) (by decide)
  have h7 := padicNormRat_divInt prime7 (a := -12) (b := 35) (by decide) (by decide)
  have hp2_35 : pPartNat prime2.1 35 = 1 := rfl
  have hp2_12 : pPartNat prime2.1 (-12 : Int).natAbs = 4 := rfl
  have hp3_35 : pPartNat prime3.1 35 = 1 := rfl
  have hp3_12 : pPartNat prime3.1 (-12 : Int).natAbs = 3 := rfl
  have hp5_35 : pPartNat prime5.1 35 = 5 := rfl
  have hp5_12 : pPartNat prime5.1 (-12 : Int).natAbs = 1 := rfl
  have hp7_35 : pPartNat prime7.1 35 = 7 := rfl
  have hp7_12 : pPartNat prime7.1 (-12 : Int).natAbs = 1 := rfl
  rw [hp2_35, hp2_12] at h2
  rw [hp3_35, hp3_12] at h3
  rw [hp5_35, hp5_12] at h5
  rw [hp7_35, hp7_12] at h7
  have habs_q : ratAbs ((-12 : Rat) / (35 : Rat)) = (12 : Rat) / (35 : Rat) := by
    unfold ratAbs
    split <;> grind
  have hcast : (((-12 : Int) : Rat) / ((35 : Nat) : Rat)) = (-12 : Rat) / (35 : Rat) := rfl
  rw [hcast] at h2 h3 h5 h7
  simp only [List.map_cons, List.map_nil, listProd_cons, listProd_nil]
  rw [habs_q, h2, h3, h5, h7]
  grind

/-- **Negative Control 2 (Support-Omission Falsification)**: Omitting `p = 5` from the prime
support of `q = -12 / 35` yields product `1 / 5 ≠ 1`, proving support completeness is necessary. -/
theorem control_incomplete_support_falsified :
    let q : Rat := (-12 : Rat) / (35 : Rat)
    ratAbs q * listProd ([prime2, prime3, prime7].map (fun p => padicNormRat p q)) ≠ 1 := by
  rcases control_product_formula_minus_12_div_35 with ⟨habs, h2, h3, _, h7, _⟩
  simp only [List.map_cons, List.map_nil, listProd_cons, listProd_nil, habs, h2, h3, h7]
  grind

/-- **Negative Control 3 (Archimedean Non-Ultrametricity)**: At `RatPlace.inf`, the ultrametric
inequality `|x + y|_∞ ≤ max(|x|_∞, |y|_∞)` is FALSE (`2 ≤ 1 → False`), confirming `c_∞ = 2` is required. -/
theorem control_archimedean_not_ultrametric :
    ¬ (ratNormAt RatPlace.inf ((1 : Rat) + (1 : Rat)) ≤
        ratMax (ratNormAt RatPlace.inf 1) (ratNormAt RatPlace.inf 1)) := by
  unfold ratNormAt ratAbs ratMax
  split <;> split <;> split <;> grind

end DiophantineParanoid.Core
