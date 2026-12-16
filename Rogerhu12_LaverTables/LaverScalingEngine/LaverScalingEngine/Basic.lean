/-
  LaverScalingEngine/Basic.lean
  Zero-Mathlib (`Init`-only) foundational arithmetic, powers of two,
  truncated 2-adic valuation `vTrunc`, constructive `Acc`-based `natFind`
  (zero `Classical.choice`), bounded search `findBelow`, and finite pigeonhole.
-/

namespace LaverScalingEngine

/-- `isPow2 d` holds when `d = 2^k` for some `k : Nat`. -/
def isPow2 (d : Nat) : Prop :=
  ∃ k : Nat, d = 2 ^ k

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem isPow2_pos {d : Nat} (hd : isPow2 d) : 0 < d := by
  rcases hd with ⟨k, rfl⟩
  exact pow2_pos k

theorem isPow2_one : isPow2 1 := ⟨0, rfl⟩

theorem isPow2_two_pow (k : Nat) : isPow2 (2 ^ k) := ⟨k, rfl⟩

theorem pow2_strictMono {a b : Nat} (hab : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hle : a ≤ b := by omega
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have hp : 0 < 2 ^ a := pow2_pos a
      rw [Nat.pow_succ]
      omega
    · have h1 : 2 ^ a < 2 ^ b := ih hlt
      rw [Nat.pow_succ]
      omega

theorem pow2_mono {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (pow2_strictMono hlt)

theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := pow2_strictMono hlt; omega
  · exact heq
  · have := pow2_strictMono hgt; omega

theorem pow2_dvd_pow2 {a b : Nat} (hab : a ≤ b) : 2 ^ a ∣ 2 ^ b := by
  refine ⟨2 ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le hab]

theorem le_of_pow2_dvd_pow2 {a b : Nat} (h : 2 ^ a ∣ 2 ^ b) : a ≤ b := by
  rcases h with ⟨c, hc⟩
  rcases Nat.lt_or_ge b a with hlt | hge
  · have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · rw [Nat.mul_zero] at hc
        have := pow2_pos b
        omega
      · exact hcp
    have h1 : 2 ^ b < 2 ^ a := pow2_strictMono hlt
    have h2 : 2 ^ a * 1 ≤ 2 ^ a * c := Nat.mul_le_mul_left (2 ^ a) hcpos
    omega
  · exact hge

theorem pow2_lt_pow2_le_half {a b : Nat} (h : 2 ^ a < 2 ^ b) : 2 * 2 ^ a ≤ 2 ^ b := by
  have hab : a < b := by
    rcases Nat.lt_or_ge a b with hlt | hge
    · exact hlt
    · have := pow2_mono hge; omega
  have hle : a + 1 ≤ b := hab
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := pow2_mono hle
  rw [Nat.pow_succ] at h1
  omega

/-- Every divisor of `2^s` is itself a power of two `2^k` with `k ≤ s`. -/
theorem dvd_pow2_isPow2 : ∀ (s d : Nat), d ∣ 2 ^ s → ∃ k ≤ s, d = 2 ^ k
  | 0, d, hd => by
    rcases hd with ⟨c, hc⟩
    have hd1 : d = 1 := by
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · rw [Nat.mul_zero] at hc; omega
      · have hle : d * 1 ≤ d * c := Nat.mul_le_mul_left d hcp
        rcases Nat.eq_zero_or_pos d with rfl | hdp
        · rw [Nat.zero_mul] at hc; omega
        · omega
    exact ⟨0, Nat.le_refl 0, hd1⟩
  | s + 1, d, hd => by
    by_cases h2 : 2 ∣ d
    · rcases h2 with ⟨d', rfl⟩
      rcases hd with ⟨c, hc⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc] at hc
      have hdiv : d' ∣ 2 ^ s := ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc⟩
      rcases dvd_pow2_isPow2 s d' hdiv with ⟨k, hks, rfl⟩
      refine ⟨k + 1, by omega, ?_⟩
      rw [Nat.pow_succ]
      omega
    · rcases hd with ⟨c, hc⟩
      have hd_odd : d % 2 = 1 := by omega
      have h_coprime_step : ∀ m : Nat, d ∣ 2 ^ m → d = 1 := by
        intro m
        induction m with
        | zero =>
          intro h0
          rcases dvd_pow2_isPow2 0 d h0 with ⟨k, hk0, hdk⟩
          have hk : k = 0 := by omega
          subst hk
          exact hdk
        | succ m ihm =>
          intro hm1
          rcases hm1 with ⟨q, hq⟩
          rw [Nat.pow_succ] at hq
          have hq_even : 2 ∣ q := by
            by_cases hqe : q % 2 = 0
            · exact ⟨q / 2, by omega⟩
            · have hqo : q % 2 = 1 := by omega
              have hmod : (d * q) % 2 = ((d % 2) * (q % 2)) % 2 := Nat.mul_mod d q 2
              have hlhs : (d * q) % 2 = 0 := by
                rw [← hq]
                omega
              rw [hlhs, hd_odd, hqo] at hmod
              omega
          rcases hq_even with ⟨q', rfl⟩
          apply ihm
          refine ⟨q', ?_⟩
          have hq' : 2 ^ m * 2 = (d * q') * 2 := by
            rw [hq, ← Nat.mul_assoc, Nat.mul_right_comm d 2 q']
          exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hq'
      have hd1 : d = 1 := h_coprime_step (s + 1) ⟨c, hc⟩
      exact ⟨0, Nat.zero_le _, hd1⟩

/-- Truncated 2-adic valuation `v_s(x)` at level `s`, with `v_s(0) = s`. -/
def vTrunc : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x =>
    if x % 2 = 0 then
      (vTrunc s (x / 2)) + 1
    else
      0

theorem vTrunc_zero (s : Nat) : vTrunc s 0 = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [vTrunc, ih]

theorem vTrunc_le (s x : Nat) : vTrunc s x ≤ s := by
  induction s generalizing x with
  | zero => simp [vTrunc]
  | succ s ih =>
    unfold vTrunc
    split
    · have := ih (x / 2); omega
    · exact Nat.zero_le _

/-- `2^k ∣ x` iff `k ≤ vTrunc s x` for all `k ≤ s`. -/
theorem pow2_dvd_iff_le_vTrunc :
    ∀ (s x k : Nat), k ≤ s → (2 ^ k ∣ x ↔ k ≤ vTrunc s x)
  | 0, _, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [vTrunc]
  | _ + 1, _, 0, _ => by
    simp
  | s + 1, x, k + 1, hk => by
    unfold vTrunc
    by_cases hx : x % 2 = 0
    · simp [hx]
      have hx2 : x = (x / 2) * 2 := by omega
      have ih := pow2_dvd_iff_le_vTrunc s (x / 2) k (by omega)
      constructor
      · intro hdvd
        rcases hdvd with ⟨q, hq⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at hq
        have hq' : (x / 2) * 2 = 2 * (2 ^ k * q) := by rw [← hx2, hq]
        have hdiv : 2 ^ k ∣ x / 2 := ⟨q, by omega⟩
        have := ih.mp hdiv
        omega
      · intro hle
        have hdiv : 2 ^ k ∣ x / 2 := ih.mpr (by omega)
        rcases hdiv with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, ← hq]
        omega
    · simp [hx]
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      rw [Nat.pow_succ, Nat.mul_assoc] at hq
      have hmod : x % 2 = 0 := by
        rw [hq, Nat.mul_comm (2 ^ k) (2 * q), Nat.mul_assoc]
        omega
      exact hx hmod

theorem dvd_pow_vTrunc (s x : Nat) : 2 ^ (vTrunc s x) ∣ x :=
  (pow2_dvd_iff_le_vTrunc s x (vTrunc s x) (vTrunc_le s x)).mpr (Nat.le_refl _)

theorem not_dvd_succ_vTrunc {s x : Nat} (h : vTrunc s x < s) :
    ¬ (2 ^ (vTrunc s x + 1) ∣ x) := by
  intro hdvd
  have hle := (pow2_dvd_iff_le_vTrunc s x (vTrunc s x + 1) h).mp hdvd
  omega

theorem vTrunc_eq_iff {s x k : Nat} (hk : k ≤ s) :
    vTrunc s x = k ↔ (2 ^ k ∣ x ∧ (k < s → ¬ (2 ^ (k + 1) ∣ x))) := by
  constructor
  · intro heq
    subst heq
    exact ⟨dvd_pow_vTrunc s x, fun hlt => not_dvd_succ_vTrunc hlt⟩
  · rintro ⟨hdvd, hndvd⟩
    have hge : k ≤ vTrunc s x := (pow2_dvd_iff_le_vTrunc s x k hk).mp hdvd
    rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · exact heq.symm
    · exfalso
      have hlt_s : k < s := Nat.lt_of_lt_of_le hlt (vTrunc_le s x)
      apply hndvd hlt_s
      have hk1 : k + 1 ≤ vTrunc s x := hlt
      exact (pow2_dvd_iff_le_vTrunc s x (k + 1) hlt_s).mpr hk1

theorem mod_pow2_dvd_iff {s k x : Nat} (hk : k ≤ s) :
    2 ^ k ∣ (x % 2 ^ s) ↔ 2 ^ k ∣ x := by
  have hdiv : 2 ^ k ∣ 2 ^ s := pow2_dvd_pow2 hk
  rcases hdiv with ⟨m, hm⟩
  have hdecomp : x = 2 ^ s * (x / 2 ^ s) + x % 2 ^ s := (Nat.div_add_mod x (2 ^ s)).symm
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨m * (x / 2 ^ s) + q, ?_⟩
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hm, ← hq]
    exact hdecomp
  · rintro ⟨q, hq⟩
    have h1 : x % 2 ^ s = 2 ^ k * q - 2 ^ k * (m * (x / 2 ^ s)) := by
      rw [← Nat.mul_assoc, ← hm, ← hq]
      omega
    rw [h1, ← Nat.mul_sub_left_distrib]
    exact ⟨q - m * (x / 2 ^ s), rfl⟩

theorem vTrunc_mod_pow2 (s x : Nat) : vTrunc s (x % 2 ^ s) = vTrunc s x := by
  have hk : vTrunc s x ≤ s := vTrunc_le s x
  apply (vTrunc_eq_iff hk).mpr
  refine ⟨(mod_pow2_dvd_iff hk).mpr (dvd_pow_vTrunc s x), ?_⟩
  intro hlt hbad
  exact not_dvd_succ_vTrunc hlt ((mod_pow2_dvd_iff hlt).mp hbad)

theorem vTrunc_mod_le {h s : Nat} (hhs : h ≤ s) (x : Nat) :
    vTrunc h (x % 2 ^ h) = min h (vTrunc s x) := by
  rw [vTrunc_mod_pow2 h x]
  rcases Nat.lt_or_ge (vTrunc s x) h with hlt | hle
  · have hm : min h (vTrunc s x) = vTrunc s x := by omega
    rw [hm]
    have hle_h : vTrunc s x ≤ h := Nat.le_of_lt hlt
    apply (vTrunc_eq_iff hle_h).mpr
    refine ⟨dvd_pow_vTrunc s x, ?_⟩
    intro hlt_h
    exact not_dvd_succ_vTrunc (Nat.lt_of_lt_of_le hlt_h hhs)
  · have hdvd : 2 ^ h ∣ x := (pow2_dvd_iff_le_vTrunc s x h hhs).mpr hle
    have heq : vTrunc h x = h :=
      (vTrunc_eq_iff (Nat.le_refl h)).mpr ⟨hdvd, fun hlt' => absurd hlt' (Nat.lt_irrefl h)⟩
    rw [heq]
    omega

theorem vTrunc_two_pow (s t : Nat) : vTrunc s (2 ^ t) = min s t := by
  rcases Nat.lt_or_ge t s with hlt | hle
  · have hm : min s t = t := by omega
    rw [hm]
    apply (vTrunc_eq_iff (Nat.le_of_lt hlt)).mpr
    refine ⟨Nat.dvd_refl _, ?_⟩
    intro _ hbad
    have := le_of_pow2_dvd_pow2 hbad
    omega
  · have hm : min s t = s := by omega
    rw [hm]
    apply (vTrunc_eq_iff (Nat.le_refl s)).mpr
    exact ⟨pow2_dvd_pow2 hle, fun h => absurd h (Nat.lt_irrefl s)⟩

/-- Bounded search returning the least `k < bound` satisfying `P k`, or `bound` if none exists. -/
def findBelow (bound : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  let rec go (i fuel : Nat) : Nat :=
    match fuel with
    | 0 => bound
    | fuel' + 1 =>
      if P i then i else go (i + 1) fuel'
  go 0 bound

theorem findBelow_go_spec (bound : Nat) (P : Nat → Prop) [DecidablePred P] :
    ∀ (i fuel : Nat), i + fuel = bound →
      (findBelow.go bound P i fuel ≤ bound) ∧
      (findBelow.go bound P i fuel < bound → P (findBelow.go bound P i fuel)) ∧
      (∀ j, i ≤ j → j < findBelow.go bound P i fuel → ¬ P j)
  | i, 0, _ => by
    unfold findBelow.go
    refine ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), ?_⟩
    intro j hij hjb
    omega
  | i, fuel' + 1, hsum => by
    by_cases hpi : P i
    · have hgo : findBelow.go bound P i (fuel' + 1) = i := by
        simp only [findBelow.go, hpi, ↓reduceIte]
      rw [hgo]
      refine ⟨by omega, fun _ => hpi, ?_⟩
      intro j hij hji
      omega
    · have hgo : findBelow.go bound P i (fuel' + 1) = findBelow.go bound P (i + 1) fuel' := by
        simp only [findBelow.go, hpi, ↓reduceIte]
      rw [hgo]
      rcases findBelow_go_spec bound P (i + 1) fuel' (by omega) with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      intro j hij hlt
      rcases Nat.eq_or_lt_of_le hij with rfl | hgt
      · exact hpi
      · exact h3 j hgt hlt

theorem findBelow_le (bound : Nat) (P : Nat → Prop) [DecidablePred P] :
    findBelow bound P ≤ bound :=
  (findBelow_go_spec bound P 0 bound (Nat.zero_add bound)).1

theorem findBelow_spec {bound : Nat} {P : Nat → Prop} [DecidablePred P]
    (h : findBelow bound P < bound) : P (findBelow bound P) :=
  (findBelow_go_spec bound P 0 bound (Nat.zero_add bound)).2.1 h

theorem findBelow_min {bound : Nat} {P : Nat → Prop} [DecidablePred P]
    {j : Nat} (hj : j < findBelow bound P) : ¬ P j :=
  (findBelow_go_spec bound P 0 bound (Nat.zero_add bound)).2.2 j (Nat.zero_le j) hj

theorem findBelow_lt_of_exists {bound : Nat} {P : Nat → Prop} [DecidablePred P]
    {j : Nat} (_hjb : j < bound) (hpj : P j) : findBelow bound P ≤ j := by
  rcases Nat.lt_or_ge j (findBelow bound P) with hgt | hle
  · exfalso
    exact findBelow_min hgt hpj
  · exact hle

/-- Bounded universal decidability for `∀ x < n, P x`. -/
def decidableForallLt (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    Decidable (∀ x, x < n → P x) :=
  match n with
  | 0 => isTrue (fun _ hx => absurd hx (Nat.not_lt_zero _))
  | m + 1 =>
    match decidableForallLt m P with
    | isFalse hnot =>
      isFalse (fun hall => hnot (fun x hxm => hall x (Nat.lt_succ_of_lt hxm)))
    | isTrue hprev =>
      if hpm : P m then
        isTrue (fun x hx => by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | hlt
          · exact hpm
          · exact hprev x hlt)
      else
        isFalse (fun hall => hpm (hall m (Nat.lt_succ_self m)))

/-- Bounded existential decidability for `∃ x < n, P x`. -/
def decidableExistsLt (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    Decidable (∃ x, x < n ∧ P x) :=
  if hlt : findBelow n P < n then
    isTrue ⟨findBelow n P, hlt, findBelow_spec hlt⟩
  else
    isFalse (by
      rintro ⟨x, hxn, hpx⟩
      have hle := findBelow_lt_of_exists hxn hpx
      omega)

/-- Guarded search step relation for `Classical.choice`-free least-number search via `Acc.rec`. -/
private def FindStepGuarded (P : Nat → Prop) (y x : Nat) : Prop :=
  y = x + 1 ∧ ∀ m, m ≤ x → ¬ P m

private theorem acc_findStepGuarded_from {P : Nat → Prop} {w : Nat} (hw : P w) :
    ∀ d x : Nat, w - x ≤ d → Acc (FindStepGuarded P) x
  | 0, x, hle =>
    Acc.intro x (fun _ ⟨_, hnone⟩ =>
      have hwx : w ≤ x := by omega
      False.elim (hnone w hwx hw))
  | d + 1, x, hle =>
    Acc.intro x (fun y ⟨hy, hnone⟩ => by
      rcases Nat.lt_or_ge x w with hlt | hge
      · exact acc_findStepGuarded_from hw d y (by omega)
      · exact False.elim (hnone w hge hw))

private theorem acc_findStepGuarded {P : Nat → Prop} (hex : ∃ n, P n) (x : Nat) :
    Acc (FindStepGuarded P) x := by
  rcases hex with ⟨w, hw⟩
  exact acc_findStepGuarded_from hw (w - x) x (Nat.le_refl _)

private def natFindLoop (P : Nat → Prop) [DecidablePred P]
    (x : Nat) (hacc : Acc (FindStepGuarded P) x) :
    (∀ m, m < x → ¬ P m) → { n : Nat // P n ∧ ∀ m, m < n → ¬ P m } :=
  @Acc.rec Nat (FindStepGuarded P)
    (fun z _ => (∀ m, m < z → ¬ P m) → { n : Nat // P n ∧ ∀ m, m < n → ¬ P m })
    (fun z _ ih hbefore =>
      if hpx : P z then
        ⟨z, hpx, hbefore⟩
      else
        have hnone : ∀ m, m ≤ z → ¬ P m := fun m hm => by
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact hpx
          · exact hbefore m hlt
        have hbefore' : ∀ m, m < z + 1 → ¬ P m := fun m hm => hnone m (Nat.le_of_lt_succ hm)
        ih (z + 1) ⟨rfl, hnone⟩ hbefore')
    x hacc

/-- Constructive least witness of a decidable predicate `P : Nat → Prop` (zero `Classical.choice`). -/
def natFind (P : Nat → Prop) [DecidablePred P] (hex : ∃ n, P n) : Nat :=
  (natFindLoop P 0 (acc_findStepGuarded hex 0) (fun _ h => absurd h (Nat.not_lt_zero _))).val

theorem natFind_spec {P : Nat → Prop} [DecidablePred P] (hex : ∃ n, P n) :
    P (natFind P hex) :=
  (natFindLoop P 0 (acc_findStepGuarded hex 0)
    (fun _ h => absurd h (Nat.not_lt_zero _))).property.1

theorem natFind_min {P : Nat → Prop} [DecidablePred P] (hex : ∃ n, P n)
    {m : Nat} (hm : m < natFind P hex) : ¬ P m :=
  (natFindLoop P 0 (acc_findStepGuarded hex 0)
    (fun _ h => absurd h (Nat.not_lt_zero _))).property.2 m hm

theorem natFind_le {P : Nat → Prop} [DecidablePred P] (hex : ∃ n, P n)
    {m : Nat} (hpm : P m) : natFind P hex ≤ m := by
  rcases Nat.lt_or_ge m (natFind P hex) with hgt | hle
  · exact False.elim (natFind_min hex hgt hpm)
  · exact hle

/-- Finite pigeonhole principle on `Nat`: there is no injection `{0, ..., m-1} → {0, ..., n-1}` when `n < m`. -/
theorem pigeonhole_nat :
    ∀ (n m : Nat) (f : Nat → Nat),
      (∀ i, i < m → f i < n) →
      (∀ i j, i < j → j < m → f i ≠ f j) →
      m ≤ n
  | 0, m, f, hlt, _ => by
    rcases Nat.eq_zero_or_pos m with rfl | hmp
    · exact Nat.le_refl 0
    · exact False.elim (Nat.not_lt_zero _ (hlt 0 hmp))
  | _ + 1, 0, _, _, _ => Nat.zero_le _
  | n + 1, m + 1, f, hlt, hinj => by
    haveI : Decidable (∃ k, k < m + 1 ∧ f k = n) :=
      decidableExistsLt (m + 1) (fun k => f k = n)
    by_cases hex : ∃ k, k < m + 1 ∧ f k = n
    · rcases hex with ⟨k₀, hk₀, hfk₀⟩
      let g : Nat → Nat := fun i => if i < k₀ then f i else f (i + 1)
      have hg_lt : ∀ i, i < m → g i < n := by
        intro i him
        by_cases hik : i < k₀
        · simp only [g, hik, ↓reduceIte]
          have h1 : f i < n + 1 := hlt i (by omega)
          have hne : f i ≠ n := by
            intro heq
            exact hinj i k₀ hik hk₀ (heq.trans hfk₀.symm)
          omega
        · simp only [g, hik, ↓reduceIte]
          have h1 : f (i + 1) < n + 1 := hlt (i + 1) (by omega)
          have hne : f (i + 1) ≠ n := by
            intro heq
            have hlt_k : k₀ < i + 1 := by omega
            exact hinj k₀ (i + 1) hlt_k (by omega) (hfk₀.trans heq.symm)
          omega
      have hg_inj : ∀ i j, i < j → j < m → g i ≠ g j := by
        intro i j hij hjm
        by_cases hik : i < k₀
        · by_cases hjk : j < k₀
          · simp only [g, hik, hjk, ↓reduceIte]
            exact hinj i j hij (by omega)
          · simp only [g, hik, hjk, ↓reduceIte]
            exact hinj i (j + 1) (by omega) (by omega)
        · have hnjk : ¬ (j < k₀) := by omega
          simp only [g, hik, hnjk, ↓reduceIte]
          exact hinj (i + 1) (j + 1) (by omega) (by omega)
      have hmle : m ≤ n := pigeonhole_nat n m g hg_lt hg_inj
      omega
    · have hg_lt : ∀ i, i < m + 1 → f i < n := by
        intro i him
        have h1 : f i < n + 1 := hlt i him
        have hne : f i ≠ n := fun heq => hex ⟨i, him, heq⟩
        omega
      have hm1le : m + 1 ≤ n := pigeonhole_nat n (m + 1) f hg_lt hinj
      omega

end LaverScalingEngine
