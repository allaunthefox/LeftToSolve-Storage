import FormalConjectures.ErdosProblems.«402»
import Mathlib

/-!
# Reduction Erdos402.erdos_402.R3 of Erdos Problem 402 (Graham's GCD Theorem)

Decomposes Graham's 1970 Greatest Common Divisor Theorem into three primitive, unit-free,
LCM-bounded regimes following the structural architecture of:
  - Winterle (1970) & Boyle (1978): prime elements `p ∈ A` and medium/large prime divisors `|A| ≤ 2p`;
  - Szemeredi (in Velez 1977) & Marica-Schonheim (1969): prime cardinalities `|A| = p` and squarefree sets;
  - Balasubramanian & Soundararajan (1996): smooth, prime-free, non-squarefree, composite-cardinality sets
    supported inside the divisors of `lcm(1, ..., |A| - 1)`.

All rescaling, singleton, unit-element (`1 ∈ B`), large-prime (`|B| ≤ p`), and LCM-envelope
(`a ∣ lcm(1, ..., |B| - 1)`) reductions are proved unconditionally in `Glue` below.
Unlike `R1.H1` (which omitted `A.gcd id = 1`), every hypothesis `H1`, `H2`, `H3` carries full
primitivity `A.gcd id = 1`, `0 ∉ A`, `1 ∉ A`, cardinality lower bounds, and the LCM divisor envelope.
-/

namespace OMA.R_Erdos402_erdos_402_R3

-- H1: Winterle prime-element and Boyle medium-prime-divisor regime on primitive unit-free sets.
def H1 : Prop := ∀ (A : Finset ℕ), 0 ∉ A → 1 ∉ A → 2 ≤ A.card → A.gcd id = 1 →
  (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
  ((∃ p ∈ A, p.Prime) ∨ (∃ a ∈ A, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ A.card ≤ 2 * p)) →
  ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

-- H2: Szemeredi prime-cardinality and Marica-Schonheim squarefree combinatorial regime.
def H2 : Prop := ∀ (A : Finset ℕ), 0 ∉ A → 1 ∉ A → 2 ≤ A.card → A.gcd id = 1 →
  (∀ p ∈ A, ¬ p.Prime) →
  (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
  (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
  (A.card.Prime ∨ (∀ a ∈ A, Squarefree a)) →
  ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

-- H3: Balasubramanian-Soundararajan smooth, prime-free, non-squarefree, composite-cardinality core.
def H3 : Prop := ∀ (A : Finset ℕ), 0 ∉ A → 1 ∉ A → 4 ≤ A.card → A.gcd id = 1 →
  ¬ A.card.Prime →
  (∀ p ∈ A, ¬ p.Prime) →
  (¬ ∀ a ∈ A, Squarefree a) →
  (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
  (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
  ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

namespace Glue

lemma pos_of_mem {A : Finset ℕ} (h0 : 0 ∉ A) {a : ℕ} (ha : a ∈ A) : 0 < a :=
  Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))

lemma gcd_pos (A : Finset ℕ) (h0 : 0 ∉ A) (hne : A.Nonempty) : 0 < A.gcd id := by
  have hne0 : ¬ ∀ x ∈ A, (id x) = 0 := by
    push Not
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, Nat.ne_of_gt (pos_of_mem h0 ha)⟩
  rw [Nat.pos_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
  exact hne0

lemma image_zero_not_mem (A : Finset ℕ) (h0 : 0 ∉ A) {g : ℕ} (hg : g = A.gcd id)
    (hgpos : 0 < g) : 0 ∉ A.image (fun a => a / g) := by
  intro h
  obtain ⟨a, ha, hdiv⟩ := Finset.mem_image.mp h
  have ha_pos : 0 < a := pos_of_mem h0 ha
  have hg_dvd : g ∣ a := by rw [hg]; exact Finset.gcd_dvd ha
  have hlt : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha_pos hg_dvd) hgpos
  rw [hdiv] at hlt
  exact lt_irrefl 0 hlt

lemma image_nonempty (A : Finset ℕ) (hne : A.Nonempty) (g : ℕ) :
    (A.image (fun a => a / g)).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨a / g, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

lemma image_card (A : Finset ℕ) {g : ℕ} (hg : g = A.gcd id) :
    (A.image (fun a => a / g)).card = A.card := by
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  have hga : g ∣ a := by rw [hg]; exact Finset.gcd_dvd ha
  have hgb : g ∣ b := by rw [hg]; exact Finset.gcd_dvd hb
  change a / g = b / g at hab
  rw [← Nat.mul_div_cancel' hga, ← Nat.mul_div_cancel' hgb, hab]

lemma image_gcd_eq_one (A : Finset ℕ) (h0 : 0 ∉ A) (hne : A.Nonempty) {g : ℕ}
    (hg : g = A.gcd id) (hgpos : 0 < g) : (A.image (fun a => a / g)).gcd id = 1 := by
  set d := (A.image (fun a => a / g)).gcd id
  have hdvd : ∀ a ∈ A, d ∣ a / g := fun a ha =>
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hdg : ∀ a ∈ A, d * g ∣ a := by
    intro a ha
    have hga : g ∣ a := by rw [hg]; exact Finset.gcd_dvd ha
    rw [(Nat.div_mul_cancel hga).symm]
    exact Nat.mul_dvd_mul (hdvd a ha) (dvd_refl g)
  have h : d * g ∣ A.gcd id := Finset.dvd_gcd hdg
  rw [← hg] at h
  have hle : d * g ≤ g := Nat.le_of_dvd hgpos h
  have hd0 : 0 < d := by
    by_contra hc
    push Not at hc
    have hd0' : d = 0 := by omega
    rw [hd0', Nat.zero_mul] at h
    have hg0 : g = 0 := Nat.eq_zero_of_zero_dvd h
    omega
  have hd1 : d ≤ 1 := by nlinarith [hle, hgpos]
  omega

lemma one_mem_bound (B : Finset ℕ) (h0 : 0 ∉ B) (hne : B.Nonempty) (h1 : 1 ∈ B) :
    ∃ a ∈ B, ∃ b ∈ B, B.card * a.gcd b ≤ a := by
  let M := B.max' hne
  have hM : M ∈ B := B.max'_mem hne
  have hsub : B ⊆ Finset.Ico 1 (M + 1) := by
    intro x hx
    exact Finset.mem_Ico.mpr ⟨pos_of_mem h0 hx, Nat.lt_succ_of_le (B.le_max' x hx)⟩
  have hcard : B.card ≤ M := by
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hle
    omega
  refine ⟨M, hM, 1, h1, ?_⟩
  simpa [Nat.gcd_one_right] using hcard

lemma large_prime_nat (B : Finset ℕ) (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    {a : ℕ} (ha : a ∈ B) {p : ℕ} (hp : p.Prime) (hpa : p ∣ a) (hpn : B.card ≤ p) :
    ∃ x ∈ B, ∃ y ∈ B, B.card * x.gcd y ≤ x := by
  have hnot : ¬ ∀ x ∈ B, p ∣ x := by
    intro hall
    have h2 : p ∣ B.gcd id := Finset.dvd_gcd hall
    rw [hg] at h2
    exact hp.not_dvd_one h2
  push Not at hnot
  obtain ⟨b, hb, hpb⟩ := hnot
  refine ⟨a, ha, b, hb, ?_⟩
  have hgl : a.gcd b ∣ a := Nat.gcd_dvd_left a b
  have hgr : a.gcd b ∣ b := Nat.gcd_dvd_right a b
  have hcop : (a.gcd b).Coprime p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact fun h => hpb (h.trans hgr)
  have ha_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have h2 : a.gcd b ∣ p * (a / p) := by rw [ha_eq]; exact hgl
  have hdvd : a.gcd b ∣ a / p := hcop.dvd_of_dvd_mul_left h2
  have ha_pos : 0 < a := pos_of_mem h0 ha
  have hle : a.gcd b ≤ a / p :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ha_pos hpa) hp.pos) hdvd
  have h3 : p * a.gcd b ≤ a := by
    have hm : a.gcd b * p ≤ a := (Nat.le_div_iff_mul_le hp.pos).mp hle
    simpa [mul_comm] using hm
  calc
    B.card * a.gcd b ≤ p * a.gcd b := Nat.mul_le_mul_right (a.gcd b) hpn
    _ ≤ a := h3

lemma lcm_div_gcd_eq (a : ℕ) (ha : a ≠ 0) (S : Finset ℕ) :
    S.lcm (fun b => a / a.gcd b) = a / a.gcd (S.gcd id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.div_self (Nat.pos_of_ne_zero ha)]
  | @insert b S hb ih =>
      rw [Finset.lcm_insert, Finset.gcd_insert, ih]
      change Nat.lcm (a / a.gcd b) (a / a.gcd (S.gcd id)) =
        a / a.gcd (b.gcd (S.gcd id))
      rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left a b)
        (Nat.gcd_dvd_left a (S.gcd id))]
      have hden : (a.gcd b).gcd (a.gcd (S.gcd id)) =
          a.gcd (b.gcd (S.gcd id)) := by
        rw [Nat.gcd_assoc, Nat.gcd_left_comm b a (S.gcd id), ← Nat.gcd_assoc,
          Nat.gcd_self]
      rw [hden]

lemma dvd_lcm_Ico_of_not_bound (B : Finset ℕ) (h0 : 0 ∉ B) (hgcd : B.gcd id = 1)
    (hbad : ¬ ∃ a ∈ B, ∃ b ∈ B, B.card * a.gcd b ≤ a) {a : ℕ} (ha : a ∈ B) :
    a ∣ (Finset.Ico 1 B.card).lcm id := by
  classical
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hquot : ∀ b ∈ B, a / a.gcd b ∈ Finset.Ico 1 B.card := by
    intro b hb
    have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
    have hqpos : 0 < a / a.gcd b :=
      Nat.div_pos (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha0)) hgpos
    have hlt : a / a.gcd b < B.card := by
      rw [Nat.div_lt_iff_lt_mul hgpos]
      exact Nat.lt_of_not_ge fun hle => hbad ⟨a, ha, b, hb, by simpa [mul_comm] using hle⟩
    exact Finset.mem_Ico.mpr ⟨hqpos, hlt⟩
  have hlcm : B.lcm (fun b => a / a.gcd b) ∣ (Finset.Ico 1 B.card).lcm id :=
    Finset.lcm_dvd fun b hb => Finset.dvd_lcm (hquot b hb)
  rw [lcm_div_gcd_eq a ha0 B, hgcd, Nat.gcd_one_right, Nat.div_one] at hlcm
  exact hlcm

lemma transfer_nat_to_rat (A : Finset ℕ) {g : ℕ} (hg : g = A.gcd id) (hgpos : 0 < g)
    (hBne : (A.image (fun a => a / g)).Nonempty)
    (hcard : (A.image (fun a => a / g)).card = A.card)
    (h : ∃ a' ∈ A.image (fun a => a / g), ∃ b' ∈ A.image (fun a => a / g),
      (A.image (fun a => a / g)).card * a'.gcd b' ≤ a') :
    ∃ a ∈ A, ∃ b ∈ A, a.gcd b ≤ (a / A.card : ℚ) := by
  obtain ⟨a', ha', b', hb', hnat⟩ := h
  have hrat_B : (a'.gcd b' : ℚ) ≤ (a' / (A.image (fun a => a / g)).card : ℚ) := by
    have hpos_B : (0 : ℚ) < ((A.image (fun a => a / g)).card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr hBne
    apply (le_div_iff₀ hpos_B).mpr
    exact_mod_cast (show a'.gcd b' * (A.image (fun a => a / g)).card ≤ a' by
      simpa [mul_comm] using hnat)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  have hga : g ∣ a := by rw [hg]; exact Finset.gcd_dvd ha
  have hgb : g ∣ b := by rw [hg]; exact Finset.gcd_dvd hb
  rw [hcard] at hrat_B
  refine ⟨a, ha, b, hb, ?_⟩
  have hab : a.gcd b = g * ((a / g).gcd (b / g)) := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
  have ha_cast : (a : ℚ) = ↑g * ↑(a / g) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hga]
  have hg0 : (0 : ℚ) ≤ ↑g := Nat.cast_nonneg g
  rw [hab, Nat.cast_mul, ha_cast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hrat_B hg0

end Glue

theorem main : H1 → H2 → H3 → type_of% @Erdos402.erdos_402 := by
  intro h1 h2 h3 A h0 hne
  let g := A.gcd id
  have hgpos : 0 < g := Glue.gcd_pos A h0 hne
  let B := A.image (fun a => a / g)
  have hB0 : 0 ∉ B := Glue.image_zero_not_mem A h0 rfl hgpos
  have hBne : B.Nonempty := Glue.image_nonempty A hne g
  have hBcard : B.card = A.card := Glue.image_card A rfl
  have hBgcd : B.gcd id = 1 := Glue.image_gcd_eq_one A h0 hne rfl hgpos
  apply Glue.transfer_nat_to_rat A rfl hgpos hBne hBcard
  by_contra hbad
  have hcard2 : 2 ≤ B.card := by
    have hpos := Finset.card_pos.mpr hBne
    have hne1 : B.card ≠ 1 := by
      intro hc1
      obtain ⟨x, hx⟩ := hBne
      exact hbad ⟨x, hx, x, hx, by simp [hc1, Nat.gcd_self]⟩
    omega
  have hno1 : 1 ∉ B := fun hone => hbad (Glue.one_mem_bound B hB0 hBne hone)
  have hlcm : ∀ a ∈ B, a ∣ (Finset.Ico 1 B.card).lcm id :=
    fun a ha => Glue.dvd_lcm_Ico_of_not_bound B hB0 hBgcd hbad ha
  have hnot_h1 : ¬ ((∃ p ∈ B, p.Prime) ∨ (∃ a ∈ B, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ B.card ≤ 2 * p)) :=
    fun hw => hbad (h1 B hB0 hno1 hcard2 hBgcd hlcm hw)
  have hprime_free : ∀ p ∈ B, ¬ p.Prime := fun p hpB hpp =>
    hnot_h1 (Or.inl ⟨p, hpB, hpp⟩)
  have hsmooth : ∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < B.card := by
    intro a ha p hp hpa
    by_contra! hge
    exact hnot_h1 (Or.inr ⟨a, ha, p, hp, hpa, hge⟩)
  have hnot_h2 : ¬ (B.card.Prime ∨ (∀ a ∈ B, Squarefree a)) :=
    fun hc => hbad (h2 B hB0 hno1 hcard2 hBgcd hprime_free hlcm hsmooth hc)
  have hnot_pcard : ¬ B.card.Prime := fun hp => hnot_h2 (Or.inl hp)
  have hnot_sq : ¬ ∀ a ∈ B, Squarefree a := fun hsq => hnot_h2 (Or.inr hsq)
  have hcard4 : 4 ≤ B.card := by
    have hne2 : B.card ≠ 2 := fun h => hnot_pcard (h ▸ Nat.prime_two)
    have hne3 : B.card ≠ 3 := fun h => hnot_pcard (h ▸ Nat.prime_three)
    omega
  exact hbad (h3 B hB0 hno1 hcard4 hBgcd hnot_pcard hprime_free hnot_sq hlcm hsmooth)

end OMA.R_Erdos402_erdos_402_R3
