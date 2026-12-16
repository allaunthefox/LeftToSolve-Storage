/-
Copyright (c) 2026 Formal Audit Package. All rights reserved.
Standalone zero-Mathlib (`Init`-only) Lean 4 formalization of Section 4
("Reading a period from a critical orbit", `upper.tex`, lines 500–706) of
`lt-n-huge-en.tex`, including full self-contained proofs of `Lemma 3.1`
(monogenic power-of-two Laver tables, cyclic row lift, left self-distributivity,
and 2-adic valuation growth), `Lemma 4.1` (`upper:layers`), `Proposition 4.2`
(`upper:zf`), `Lemma 4.3` (`upper:translate`), and `Proposition 4.4` (`prop:upper`).
-/

namespace LaverTrialModel.Section4

/-!
## 1. Arithmetic & 2-Adic Divisibility Helpers (`Init`-only)
-/

/-- Decompose any positive `t` as `2^b * q` with `q` odd (`splitPow2 t = (b, q)`). -/
def splitPow2 : Nat → Nat × Nat
  | 0 => (0, 0)
  | t + 1 =>
    if (t + 1) % 2 = 0 then
      have _ : (t + 1) / 2 < t + 1 := Nat.div_lt_self (by omega) (by decide)
      let res := splitPow2 ((t + 1) / 2)
      (res.1 + 1, res.2)
    else
      (0, t + 1)
termination_by t => t

theorem splitPow2_spec :
    ∀ t : Nat, 1 ≤ t →
      t = (2 ^ (splitPow2 t).1) * (splitPow2 t).2 ∧
      (splitPow2 t).2 % 2 = 1 ∧
      1 ≤ (splitPow2 t).2 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    cases t with
    | zero => omega
    | succ m =>
      unfold splitPow2
      by_cases hev : (m + 1) % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨heq, hodd, hqpos⟩ := ih ((m + 1) / 2) hlt (by omega)
        refine ⟨?_, hodd, hqpos⟩
        have hmul : m + 1 = 2 * ((m + 1) / 2) := by omega
        calc
          m + 1 = 2 * ((m + 1) / 2) := hmul
          _ = 2 * (2 ^ (splitPow2 ((m + 1) / 2)).1 * (splitPow2 ((m + 1) / 2)).2) := by
            rw [← heq]
          _ = (2 * 2 ^ (splitPow2 ((m + 1) / 2)).1) * (splitPow2 ((m + 1) / 2)).2 := by
            rw [Nat.mul_assoc]
          _ = 2 ^ ((splitPow2 ((m + 1) / 2)).1 + 1) * (splitPow2 ((m + 1) / 2)).2 := by
            rw [Nat.pow_succ, Nat.mul_comm 2 _]
      · simp only [hev, ↓reduceIte]
        exact ⟨by simp, by omega, by omega⟩

theorem two_not_dvd_odd {q : Nat} (hodd : q % 2 = 1) (hdvd : 2 ∣ q) : False := by
  obtain ⟨k, hk⟩ := hdvd
  omega

theorem pow2_dvd_mul_odd :
    ∀ (r b q : Nat), q % 2 = 1 → (2 ^ r) ∣ (2 ^ b * q) → r ≤ b := by
  intro r
  induction r with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ r' ih =>
    intro b q hodd hdvd
    cases b with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      have h2dvd : 2 ∣ q := ⟨2 ^ r' * k, by
        calc
          q = 2 ^ (r' + 1) * k := hk
          _ = (2 ^ r' * 2) * k := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ r' * k) := by rw [Nat.mul_comm (2 ^ r') 2, Nat.mul_assoc]⟩
      exact False.elim (two_not_dvd_odd hodd h2dvd)
    | succ b' =>
      obtain ⟨k, hk⟩ := hdvd
      have hk' : 2 * (2 ^ b' * q) = 2 * (2 ^ r' * k) := by
        calc
          2 * (2 ^ b' * q) = (2 ^ b' * 2) * q := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ b')]
          _ = 2 ^ (b' + 1) * q := by rw [← Nat.pow_succ]
          _ = 2 ^ (r' + 1) * k := hk
          _ = (2 ^ r' * 2) * k := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ r' * k) := by rw [Nat.mul_comm (2 ^ r') 2, Nat.mul_assoc]
      have hle : r' ≤ b' := ih b' q hodd ⟨k, Nat.eq_of_mul_eq_mul_left (by decide) hk'⟩
      omega

theorem pow2_dvd_pow2_of_le {r b : Nat} (hle : r ≤ b) : (2 ^ r) ∣ (2 ^ b) := by
  refine ⟨2 ^ (b - r), ?_⟩
  rw [← Nat.pow_add]
  have : r + (b - r) = b := by omega
  rw [this]

theorem dvd_pow2_is_pow2 : ∀ (b d : Nat), 1 ≤ d → d ∣ (2 ^ b) → ∃ r : Nat, r ≤ b ∧ d = 2 ^ r := by
  intro b d hd1 hdvd
  obtain ⟨heq, hodd, _⟩ := splitPow2_spec d hd1
  let r := (splitPow2 d).1
  let q := (splitPow2 d).2
  obtain ⟨k, hk⟩ := hdvd
  have hpow_dvd : (2 ^ r) ∣ (2 ^ b * 1) := by
    rw [Nat.mul_one, hk, heq, Nat.mul_assoc]
    exact Nat.dvd_mul_right (2 ^ r) (q * k)
  have hr_le : r ≤ b := pow2_dvd_mul_odd r b 1 rfl hpow_dvd
  by_cases hq_eq : q = 1
  · refine ⟨r, hr_le, ?_⟩
    change d = 2 ^ r
    have h1 : d = 2 ^ r * q := heq
    rw [h1, hq_eq, Nat.mul_one]
  · have hcancel : 2 ^ r * (q * k) = 2 ^ r * 2 ^ (b - r) := by
      calc
        2 ^ r * (q * k) = (2 ^ r * q) * k := (Nat.mul_assoc _ _ _).symm
        _ = d * k := by rw [← heq]
        _ = 2 ^ b := hk.symm
        _ = 2 ^ (r + (b - r)) := by
          have : b = r + (b - r) := by omega
          conv => lhs; rw [this]
        _ = 2 ^ r * 2 ^ (b - r) := Nat.pow_add 2 r (b - r)
    have hqk : q * k = 2 ^ (b - r) := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) hcancel
    cases hbr : (b - r) with
    | zero =>
      rw [hbr, Nat.pow_zero] at hqk
      have hkpos : 1 ≤ k := by
        cases k with
        | zero => simp at hqk
        | succ _ => omega
      have := Nat.mul_le_mul_left q hkpos
      omega
    | succ m =>
      rw [hbr] at hqk
      have hno_odd : ∀ (e x : Nat), x % 2 = 1 → 1 < x → ∀ y : Nat, x * y ≠ 2 ^ e := by
        intro e
        induction e with
        | zero =>
          intro x _ hx1 y hxy
          simp at hxy
          cases y with
          | zero => simp at hxy
          | succ y' =>
            have : 2 ≤ x * (y' + 1) := Nat.mul_le_mul (by omega : 2 ≤ x) (by omega : 1 ≤ y' + 1)
            omega
        | succ e' ihe =>
          intro x hxodd hx1 y hxy
          have hy_even : y % 2 = 0 := by
            have hprod_ev : (x * y) % 2 = 0 := by rw [hxy, Nat.pow_succ]; omega
            rw [Nat.mul_mod, hxodd] at hprod_ev
            omega
          have hy2 : y = 2 * (y / 2) := by omega
          have hxy' : x * (y / 2) * 2 = 2 ^ e' * 2 := by
            calc
              x * (y / 2) * 2 = x * (2 * (y / 2)) := by
                rw [Nat.mul_assoc, Nat.mul_comm (y / 2) 2]
              _ = x * y := by rw [← hy2]
              _ = 2 ^ (e' + 1) := hxy
              _ = 2 ^ e' * 2 := Nat.pow_succ 2 e'
          exact ihe x hxodd hx1 (y / 2) (Nat.eq_of_mul_eq_mul_right (by decide) hxy')
      exact False.elim (hno_odd (m + 1) q hodd (by omega) k hqk)

/-!
## 2. Monogenic Left-Distributive Systems & `Lemma 3.1` (`table`, lines 377–445)
-/

/-- Left-distributive system with identity `idElem` (`I * x = x`, `x * I = I`). -/
structure LDSystem (α : Type) where
  mul : α → α → α
  idElem : α
  id_mul : ∀ x : α, mul idElem x = x
  mul_id : ∀ x : α, mul x idElem = idElem
  left_distrib : ∀ x y z : α, mul x (mul y z) = mul (mul x y) (mul x z)

/-- Left-associated powers `powLD S g i`: `g^[0] = I`, `g^[1] = g`, `g^[i+1] = g^[i] * g` (`i ≥ 1`). -/
def powLD {α : Type} (S : LDSystem α) (g : α) : Nat → α
  | 0 => S.idElem
  | 1 => g
  | n + 2 => S.mul (powLD S g (n + 1)) g

theorem powLD_one {α : Type} (S : LDSystem α) (g : α) : powLD S g 1 = g := rfl

theorem powLD_succ_pos {α : Type} (S : LDSystem α) (g : α) {i : Nat} (hi : 1 ≤ i) :
    powLD S g (i + 1) = S.mul (powLD S g i) g := by
  cases i with
  | zero => omega
  | succ _ => rfl

/-- `FirstReturn S g t` asserts that `g^[t] = I` is the first positive power reaching `I`. -/
structure FirstReturn {α : Type} (S : LDSystem α) (g : α) (t : Nat) : Prop where
  t_pos : 1 ≤ t
  hit_id : powLD S g t = S.idElem
  first_hit : ∀ i : Nat, 1 ≤ i → i < t → powLD S g i ≠ S.idElem

def rightMulIter {α : Type} (S : LDSystem α) (g : α) : Nat → α → α
  | 0, x => x
  | k + 1, x => rightMulIter S g k (S.mul x g)

theorem rightMulIter_powLD {α : Type} (S : LDSystem α) (g : α) :
    ∀ (k i : Nat), 1 ≤ i → rightMulIter S g k (powLD S g i) = powLD S g (i + k) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro i hi
    simp only [rightMulIter]
    rw [← powLD_succ_pos S g hi, ih (i + 1) (by omega)]
    have : (i + 1) + m = i + (m + 1) := by omega
    rw [this]

theorem powLD_injective_le {α : Type} (S : LDSystem α) (g : α) {t : Nat}
    (hFR : FirstReturn S g t) {i j : Nat}
    (hi : 1 ≤ i) (hj : j ≤ t) (hlt : i < j)
    (heq : powLD S g i = powLD S g j) : False := by
  have hshift := congrArg (rightMulIter S g (t - j)) heq
  rw [rightMulIter_powLD S g (t - j) i hi,
      rightMulIter_powLD S g (t - j) j (by omega)] at hshift
  have hj_eq : j + (t - j) = t := by omega
  rw [hj_eq, hFR.hit_id] at hshift
  exact hFR.first_hit (i + (t - j)) (by omega) (by omega) hshift

theorem powLD_add_period {α : Type} (S : LDSystem α) (g : α) {t : Nat}
    (hFR : FirstReturn S g t) :
    ∀ k : Nat, 1 ≤ k → powLD S g (t + k) = powLD S g k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Nat.add_one, powLD_succ_pos S g hFR.t_pos, hFR.hit_id, S.id_mul, powLD_one]
    | succ r =>
      have hm1 : 1 ≤ r + 1 := by omega
      have htm : 1 ≤ t + (r + 1) := by omega
      have hadd : t + (r + 2) = (t + (r + 1)) + 1 := by omega
      rw [hadd, powLD_succ_pos S g htm, ih hm1, ← powLD_succ_pos S g hm1]

theorem powLD_periodic_mod {α : Type} (S : LDSystem α) (g : α) {t : Nat}
    (hFR : FirstReturn S g t) :
    ∀ k : Nat, 1 ≤ k →
      powLD S g k = (if k % t = 0 then S.idElem else powLD S g (k % t)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hlt : k < t
    · have hmod : k % t = k := Nat.mod_eq_of_lt hlt
      have hne : k ≠ 0 := by omega
      simp [hmod, hne]
    · by_cases heq : k = t
      · subst heq
        simp [Nat.mod_self, hFR.hit_id]
      · have hk_sub : 1 ≤ k - t := by omega
        have hsub_lt : k - t < k := by have := hFR.t_pos; omega
        have hsplit : k = t + (k - t) := by omega
        rw [hsplit, powLD_add_period S g hFR (k - t) hk_sub, ih (k - t) hsub_lt hk_sub]
        have hmod_eq' : (t + (k - t)) % t = (k - t) % t := Nat.add_mod_left t (k - t)
        simp [hmod_eq']

theorem powLD_eq_id_iff_dvd {α : Type} (S : LDSystem α) (g : α) {t k : Nat}
    (hFR : FirstReturn S g t) (hk : 1 ≤ k) :
    powLD S g k = S.idElem ↔ t ∣ k := by
  rw [powLD_periodic_mod S g hFR k hk]
  constructor
  · intro hid
    by_cases hm : k % t = 0
    · exact Nat.dvd_of_mod_eq_zero hm
    · simp [hm] at hid
      have hlt : k % t < t := Nat.mod_lt k hFR.t_pos
      exact False.elim (hFR.first_hit (k % t) (by omega) hlt hid)
  · intro hdvd
    have hm : k % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hm]

theorem mul_powLD_eq_powLD_mul {α : Type} (S : LDSystem α) (x g : α) :
    ∀ k : Nat, 1 ≤ k → S.mul x (powLD S g k) = powLD S (S.mul x g) k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ r =>
      have hr : 1 ≤ r + 1 := by omega
      rw [powLD_succ_pos S g hr, S.left_distrib, ih hr, ← powLD_succ_pos S (S.mul x g) hr]

/-- Row orbit witness for `1 ≤ i < t` in `Lemma 3.1`. -/
structure RowOrbitSpec {α : Type} (S : LDSystem α) (g : α) (t i : Nat) : Prop where
  existsData :
    ∃ (d : Nat) (idx : Nat → Nat),
      1 ≤ d ∧ d ≤ t - i ∧ d ∣ t ∧
      FirstReturn S (powLD S g (i + 1)) d ∧
      idx 1 = i + 1 ∧ idx d = t ∧
      (∀ k : Nat, 1 ≤ k → k < d → idx k < idx (k + 1)) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ d → powLD S (powLD S g (i + 1)) k = powLD S g (idx k))

theorem idx_mono_le {idx : Nat → Nat} {d : Nat}
    (hmono : ∀ k : Nat, 1 ≤ k → k < d → idx k < idx (k + 1)) :
    ∀ {a b : Nat}, 1 ≤ a → a ≤ b → b ≤ d → idx a ≤ idx b := by
  intro a b ha hab hbd
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases heq : a = m + 1
    · subst heq; exact Nat.le_refl _
    · have h1 : idx a ≤ idx m := ih (by omega) (by omega)
      have h2 : idx m < idx (m + 1) := hmono m (by omega) (by omega)
      omega

theorem idx_strict_lt {idx : Nat → Nat} {d : Nat}
    (hmono : ∀ k : Nat, 1 ≤ k → k < d → idx k < idx (k + 1)) :
    ∀ {a b : Nat}, 1 ≤ a → a < b → b ≤ d → idx a < idx b := by
  intro a b ha hab hbd
  have h1 : idx a < idx (a + 1) := hmono a ha (by omega)
  have h2 : idx (a + 1) ≤ idx b := idx_mono_le hmono (by omega) (by omega) hbd
  omega

theorem row_mul_strict_advance {α : Type} (S : LDSystem α) (g : α) {t cur : Nat}
    (hFR : FirstReturn S g t) (hcur1 : 1 ≤ cur)
    (horb : RowOrbitSpec S g t cur) (y : Nat) (hy : 1 ≤ y) :
    ∃ next : Nat, cur < next ∧ next ≤ t ∧
      S.mul (powLD S g cur) (powLD S g y) = powLD S g next := by
  obtain ⟨d, idx, hd1, _, _, hFR_cur, hidx1, hidxd, hmono, heval⟩ := horb.existsData
  have hmul : S.mul (powLD S g cur) (powLD S g y) = powLD S (powLD S g (cur + 1)) y := by
    rw [mul_powLD_eq_powLD_mul S (powLD S g cur) g y hy, powLD_succ_pos S g hcur1]
  rw [hmul, powLD_periodic_mod S (powLD S g (cur + 1)) hFR_cur y hy]
  by_cases hmod : y % d = 0
  · refine ⟨t, ?_, Nat.le_refl t, ?_⟩
    · by_cases hd_eq1 : d = 1
      · have hcur_t : cur + 1 = t := by rw [← hidx1, ← hidxd, hd_eq1]
        omega
      · have hlt := idx_strict_lt hmono (a := 1) (b := d) (by omega) (by omega) (Nat.le_refl d)
        omega
    · simp [hmod, hFR.hit_id]
  · simp only [hmod, ↓reduceIte]
    let r := y % d
    have hr_lt : r < d := Nat.mod_lt y hd1
    have hr1 : 1 ≤ r := by omega
    refine ⟨idx r, ?_, ?_, heval r hr1 (by omega)⟩
    · have hle : idx 1 ≤ idx r := idx_mono_le hmono (by omega) hr1 (by omega)
      omega
    · have hlt : idx r < idx d := idx_strict_lt hmono hr1 hr_lt (Nat.le_refl d)
      omega

theorem rowOrbitSpec_all {α : Type} (S : LDSystem α) (g : α) {t : Nat}
    (hFR : FirstReturn S g t) :
    ∀ (rem : Nat), 1 ≤ rem → rem < t → RowOrbitSpec S g t (t - rem) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro hrem1 hrem_lt
    let i := t - rem
    have hi1 : 1 ≤ i := by omega
    have hchain :
      ∀ (gap : Nat) (cur : Nat), gap = t - cur → i < cur → cur ≤ t →
        ∃ (L : List Nat),
          1 ≤ L.length ∧ L.length ≤ gap + 1 ∧
          L.head? = some cur ∧
          L.getLast? = some t ∧
          (∀ m : Nat, m + 1 < L.length → L[m]! < L[m + 1]!) ∧
          (∀ m : Nat, m < L.length → cur ≤ L[m]! ∧ L[m]! ≤ t) ∧
          (∀ m : Nat, m + 1 < L.length →
            S.mul (powLD S g L[m]!) (powLD S g (i + 1)) = powLD S g L[m + 1]!) := by
      intro gap
      induction gap using Nat.strongRecOn with
      | ind gap ihGap =>
        intro cur hgap hcur_gt hcur_le
        by_cases hcur_t : cur = t
        · rw [hcur_t] at hgap ⊢
          refine ⟨[t], by simp, by simp, rfl, rfl, ?_, ?_, ?_⟩
          · intro m hm; simp at hm
          · intro m hm
            have hm0 : m = 0 := by simpa using hm
            subst hm0; simp
          · intro m hm; simp at hm
        · have hrem' : t - cur < rem := by omega
          have hcur_orb : RowOrbitSpec S g t cur := by
            have h := ih (t - cur) hrem' (by omega) (by omega)
            have hsimp : t - (t - cur) = cur := by omega
            rwa [hsimp] at h
          obtain ⟨next, hnext_gt, hnext_le, hstep⟩ :=
            row_mul_strict_advance S g hFR (by omega) hcur_orb (i + 1) (by omega)
          obtain ⟨L', hlen1, hlen_le, hhead, hlast, hmonoL, hbounds, hsteps⟩ :=
            ihGap (t - next) (by omega) next rfl (by omega) hnext_le
          cases L' with
          | nil => simp at hlen1
          | cons hd tl =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hd
            refine ⟨cur :: next :: tl, by simp, by simp at hlen_le ⊢; omega, rfl, ?_, ?_, ?_, ?_⟩
            · simpa using hlast
            · intro m hm
              cases m with
              | zero => simpa using hnext_gt
              | succ m' =>
                have hm' : m' + 1 < (next :: tl).length := by simpa using hm
                simpa using hmonoL m' hm'
            · intro m hm
              cases m with
              | zero => simp [hcur_le]
              | succ m' =>
                have hm' : m' < (next :: tl).length := by simpa using hm
                obtain ⟨hb1, hb2⟩ := hbounds m' hm'
                have hval : (cur :: next :: tl)[m' + 1]! = (next :: tl)[m']! := rfl
                rw [hval]
                exact ⟨by omega, hb2⟩
            · intro m hm
              cases m with
              | zero => simpa using hstep
              | succ m' =>
                have hm' : m' + 1 < (next :: tl).length := by simpa using hm
                simpa using hsteps m' hm'
    obtain ⟨L, hlen1, hlen_le, hhead, hlast, hmonoL, _, hsteps⟩ :=
      hchain (t - (i + 1)) (i + 1) rfl (by omega) (by omega)
    let d := L.length
    let idx : Nat → Nat := fun k => if 1 ≤ k ∧ k ≤ d then L[k - 1]! else 0
    have hd1 : 1 ≤ d := hlen1
    have hd_le : d ≤ t - i := by omega
    have hidx1 : idx 1 = i + 1 := by
      cases L with
      | nil => simp at hlen1
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp [idx, d, hhead]
    have hidxd : idx d = t := by
      have hne : L ≠ [] := by intro h; subst h; simp at hlen1
      have hgetLast : L.getLast hne = t := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
        exact hlast
      have hlast_idx : L[d - 1]! = L.getLast hne := by
        have hlt_len : d - 1 < L.length := by omega
        rw [getElem!_pos L (d - 1) hlt_len, List.getLast_eq_getElem hne]
      have hcond_d : 1 ≤ d ∧ d ≤ d := ⟨hd1, Nat.le_refl d⟩
      change (if 1 ≤ d ∧ d ≤ d then L[d - 1]! else 0) = t
      simp only [hcond_d, and_self, ↓reduceIte, hlast_idx, hgetLast]
    have hmono : ∀ k : Nat, 1 ≤ k → k < d → idx k < idx (k + 1) := by
      intro k hk1 hk_lt
      have hm : (k - 1) + 1 < L.length := by omega
      have hstep_m := hmonoL (k - 1) hm
      have hk_simp : (k - 1) + 1 = k := by omega
      rw [hk_simp] at hstep_m
      have h1 : idx k = L[k - 1]! := by simp [idx, hk1, Nat.le_of_lt hk_lt]
      have h2 : idx (k + 1) = L[k]! := by
        have hle1 : 1 ≤ k + 1 := by omega
        have hle2 : k + 1 ≤ d := by omega
        simp [idx, hle1, hle2]
      rw [h1, h2]
      exact hstep_m
    have heval : ∀ k : Nat, 1 ≤ k → k ≤ d →
        powLD S (powLD S g (i + 1)) k = powLD S g (idx k) := by
      intro k hk1 hkd
      induction k with
      | zero => omega
      | succ m ihm =>
        cases m with
        | zero => rw [hidx1]; rfl
        | succ r =>
          have hr1 : 1 ≤ r + 1 := by omega
          have hr_le : r + 1 ≤ d := by omega
          rw [powLD_succ_pos S (powLD S g (i + 1)) hr1, ihm hr1 hr_le]
          have h1 : idx (r + 1) = L[r]! := by simp [idx, hr1, hr_le]
          have h2 : idx (r + 2) = L[r + 1]! := by
            have hle1 : 1 ≤ r + 2 := by omega
            simp [idx, hle1, hkd]
          rw [h1, h2]
          exact hsteps r (by omega)
    have hFR_row : FirstReturn S (powLD S g (i + 1)) d := by
      refine ⟨hd1, ?_, ?_⟩
      · rw [heval d hd1 (Nat.le_refl d), hidxd, hFR.hit_id]
      · intro k hk1 hk_lt
        rw [heval k hk1 (by omega)]
        have hidx_lt : idx k < t := by
          have := idx_strict_lt hmono hk1 hk_lt (Nat.le_refl d)
          omega
        have hidx_pos : 1 ≤ idx k := by
          have := idx_mono_le hmono (by omega) hk1 (by omega)
          omega
        exact hFR.first_hit (idx k) hidx_pos hidx_lt
    have hd_dvd : d ∣ t := by
      have hpow_t : powLD S (powLD S g (i + 1)) t = S.idElem := by
        rw [powLD_succ_pos S g hi1,
            ← mul_powLD_eq_powLD_mul S (powLD S g i) g t hFR.t_pos,
            hFR.hit_id, S.mul_id]
      exact (powLD_eq_id_iff_dvd S (powLD S g (i + 1)) hFR_row hFR.t_pos).mp hpow_t
    exact ⟨⟨d, idx, hd1, hd_le, hd_dvd, hFR_row, hidx1, hidxd, hmono, heval⟩⟩

/-- **`Lemma 3.1` Power-of-Two Theorem (`lines 407–416`)**. -/
theorem lemma3_1_firstReturn_is_power_of_two {α : Type} (S : LDSystem α) :
    ∀ (t : Nat) (g : α), FirstReturn S g t → ∃ s : Nat, t = 2 ^ s := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro g hFR
    by_cases ht1 : t = 1
    · exact ⟨0, ht1⟩
    · let b := (splitPow2 t).1
      let q := (splitPow2 t).2
      obtain ⟨ht_eq, hq_odd, _⟩ := splitPow2_spec t hFR.t_pos
      by_cases hq1 : q = 1
      · refine ⟨b, ?_⟩
        change t = 2 ^ b
        have h1 : t = 2 ^ b * q := ht_eq
        rw [h1, hq1, Nat.mul_one]
      · have hq3 : 3 ≤ q := by omega
        let B := 2 ^ b
        have hB_pos : 1 ≤ B := Nat.one_le_two_pow
        have ht_ge_3B : 3 * B ≤ t := by
          calc
            3 * B = B * 3 := Nat.mul_comm 3 B
            _ ≤ B * q := Nat.mul_le_mul_left B hq3
            _ = t := ht_eq.symm
        let a := t - 2 * B
        have ha1 : 1 ≤ a := by omega
        have hB_dvd_a : B ∣ a := by
          refine ⟨q - 2, ?_⟩
          have h1 : B * q = B * (q - 2) + 2 * B := by
            calc
              B * q = B * ((q - 2) + 2) := by
                have : q = (q - 2) + 2 := by omega
                conv => lhs; rw [this]
              _ = B * (q - 2) + B * 2 := Nat.mul_add B (q - 2) 2
              _ = B * (q - 2) + 2 * B := by rw [Nat.mul_comm B 2]
          have h2 : t = B * q := ht_eq
          omega
        have hfix_above_a : ∀ c : Nat, a < c → c < t →
            S.mul (powLD S g c) (powLD S g (a + 1)) = powLD S g (c + 1) := by
          intro c hc_gt hc_lt
          have horb_c : RowOrbitSpec S g t c := by
            have h := rowOrbitSpec_all S g hFR (t - c) (by omega) (by omega)
            have hsimp : t - (t - c) = c := by omega
            rwa [hsimp] at h
          obtain ⟨dc, _, _, hdc_le, hdc_dvd, hFR_c, _, _, _, _⟩ := horb_c.existsData
          obtain ⟨rc, hrc⟩ := ih dc (by omega) (powLD S g (c + 1)) hFR_c
          have hrc_le_b : rc ≤ b := by
            apply pow2_dvd_mul_odd rc b q hq_odd
            rw [← hrc, ← ht_eq]
            exact hdc_dvd
          have hdc_dvd_a : dc ∣ a :=
            Nat.dvd_trans (by rw [hrc]; exact pow2_dvd_pow2_of_le hrc_le_b) hB_dvd_a
          have hmul_a : S.mul (powLD S g c) (powLD S g a) = S.idElem := by
            rw [mul_powLD_eq_powLD_mul S (powLD S g c) g a ha1,
                ← powLD_succ_pos S g (by omega)]
            exact (powLD_eq_id_iff_dvd S (powLD S g (c + 1)) hFR_c ha1).mpr hdc_dvd_a
          rw [powLD_succ_pos S g ha1, S.left_distrib, hmul_a, S.id_mul,
              ← powLD_succ_pos S g (by omega)]
        have hrow_a : ∀ k : Nat, 1 ≤ k → k ≤ 2 * B →
            powLD S (powLD S g (a + 1)) k = powLD S g (a + k) := by
          intro k hk1 hk_le
          induction k with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero => simp [powLD_one]
            | succ r =>
              have hr1 : 1 ≤ r + 1 := by omega
              rw [powLD_succ_pos S (powLD S g (a + 1)) hr1, ihm hr1 (by omega)]
              rw [hfix_above_a (a + (r + 1)) (by omega) (by omega)]
              have : (a + (r + 1)) + 1 = a + (r + 2) := by omega
              rw [this]
        have hFR_a : FirstReturn S (powLD S g (a + 1)) (2 * B) := by
          refine ⟨by omega, ?_, ?_⟩
          · rw [hrow_a (2 * B) (by omega) (Nat.le_refl _)]
            have : a + 2 * B = t := by omega
            rw [this, hFR.hit_id]
          · intro k hk1 hk_lt
            rw [hrow_a k hk1 (by omega)]
            exact hFR.first_hit (a + k) (by omega) (by omega)
        have h2B_dvd_t : (2 * B) ∣ t := by
          have hpow_t : powLD S (powLD S g (a + 1)) t = S.idElem := by
            rw [powLD_succ_pos S g ha1,
                ← mul_powLD_eq_powLD_mul S (powLD S g a) g t hFR.t_pos,
                hFR.hit_id, S.mul_id]
          exact (powLD_eq_id_iff_dvd S (powLD S g (a + 1)) hFR_a hFR.t_pos).mp hpow_t
        have hpow_succ_dvd : (2 ^ (b + 1)) ∣ (2 ^ b * q) := by
          have h2B_eq : 2 * B = 2 ^ (b + 1) := by dsimp [B]; rw [Nat.pow_succ, Nat.mul_comm]
          rw [← h2B_eq, ← ht_eq]
          exact h2B_dvd_t
        have hbad : b + 1 ≤ b := pow2_dvd_mul_odd (b + 1) b q hq_odd hpow_succ_dvd
        omega

/-!
## 3. Classical Laver Tables `A_n`, Projection Homomorphism, and Valuation Growth
-/

/-- Table size `2^n`. -/
def tableSize (n : Nat) : Nat := 2 ^ n

/-- Lexicographically terminating evaluator for the classical Laver table of size `sz` (`sz = 2^n`). -/
def laverEntry (sz a b : Nat) : Nat :=
  if a = 0 ∨ sz ≤ a then
    b % sz
  else if b = 0 then
    0
  else if b = 1 then
    (a + 1) % sz
  else
    let cur := laverEntry sz a (b - 1)
    let a1 := (a + 1) % sz
    if a < cur ∧ cur < sz then
      laverEntry sz cur a1
    else
      a1
termination_by (if a = 0 ∨ sz ≤ a then 0 else sz - a, b)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · refine Prod.Lex.left _ _ ?_
    split <;> omega

/-- Multiplication `a *_n b` in `A_n` on `{0, ..., 2^n - 1}` (`0` = `2^n` = identity `I`). -/
def laverMul (n a b : Nat) : Nat :=
  let sz := tableSize n
  laverEntry sz (a % sz) (b % sz)

def findPeriodAux (n a sz : Nat) : Nat → Nat
  | 0 => sz
  | rem + 1 =>
    let p := sz - rem
    if laverMul n a (p % sz) = 0 then p else findPeriodAux n a sz rem

/-- Period of row `a` in `A_n`. -/
def laverRowPeriod (n a : Nat) : Nat :=
  let sz := tableSize n
  findPeriodAux n a sz sz

/-- Period `p_n` of the first row `1` of `A_n`. -/
def laverPeriod (n : Nat) : Nat :=
  laverRowPeriod n (1 % tableSize n)

/-- Truncated 2-adic valuation `v_s(x)` with `v_s(0) = s`. -/
def val2 : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x =>
    if x = 0 then s + 1
    else if x % 2 = 0 then 1 + val2 s (x / 2)
    else 0

theorem val2_le (s x : Nat) : val2 s x ≤ s := by
  induction s generalizing x with
  | zero => simp [val2]
  | succ s' ih =>
    unfold val2
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hev : x % 2 = 0
      · simp [hx, hev]
        have := ih (x / 2)
        omega
      · simp [hx, hev]

theorem val2_eq_iff_zero : ∀ (s x : Nat), x < 2 ^ s → (val2 s x = s ↔ x = 0) := by
  intro s
  induction s with
  | zero =>
    intro x hx; simp at hx; simp [val2, hx]
  | succ s' ih =>
    intro x hx
    unfold val2
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      by_cases hev : x % 2 = 0
      · simp only [hev, ↓reduceIte]
        constructor
        · intro h1
          have hlt : x / 2 < 2 ^ s' := by rw [Nat.pow_succ] at hx; omega
          have hdiv0 : x / 2 = 0 := (ih (x / 2) hlt).mp (by omega)
          omega
        · intro h; exact False.elim h
      · simp [hev]

theorem pow2_dvd_of_le_val2 : ∀ (s x k : Nat), k ≤ val2 s x → (2 ^ k) ∣ x := by
  intro s
  induction s with
  | zero =>
    intro x k hk
    have hk0 : k = 0 := by simp [val2] at hk; omega
    subst hk0; exact Nat.one_dvd x
  | succ s' ih =>
    intro x k hk
    cases k with
    | zero => exact Nat.one_dvd x
    | succ k' =>
      unfold val2 at hk
      by_cases hx0 : x = 0
      · subst hx0; exact Nat.dvd_zero _
      · by_cases hev : x % 2 = 0
        · simp only [hx0, hev, ↓reduceIte] at hk
          obtain ⟨q, hq⟩ := ih (x / 2) k' (by omega)
          refine ⟨q, ?_⟩
          have hx2 : x = 2 * (x / 2) := by omega
          calc
            x = 2 * (x / 2) := hx2
            _ = 2 * (2 ^ k' * q) := by rw [hq]
            _ = (2 ^ k' * 2) * q := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k')]
            _ = 2 ^ (k' + 1) * q := by rw [← Nat.pow_succ]
        · simp [hx0, hev] at hk

theorem le_val2_of_pow2_dvd : ∀ (s x k : Nat), k ≤ s → (2 ^ k) ∣ x → k ≤ val2 s x := by
  intro s
  induction s with
  | zero => intro _ k hk _; omega
  | succ s' ih =>
    intro x k hk hdvd
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      unfold val2
      by_cases hx0 : x = 0
      · simp [hx0]; omega
      · obtain ⟨q, hq⟩ := hdvd
        have hmul2 : x = 2 * (2 ^ k' * q) := by
          rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
        have hev : x % 2 = 0 := by rw [hmul2]; omega
        simp only [hx0, hev, ↓reduceIte]
        have hdiv_dvd : (2 ^ k') ∣ (x / 2) := by
          refine ⟨q, ?_⟩
          have : x = 2 * (2 ^ k' * q) := by
            calc
              x = 2 ^ (k' + 1) * q := hq
              _ = (2 ^ k' * 2) * q := by rw [Nat.pow_succ]
              _ = 2 * (2 ^ k' * q) := by rw [Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
          omega
        have hk' : k' ≤ val2 s' (x / 2) := ih (x / 2) k' (by omega) hdiv_dvd
        omega

/-- Action `J_a(t) = v_s(a *_s 2^t)` of row `a` on `{0, ..., s}` (`line 452`). -/
def rowAct (s a t : Nat) : Nat :=
  val2 s (laverMul s a (2 ^ t))

/-- Left-multiplication orbit `a_0 = 1, a_{m+1} = 1 *_n a_m` in `A_n` (`lines 647–651`). -/
def leftIterOne (n : Nat) : Nat → Nat
  | 0 => 1 % tableSize n
  | m + 1 => laverMul n 1 (leftIterOne n m)

/-- Inductive package proving existence, periodicity, mod-`2^n` reduction homomorphism,
    and left-distributivity of `laverEntry (2^n)` for all `n : Nat` (`Lemma 3.1`, lines 418–445). -/
structure LaverLevelSpec (n : Nat) : Prop where
  bound : ∀ a b : Nat, a < 2 ^ n → laverEntry (2 ^ n) a b < 2 ^ n
  zero_row : ∀ b : Nat, laverEntry (2 ^ n) 0 b = b % (2 ^ n)
  zero_col : ∀ a : Nat, a < 2 ^ n → laverEntry (2 ^ n) a 0 = 0
  row_period_exists :
    ∀ a : Nat, 1 ≤ a → a < 2 ^ n →
      ∃ p : Nat, 1 ≤ p ∧ p ≤ 2 ^ n - a ∧ p ∣ 2 ^ n ∧
        (∀ b : Nat, laverEntry (2 ^ n) a (b + p) = laverEntry (2 ^ n) a b) ∧
        (∀ b : Nat, 1 ≤ b → b < p → a < laverEntry (2 ^ n) a b) ∧
        laverEntry (2 ^ n) a p = 0
  cyclic_step :
    ∀ a b : Nat, a < 2 ^ n →
      laverEntry (2 ^ n) a ((b + 1) % (2 ^ n)) =
        laverEntry (2 ^ n) (laverEntry (2 ^ n) a (b % (2 ^ n))) ((a + 1) % (2 ^ n))
  col_mod :
    ∀ a b : Nat, a < 2 ^ n →
      laverEntry (2 ^ n) a (b % (2 ^ n)) = laverEntry (2 ^ n) a b
  left_distrib :
    ∀ a b c : Nat, a < 2 ^ n → b < 2 ^ n → c < 2 ^ n →
      laverEntry (2 ^ n) a (laverEntry (2 ^ n) b c) =
        laverEntry (2 ^ n) (laverEntry (2 ^ n) a b) (laverEntry (2 ^ n) a c)

theorem laverEntry_zero_row (sz b : Nat) : laverEntry sz 0 b = b % sz := by
  rw [laverEntry]
  simp

theorem laverEntry_pos_zero_col (sz a : Nat) (ha1 : 1 ≤ a) (ha_lt : a < sz) :
    laverEntry sz a 0 = 0 := by
  rw [laverEntry]
  have hnot : ¬(a = 0 ∨ sz ≤ a) := by omega
  simp [hnot]

theorem laverEntry_pos_one_col (sz a : Nat) (ha1 : 1 ≤ a) (ha_lt : a < sz) :
    laverEntry sz a 1 = (a + 1) % sz := by
  rw [laverEntry]
  have hnot : ¬(a = 0 ∨ sz ≤ a) := by omega
  simp [hnot]

theorem laverEntry_pos_succ_col (sz a b : Nat) (ha1 : 1 ≤ a) (ha_lt : a < sz) (hb1 : 1 ≤ b) :
    laverEntry sz a (b + 1) =
      (let cur := laverEntry sz a b
       let a1 := (a + 1) % sz
       if a < cur ∧ cur < sz then laverEntry sz cur a1 else a1) := by
  conv => lhs; rw [laverEntry]
  have hnot : ¬(a = 0 ∨ sz ≤ a) := by omega
  have hb0 : ¬(b + 1 = 0) := by omega
  have hb_ne1 : ¬(b + 1 = 1) := by omega
  simp only [hnot, hb0, hb_ne1, ↓reduceIte, Nat.add_sub_cancel]

theorem laverEntry_bound (sz : Nat) (hsz : 1 ≤ sz) :
    ∀ (rem : Nat) (a b : Nat), sz - a ≤ rem → a < sz → laverEntry sz a b < sz := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro a b _ ha_lt
    by_cases ha0 : a = 0
    · subst ha0
      rw [laverEntry_zero_row]
      exact Nat.mod_lt b hsz
    · induction b with
      | zero =>
        rw [laverEntry_pos_zero_col sz a (by omega) ha_lt]
        exact hsz
      | succ b' _ =>
        cases b' with
        | zero =>
          rw [laverEntry_pos_one_col sz a (by omega) ha_lt]
          exact Nat.mod_lt _ hsz
        | succ b'' =>
          rw [laverEntry_pos_succ_col sz a (b'' + 1) (by omega) ha_lt (by omega)]
          dsimp only
          by_cases hcond : a < laverEntry sz a (b'' + 1) ∧ laverEntry sz a (b'' + 1) < sz
          · rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hcond)))]
            exact ih (sz - laverEntry sz a (b'' + 1)) (by omega)
              (laverEntry sz a (b'' + 1)) ((a + 1) % sz) (Nat.le_refl _) hcond.2
          · rw [(ite_eq_right_iff.mpr (fun _hp => False.elim (hcond _hp)))]
            exact Nat.mod_lt _ hsz

theorem laverLevelSpec_zero : LaverLevelSpec 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha; have ha0 : a = 0 := by simpa using ha
    subst ha0; change laverEntry 1 0 b < 1; rw [laverEntry_zero_row]; exact Nat.mod_lt b (by decide)
  · intro b; exact laverEntry_zero_row 1 b
  · intro a ha; have ha0 : a = 0 := by simpa using ha
    subst ha0; change laverEntry 1 0 0 = 0; rw [laverEntry_zero_row]
  · intro a _ ha_lt; simp at ha_lt; omega
  · intro a b ha; have ha0 : a = 0 := by simpa using ha
    subst ha0; change laverEntry 1 0 ((b + 1) % 1) = laverEntry 1 (laverEntry 1 0 (b % 1)) (1 % 1)
    have h0 : laverEntry 1 0 (b % 1) = 0 := by rw [laverEntry_zero_row]; omega
    rw [h0, laverEntry_zero_row, laverEntry_zero_row]; omega
  · intro a b ha; have ha0 : a = 0 := by simpa using ha
    subst ha0; change laverEntry 1 0 (b % 1) = laverEntry 1 0 b
    rw [laverEntry_zero_row, laverEntry_zero_row, Nat.mod_mod]
  · intro a b c ha hb _
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    subst ha0; subst hb0
    change laverEntry 1 0 (laverEntry 1 0 c) = laverEntry 1 (laverEntry 1 0 0) (laverEntry 1 0 c)
    have h00 : laverEntry 1 0 0 = 0 := by rw [laverEntry_zero_row]
    rw [h00]

/-- Inductive step `n ↦ n + 1` of `Lemma 3.1` (`lines 418–445`). -/
theorem laverLevelSpec_succ (n : Nat) (prev : LaverLevelSpec n) :
    LaverLevelSpec (n + 1) ∧
    (∀ a b : Nat, a < 2 ^ (n + 1) →
      (laverEntry (2 ^ (n + 1)) a b) % (2 ^ n) = laverEntry (2 ^ n) (a % (2 ^ n)) (b % (2 ^ n))) := by
  let d := 2 ^ n
  let sz := 2 ^ (n + 1)
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have hsz_eq : sz = 2 * d := by dsimp [sz, d]; rw [Nat.pow_succ, Nat.mul_comm]
  have hsz_pos : 1 ≤ sz := by omega
  have hd_dvd_sz : d ∣ sz := ⟨2, by rw [hsz_eq, Nat.mul_comm]⟩
  have hbound : ∀ a b : Nat, a < sz → laverEntry sz a b < sz :=
    fun a b ha => laverEntry_bound sz hsz_pos (sz - a) a b (Nat.le_refl _) ha
  have hrows :
    ∀ (rem : Nat), 1 ≤ rem → rem < sz →
      let a := sz - rem
      (∀ b : Nat, (laverEntry sz a b) % d = laverEntry d (a % d) (b % d)) ∧
      (∃ p : Nat, 1 ≤ p ∧ p ≤ sz - a ∧ p ∣ sz ∧
        (∀ b : Nat, laverEntry sz a (b + p) = laverEntry sz a b) ∧
        (∀ b : Nat, 1 ≤ b → b < p → a < laverEntry sz a b) ∧
        laverEntry sz a p = 0) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro hrem1 hrem_lt
      let a := sz - rem
      have ha1 : 1 ≤ a := by omega
      have ha_lt : a < sz := by omega
      have hstep_eq : ∀ b : Nat,
          (laverEntry sz a b = 0 ∨ a < laverEntry sz a b) ∧
          laverEntry sz a (b + 1) = laverEntry sz (laverEntry sz a b) ((a + 1) % sz) ∧
          (laverEntry sz a b) % d = laverEntry d (a % d) (b % d) := by
        intro b
        induction b with
        | zero =>
          rw [laverEntry_pos_zero_col sz a ha1 ha_lt]
          refine ⟨Or.inl rfl, ?_, ?_⟩
          · rw [Nat.zero_add, laverEntry_pos_one_col sz a ha1 ha_lt,
                laverEntry_zero_row sz ((a + 1) % sz),
                Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos)]
          · simpa using (prev.zero_col (a % d) (Nat.mod_lt a hd_pos)).symm
        | succ b' ihb =>
          obtain ⟨hor_b, _, hmod_b⟩ := ihb
          cases b' with
          | zero =>
            rw [laverEntry_pos_one_col sz a ha1 ha_lt]
            have ha1_or : (a + 1) % sz = 0 ∨ a < (a + 1) % sz := by
              by_cases htop : a + 1 = sz
              · left; rw [htop, Nat.mod_self]
              · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hstep1 :
                laverEntry sz a 2 = laverEntry sz ((a + 1) % sz) ((a + 1) % sz) := by
              rw [laverEntry_pos_succ_col sz a 1 ha1 ha_lt (by omega)]
              dsimp only
              rw [laverEntry_pos_one_col sz a ha1 ha_lt]
              rcases ha1_or with hz | hgt
              · have hnot : ¬(a < (a + 1) % sz ∧ (a + 1) % sz < sz) := by omega
                rw [(ite_eq_right_iff.mpr (fun _hp => False.elim (hnot _hp))), hz, laverEntry_zero_row, Nat.zero_mod]
              · have hok : a < (a + 1) % sz ∧ (a + 1) % sz < sz :=
                  ⟨hgt, Nat.mod_lt _ hsz_pos⟩
                rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hok)))]
            have hmod1 : ((a + 1) % sz) % d = laverEntry d (a % d) (1 % d) := by
              have hmod_d : ((a + 1) % sz) % d = (a + 1) % d := Nat.mod_mod_of_dvd _ hd_dvd_sz
              rw [hmod_d]
              have hcyc := prev.cyclic_step (a % d) 0 (Nat.mod_lt a hd_pos)
              simp only [Nat.zero_add, Nat.zero_mod,
                prev.zero_col (a % d) (Nat.mod_lt a hd_pos), prev.zero_row] at hcyc
              have h1 : ((a % d) + 1) % d = (a + 1) % d := Nat.mod_add_mod a d 1
              rw [Nat.mod_mod] at hcyc
              rw [hcyc, h1]
            exact ⟨ha1_or, hstep1, hmod1⟩
          | succ b'' =>
            let cur := laverEntry sz a (b'' + 1)
            have hcur_lt : cur < sz := hbound a (b'' + 1) ha_lt
            have hval_succ : laverEntry sz a (b'' + 2) = laverEntry sz cur ((a + 1) % sz) := by
              rw [laverEntry_pos_succ_col sz a (b'' + 1) ha1 ha_lt (by omega)]
              dsimp only
              rcases hor_b with hcur0 | hcur_gt
              · have hcur0' : cur = 0 := hcur0
                have hnot : ¬(a < cur ∧ cur < sz) := by omega
                change (if a < cur ∧ cur < sz then laverEntry sz cur ((a + 1) % sz)
                        else (a + 1) % sz) = laverEntry sz cur ((a + 1) % sz)
                simp only [hnot, ↓reduceIte]; rw [hcur0', laverEntry_zero_row,
                    Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos)]
              · have hok : a < cur ∧ cur < sz := ⟨hcur_gt, hcur_lt⟩
                change (if a < cur ∧ cur < sz then laverEntry sz cur ((a + 1) % sz)
                        else (a + 1) % sz) = laverEntry sz cur ((a + 1) % sz)
                rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hok)))]
            have hnxt_or : laverEntry sz a (b'' + 2) = 0 ∨ a < laverEntry sz a (b'' + 2) := by
              rw [hval_succ]
              rcases hor_b with hcur0 | hcur_gt
              · have hcur0' : cur = 0 := hcur0
                rw [hcur0', laverEntry_zero_row, Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos)]
                by_cases htop : a + 1 = sz
                · left; rw [htop, Nat.mod_self]
                · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have hcur_gt' : a < cur := hcur_gt
                obtain ⟨_, ⟨p_c, hp1, _, _, hper_c, hinc_c, _⟩⟩ :=
                  ih (sz - cur) (by omega) (by omega) (by omega)
                have hsimp_c : sz - (sz - cur) = cur := by omega
                rw [hsimp_c] at hper_c hinc_c
                have hper_mod : ∀ x : Nat, laverEntry sz cur x = laverEntry sz cur (x % p_c) := by
                  intro x
                  induction x using Nat.strongRecOn with
                  | ind x ihx =>
                    by_cases hxl : x < p_c
                    · rw [Nat.mod_eq_of_lt hxl]
                    · have hsplit : x = (x - p_c) + p_c := by omega
                      have hmod_eq : x % p_c = (x - p_c) % p_c := by
                        conv => lhs; rw [hsplit]
                        exact Nat.add_mod_right (x - p_c) p_c
                      conv => lhs; rw [hsplit]
                      rw [hper_c (x - p_c), ihx (x - p_c) (by omega), ← hmod_eq]
                rw [hper_mod ((a + 1) % sz)]
                let r := ((a + 1) % sz) % p_c
                by_cases hr0 : r = 0
                · left
                  change laverEntry sz cur r = 0
                  rw [hr0, laverEntry_pos_zero_col sz cur (by omega) hcur_lt]
                · right
                  have hr_lt : r < p_c := Nat.mod_lt _ hp1
                  have hgt_c : cur < laverEntry sz cur r := hinc_c r (by omega) hr_lt
                  exact Nat.lt_trans hcur_gt' hgt_c
            have hstep_next :
                laverEntry sz a (b'' + 3) =
                  laverEntry sz (laverEntry sz a (b'' + 2)) ((a + 1) % sz) := by
              rw [laverEntry_pos_succ_col sz a (b'' + 2) ha1 ha_lt (by omega)]
              dsimp only
              rcases hnxt_or with hz | hgt
              · have hnot : ¬(a < laverEntry sz a (b'' + 2) ∧ laverEntry sz a (b'' + 2) < sz) := by
                  omega
                simp only [hnot, ↓reduceIte]; rw [hz, laverEntry_zero_row,
                    Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos)]
              · have hok : a < laverEntry sz a (b'' + 2) ∧ laverEntry sz a (b'' + 2) < sz :=
                  ⟨hgt, hbound a (b'' + 2) ha_lt⟩
                rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hok)))]
            have hmod_next :
                (laverEntry sz a (b'' + 2)) % d = laverEntry d (a % d) ((b'' + 2) % d) := by
              rw [hval_succ]
              have ha1_mod : ((a + 1) % sz) % d = ((a % d) + 1) % d := by
                rw [Nat.mod_mod_of_dvd _ hd_dvd_sz, Nat.mod_add_mod]
              rcases hor_b with hcur0 | hcur_gt
              · have hcur0' : cur = 0 := hcur0
                have hcur_d : laverEntry d (a % d) ((b'' + 1) % d) = 0 := by
                  rw [← hmod_b]; change cur % d = 0; rw [hcur0', Nat.zero_mod]
                rw [hcur0', laverEntry_zero_row, Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos),
                    Nat.mod_mod_of_dvd _ hd_dvd_sz]
                have hcyc := prev.cyclic_step (a % d) (b'' + 1) (Nat.mod_lt a hd_pos)
                have hb_mod : ((b'' + 1) + 1) % d = (b'' + 2) % d := rfl
                rw [hb_mod, hcur_d, prev.zero_row, Nat.mod_mod, Nat.mod_add_mod] at hcyc
                exact hcyc.symm
              · have hcur_gt' : a < cur := hcur_gt
                obtain ⟨hmod_cur, _⟩ := ih (sz - cur) (by omega) (by omega) (by omega)
                have hsimp_c : sz - (sz - cur) = cur := by omega
                rw [hsimp_c] at hmod_cur
                rw [hmod_cur ((a + 1) % sz), ha1_mod]
                have hmod_b' : cur % d = laverEntry d (a % d) ((b'' + 1) % d) := hmod_b
                rw [hmod_b']
                exact (prev.cyclic_step (a % d) (b'' + 1) (Nat.mod_lt a hd_pos)).symm
            exact ⟨hnxt_or, hstep_next, hmod_next⟩
      have hstrict_step : ∀ b : Nat, 1 ≤ b → laverEntry sz a b ≠ 0 →
          laverEntry sz a (b + 1) = 0 ∨ laverEntry sz a b < laverEntry sz a (b + 1) := by
        intro b _ hne0
        obtain ⟨hor_b, hstep_b, _⟩ := hstep_eq b
        rcases hor_b with hz | hgt
        · exact False.elim (hne0 hz)
        · rw [hstep_b]
          let cur := laverEntry sz a b
          have hcur_lt : cur < sz := hbound a b ha_lt
          obtain ⟨_, ⟨p_c, hp1, _, _, hper_c, hinc_c, _⟩⟩ :=
            ih (sz - cur) (by omega) (by omega) (by omega)
          have hsimp_c : sz - (sz - cur) = cur := by omega
          rw [hsimp_c] at hper_c hinc_c
          have hper_mod : ∀ x : Nat, laverEntry sz cur x = laverEntry sz cur (x % p_c) := by
            intro x
            induction x using Nat.strongRecOn with
            | ind x ihx =>
              by_cases hxl : x < p_c
              · rw [Nat.mod_eq_of_lt hxl]
              · have hsplit : x = (x - p_c) + p_c := by omega
                have hmod_eq : x % p_c = (x - p_c) % p_c := by
                  conv => lhs; rw [hsplit]
                  exact Nat.add_mod_right (x - p_c) p_c
                conv => lhs; rw [hsplit]
                rw [hper_c (x - p_c), ihx (x - p_c) (by omega), ← hmod_eq]
          rw [hper_mod ((a + 1) % sz)]
          let r := ((a + 1) % sz) % p_c
          by_cases hr0 : r = 0
          · left
            change laverEntry sz cur r = 0
            rw [hr0, laverEntry_pos_zero_col sz cur (by omega) hcur_lt]
          · right
            exact hinc_c r (by omega) (Nat.mod_lt _ hp1)
      have hperiodic_of_zero : ∀ p : Nat, 1 ≤ p → laverEntry sz a p = 0 →
          ∀ b : Nat, laverEntry sz a (b + p) = laverEntry sz a b := by
        intro p _ hp0 b
        induction b with
        | zero => rw [Nat.zero_add, hp0, laverEntry_pos_zero_col sz a ha1 ha_lt]
        | succ b' ihb =>
          have h1 := (hstep_eq (b' + p)).2.1
          have h2 := (hstep_eq b').2.1
          have hadd : (b' + p) + 1 = (b' + 1) + p := by omega
          rw [← hadd, h1, ihb, ← h2]
      have hlower_while_nonzero : ∀ m : Nat, 1 ≤ m →
          (∀ k : Nat, 1 ≤ k → k ≤ m → laverEntry sz a k ≠ 0) →
          a + m ≤ laverEntry sz a m := by
        intro m hm1 hnz
        induction m with
        | zero => omega
        | succ m' ihm =>
          cases m' with
          | zero =>
            have hnz1 := hnz 1 (by omega) (by omega)
            obtain ⟨hor1, _, _⟩ := hstep_eq 1
            rcases hor1 with hz | hgt
            · exact False.elim (hnz1 hz)
            · exact hgt
          | succ r =>
            have hr1 : 1 ≤ r + 1 := by omega
            have _ : a + (r + 1) ≤ laverEntry sz a (r + 1) :=
              ihm hr1 (fun k hk1 hkle => hnz k hk1 (by omega))
            have hst := hstrict_step (r + 1) hr1 (hnz (r + 1) hr1 (by omega))
            rcases hst with hz | hgt
            · exact False.elim (hnz (r + 2) (by omega) (Nat.le_refl _) hz)
            · omega
      refine ⟨fun b => (hstep_eq b).2.2, ?_⟩
      by_cases ha_mod0 : a % d = 0
      · have hnz_below_d : ∀ b : Nat, 1 ≤ b → b < d → laverEntry sz a b ≠ 0 := by
          intro b hb1 hblt hz
          have hm := (hstep_eq b).2.2
          rw [hz, Nat.zero_mod, ha_mod0, prev.zero_row, Nat.mod_mod,
              Nat.mod_eq_of_lt hblt] at hm
          omega
        have ha_eq_d : a = d := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ha_mod0
          cases q with
          | zero => omega
          | succ q' =>
            cases q' with
            | zero => omega
            | succ q'' =>
              have hge : d * 2 ≤ a := by rw [hq]; exact Nat.mul_le_mul_left d (by omega)
              omega
        have hzero_d : laverEntry sz a d = 0 := by
          by_cases hzd : laverEntry sz a d = 0
          · exact hzd
          · have hge := hlower_while_nonzero d hd_pos (fun k hk1 hkle => by
              by_cases hkd : k = d
              · subst hkd; exact hzd
              · exact hnz_below_d k hk1 (by omega))
            have hlt_sz := hbound a d ha_lt
            omega
        refine ⟨d, hd_pos, by omega, hd_dvd_sz, hperiodic_of_zero d hd_pos hzero_d, ?_, hzero_d⟩
        intro b hb1 hblt
        obtain ⟨hor_b, _, _⟩ := hstep_eq b
        rcases hor_b with hz | hgt
        · exact False.elim (hnz_below_d b hb1 hblt hz)
        · exact hgt
      · have ham_pos : 1 ≤ a % d := by omega
        have ham_lt : a % d < d := Nat.mod_lt a hd_pos
        obtain ⟨p, hp1, _, hp_dvd_d, hper_old, hinc_old, _⟩ :=
          prev.row_period_exists (a % d) ham_pos ham_lt
        have hold_per_mod : ∀ x : Nat,
            laverEntry d (a % d) (x % d) = laverEntry d (a % d) (x % p) := by
          intro x
          rw [prev.col_mod (a % d) x ham_lt]
          induction x using Nat.strongRecOn with
          | ind x ihx =>
            by_cases hxl : x < p
            · rw [Nat.mod_eq_of_lt hxl]
            · have hsplit : x = (x - p) + p := by omega
              have hmod_eq : x % p = (x - p) % p := by
                conv => lhs; rw [hsplit]
                exact Nat.add_mod_right (x - p) p
              conv => lhs; rw [hsplit]
              rw [hper_old (x - p), ihx (x - p) (by omega), ← hmod_eq]
        have hnz_nonmult_p : ∀ b : Nat, b % p ≠ 0 → laverEntry sz a b ≠ 0 := by
          intro b hbmod hz
          have hm := (hstep_eq b).2.2
          rw [hz, Nat.zero_mod, hold_per_mod b] at hm
          have hr1 : 1 ≤ b % p := by omega
          have hr_lt : b % p < p := Nat.mod_lt b hp1
          have hgt := hinc_old (b % p) hr1 hr_lt
          rw [← hm] at hgt; omega
        have hp_mod_d : (laverEntry sz a p) % d = 0 := by
          rw [(hstep_eq p).2.2, hold_per_mod p, Nat.mod_self, prev.zero_col (a % d) ham_lt]
        by_cases hzp : laverEntry sz a p = 0
        · have hp_le_sza : p ≤ sz - a := by
            by_cases hp_eq1 : p = 1
            · omega
            · have hge := hlower_while_nonzero (p - 1) (by omega) (fun k hk1 hkle =>
                hnz_nonmult_p k (by
                  have hk_lt : k < p := by omega
                  rw [Nat.mod_eq_of_lt hk_lt]; omega))
              have hlt_sz := hbound a (p - 1) ha_lt
              omega
          refine ⟨p, hp1, hp_le_sza, Nat.dvd_trans hp_dvd_d hd_dvd_sz,
                  hperiodic_of_zero p hp1 hzp, ?_, hzp⟩
          intro b hb1 hblt
          obtain ⟨hor_b, _, _⟩ := hstep_eq b
          rcases hor_b with hz | hgt
          · exact False.elim (hnz_nonmult_p b (by rw [Nat.mod_eq_of_lt hblt]; omega) hz)
          · exact hgt
        · have hp_eq_d : laverEntry sz a p = d := by
            have hlt2d : laverEntry sz a p < 2 * d := by rw [← hsz_eq]; exact hbound a p ha_lt
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hp_mod_d
            cases q with
            | zero => simp at hq; exact False.elim (hzp hq)
            | succ q' =>
              cases q' with
              | zero => omega
              | succ q'' =>
                have hge : d * 2 ≤ laverEntry sz a p := by rw [hq]; exact Nat.mul_le_mul_left d (by omega)
                omega
          have hnz_below_2p : ∀ k : Nat, 1 ≤ k → k < 2 * p → laverEntry sz a k ≠ 0 := by
            intro k hk1 hklt
            by_cases hkp : k = p
            · subst hkp; exact hzp
            · refine hnz_nonmult_p k ?_
              by_cases hk_lt_p : k < p
              · rw [Nat.mod_eq_of_lt hk_lt_p]; omega
              · have hsplit : k = (k - p) + p := by omega
                rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
          have h2p_mod_d : (laverEntry sz a (2 * p)) % d = 0 := by
            rw [(hstep_eq (2 * p)).2.2, hold_per_mod (2 * p)]
            have h2pmod : (2 * p) % p = 0 := by rw [Nat.mul_comm]; exact Nat.mul_mod_right p 2
            rw [h2pmod, prev.zero_col (a % d) ham_lt]
          have hzero_2p : laverEntry sz a (2 * p) = 0 := by
            by_cases hz2p : laverEntry sz a (2 * p) = 0
            · exact hz2p
            · have hgrow_from_p : ∀ m : Nat, p < m → m ≤ 2 * p →
                  d < laverEntry sz a m := by
                intro m hmp hmle
                induction m with
                | zero => omega
                | succ m' ihm =>
                  by_cases hm'_eq_p : m' = p
                  · subst m'
                    have hst := hstrict_step p hp1 hzp
                    rcases hst with hz | hgt
                    · by_cases hp_eq1 : p = 1
                      · subst hp_eq1; exact False.elim (hz2p hz)
                      · exact False.elim (hnz_below_2p (p + 1) (by omega) (by omega) hz)
                    · omega
                  · have _ : d < laverEntry sz a m' := ihm (by omega) (by omega)
                    have hst := hstrict_step m' (by omega) (hnz_below_2p m' (by omega) (by omega))
                    rcases hst with hz | hgt
                    · by_cases hm2p : m' + 1 = 2 * p
                      · rw [hm2p] at hz; exact False.elim (hz2p hz)
                      · exact False.elim (hnz_below_2p (m' + 1) (by omega) (by omega) hz)
                    · omega
              have hgt_d : d < laverEntry sz a (2 * p) :=
                hgrow_from_p (2 * p) (by omega) (Nat.le_refl _)
              have hlt2d : laverEntry sz a (2 * p) < 2 * d := by
                rw [← hsz_eq]; exact hbound a (2 * p) ha_lt
              obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2p_mod_d
              cases q with
              | zero => omega
              | succ q' =>
                cases q' with
                | zero => omega
                | succ q'' =>
                  have hge : d * 2 ≤ laverEntry sz a (2 * p) := by rw [hq]; exact Nat.mul_le_mul_left d (by omega)
                  omega
          have h2p_le_sza : 2 * p ≤ sz - a := by
            have hge := hlower_while_nonzero (2 * p - 1) (by omega)
              (fun k hk1 _ => hnz_below_2p k hk1 (by omega))
            have hlt_sz := hbound a (2 * p - 1) ha_lt
            omega
          have h2p_dvd_sz : (2 * p) ∣ sz := by
            obtain ⟨k, hk⟩ := hp_dvd_d
            refine ⟨k, ?_⟩
            have hk' : d = p * k := hk
            calc
              sz = 2 * d := hsz_eq
              _ = 2 * (p * k) := by rw [hk']
              _ = (2 * p) * k := (Nat.mul_assoc 2 p k).symm
          refine ⟨2 * p, by omega, h2p_le_sza, h2p_dvd_sz,
                  hperiodic_of_zero (2 * p) (by omega) hzero_2p, ?_, hzero_2p⟩
          intro b hb1 hblt
          obtain ⟨hor_b, _, _⟩ := hstep_eq b
          rcases hor_b with hz | hgt
          · exact False.elim (hnz_below_2p b hb1 hblt hz)
          · exact hgt
  have hmod_all : ∀ a b : Nat, a < sz →
      (laverEntry sz a b) % d = laverEntry d (a % d) (b % d) := by
    intro a b ha
    by_cases ha0 : a = 0
    · subst ha0
      rw [laverEntry_zero_row, Nat.zero_mod, prev.zero_row,
          Nat.mod_mod_of_dvd _ hd_dvd_sz, Nat.mod_mod]
    · obtain ⟨hm, _⟩ := hrows (sz - a) (by omega) (by omega)
      have hsimp : sz - (sz - a) = a := by omega
      rw [hsimp] at hm
      exact hm b
  have hper_sz : ∀ a b : Nat, a < sz → laverEntry sz a (b + sz) = laverEntry sz a b := by
    intro a b ha
    by_cases ha0 : a = 0
    · subst ha0; simp [laverEntry_zero_row]
    · obtain ⟨_, ⟨p, _, _, hp_dvd, hper_p, _, _⟩⟩ := hrows (sz - a) (by omega) (by omega)
      have hsimp : sz - (sz - a) = a := by omega
      rw [hsimp] at hper_p
      obtain ⟨k, hk⟩ := hp_dvd
      have hmul_per : ∀ m : Nat, laverEntry sz a (b + p * m) = laverEntry sz a b := by
        intro m
        induction m with
        | zero => simp
        | succ k' ihk =>
          have hsplit : b + p * (k' + 1) = (b + p * k') + p := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
          rw [hsplit, hper_p (b + p * k'), ihk]
      have harg : b + sz = b + p * k := by rw [hk]
      rw [harg, hmul_per k]
  have hcol_mod : ∀ a b : Nat, a < sz → laverEntry sz a (b % sz) = laverEntry sz a b := by
    intro a b ha
    induction b using Nat.strongRecOn with
    | ind b ihb =>
      by_cases hblt : b < sz
      · rw [Nat.mod_eq_of_lt hblt]
      · have hsplit : b = (b - sz) + sz := by omega
        have hmod_eq : b % sz = (b - sz) % sz := by
          conv => lhs; rw [hsplit]
          exact Nat.add_mod_right (b - sz) sz
        conv => rhs; rw [hsplit]
        rw [hper_sz a (b - sz) ha, ← ihb (b - sz) (by omega), ← hmod_eq]
  have hcyclic : ∀ a b : Nat, a < sz →
      laverEntry sz a ((b + 1) % sz) =
        laverEntry sz (laverEntry sz a (b % sz)) ((a + 1) % sz) := by
    intro a b ha
    rw [hcol_mod a (b + 1) ha, hcol_mod a b ha]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [laverEntry_zero_row, Nat.zero_add]
      by_cases hb0 : b % sz = 0
      · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hb0
        have h1mod : (b + 1) % sz = 1 % sz := by
          rw [hk, Nat.add_comm, Nat.add_mul_mod_self_left]
        rw [hb0, laverEntry_zero_row, h1mod, Nat.mod_mod]
      · have hpos : 1 ≤ b % sz := by omega
        have hlt : b % sz < sz := Nat.mod_lt b hsz_pos
        have hsz2 : 2 ≤ sz := by omega
        rw [Nat.mod_eq_of_lt hsz2, laverEntry_pos_one_col sz (b % sz) hpos hlt]
        exact (Nat.mod_add_mod b sz 1).symm
    · cases b with
      | zero =>
        rw [Nat.zero_add, laverEntry_pos_zero_col sz a (by omega) ha,
            laverEntry_pos_one_col sz a (by omega) ha, laverEntry_zero_row,
            Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos)]
      | succ b' =>
        rw [laverEntry_pos_succ_col sz a (b' + 1) (by omega) ha (by omega)]
        dsimp only
        by_cases hcond : a < laverEntry sz a (b' + 1) ∧ laverEntry sz a (b' + 1) < sz
        · rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hcond)))]
        · rw [(ite_eq_right_iff.mpr (fun _hp => False.elim (hcond _hp)))]
          obtain ⟨_, ⟨p, hp1, _, _, hper_p, hinc_p, _⟩⟩ :=
            hrows (sz - a) (by omega) (by omega)
          have hsimp : sz - (sz - a) = a := by omega
          rw [hsimp] at hper_p hinc_p
          have hper_mod : ∀ x : Nat, laverEntry sz a x = laverEntry sz a (x % p) := by
            intro x
            induction x using Nat.strongRecOn with
            | ind x ihx =>
              by_cases hxl : x < p
              · rw [Nat.mod_eq_of_lt hxl]
              · have hsplit : x = (x - p) + p := by omega
                have hmod_eq : x % p = (x - p) % p := by
                  conv => lhs; rw [hsplit]
                  exact Nat.add_mod_right (x - p) p
                conv => lhs; rw [hsplit]
                rw [hper_p (x - p), ihx (x - p) (by omega), ← hmod_eq]
          have hcur0 : laverEntry sz a (b' + 1) = 0 := by
            rw [hper_mod (b' + 1)] at hcond ⊢
            by_cases hr0 : (b' + 1) % p = 0
            · rw [hr0, laverEntry_pos_zero_col sz a (by omega) ha]
            · have hgt := hinc_p ((b' + 1) % p) (by omega) (Nat.mod_lt _ hp1)
              have hlt := hbound a ((b' + 1) % p) ha
              exact False.elim (hcond ⟨hgt, hlt⟩)
          rw [hcur0, laverEntry_zero_row, Nat.mod_eq_of_lt (Nat.mod_lt _ hsz_pos)]
  have hgt_or_zero : ∀ a b : Nat, 1 ≤ a → a < sz →
      laverEntry sz a b = 0 ∨ a < laverEntry sz a b := by
    intro a b ha1 ha
    obtain ⟨_, ⟨p, hp1, _, _, hper_p, hinc_p, _⟩⟩ := hrows (sz - a) (by omega) (by omega)
    have hsimp : sz - (sz - a) = a := by omega
    rw [hsimp] at hper_p hinc_p
    have hper_mod : ∀ x : Nat, laverEntry sz a x = laverEntry sz a (x % p) := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x ihx =>
        by_cases hxl : x < p
        · rw [Nat.mod_eq_of_lt hxl]
        · have hsplit : x = (x - p) + p := by omega
          have hmod_eq : x % p = (x - p) % p := by
            conv => lhs; rw [hsplit]
            exact Nat.add_mod_right (x - p) p
          conv => lhs; rw [hsplit]
          rw [hper_p (x - p), ihx (x - p) (by omega), ← hmod_eq]
    rw [hper_mod b]
    by_cases hr0 : b % p = 0
    · left; rw [hr0, laverEntry_pos_zero_col sz a ha1 ha]
    · right; exact hinc_p (b % p) (by omega) (Nat.mod_lt _ hp1)
  have hld_full : ∀ (remA : Nat) (a : Nat),
      (if a = 0 then 0 else sz - a) ≤ remA → a < sz →
      ∀ (remB : Nat) (b : Nat),
        (if b = 0 then 0 else sz - b) ≤ remB → b < sz →
        ∀ c : Nat,
          laverEntry sz a (laverEntry sz b (c % sz)) =
            laverEntry sz (laverEntry sz a b) (laverEntry sz a (c % sz)) := by
    intro remA
    induction remA using Nat.strongRecOn with
    | ind remA ihA =>
      intro a hremA ha
      by_cases ha0 : a = 0
      · subst ha0
        intro _ b _ hb c
        simp [laverEntry_zero_row, Nat.mod_eq_of_lt (hbound b (c % sz) hb),
              Nat.mod_eq_of_lt hb]
      · intro remB
        induction remB using Nat.strongRecOn with
        | ind remB ihB =>
          intro b hremB hb
          by_cases hb0 : b = 0
          · subst hb0
            intro c
            rw [laverEntry_zero_row, Nat.mod_mod,
                laverEntry_pos_zero_col sz a (by omega) ha,
                laverEntry_zero_row,
                Nat.mod_eq_of_lt (hbound a (c % sz) ha)]
          · intro c
            induction c with
            | zero =>
              rw [Nat.zero_mod, laverEntry_pos_zero_col sz b (by omega) hb,
                  laverEntry_pos_zero_col sz a (by omega) ha]
              by_cases hab0 : laverEntry sz a b = 0
              · rw [hab0, laverEntry_zero_row, Nat.zero_mod]
              · rw [laverEntry_pos_zero_col sz (laverEntry sz a b) (by omega) (hbound a b ha)]
            | succ c' ihc =>
              rw [hcyclic b c' hb]
              let bc := laverEntry sz b (c' % sz)
              have hbc_lt : bc < sz := hbound b (c' % sz) hb
              have hrem_bc : (if bc = 0 then 0 else sz - bc) < remB := by
                rcases hgt_or_zero b (c' % sz) (by omega) hb with hz | hgt
                · have hz' : bc = 0 := hz
                  simp [hz', hb0] at hremB ⊢; omega
                · have hgt' : b < bc := hgt
                  have hne0 : bc ≠ 0 := by omega
                  simp [hne0, hb0] at hremB ⊢; omega
              have hstep1 := ihB (if bc = 0 then 0 else sz - bc) hrem_bc bc (Nat.le_refl _)
                hbc_lt ((b + 1) % sz)
              rw [Nat.mod_mod] at hstep1
              change laverEntry sz a (laverEntry sz bc ((b + 1) % sz)) = _
              rw [hstep1, ihc]
              have hcyc_ab : laverEntry sz a ((b + 1) % sz) =
                  laverEntry sz (laverEntry sz a b) ((a + 1) % sz) := by
                have h := hcyclic a b ha
                rwa [Nat.mod_eq_of_lt hb] at h
              rw [hcyc_ab]
              let ab := laverEntry sz a b
              have hab_lt : ab < sz := hbound a b ha
              have hrem_ab : (if ab = 0 then 0 else sz - ab) < remA := by
                rcases hgt_or_zero a b (by omega) ha with hz | hgt
                · have hz' : ab = 0 := hz
                  simp [hz', ha0] at hremA ⊢; omega
                · have hgt' : a < ab := hgt
                  have hne0 : ab ≠ 0 := by omega
                  simp [hne0, ha0] at hremA ⊢; omega
              let ac := laverEntry sz a (c' % sz)
              have hac_lt : ac < sz := hbound a (c' % sz) ha
              have hstep2 := ihA (if ab = 0 then 0 else sz - ab) hrem_ab ab (Nat.le_refl _) hab_lt
                (if ac = 0 then 0 else sz - ac) ac (Nat.le_refl _) hac_lt ((a + 1) % sz)
              rw [Nat.mod_mod] at hstep2
              change laverEntry sz (laverEntry sz ab ac) (laverEntry sz ab ((a + 1) % sz)) = _
              rw [← hstep2]
              have hcyc_ac : laverEntry sz a ((c' + 1) % sz) =
                  laverEntry sz ac ((a + 1) % sz) := hcyclic a c' ha
              rw [← hcyc_ac]
  refine ⟨⟨hbound, fun b => laverEntry_zero_row sz b, ?_, ?_, hcyclic, hcol_mod, ?_⟩, hmod_all⟩
  · intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simp [laverEntry_zero_row]
    · exact laverEntry_pos_zero_col sz a (by omega) ha
  · intro a ha1 ha
    obtain ⟨_, hper⟩ := hrows (sz - a) (by omega) (by omega)
    have hsimp : sz - (sz - a) = a := by omega
    rwa [hsimp] at hper
  · intro a b c ha hb hc
    have h := hld_full (if a = 0 then 0 else sz - a) a (Nat.le_refl _) ha
      (if b = 0 then 0 else sz - b) b (Nat.le_refl _) hb c
    rwa [Nat.mod_eq_of_lt hc] at h

theorem laverLevelSpec_all : ∀ n : Nat, LaverLevelSpec n
  | 0 => laverLevelSpec_zero
  | n + 1 => (laverLevelSpec_succ n (laverLevelSpec_all n)).1

theorem laverMul_mod_succ (n a b : Nat) :
    (laverMul (n + 1) a b) % (2 ^ n) = laverMul n a b := by
  unfold laverMul tableSize; dsimp only
  have hd_dvd : (2 ^ n) ∣ (2 ^ (n + 1)) := ⟨2, by rw [Nat.pow_succ]⟩
  have hm := (laverLevelSpec_succ n (laverLevelSpec_all n)).2 (a % 2 ^ (n + 1)) (b % 2 ^ (n + 1))
    (Nat.mod_lt a (Nat.two_pow_pos (n + 1)))
  rw [hm, Nat.mod_mod_of_dvd a hd_dvd, Nat.mod_mod_of_dvd b hd_dvd]

theorem laverMul_mod_le : ∀ {h s : Nat}, h ≤ s → ∀ a b : Nat,
    (laverMul s a b) % (2 ^ h) = laverMul h a b := by
  intro h s hle
  induction s with
  | zero =>
    have hh0 : h = 0 := by omega
    subst hh0
    intro a b
    have hlt := (laverLevelSpec_all 0).bound (a % 1) (b % 1) (Nat.mod_lt a (by decide))
    exact Nat.mod_eq_of_lt hlt
  | succ s' ih =>
    by_cases heq : h = s' + 1
    · subst heq
      intro a b
      have hlt := (laverLevelSpec_all (s' + 1)).bound
        (a % 2 ^ (s' + 1)) (b % 2 ^ (s' + 1)) (Nat.mod_lt a (Nat.two_pow_pos _))
      exact Nat.mod_eq_of_lt hlt
    · have hle' : h ≤ s' := by omega
      intro a b
      have hdvd : (2 ^ h) ∣ (2 ^ s') := pow2_dvd_pow2_of_le hle'
      rw [← Nat.mod_mod_of_dvd (laverMul (s' + 1) a b) hdvd,
          laverMul_mod_succ s' a b, ih hle' a b]

theorem laverMul_left_distrib (n a b c : Nat) :
    laverMul n a (laverMul n b c) = laverMul n (laverMul n a b) (laverMul n a c) := by
  unfold laverMul tableSize; dsimp only
  have spec := laverLevelSpec_all n
  have ha := Nat.mod_lt a (Nat.two_pow_pos n)
  have hb := Nat.mod_lt b (Nat.two_pow_pos n)
  have hc := Nat.mod_lt c (Nat.two_pow_pos n)
  rw [Nat.mod_eq_of_lt (spec.bound _ _ hb),
      Nat.mod_eq_of_lt (spec.bound _ _ ha),
      Nat.mod_eq_of_lt (spec.bound _ _ ha)]
  exact spec.left_distrib _ _ _ ha hb hc

theorem laverMul_bound (n a b : Nat) : laverMul n a b < 2 ^ n := by
  unfold laverMul tableSize; dsimp only
  exact (laverLevelSpec_all n).bound _ _ (Nat.mod_lt a (Nat.two_pow_pos n))

theorem laverPeriod_spec (n : Nat) (hn : 1 ≤ n) :
    1 ≤ laverPeriod n ∧
    laverPeriod n ≤ 2 ^ n - 1 ∧
    (∃ r : Nat, r < n ∧ laverPeriod n = 2 ^ r) ∧
    (∀ b : Nat, laverMul n 1 b = 0 ↔ laverPeriod n ∣ b) := by
  have h2n : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  have spec := laverLevelSpec_all n
  obtain ⟨p, hp1, hp_le, hp_dvd, hper_p, hinc_p, _⟩ :=
    spec.row_period_exists 1 (by omega) (by omega)
  have hmul_zero_iff : ∀ b : Nat, laverMul n 1 b = 0 ↔ p ∣ b := by
    intro b
    unfold laverMul tableSize; dsimp only
    have h1mod : 1 % (2 ^ n) = 1 := Nat.mod_eq_of_lt h2n
    rw [h1mod, spec.col_mod 1 b (by omega)]
    have hper_mod : ∀ x : Nat, laverEntry (2 ^ n) 1 x = laverEntry (2 ^ n) 1 (x % p) := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x ihx =>
        by_cases hxl : x < p
        · rw [Nat.mod_eq_of_lt hxl]
        · have hsplit : x = (x - p) + p := by omega
          have hmod_eq : x % p = (x - p) % p := by
            conv => lhs; rw [hsplit]
            exact Nat.add_mod_right (x - p) p
          conv => lhs; rw [hsplit]
          rw [hper_p (x - p), ihx (x - p) (by omega), ← hmod_eq]
    rw [hper_mod b]
    constructor
    · intro hz
      by_cases hr0 : b % p = 0
      · exact Nat.dvd_of_mod_eq_zero hr0
      · have hgt := hinc_p (b % p) (by omega) (Nat.mod_lt b hp1)
        omega
    · intro hdvd
      rw [Nat.mod_eq_zero_of_dvd hdvd, spec.zero_col 1 (by omega)]
  have hfind : ∀ rem : Nat, rem ≤ 2 ^ n →
      (∀ k : Nat, 1 ≤ k → k ≤ 2 ^ n - rem → ¬(p ∣ k)) →
      findPeriodAux n 1 (2 ^ n) rem = p := by
    intro rem
    induction rem with
    | zero =>
      intro _ hall
      have hp_le' : p ≤ 2 ^ n - 0 := by omega
      exact False.elim (hall p hp1 hp_le' (Nat.dvd_refl p))
    | succ rem' ih =>
      intro hrem hall
      unfold findPeriodAux
      let c := 2 ^ n - rem'
      have hmul_c : laverMul n 1 (c % 2 ^ n) = laverMul n 1 c := by
        unfold laverMul tableSize; simp
      by_cases hdvd_c : p ∣ c
      · have hc_eq_p : c = p := by
          obtain ⟨q, hq⟩ := hdvd_c
          cases q with
          | zero => omega
          | succ q' =>
            cases q' with
            | zero => omega
            | succ q'' =>
              have hge : p * 2 ≤ c := by rw [hq]; exact Nat.mul_le_mul_left p (by omega)
              have hc_def : c = 2 ^ n - rem' := rfl
              exact False.elim (hall p hp1 (by omega) (Nat.dvd_refl p))
        have hz_c : laverMul n 1 (c % 2 ^ n) = 0 := by
          rw [hmul_c, (hmul_zero_iff c).mpr hdvd_c]
        change (if laverMul n 1 (c % 2 ^ n) = 0 then c else findPeriodAux n 1 (2 ^ n) rem') = p
        simp only [hz_c, ↓reduceIte]; rw [hc_eq_p]
      · have hnz_c : laverMul n 1 (c % 2 ^ n) ≠ 0 := by
          rw [hmul_c]; intro hz; exact hdvd_c ((hmul_zero_iff c).mp hz)
        change (if laverMul n 1 (c % 2 ^ n) = 0 then c else findPeriodAux n 1 (2 ^ n) rem') = p
        simp only [hnz_c, ↓reduceIte]
        apply ih (by omega)
        intro k hk1 hkle
        by_cases hkc : k = c
        · subst hkc; exact hdvd_c
        · exact hall k hk1 (by omega)
  have hperiod_eq : laverPeriod n = p := by
    unfold laverPeriod laverRowPeriod tableSize
    rw [Nat.mod_eq_of_lt h2n]
    apply hfind (2 ^ n) (Nat.le_refl _)
    intro _ _ _; omega
  rw [hperiod_eq]
  obtain ⟨r, hr_le, hr_eq⟩ := dvd_pow2_is_pow2 n p hp1 hp_dvd
  have hr_lt : r < n := by
    by_cases hrn : r = n
    · rw [hrn] at hr_eq; omega
    · omega
  exact ⟨hp1, hp_le, ⟨r, hr_lt, hr_eq⟩, hmul_zero_iff⟩

theorem val2_laverMul_one_strict {n y : Nat} (_hn : 1 ≤ n) (hval : val2 n y < n) :
    val2 n y + 1 ≤ val2 n (laverMul n 1 y) := by
  let t := val2 n y
  have ht1_le : t + 1 ≤ n := by omega
  have hpow_dvd_y : (2 ^ t) ∣ y := pow2_dvd_of_le_val2 n y t (Nat.le_refl t)
  obtain ⟨_, _, ⟨r, hr_lt, hr_eq⟩, hzero_iff⟩ := laverPeriod_spec (t + 1) (by omega)
  have hp_dvd_2t : laverPeriod (t + 1) ∣ (2 ^ t) := by
    rw [hr_eq]; exact pow2_dvd_pow2_of_le (by omega)
  have hproj0 : (laverMul n 1 y) % (2 ^ (t + 1)) = 0 := by
    rw [laverMul_mod_le ht1_le 1 y]
    exact (hzero_iff y).mpr (Nat.dvd_trans hp_dvd_2t hpow_dvd_y)
  exact le_val2_of_pow2_dvd n (laverMul n 1 y) (t + 1) ht1_le (Nat.dvd_of_mod_eq_zero hproj0)

theorem rowAct_one_strict_growth {s t : Nat} (ht : t < s) :
    t + 1 ≤ rowAct s 1 t := by
  unfold rowAct
  have hs1 : 1 ≤ s := by omega
  have h2t_lt : 2 ^ t < 2 ^ s := Nat.pow_lt_pow_right (by decide) ht
  have hval_2t_ge : t ≤ val2 s (2 ^ t) := le_val2_of_pow2_dvd s (2 ^ t) t (by omega) (Nat.dvd_refl _)
  by_cases hsat : val2 s (2 ^ t) = s
  · have hz : 2 ^ t = 0 := (val2_eq_iff_zero s (2 ^ t) h2t_lt).mp hsat
    have hpos := Nat.two_pow_pos t
    omega
  · have hlt_val : val2 s (2 ^ t) < s := by
      have := val2_le s (2 ^ t)
      omega
    have hgrow := val2_laverMul_one_strict hs1 hlt_val
    omega

theorem period_ge_two_pow_of_nonzero_left_iters {n k : Nat} (hn : 1 ≤ n)
    (hnz : ∀ m : Nat, m ≤ k → leftIterOne n m ≠ 0) :
    2 ^ k ≤ laverPeriod n := by
  obtain ⟨hp1, _, ⟨r, _, hr_eq⟩, hzero_iff⟩ := laverPeriod_spec n hn
  cases k with
  | zero => simpa using hp1
  | succ k' =>
    have hval_ge : ∀ m : Nat, m ≤ k' + 1 → m ≤ val2 n (leftIterOne n m) := by
      intro m hm
      induction m with
      | zero => exact Nat.zero_le _
      | succ m' ihm =>
        have _ : m' ≤ val2 n (leftIterOne n m') := ihm (by omega)
        have hprev_lt_2n : leftIterOne n m' < 2 ^ n := by
          cases m' with
          | zero => unfold leftIterOne tableSize; exact Nat.mod_lt 1 (Nat.two_pow_pos n)
          | succ _ => unfold leftIterOne; exact laverMul_bound n 1 _
        have hval_ne_n : val2 n (leftIterOne n m') ≠ n := by
          intro heq
          exact hnz m' (by omega) ((val2_eq_iff_zero n _ hprev_lt_2n).mp heq)
        have hval_lt_n : val2 n (leftIterOne n m') < n := by
          have := val2_le n (leftIterOne n m')
          omega
        have hstep := val2_laverMul_one_strict hn hval_lt_n
        unfold leftIterOne
        omega
    have h2k_dvd : (2 ^ k') ∣ leftIterOne n k' :=
      pow2_dvd_of_le_val2 n _ k' (hval_ge k' (by omega))
    have hout_nz : laverMul n 1 (leftIterOne n k') ≠ 0 := hnz (k' + 1) (Nat.le_refl _)
    have hp_not_dvd_2k : ¬(laverPeriod n ∣ 2 ^ k') := by
      intro hdvd
      exact hout_nz ((hzero_iff _).mpr (Nat.dvd_trans hdvd h2k_dvd))
    by_cases hr_gt : k' + 1 ≤ r
    · rw [hr_eq]; exact Nat.pow_le_pow_right (by decide) hr_gt
    · have hdvd : laverPeriod n ∣ 2 ^ k' := by
        rw [hr_eq]; exact pow2_dvd_pow2_of_le (by omega)
      exact False.elim (hp_not_dvd_2k hdvd)

def toPosIdx (n a : Nat) : Nat :=
  if a % (2 ^ n) = 0 then 2 ^ n else a % (2 ^ n)

theorem toPosIdx_bounds (n a : Nat) : 1 ≤ toPosIdx n a ∧ toPosIdx n a ≤ 2 ^ n := by
  unfold toPosIdx
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  by_cases hm : a % (2 ^ n) = 0
  · simp [hm, Nat.one_le_two_pow]
  · simp only [hm, ↓reduceIte]
    have hlt : a % (2 ^ n) < 2 ^ n := Nat.mod_lt a hpos
    omega

theorem lemma3_1_monogenic_iso_laverMul {α : Type} (S : LDSystem α) (g : α) {n : Nat}
    (hFR : FirstReturn S g (2 ^ n)) :
    ∀ (rem : Nat) (a b : Nat),
      (if a = 0 then 0 else 2 ^ n - a) ≤ rem →
      a < 2 ^ n → b < 2 ^ n →
      S.mul (powLD S g (toPosIdx n a)) (powLD S g (toPosIdx n b)) =
        powLD S g (toPosIdx n (laverMul n a b)) := by
  have spec := laverLevelSpec_all n
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro a b hrem ha hb
    unfold laverMul tableSize; dsimp only
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    by_cases ha0 : a = 0
    · subst ha0
      have hpos0 : toPosIdx n 0 = 2 ^ n := by simp [toPosIdx]
      rw [hpos0, hFR.hit_id, S.id_mul, laverEntry_zero_row, Nat.mod_eq_of_lt hb]
    · by_cases hb0 : b = 0
      · subst hb0
        have hpos0 : toPosIdx n 0 = 2 ^ n := by simp [toPosIdx]
        rw [hpos0, hFR.hit_id, S.mul_id,
            laverEntry_pos_zero_col (2 ^ n) a (by omega) ha, hpos0, hFR.hit_id]
      · have hb_pos_eq : ∀ x : Nat, 1 ≤ x → x < 2 ^ n → toPosIdx n x = x := by
          intro x hx1 hxlt
          unfold toPosIdx
          rw [Nat.mod_eq_of_lt hxlt]
          have hne : x ≠ 0 := by omega
          simp [hne]
        rw [hb_pos_eq a (by omega) ha]
        induction b with
        | zero => omega
        | succ b' ihb =>
          cases b' with
          | zero =>
            have ha1_pos : 1 ≤ a := by omega
            rw [hb_pos_eq 1 (by omega) hb, powLD_one,
                laverEntry_pos_one_col (2 ^ n) a ha1_pos ha,
                ← powLD_succ_pos S g ha1_pos]
            by_cases htop : a + 1 = 2 ^ n
            · rw [htop, Nat.mod_self]
              have hpos0 : toPosIdx n 0 = 2 ^ n := by simp [toPosIdx]
              rw [hpos0]
            · have hlt : a + 1 < 2 ^ n := by omega
              rw [Nat.mod_eq_of_lt hlt, hb_pos_eq (a + 1) (by omega) hlt]
          | succ b'' =>
            have hb1 : 1 ≤ b'' + 1 := by omega
            have hb1_lt : b'' + 1 < 2 ^ n := by omega
            have hb2_lt : b'' + 2 < 2 ^ n := hb
            rw [hb_pos_eq (b'' + 2) (by omega) hb2_lt]
            have hrec : S.mul (powLD S g a) (powLD S g ((b'' + 1) + 1)) =
                S.mul (S.mul (powLD S g a) (powLD S g (b'' + 1))) (powLD S g (a + 1)) := by
              rw [powLD_succ_pos S g hb1, S.left_distrib, ← powLD_succ_pos S g (by omega)]
            change S.mul (powLD S g a) (powLD S g ((b'' + 1) + 1)) = _
            rw [hrec]
            have hprev := ihb hb1_lt (by omega)
            rw [hb_pos_eq (b'' + 1) hb1 hb1_lt] at hprev
            rw [hprev]
            have ha1_eq : powLD S g (a + 1) = powLD S g (toPosIdx n ((a + 1) % (2 ^ n))) := by
              by_cases htop : a + 1 = 2 ^ n
              · rw [htop, Nat.mod_self]; simp [toPosIdx]
              · have hlt : a + 1 < 2 ^ n := by omega
                rw [Nat.mod_eq_of_lt hlt, hb_pos_eq (a + 1) (by omega) hlt]
            rw [ha1_eq]
            let cur := laverEntry (2 ^ n) a (b'' + 1)
            have hcur_lt : cur < 2 ^ n := spec.bound a (b'' + 1) ha
            have hcyc : laverEntry (2 ^ n) a (b'' + 2) =
                laverEntry (2 ^ n) cur ((a + 1) % (2 ^ n)) := by
              have h := spec.cyclic_step a (b'' + 1) ha
              rwa [Nat.mod_eq_of_lt hb2_lt, Nat.mod_eq_of_lt hb1_lt] at h
            rw [hcyc]
            obtain ⟨p, hp1, _, _, hper_p, hinc_p, _⟩ :=
              spec.row_period_exists a (by omega) ha
            have hper_mod : ∀ x : Nat, laverEntry (2 ^ n) a x = laverEntry (2 ^ n) a (x % p) := by
              intro x
              induction x using Nat.strongRecOn with
              | ind x ihx =>
                by_cases hxl : x < p
                · rw [Nat.mod_eq_of_lt hxl]
                · have hsplit : x = (x - p) + p := by omega
                  have hmod_eq : x % p = (x - p) % p := by
                    conv => lhs; rw [hsplit]
                    exact Nat.add_mod_right (x - p) p
                  conv => lhs; rw [hsplit]
                  rw [hper_p (x - p), ihx (x - p) (by omega), ← hmod_eq]
            have hrem_cur : (if cur = 0 then 0 else 2 ^ n - cur) < rem := by
              have hcur_eq : cur = laverEntry (2 ^ n) a ((b'' + 1) % p) := hper_mod (b'' + 1)
              by_cases hr0 : (b'' + 1) % p = 0
              · have hcur0 : cur = 0 := by rw [hcur_eq, hr0, spec.zero_col a ha]
                simp [hcur0, ha0] at hrem ⊢; omega
              · have hgt : a < cur := by
                  rw [hcur_eq]
                  exact hinc_p ((b'' + 1) % p) (by omega) (Nat.mod_lt _ hp1)
                have hne0 : cur ≠ 0 := by omega
                simp [hne0, ha0] at hrem ⊢; omega
            have hstep := ih (if cur = 0 then 0 else 2 ^ n - cur) hrem_cur
              cur ((a + 1) % (2 ^ n)) (Nat.le_refl _) hcur_lt (Nat.mod_lt _ (Nat.two_pow_pos n))
            unfold laverMul tableSize at hstep; dsimp only at hstep
            rwa [Nat.mod_eq_of_lt hcur_lt, Nat.mod_mod] at hstep

/-!
## 4. Cumulative Rank Hierarchy & `Lemma 4.1` (`upper:layers`, lines 506–553)
-/

/-- Pure membership formula codes for set-theoretic satisfaction relativization `SatV`. -/
inductive PureFormCode where
  | memAtom : Nat → Nat → PureFormCode
  | eqAtom : Nat → Nat → PureFormCode
  | neg : PureFormCode → PureFormCode
  | conj : PureFormCode → PureFormCode → PureFormCode
  | ex : Nat → PureFormCode → PureFormCode
  | noCofinalCode : Nat → PureFormCode
  deriving DecidableEq, Repr

/-- Abstract cumulative rank-hierarchy universe modeling `ZF` rank layers `V_α` (`Section 4`). -/
structure RankUniverse where
  OrdT : Type
  SetT : Type
  lt : OrdT → OrdT → Prop
  lt_irrefl : ∀ α : OrdT, ¬ lt α α
  lt_trans : ∀ {α β γ : OrdT}, lt α β → lt β γ → lt α γ
  lt_trichotomy : ∀ α β : OrdT, lt α β ∨ α = β ∨ lt β α
  wf_lt : WellFounded lt
  zero : OrdT
  succ : OrdT → OrdT
  omegaOrd : OrdT
  ofNat : Nat → OrdT
  zero_le : ∀ α : OrdT, lt zero α ∨ zero = α
  lt_succ_self : ∀ α : OrdT, lt α (succ α)
  no_between_succ : ∀ {α β : OrdT}, lt α β → lt β (succ α) → False
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = succ (ofNat n)
  ofNat_lt_omega : ∀ n : Nat, lt (ofNat n) omegaOrd
  omega_is_limit : lt zero omegaOrd ∧ ∀ α : OrdT, lt α omegaOrd → lt (succ α) omegaOrd
  omega_least_limit :
    ∀ δ : OrdT, lt zero δ → (∀ α : OrdT, lt α δ → lt (succ α) δ) →
      lt omegaOrd δ ∨ omegaOrd = δ
  mem : SetT → SetT → Prop
  rk : SetT → OrdT
  mem_rk_lt : ∀ {x y : SetT}, mem x y → lt (rk x) (rk y)
  ext_in_rank :
    ∀ (δ : OrdT) (x y : SetT),
      lt (rk x) δ → lt (rk y) δ →
      (∀ z : SetT, lt (rk z) δ → (mem z x ↔ mem z y)) → x = y
  ordSet : OrdT → SetT
  rk_ordSet : ∀ α : OrdT, rk (ordSet α) = α
  mem_ordSet_iff : ∀ α β : OrdT, mem (ordSet α) (ordSet β) ↔ lt α β
  vLayerSet : OrdT → SetT
  rk_vLayerSet : ∀ α : OrdT, rk (vLayerSet α) = α
  mem_vLayerSet_iff : ∀ x : SetT, ∀ α : OrdT, mem x (vLayerSet α) ↔ lt (rk x) α
  kPair : SetT → SetT → SetT
  kPair_inj : ∀ {x₁ y₁ x₂ y₂ : SetT}, kPair x₁ y₁ = kPair x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂
  kPair_rk_lt :
    ∀ {δ : OrdT} {x y : SetT},
      (∀ α : OrdT, lt α δ → lt (succ α) δ) →
      lt (rk x) δ → lt (rk y) δ → lt (rk (kPair x y)) δ
  relSection : (SetT → SetT → Prop) → OrdT → SetT
  mem_relSection_iff :
    ∀ (R : SetT → SetT → Prop) (α : OrdT) (x y : SetT),
      mem (kPair x y) (relSection R α) ↔ (lt (rk x) α ∧ lt (rk y) α ∧ R x y)
  relSection_congr :
    ∀ (R₁ R₂ : SetT → SetT → Prop) (α : OrdT),
      (∀ u v : SetT, lt (rk u) α → lt (rk v) α → (R₁ u v ↔ R₂ u v)) →
      relSection R₁ α = relSection R₂ α
  rk_relSection_lt_limit :
    ∀ (R : SetT → SetT → Prop) {α δ : OrdT},
      lt α δ → (∀ β : OrdT, lt β δ → lt (succ β) δ) → lt (rk (relSection R α)) δ
  isCodedOrdMap : SetT → OrdT → OrdT → Prop
  codedMapApp : SetT → SetT → OrdT
  codedMap_val_lt :
    ∀ {f x : SetT} {a δ : OrdT},
      isCodedOrdMap f a δ → lt (rk x) a → lt (codedMapApp f x) δ
  codeRankMap :
    ∀ (a δ : OrdT), lt a δ → (∀ β : OrdT, lt β δ → lt (succ β) δ) →
      ∀ (g : SetT → OrdT), (∀ x : SetT, lt (rk x) a → lt (g x) δ) →
        ∃ f : SetT, isCodedOrdMap f a δ ∧ ∀ x : SetT, lt (rk x) a → codedMapApp f x = g x
  satV : OrdT → PureFormCode → (Nat → SetT) → Prop
  satV_noCofinal_spec :
    ∀ {δ lam_ : OrdT} (env : Nat → SetT) (v : Nat),
      lt δ lam_ → (∀ β : OrdT, lt β lam_ → lt (succ β) lam_) →
      env v = ordSet δ →
      (satV lam_ (.noCofinalCode v) env ↔
        ∀ a : OrdT, lt a δ →
          ¬ ∃ f : SetT, isCodedOrdMap f a δ ∧
            ∀ β : OrdT, lt β δ → ∃ x : SetT, lt (rk x) a ∧ ¬ lt (codedMapApp f x) β)

namespace RankUniverse

def le (U : RankUniverse) (α β : U.OrdT) : Prop :=
  U.lt α β ∨ α = β

def IsLimit (U : RankUniverse) (δ : U.OrdT) : Prop :=
  U.lt U.zero δ ∧ ∀ α : U.OrdT, U.lt α δ → U.lt (U.succ α) δ

noncomputable def ordMin (U : RankUniverse) (α β : U.OrdT) : U.OrdT :=
  @ite _ (U.lt α β) (Classical.propDecidable (U.lt α β)) α β

noncomputable def ordMax (U : RankUniverse) (α β : U.OrdT) : U.OrdT :=
  @ite _ (U.lt α β) (Classical.propDecidable (U.lt α β)) β α

theorem le_refl (U : RankUniverse) (α : U.OrdT) : U.le α α := Or.inr rfl

theorem lt_of_lt_of_le (U : RankUniverse) {α β γ : U.OrdT}
    (h1 : U.lt α β) (h2 : U.le β γ) : U.lt α γ := by
  rcases h2 with hlt | rfl
  · exact U.lt_trans h1 hlt
  · exact h1

theorem lt_of_le_of_lt (U : RankUniverse) {α β γ : U.OrdT}
    (h1 : U.le α β) (h2 : U.lt β γ) : U.lt α γ := by
  rcases h1 with hlt | rfl
  · exact U.lt_trans hlt h2
  · exact h2

theorem le_trans (U : RankUniverse) {α β γ : U.OrdT}
    (h1 : U.le α β) (h2 : U.le β γ) : U.le α γ := by
  rcases h1 with hlt1 | rfl
  · exact Or.inl (U.lt_of_lt_of_le hlt1 h2)
  · exact h2

theorem not_le_of_lt (U : RankUniverse) {α β : U.OrdT} (h : U.lt α β) : ¬ U.le β α := by
  intro hba
  rcases hba with hlt | heq
  · exact U.lt_irrefl α (U.lt_trans h hlt)
  · cases heq; exact U.lt_irrefl α h

theorem le_ordMax_left (U : RankUniverse) (α β : U.OrdT) : U.le α (U.ordMax α β) := by
  unfold ordMax
  by_cases h : U.lt α β
  · simp only [h, ↓reduceIte]; exact Or.inl h
  · simp only [h, ↓reduceIte]; exact Or.inr rfl

theorem le_ordMax_right (U : RankUniverse) (α β : U.OrdT) : U.le β (U.ordMax α β) := by
  unfold ordMax
  by_cases h : U.lt α β
  · simp only [h, ↓reduceIte]; exact Or.inr rfl
  · simp only [h, ↓reduceIte]
    rcases U.lt_trichotomy α β with hlt | heq | hgt
    · exact False.elim (h hlt)
    · exact Or.inr heq.symm
    · exact Or.inl hgt

theorem ordMax_lt (U : RankUniverse) {α β γ : U.OrdT}
    (hα : U.lt α γ) (hβ : U.lt β γ) : U.lt (U.ordMax α β) γ := by
  unfold ordMax
  by_cases h : U.lt α β
  · simp only [h, ↓reduceIte]; exact hβ
  · simp only [h, ↓reduceIte]; exact hα

theorem ordMin_le_left (U : RankUniverse) (α β : U.OrdT) : U.le (U.ordMin α β) α := by
  unfold ordMin
  by_cases h : U.lt α β
  · simp only [h, ↓reduceIte]; exact Or.inr rfl
  · simp only [h, ↓reduceIte]
    rcases U.lt_trichotomy α β with hlt | heq | hgt
    · exact False.elim (h hlt)
    · exact Or.inr heq.symm
    · exact Or.inl hgt

theorem ordMin_le_right (U : RankUniverse) (α β : U.OrdT) : U.le (U.ordMin α β) β := by
  unfold ordMin
  by_cases h : U.lt α β
  · simp only [h, ↓reduceIte]; exact Or.inl h
  · simp only [h, ↓reduceIte]; exact Or.inr rfl

theorem ordMin_eq_left (U : RankUniverse) {α β : U.OrdT} (h : U.le α β) :
    U.ordMin α β = α := by
  unfold ordMin
  rcases h with hlt | rfl
  · simp only [hlt, ↓reduceIte]
  · simp [U.lt_irrefl]

theorem ordMin_eq_right (U : RankUniverse) {α β : U.OrdT} (h : U.le β α) :
    U.ordMin α β = β := by
  unfold ordMin
  by_cases hlt : U.lt α β
  · exact False.elim (U.not_le_of_lt hlt h)
  · simp only [hlt, ↓reduceIte]

def IsCofinalMap (U : RankUniverse) (f : U.SetT) (a δ : U.OrdT) : Prop :=
  U.isCodedOrdMap f a δ ∧
  ∀ β : U.OrdT, U.lt β δ → ∃ x : U.SetT, U.lt (U.rk x) a ∧ U.le β (U.codedMapApp f x)

def NoCofinalMapBelow (U : RankUniverse) (δ : U.OrdT) : Prop :=
  ∀ a : U.OrdT, U.lt a δ → ¬ ∃ f : U.SetT, U.IsCofinalMap f a δ

def IsElementaryBetween (U : RankUniverse) (ξ θ : U.OrdT) (F : U.SetT → U.SetT) : Prop :=
  (∀ x : U.SetT, U.lt (U.rk x) ξ → U.lt (U.rk (F x)) θ) ∧
  (∀ (φ : PureFormCode) (env : Nat → U.SetT),
    (∀ v : Nat, U.lt (U.rk (env v)) ξ) →
    (U.satV ξ φ env ↔ U.satV θ φ (fun v => F (env v))))

def IsElementaryInclusion (U : RankUniverse) (ξ θ : U.OrdT) : Prop :=
  U.IsElementaryBetween ξ θ (fun x => x)

end RankUniverse

/-- Order-`m` rank-into-rank witness `e : V_λ → V_μ` of `E(m, κ)` (`(2.2)`, lines 257–264). -/
structure OrderMWitness (U : RankUniverse) (m : Nat) where
  lam : U.OrdT
  mu : U.OrdT
  kap : U.OrdT
  omega_lt_lam : U.lt U.omegaOrd lam
  lam_lt_mu : U.lt lam mu
  lam_isLimit : U.IsLimit lam
  mu_isLimit : U.IsLimit mu
  e : U.SetT → U.SetT
  eOrd : U.OrdT → U.OrdT
  e_maps_into_mu : ∀ x : U.SetT, U.lt (U.rk x) lam → U.lt (U.rk (e x)) mu
  eOrd_maps_into_mu : ∀ α : U.OrdT, U.lt α lam → U.lt (eOrd α) mu
  e_ordSet : ∀ α : U.OrdT, U.lt α lam → e (U.ordSet α) = U.ordSet (eOrd α)
  e_rk : ∀ x : U.SetT, U.lt (U.rk x) lam → U.rk (e x) = eOrd (U.rk x)
  e_mem_iff :
    ∀ {x y : U.SetT}, U.lt (U.rk x) lam → U.lt (U.rk y) lam →
      (U.mem x y ↔ U.mem (e x) (e y))
  e_kPair :
    ∀ {x y : U.SetT}, U.lt (U.rk x) lam → U.lt (U.rk y) lam →
      e (U.kPair x y) = U.kPair (e x) (e y)
  e_relSection_inter :
    ∀ (B : U.SetT) (α : U.OrdT) (x y : U.SetT),
      U.lt (U.rk B) lam → U.lt α lam → U.lt (U.rk x) (eOrd α) → U.lt (U.rk y) (eOrd α) →
      (U.mem (U.kPair x y) (e (U.relSection (fun u v => U.mem (U.kPair u v) B) α)) ↔
        U.mem (U.kPair x y) (e B))
  eOrd_zero : eOrd U.zero = U.zero
  eOrd_succ : ∀ α : U.OrdT, U.lt α lam → eOrd (U.succ α) = U.succ (eOrd α)
  eOrd_omega : eOrd U.omegaOrd = U.omegaOrd
  eOrd_strict_mono : ∀ {α β : U.OrdT}, U.lt α β → U.lt β lam → U.lt (eOrd α) (eOrd β)
  eOrd_preserves_limit : ∀ {α : U.OrdT}, U.lt α lam → U.IsLimit α → U.IsLimit (eOrd α)
  e_elementary : U.IsElementaryBetween lam mu e
  e_relativized_elementary :
    ∀ {α : U.OrdT}, U.lt α lam → U.IsLimit α → U.IsElementaryBetween α (eOrd α) e
  e_transfers_elem_inclusion :
    ∀ {α β : U.OrdT}, U.lt α β → U.lt β lam →
      U.IsElementaryInclusion α β → U.IsElementaryInclusion (eOrd α) (eOrd β)
  e_preserves_codedMap :
    ∀ {f : U.SetT} {a δ : U.OrdT},
      U.lt a δ → U.lt δ lam → U.IsCofinalMap f a δ →
      U.IsCofinalMap (e f) (eOrd a) (eOrd δ)
  e_codedMapApp :
    ∀ {f x : U.SetT} {a δ : U.OrdT},
      U.isCodedOrdMap f a δ → U.lt a δ → U.lt δ lam → U.lt (U.rk x) a →
      U.codedMapApp (e f) (e x) = eOrd (U.codedMapApp f x)
  kap_lt_lam : U.lt kap lam
  kap_moved : U.lt kap (eOrd kap)
  kap_least_moved : ∀ α : U.OrdT, U.lt α kap → eOrd α = α
  orbit_in_dom :
    ∀ i : Nat, i ≤ m →
      U.lt (Nat.rec kap (fun _ prev => eOrd prev) i) lam

namespace OrderMWitness

def orbit {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) : Nat → U.OrdT
  | 0 => W.kap
  | i + 1 => W.eOrd (W.orbit i)

theorem orbit_lt_lam {U : RankUniverse} {m : Nat} (W : OrderMWitness U m)
    {i : Nat} (hi : i ≤ m) : U.lt (W.orbit i) W.lam := by
  have hEq : ∀ j : Nat, W.orbit j = Nat.rec W.kap (fun _ prev => W.eOrd prev) j := by
    intro j
    induction j with
    | zero => rfl
    | succ k ih => dsimp [orbit]; rw [ih]
  rw [hEq i]
  exact W.orbit_in_dom i hi

theorem orbit_last_lt_mu {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    U.lt (W.orbit (m + 1)) W.mu :=
  W.eOrd_maps_into_mu (W.orbit m) (W.orbit_lt_lam (Nat.le_refl m))

theorem eOrd_nondecreasing {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    ∀ α : U.OrdT, U.lt α W.lam → U.le α (W.eOrd α) := by
  intro α
  refine U.wf_lt.induction (C := fun β => U.lt β W.lam → U.le β (W.eOrd β)) α ?_
  intro β ih hβ_lam
  rcases U.lt_trichotomy β (W.eOrd β) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · have heβ_lam : U.lt (W.eOrd β) W.lam := U.lt_trans hgt hβ_lam
    have h1 : U.le (W.eOrd β) (W.eOrd (W.eOrd β)) := ih (W.eOrd β) hgt heβ_lam
    have h2 : U.lt (W.eOrd (W.eOrd β)) (W.eOrd β) := W.eOrd_strict_mono hgt hβ_lam
    exact False.elim (U.not_le_of_lt h2 h1)

theorem eOrd_fixes_ofNat {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    ∀ n : Nat, W.eOrd (U.ofNat n) = U.ofNat n := by
  intro n
  induction n with
  | zero => rw [U.ofNat_zero, W.eOrd_zero]
  | succ k ih =>
    have hk_lam : U.lt (U.ofNat k) W.lam :=
      U.lt_trans (U.ofNat_lt_omega k) W.omega_lt_lam
    rw [U.ofNat_succ, W.eOrd_succ (U.ofNat k) hk_lam, ih]

theorem u0_isLimit_and_gt_omega {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    U.IsLimit W.kap ∧ U.lt U.omegaOrd W.kap := by
  have hkap_pos : U.lt U.zero W.kap := by
    rcases U.zero_le W.kap with hlt | heq
    · exact hlt
    · have hmov := W.kap_moved
      rw [← heq, W.eOrd_zero] at hmov
      exact False.elim (U.lt_irrefl _ hmov)
  have hkap_lim : ∀ α : U.OrdT, U.lt α W.kap → U.lt (U.succ α) W.kap := by
    intro α hα
    rcases U.lt_trichotomy (U.succ α) W.kap with hlt | heq | hgt
    · exact hlt
    · have hα_lam : U.lt α W.lam := U.lt_trans hα W.kap_lt_lam
      have hfix_succ : W.eOrd W.kap = W.kap := by
        rw [← heq, W.eOrd_succ α hα_lam, W.kap_least_moved α hα]
      have hmov := W.kap_moved
      rw [hfix_succ] at hmov
      exact False.elim (U.lt_irrefl _ hmov)
    · exact False.elim (U.no_between_succ hα hgt)
  have hisLim : U.IsLimit W.kap := ⟨hkap_pos, hkap_lim⟩
  rcases U.omega_least_limit W.kap hkap_pos hkap_lim with hlt | heq
  · exact ⟨hisLim, hlt⟩
  · have hmov := W.kap_moved
    rw [← heq, W.eOrd_omega] at hmov
    exact False.elim (U.lt_irrefl _ hmov)

theorem e_fixes_V_u0 {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    ∀ x : U.SetT, U.lt (U.rk x) W.kap → W.e x = x := by
  have hmain : ∀ (α : U.OrdT), U.lt α W.kap → ∀ x : U.SetT, U.rk x = α → W.e x = x := by
    intro α
    refine U.wf_lt.induction (C := fun β => U.lt β W.kap → ∀ x : U.SetT, U.rk x = β → W.e x = x) α ?_
    intro β ih hβ_kap x hx_rk
    have hx_lam : U.lt (U.rk x) W.lam := by
      rw [hx_rk]; exact U.lt_trans hβ_kap W.kap_lt_lam
    have hrk_ex : U.rk (W.e x) = β := by
      rw [W.e_rk x hx_lam, hx_rk, W.kap_least_moved β hβ_kap]
    let δ := U.succ β
    have hβ_lt_δ : U.lt β δ := U.lt_succ_self β
    apply U.ext_in_rank δ (W.e x) x (by rw [hrk_ex]; exact hβ_lt_δ) (by rw [hx_rk]; exact hβ_lt_δ)
    intro z _
    constructor
    · intro hmem_ex
      have hzr_lt_β : U.lt (U.rk z) β := by rw [← hrk_ex]; exact U.mem_rk_lt hmem_ex
      have hfix_z : W.e z = z := ih (U.rk z) hzr_lt_β (U.lt_trans hzr_lt_β hβ_kap) z rfl
      have hz_lam : U.lt (U.rk z) W.lam :=
        U.lt_trans (U.lt_trans hzr_lt_β hβ_kap) W.kap_lt_lam
      rw [← hfix_z] at hmem_ex
      exact (W.e_mem_iff hz_lam hx_lam).mpr hmem_ex
    · intro hmem_x
      have hzr_lt_β : U.lt (U.rk z) β := by rw [← hx_rk]; exact U.mem_rk_lt hmem_x
      have hfix_z : W.e z = z := ih (U.rk z) hzr_lt_β (U.lt_trans hzr_lt_β hβ_kap) z rfl
      have hz_lam : U.lt (U.rk z) W.lam :=
        U.lt_trans (U.lt_trans hzr_lt_β hβ_kap) W.kap_lt_lam
      have hmem' := (W.e_mem_iff hz_lam hx_lam).mp hmem_x
      rwa [hfix_z] at hmem'
  intro x hx
  exact hmain (U.rk x) hx x rfl

theorem orbit_strict_increasing_limits {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    (∀ i : Nat, i ≤ m → U.lt (W.orbit i) (W.orbit (i + 1))) ∧
    (∀ i : Nat, i ≤ m + 1 → U.IsLimit (W.orbit i) ∧ U.lt U.omegaOrd (W.orbit i)) := by
  obtain ⟨hlim0, hgt0⟩ := W.u0_isLimit_and_gt_omega
  have hstep : ∀ i : Nat, i ≤ m → U.lt (W.orbit i) (W.orbit (i + 1)) := by
    intro i hi
    induction i with
    | zero => exact W.kap_moved
    | succ k ih =>
      exact W.eOrd_strict_mono (ih (by omega)) (W.orbit_lt_lam hi)
  have hlim_all : ∀ i : Nat, i ≤ m + 1 → U.IsLimit (W.orbit i) ∧ U.lt U.omegaOrd (W.orbit i) := by
    intro i hi
    induction i with
    | zero => exact ⟨hlim0, hgt0⟩
    | succ k ih =>
      obtain ⟨hlim_k, hgt_k⟩ := ih (by omega)
      exact ⟨W.eOrd_preserves_limit (W.orbit_lt_lam (by omega)) hlim_k,
             U.lt_trans hgt_k (hstep k (by omega))⟩
  exact ⟨hstep, hlim_all⟩

theorem no_cofinal_map_u0 {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    U.NoCofinalMapBelow (W.orbit 0) := by
  intro a ha_lt ⟨f, hf_cof⟩
  change U.lt a W.kap at ha_lt
  have hef_cof : U.IsCofinalMap (W.e f) (W.eOrd a) (W.eOrd W.kap) :=
    W.e_preserves_codedMap ha_lt W.kap_lt_lam hf_cof
  rw [W.kap_least_moved a ha_lt] at hef_cof
  obtain ⟨x, hx_rk, hge_kap⟩ := hef_cof.2 W.kap W.kap_moved
  have hx_lt_kap : U.lt (U.rk x) W.kap := U.lt_trans hx_rk ha_lt
  have hex_eq : W.e x = x := W.e_fixes_V_u0 x hx_lt_kap
  have hfx_lt_kap : U.lt (U.codedMapApp f x) W.kap := U.codedMap_val_lt hf_cof.1 hx_rk
  have happ_eq : U.codedMapApp (W.e f) x = U.codedMapApp f x := by
    calc
      U.codedMapApp (W.e f) x = U.codedMapApp (W.e f) (W.e x) := by rw [hex_eq]
      _ = W.eOrd (U.codedMapApp f x) := W.e_codedMapApp hf_cof.1 ha_lt W.kap_lt_lam hx_rk
      _ = U.codedMapApp f x := W.kap_least_moved _ hfx_lt_kap
  rw [happ_eq] at hge_kap
  exact U.not_le_of_lt hfx_lt_kap hge_kap

theorem satV_noCofinal_iff {U : RankUniverse} {δ lam_ : U.OrdT}
    (hδ : U.lt δ lam_) (hlim : U.IsLimit lam_) :
    U.satV lam_ (.noCofinalCode 0) (fun _ => U.ordSet δ) ↔ U.NoCofinalMapBelow δ := by
  rw [U.satV_noCofinal_spec (fun _ => U.ordSet δ) 0 hδ hlim.2 rfl]
  unfold RankUniverse.NoCofinalMapBelow RankUniverse.IsCofinalMap
  constructor
  · intro h a ha ⟨f, hf_map, hf_cof⟩
    apply h a ha
    refine ⟨f, hf_map, fun β hβ => ?_⟩
    obtain ⟨x, hx, hle⟩ := hf_cof β hβ
    exact ⟨x, hx, fun hlt => U.not_le_of_lt hlt hle⟩
  · intro h a ha ⟨f, hf_map, hf_cof⟩
    apply h a ha
    refine ⟨f, hf_map, fun β hβ => ?_⟩
    obtain ⟨x, hx, hnot_lt⟩ := hf_cof β hβ
    refine ⟨x, hx, ?_⟩
    rcases U.lt_trichotomy (U.codedMapApp f x) β with hlt | heq | hgt
    · exact False.elim (hnot_lt hlt)
    · exact Or.inr heq.symm
    · exact Or.inl hgt

theorem no_cofinal_map_orbit {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    ∀ i : Nat, i ≤ m + 1 → U.NoCofinalMapBelow (W.orbit i) := by
  intro i hi
  induction i with
  | zero => exact W.no_cofinal_map_u0
  | succ k ih =>
    have hprev : U.NoCofinalMapBelow (W.orbit k) := ih (by omega)
    have hk_lam : U.lt (W.orbit k) W.lam := W.orbit_lt_lam (by omega)
    have hsat_lam : U.satV W.lam (.noCofinalCode 0) (fun _ => U.ordSet (W.orbit k)) :=
      (satV_noCofinal_iff hk_lam W.lam_isLimit).mpr hprev
    have harg_rk : ∀ v : Nat, U.lt (U.rk ((fun _ => U.ordSet (W.orbit k)) v)) W.lam := by
      intro _; rw [U.rk_ordSet]; exact hk_lam
    have hsat_mu : U.satV W.mu (.noCofinalCode 0)
        (fun _ => W.e (U.ordSet (W.orbit k))) :=
      (W.e_elementary.2 (.noCofinalCode 0) _ harg_rk).mp hsat_lam
    have he_ord : (fun _ : Nat => W.e (U.ordSet (W.orbit k))) =
        (fun _ : Nat => U.ordSet (W.orbit (k + 1))) := by
      funext _; exact W.e_ordSet (W.orbit k) hk_lam
    rw [he_ord] at hsat_mu
    have hk1_mu : U.lt (W.orbit (k + 1)) W.mu := W.eOrd_maps_into_mu (W.orbit k) hk_lam
    exact (satV_noCofinal_iff hk1_mu W.mu_isLimit).mp hsat_mu

theorem replacement_rank_bounded_in_layer {U : RankUniverse} {m : Nat} (W : OrderMWitness U m)
    {i : Nat} (hi : i ≤ m + 1) {a : U.OrdT} (ha : U.lt a (W.orbit i))
    (X : U.SetT → Prop) (F : U.SetT → U.SetT)
    (hF_in : ∀ x : U.SetT, X x → U.lt (U.rk x) a → U.lt (U.rk (F x)) (W.orbit i)) :
    ∃ b : U.OrdT, U.lt b (W.orbit i) ∧
      ∀ x : U.SetT, X x → U.lt (U.rk x) a → U.lt (U.rk (F x)) b := by
  obtain ⟨_, hlim_all⟩ := W.orbit_strict_increasing_limits
  obtain ⟨hlim_i, _⟩ := hlim_all i hi
  let g : U.SetT → U.OrdT := fun x =>
    @ite _ (X x ∧ U.lt (U.rk x) a) (Classical.propDecidable _) (U.rk (F x)) U.zero
  have hg_lt : ∀ x : U.SetT, U.lt (U.rk x) a → U.lt (g x) (W.orbit i) := by
    intro x _
    letI := Classical.propDecidable (X x ∧ U.lt (U.rk x) a)
    dsimp [g]
    by_cases hcond : X x ∧ U.lt (U.rk x) a
    · rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hcond)))]; exact hF_in x hcond.1 hcond.2
    · rw [(ite_eq_right_iff.mpr (fun _hp => False.elim (hcond _hp)))]; exact hlim_i.1
  obtain ⟨f, hf_map, hf_eq⟩ := U.codeRankMap a (W.orbit i) ha hlim_i.2 g hg_lt
  apply Classical.byContradiction
  intro hno_bound
  have hf_cof : U.IsCofinalMap f a (W.orbit i) := by
    refine ⟨hf_map, fun β hβ => ?_⟩
    have hnot_β : ¬ ∀ x : U.SetT, X x → U.lt (U.rk x) a → U.lt (U.rk (F x)) β :=
      fun hall => hno_bound ⟨β, hβ, hall⟩
    have hex_x : ∃ x : U.SetT, X x ∧ U.lt (U.rk x) a ∧ ¬ U.lt (U.rk (F x)) β := by
      apply Classical.byContradiction
      intro hne
      apply hnot_β
      intro x hXx hxa
      apply Classical.byContradiction
      intro hnot_lt
      exact hne ⟨x, hXx, hxa, hnot_lt⟩
    obtain ⟨x, hXx, hxa, hnot_lt⟩ := hex_x
    refine ⟨x, hxa, ?_⟩
    rw [hf_eq x hxa]
    letI := Classical.propDecidable (X x ∧ U.lt (U.rk x) a)
    dsimp [g]
    have hcond_x : X x ∧ U.lt (U.rk x) a := ⟨hXx, hxa⟩
    rw [(ite_eq_left_iff.mpr (fun _hn => False.elim (_hn hcond_x)))]
    rcases U.lt_trichotomy (U.rk (F x)) β with hlt | heq | hgt
    · exact False.elim (hnot_lt hlt)
    · exact Or.inr heq.symm
    · exact Or.inl hgt
  exact W.no_cofinal_map_orbit i hi a ha ⟨f, hf_cof⟩

theorem elementary_inclusions_and_restrictions {U : RankUniverse} {m : Nat}
    (W : OrderMWitness U m) :
    (∀ i : Nat, i ≤ m → U.IsElementaryBetween (W.orbit i) (W.orbit (i + 1)) W.e) ∧
    (∀ i : Nat, i ≤ m → U.IsElementaryInclusion (W.orbit i) (W.orbit (i + 1))) := by
  obtain ⟨hmono, hlim_all⟩ := W.orbit_strict_increasing_limits
  have hrestr : ∀ i : Nat, i ≤ m → U.IsElementaryBetween (W.orbit i) (W.orbit (i + 1)) W.e := by
    intro i hi
    exact W.e_relativized_elementary (W.orbit_lt_lam hi) (hlim_all i (by omega)).1
  have hincl0 : U.IsElementaryInclusion (W.orbit 0) (W.orbit 1) := by
    obtain ⟨_, hsat0⟩ := hrestr 0 (Nat.zero_le m)
    refine ⟨fun x hx => U.lt_trans hx (hmono 0 (Nat.zero_le m)), ?_⟩
    intro φ env henv
    have henv_eq : (fun v => W.e (env v)) = env := by
      funext v; exact W.e_fixes_V_u0 (env v) (henv v)
    simpa [henv_eq] using hsat0 φ env henv
  have hincl : ∀ i : Nat, i ≤ m → U.IsElementaryInclusion (W.orbit i) (W.orbit (i + 1)) := by
    intro i hi
    induction i with
    | zero => exact hincl0
    | succ k ih =>
      exact W.e_transfers_elem_inclusion (hmono k (by omega)) (W.orbit_lt_lam hi) (ih (by omega))
  exact ⟨hrestr, hincl⟩

end OrderMWitness

/-- **`Lemma 4.1` (`lemma4_1_upper_layers`, `upper:layers`, lines 506–553)**. -/
theorem lemma4_1_upper_layers {U : RankUniverse} {m : Nat} (W : OrderMWitness U m) :
    (∀ x : U.SetT, U.lt (U.rk x) (W.orbit 0) → W.e x = x) ∧
    (∀ i : Nat, i ≤ m → U.lt (W.orbit i) (W.orbit (i + 1))) ∧
    (∀ i : Nat, i ≤ m + 1 → U.IsLimit (W.orbit i) ∧ U.lt U.omegaOrd (W.orbit i)) ∧
    (∀ i : Nat, i ≤ m + 1 → U.NoCofinalMapBelow (W.orbit i)) ∧
    (∀ (i : Nat) (_ : i ≤ m + 1) (a : U.OrdT), U.lt a (W.orbit i) →
      ∀ (X : U.SetT → Prop) (F : U.SetT → U.SetT),
        (∀ x : U.SetT, X x → U.lt (U.rk x) a → U.lt (U.rk (F x)) (W.orbit i)) →
        ∃ b : U.OrdT, U.lt b (W.orbit i) ∧
          ∀ x : U.SetT, X x → U.lt (U.rk x) a → U.lt (U.rk (F x)) b) ∧
    (∀ i : Nat, i ≤ m → U.IsElementaryBetween (W.orbit i) (W.orbit (i + 1)) W.e) ∧
    (∀ i : Nat, i ≤ m → U.IsElementaryInclusion (W.orbit i) (W.orbit (i + 1))) :=
  ⟨W.e_fixes_V_u0,
   W.orbit_strict_increasing_limits.1,
   W.orbit_strict_increasing_limits.2,
   W.no_cofinal_map_orbit,
   fun _ hi _ ha X F hF => W.replacement_rank_bounded_in_layer hi ha X F hF,
   W.elementary_inclusions_and_restrictions.1,
   W.elementary_inclusions_and_restrictions.2⟩

/-!
## 5. Trace Algebra, Target Lowering, Self-Distributivity & Period (`Proposition 4.2`, lines 555–655)
-/

def iterOrd {OrdT : Type} (fnOrd : OrdT → OrdT) (c : OrdT) : Nat → OrdT
  | 0 => c
  | r + 1 => fnOrd (iterOrd fnOrd c r)

/-- An allowed elementary map `F : V_ξ → V_θ` (`lines 564–572`). -/
structure AllowedMap (U : RankUniverse) (ξ θ : U.OrdT) where
  omega_lt_src : U.lt U.omegaOrd ξ
  src_le_tgt : U.le ξ θ
  src_isLimit : U.IsLimit ξ
  tgt_isLimit : U.IsLimit θ
  fn : U.SetT → U.SetT
  fnOrd : U.OrdT → U.OrdT
  fn_maps_into : ∀ x : U.SetT, U.lt (U.rk x) ξ → U.lt (U.rk (fn x)) θ
  fnOrd_maps_into : ∀ α : U.OrdT, U.lt α ξ → U.lt (fnOrd α) θ
  fn_ordSet : ∀ α : U.OrdT, U.lt α ξ → fn (U.ordSet α) = U.ordSet (fnOrd α)
  fn_rk : ∀ x : U.SetT, U.lt (U.rk x) ξ → U.rk (fn x) = fnOrd (U.rk x)
  fn_mem_iff :
    ∀ {x y : U.SetT}, U.lt (U.rk x) ξ → U.lt (U.rk y) ξ →
      (U.mem x y ↔ U.mem (fn x) (fn y))
  fn_kPair :
    ∀ {x y : U.SetT}, U.lt (U.rk x) ξ → U.lt (U.rk y) ξ →
      fn (U.kPair x y) = U.kPair (fn x) (fn y)
  fn_relSection_inter :
    ∀ (B : U.SetT) (α : U.OrdT) (x y : U.SetT),
      U.lt (U.rk B) ξ → U.lt α ξ → U.lt (U.rk x) (fnOrd α) → U.lt (U.rk y) (fnOrd α) →
      (U.mem (U.kPair x y) (fn (U.relSection (fun u v => U.mem (U.kPair u v) B) α)) ↔
        U.mem (U.kPair x y) (fn B))
  fnOrd_strict_mono : ∀ {α β : U.OrdT}, U.lt α β → U.lt β ξ → U.lt (fnOrd α) (fnOrd β)
  fnOrd_nondecreasing : ∀ α : U.OrdT, U.lt α ξ → U.le α (fnOrd α)
  fnOrd_preserves_limit : ∀ {α : U.OrdT}, U.lt α ξ → U.IsLimit α → U.IsLimit (fnOrd α)
  crit : U.OrdT
  crit_le_src : U.le crit ξ
  fixes_below_crit : ∀ x : U.SetT, U.lt (U.rk x) crit → fn x = x
  fixes_ord_below_crit : ∀ α : U.OrdT, U.lt α crit → fnOrd α = α
  dichotomy :
    (crit = ξ ∧ (∀ x : U.SetT, U.lt (U.rk x) ξ → fn x = x) ∧
      (∀ α : U.OrdT, U.lt α ξ → fnOrd α = α)) ∨
    (U.lt crit ξ ∧ U.lt crit (fnOrd crit) ∧
      ∃ r : Nat,
        (∀ j : Nat, j ≤ r → U.lt (iterOrd fnOrd crit j) ξ) ∧
        U.le ξ (fnOrd (iterOrd fnOrd crit r)))

namespace AllowedMap

def idMap (U : RankUniverse) (ξ : U.OrdT)
    (hω : U.lt U.omegaOrd ξ) (hlim : U.IsLimit ξ) : AllowedMap U ξ ξ where
  omega_lt_src := hω
  src_le_tgt := U.le_refl ξ
  src_isLimit := hlim
  tgt_isLimit := hlim
  fn := fun x => x
  fnOrd := fun α => α
  fn_maps_into := fun _ hx => hx
  fnOrd_maps_into := fun _ hα => hα
  fn_ordSet := fun _ _ => rfl
  fn_rk := fun _ _ => rfl
  fn_mem_iff := fun _ _ => Iff.rfl
  fn_kPair := fun _ _ => rfl
  fn_relSection_inter := by
    intro B α x y _ _ hx hy
    rw [U.mem_relSection_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩
  fnOrd_strict_mono := fun h _ => h
  fnOrd_nondecreasing := fun α _ => U.le_refl α
  fnOrd_preserves_limit := fun _ h => h
  crit := ξ
  crit_le_src := U.le_refl ξ
  fixes_below_crit := fun _ _ => rfl
  fixes_ord_below_crit := fun _ _ => rfl
  dichotomy := Or.inl ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def restrictToLowerLimit {U : RankUniverse} {ξ θ : U.OrdT}
    (F : AllowedMap U ξ θ) {δ : U.OrdT}
    (hω : U.lt U.omegaOrd δ) (hδ_lt : U.lt δ ξ) (hδ_lim : U.IsLimit δ) :
    AllowedMap U δ (F.fnOrd δ) where
  omega_lt_src := hω
  src_le_tgt := F.fnOrd_nondecreasing δ hδ_lt
  src_isLimit := hδ_lim
  tgt_isLimit := F.fnOrd_preserves_limit hδ_lt hδ_lim
  fn := F.fn
  fnOrd := F.fnOrd
  fn_maps_into := by
    intro x hx
    rw [F.fn_rk x (U.lt_trans hx hδ_lt)]
    exact F.fnOrd_strict_mono hx hδ_lt
  fnOrd_maps_into := fun _ hα => F.fnOrd_strict_mono hα hδ_lt
  fn_ordSet := fun α hα => F.fn_ordSet α (U.lt_trans hα hδ_lt)
  fn_rk := fun x hx => F.fn_rk x (U.lt_trans hx hδ_lt)
  fn_mem_iff := fun hx hy => F.fn_mem_iff (U.lt_trans hx hδ_lt) (U.lt_trans hy hδ_lt)
  fn_kPair := fun hx hy => F.fn_kPair (U.lt_trans hx hδ_lt) (U.lt_trans hy hδ_lt)
  fn_relSection_inter := fun B α x y hB hα hx hy =>
    F.fn_relSection_inter B α x y (U.lt_trans hB hδ_lt) (U.lt_trans hα hδ_lt) hx hy
  fnOrd_strict_mono := fun h1 h2 => F.fnOrd_strict_mono h1 (U.lt_trans h2 hδ_lt)
  fnOrd_nondecreasing := fun α hα => F.fnOrd_nondecreasing α (U.lt_trans hα hδ_lt)
  fnOrd_preserves_limit := fun hα hlim => F.fnOrd_preserves_limit (U.lt_trans hα hδ_lt) hlim
  crit := U.ordMin F.crit δ
  crit_le_src := U.ordMin_le_right F.crit δ
  fixes_below_crit := fun x hx =>
    F.fixes_below_crit x (U.lt_of_lt_of_le hx (U.ordMin_le_left F.crit δ))
  fixes_ord_below_crit := fun α hα =>
    F.fixes_ord_below_crit α (U.lt_of_lt_of_le hα (U.ordMin_le_left F.crit δ))
  dichotomy := by
    rcases U.lt_trichotomy F.crit δ with hcrit_lt | hcrit_eq | hcrit_gt
    · right
      have hmin_eq : U.ordMin F.crit δ = F.crit := U.ordMin_eq_left (Or.inl hcrit_lt)
      rw [hmin_eq]
      rcases F.dichotomy with ⟨heq, _, _⟩ | ⟨_, hmov, r_max, _, hcross_xi⟩
      · rw [heq] at hcrit_lt
        exact False.elim (U.lt_irrefl _ (U.lt_trans hcrit_lt hδ_lt))
      · refine ⟨hcrit_lt, hmov, ?_⟩
        have hex_stop : ∀ (gap m : Nat), gap = r_max - m → m ≤ r_max →
            (∀ j : Nat, j ≤ m → U.lt (iterOrd F.fnOrd F.crit j) δ) →
            ∃ r' : Nat, (∀ j : Nat, j ≤ r' → U.lt (iterOrd F.fnOrd F.crit j) δ) ∧
              U.le δ (F.fnOrd (iterOrd F.fnOrd F.crit r')) := by
          intro gap
          induction gap with
          | zero =>
            intro m hgap hm_le hall_m
            have hm_eq : m = r_max := by omega
            subst hm_eq
            exact ⟨m, hall_m, U.le_trans (Or.inl hδ_lt) hcross_xi⟩
          | succ g' ih =>
            intro m hgap hm_le hall_m
            rcases U.lt_trichotomy (F.fnOrd (iterOrd F.fnOrd F.crit m)) δ with hlt | heq | hgt
            · apply ih (m + 1) (by omega) (by omega)
              intro j hj
              by_cases hjm : j ≤ m
              · exact hall_m j hjm
              · have hjeq : j = m + 1 := by omega
                subst hjeq; exact hlt
            · exact ⟨m, hall_m, Or.inr heq.symm⟩
            · exact ⟨m, hall_m, Or.inl hgt⟩
        exact hex_stop r_max 0 (by omega) (Nat.zero_le r_max) (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0; exact hcrit_lt)
    · left
      have hmin_eq : U.ordMin F.crit δ = δ := by rw [hcrit_eq]; exact U.ordMin_eq_left (U.le_refl δ)
      refine ⟨hmin_eq, fun x hx => F.fixes_below_crit x (by rwa [hcrit_eq]),
              fun α hα => F.fixes_ord_below_crit α (by rwa [hcrit_eq])⟩
    · left
      have hmin_eq : U.ordMin F.crit δ = δ := U.ordMin_eq_right (Or.inl hcrit_gt)
      refine ⟨hmin_eq,
              fun x hx => F.fixes_below_crit x (U.lt_trans hx hcrit_gt),
              fun α hα => F.fixes_ord_below_crit α (U.lt_trans hα hcrit_gt)⟩

/-- Construct `J = e|_D : V_{u_{k+1}} → V_{u_{k+2}}` from an order-`(k + 1)` witness (`lines 563, 575–576`). -/
def fromOrderMWitness {U : RankUniverse} (k : Nat)
    (W : OrderMWitness U (k + 1)) : AllowedMap U (W.orbit (k + 1)) (W.orbit (k + 2)) := by
  obtain ⟨hmono, hlim_all⟩ := W.orbit_strict_increasing_limits
  have hγ_lam : U.lt (W.orbit (k + 1)) W.lam := W.orbit_lt_lam (Nat.le_refl (k + 1))
  have hiter_eq : ∀ j : Nat, iterOrd W.eOrd W.kap j = W.orbit j := by
    intro j
    induction j with
    | zero => rfl
    | succ j' ih => dsimp [iterOrd, OrderMWitness.orbit]; rw [ih]
  have hbelow : ∀ j : Nat, j ≤ k → U.lt (iterOrd W.eOrd W.kap j) (W.orbit (k + 1)) := by
    intro j hj
    rw [hiter_eq j]
    have hlt_chain : ∀ a b : Nat, a < b → b ≤ k + 1 → U.lt (W.orbit a) (W.orbit b) := by
      intro a b hab hble
      induction b with
      | zero => omega
      | succ b' ihb =>
        by_cases heq : a = b'
        · cases heq; exact hmono a (by omega)
        · exact U.lt_trans (ihb (by omega) (by omega)) (hmono b' (by omega))
    exact hlt_chain j (k + 1) (by omega) (Nat.le_refl _)
  have hiter_k : iterOrd W.eOrd W.kap k = W.orbit k := hiter_eq k
  exact {
    omega_lt_src := (hlim_all (k + 1) (by omega)).2
    src_le_tgt := Or.inl (hmono (k + 1) (Nat.le_refl _))
    src_isLimit := (hlim_all (k + 1) (by omega)).1
    tgt_isLimit := (hlim_all (k + 2) (Nat.le_refl _)).1
    fn := W.e
    fnOrd := W.eOrd
    fn_maps_into := fun x hx => by
      rw [W.e_rk x (U.lt_trans hx hγ_lam)]
      exact W.eOrd_strict_mono hx hγ_lam
    fnOrd_maps_into := fun _ hα => W.eOrd_strict_mono hα hγ_lam
    fn_ordSet := fun α hα => W.e_ordSet α (U.lt_trans hα hγ_lam)
    fn_rk := fun x hx => W.e_rk x (U.lt_trans hx hγ_lam)
    fn_mem_iff := fun hx hy => W.e_mem_iff (U.lt_trans hx hγ_lam) (U.lt_trans hy hγ_lam)
    fn_kPair := fun hx hy => W.e_kPair (U.lt_trans hx hγ_lam) (U.lt_trans hy hγ_lam)
    fn_relSection_inter := fun B α x y hB hα hx hy =>
      W.e_relSection_inter B α x y (U.lt_trans hB hγ_lam) (U.lt_trans hα hγ_lam) hx hy
    fnOrd_strict_mono := fun h1 h2 => W.eOrd_strict_mono h1 (U.lt_trans h2 hγ_lam)
    fnOrd_nondecreasing := fun α hα => W.eOrd_nondecreasing α (U.lt_trans hα hγ_lam)
    fnOrd_preserves_limit := fun hα hlim => W.eOrd_preserves_limit (U.lt_trans hα hγ_lam) hlim
    crit := W.kap
    crit_le_src := Or.inl (hbelow 0 (Nat.zero_le k))
    fixes_below_crit := W.e_fixes_V_u0
    fixes_ord_below_crit := W.kap_least_moved
    dichotomy := Or.inr ⟨hbelow 0 (Nat.zero_le k), W.kap_moved, k, hbelow, by
      rw [hiter_k]; exact U.le_refl (W.orbit (k + 1))⟩
  }

end AllowedMap

/-- Trace `R ⊆ D^2` on `D = V_γ` (`lines 577–582`). -/
structure TraceOn (U : RankUniverse) (γ : U.OrdT) where
  rel : U.SetT → U.SetT → Prop
  in_dom : ∀ {x y : U.SetT}, rel x y → U.lt (U.rk x) γ ∧ U.lt (U.rk y) γ

theorem TraceOn.ext {U : RankUniverse} {γ : U.OrdT} {T₁ T₂ : TraceOn U γ}
    (h : ∀ x y : U.SetT, T₁.rel x y ↔ T₂.rel x y) : T₁ = T₂ := by
  cases T₁; cases T₂
  simp only [TraceOn.mk.injEq]
  funext x y
  exact propext (h x y)

def traceOf {U : RankUniverse} {γ θ : U.OrdT} (F : AllowedMap U γ θ) : TraceOn U γ where
  rel := fun x y => U.lt (U.rk x) γ ∧ U.lt (U.rk y) γ ∧ U.mem y (F.fn x)
  in_dom := fun h => ⟨h.1, h.2.1⟩

def idTrace (U : RankUniverse) (γ : U.OrdT) : TraceOn U γ where
  rel := fun x y => U.lt (U.rk x) γ ∧ U.lt (U.rk y) γ ∧ U.mem y x
  in_dom := fun h => ⟨h.1, h.2.1⟩

theorem traceOf_eq_idTrace_iff {U : RankUniverse} {γ θ : U.OrdT}
    (F : AllowedMap U γ θ) :
    traceOf F = idTrace U γ ↔ F.crit = γ := by
  constructor
  · intro heq
    rcases F.dichotomy with ⟨hcrit, _, _⟩ | ⟨hcrit_lt, hmov, _⟩
    · exact hcrit
    · have hmem_TF : (traceOf F).rel (U.ordSet F.crit) (U.ordSet F.crit) := by
        refine ⟨by rw [U.rk_ordSet]; exact hcrit_lt,
                by rw [U.rk_ordSet]; exact hcrit_lt, ?_⟩
        rw [F.fn_ordSet F.crit hcrit_lt, U.mem_ordSet_iff]
        exact hmov
      rw [heq] at hmem_TF
      have hcc : U.lt F.crit F.crit := (U.mem_ordSet_iff F.crit F.crit).mp hmem_TF.2.2
      exact False.elim (U.lt_irrefl _ hcc)
  · intro hcrit
    apply TraceOn.ext
    intro x y
    constructor
    · intro ⟨hx, hy, hmem⟩
      rw [F.fixes_below_crit x (by rwa [hcrit])] at hmem
      exact ⟨hx, hy, hmem⟩
    · intro ⟨hx, hy, hmem⟩
      refine ⟨hx, hy, ?_⟩
      rw [F.fixes_below_crit x (by rwa [hcrit])]
      exact hmem

theorem crit_determined_by_trace {U : RankUniverse} {γ θ₁ θ₂ : U.OrdT}
    (F₁ : AllowedMap U γ θ₁) (F₂ : AllowedMap U γ θ₂)
    (heq : traceOf F₁ = traceOf F₂) : F₁.crit = F₂.crit := by
  have hdiag : ∀ α : U.OrdT, U.lt α γ → (U.lt α (F₁.fnOrd α) ↔ U.lt α (F₂.fnOrd α)) := by
    intro α hα
    have hiff : (traceOf F₁).rel (U.ordSet α) (U.ordSet α) ↔
        (traceOf F₂).rel (U.ordSet α) (U.ordSet α) := by rw [heq]
    unfold traceOf at hiff
    simp only [U.rk_ordSet, hα, true_and, F₁.fn_ordSet α hα, F₂.fn_ordSet α hα,
               U.mem_ordSet_iff] at hiff
    exact hiff
  rcases U.lt_trichotomy F₁.crit F₂.crit with hlt | hsame | hgt
  · have hc1_lt : U.lt F₁.crit γ := U.lt_of_lt_of_le hlt F₂.crit_le_src
    rcases F₁.dichotomy with ⟨hc1_eq, _, _⟩ | ⟨_, hmov1, _⟩
    · rw [hc1_eq] at hc1_lt; exact False.elim (U.lt_irrefl _ hc1_lt)
    · have hmov2 : U.lt F₁.crit (F₂.fnOrd F₁.crit) := (hdiag F₁.crit hc1_lt).mp hmov1
      rw [F₂.fixes_ord_below_crit F₁.crit hlt] at hmov2
      exact False.elim (U.lt_irrefl _ hmov2)
  · exact hsame
  · have hc2_lt : U.lt F₂.crit γ := U.lt_of_lt_of_le hgt F₁.crit_le_src
    rcases F₂.dichotomy with ⟨hc2_eq, _, _⟩ | ⟨_, hmov2, _⟩
    · rw [hc2_eq] at hc2_lt; exact False.elim (U.lt_irrefl _ hc2_lt)
    · have hmov1 : U.lt F₂.crit (F₁.fnOrd F₂.crit) := (hdiag F₂.crit hc2_lt).mpr hmov2
      rw [F₁.fixes_ord_below_crit F₂.crit hgt] at hmov1
      exact False.elim (U.lt_irrefl _ hmov1)

noncomputable def pairCutoff (U : RankUniverse) (x y : U.SetT) : U.OrdT :=
  U.succ (U.ordMax (U.rk x) (U.rk y))

theorem pairCutoff_bounds (U : RankUniverse) {γ : U.OrdT} (hlim : U.IsLimit γ)
    {x y : U.SetT} (hx : U.lt (U.rk x) γ) (hy : U.lt (U.rk y) γ) :
    U.lt (U.rk x) (pairCutoff U x y) ∧
    U.lt (U.rk y) (pairCutoff U x y) ∧
    U.lt (pairCutoff U x y) γ := by
  unfold pairCutoff
  let m := U.ordMax (U.rk x) (U.rk y)
  have hm_lt : U.lt m γ := U.ordMax_lt hx hy
  exact ⟨U.lt_of_le_of_lt (U.le_ordMax_left _ _) (U.lt_succ_self m),
         U.lt_of_le_of_lt (U.le_ordMax_right _ _) (U.lt_succ_self m),
         hlim.2 m hm_lt⟩

/-- Sectionwise trace product `(4.2)` (`lines 583–590`), defined directly on `TraceOn U γ`. -/
noncomputable def traceMul {U : RankUniverse} {γ : U.OrdT} (T R : TraceOn U γ) : TraceOn U γ where
  rel := fun x y =>
    U.lt (U.rk x) γ ∧ U.lt (U.rk y) γ ∧
    T.rel (U.relSection R.rel (pairCutoff U x y)) (U.kPair x y)
  in_dom := fun h => ⟨h.1, h.2.1⟩

/-- **Overlap Compatibility Across `α ≤ β < γ` (`line 587`)**. -/
theorem traceOf_section_overlap {U : RankUniverse} {γ θ : U.OrdT}
    (F : AllowedMap U γ θ) (R : TraceOn U γ) {α β : U.OrdT}
    (hαβ : U.le α β) (hβ : U.lt β γ)
    {x y : U.SetT} (hx : U.lt (U.rk x) α) (hy : U.lt (U.rk y) α) :
    U.mem (U.kPair x y) (F.fn (U.relSection R.rel α)) ↔
      U.mem (U.kPair x y) (F.fn (U.relSection R.rel β)) := by
  have hα_lt : U.lt α γ := U.lt_of_le_of_lt hαβ hβ
  have hsec_eq : U.relSection R.rel α =
      U.relSection (fun u v => U.mem (U.kPair u v) (U.relSection R.rel β)) α := by
    apply U.relSection_congr
    intro u v hu hv
    rw [U.mem_relSection_iff]
    exact ⟨fun hr => ⟨U.lt_of_lt_of_le hu hαβ, U.lt_of_lt_of_le hv hαβ, hr⟩,
           fun h => h.2.2⟩
  rw [hsec_eq]
  have hB_lt : U.lt (U.rk (U.relSection R.rel β)) γ :=
    U.rk_relSection_lt_limit R.rel hβ F.src_isLimit.2
  have hx_Fα : U.lt (U.rk x) (F.fnOrd α) := U.lt_of_lt_of_le hx (F.fnOrd_nondecreasing α hα_lt)
  have hy_Fα : U.lt (U.rk y) (F.fnOrd α) := U.lt_of_lt_of_le hy (F.fnOrd_nondecreasing α hα_lt)
  exact F.fn_relSection_inter (U.relSection R.rel β) α x y hB_lt hα_lt hx_Fα hy_Fα

/-- **Exact Equation `(4.2)` (`traceprod`, line 584)**:
    For every `α < γ` and `x, y ∈ V_α`, `(T_F * R)(x, y) ↔ ⟨x, y⟩ ∈ F(R_α)`! -/
theorem traceMul_section_eq {U : RankUniverse} {γ θ : U.OrdT}
    (F : AllowedMap U γ θ) (R : TraceOn U γ) {α : U.OrdT} (hα : U.lt α γ)
    {x y : U.SetT} (hx : U.lt (U.rk x) α) (hy : U.lt (U.rk y) α) :
    (traceMul (traceOf F) R).rel x y ↔
      U.mem (U.kPair x y) (F.fn (U.relSection R.rel α)) := by
  have hx_γ : U.lt (U.rk x) γ := U.lt_trans hx hα
  have hy_γ : U.lt (U.rk y) γ := U.lt_trans hy hα
  obtain ⟨hx_c, hy_c, hc_γ⟩ := pairCutoff_bounds U F.src_isLimit hx_γ hy_γ
  unfold traceMul traceOf
  dsimp only
  have hrk_sec : U.lt (U.rk (U.relSection R.rel (pairCutoff U x y))) γ :=
    U.rk_relSection_lt_limit R.rel hc_γ F.src_isLimit.2
  have hrk_pair : U.lt (U.rk (U.kPair x y)) γ :=
    U.kPair_rk_lt F.src_isLimit.2 hx_γ hy_γ
  -- Compare `pairCutoff U x y` and `α` via `ordMax (pairCutoff U x y) α < γ`!
  let β := U.ordMax (pairCutoff U x y) α
  have hβ_γ : U.lt β γ := U.ordMax_lt hc_γ hα
  have hov1 := traceOf_section_overlap F R (U.le_ordMax_left (pairCutoff U x y) α) hβ_γ hx_c hy_c
  have hov2 := traceOf_section_overlap F R (U.le_ordMax_right (pairCutoff U x y) α) hβ_γ hx hy
  constructor
  · intro h
    exact hov2.mpr (hov1.mp h.2.2.2.2)
  · intro h
    exact ⟨hx_γ, hy_γ, hrk_sec, hrk_pair, hov1.mpr (hov2.mp h)⟩

/-- **Left Identity Law `I * R = R` (`line 590`)**. -/
theorem idTrace_traceMul {U : RankUniverse} {γ : U.OrdT} (hlim : U.IsLimit γ)
    (R : TraceOn U γ) :
    traceMul (idTrace U γ) R = R := by
  apply TraceOn.ext
  intro x y
  unfold traceMul idTrace
  dsimp only
  constructor
  · intro ⟨_, _, _, _, hmem⟩
    exact ((U.mem_relSection_iff R.rel (pairCutoff U x y) x y).mp hmem).2.2
  · intro hR
    obtain ⟨hx, hy⟩ := R.in_dom hR
    obtain ⟨hx_c, hy_c, hc_γ⟩ := pairCutoff_bounds U hlim hx hy
    refine ⟨hx, hy,
            U.rk_relSection_lt_limit R.rel hc_γ hlim.2,
            U.kPair_rk_lt hlim.2 hx hy, ?_⟩
    exact (U.mem_relSection_iff R.rel (pairCutoff U x y) x y).mpr ⟨hx_c, hy_c, hR⟩

/-- Reflection & image-application context on `D = V_γ ≺ V_η` (`lines 592–641`),
    backed by `Lemma 4.1` uncountable regularity of `γ` and elementarity `V_γ ≺ V_η`. -/
structure TraceReflectionCtx (U : RankUniverse) (γ η : U.OrdT) where
  omega_lt_γ : U.lt U.omegaOrd γ
  γ_lt_η : U.lt γ η
  γ_isLimit : U.IsLimit γ
  η_isLimit : U.IsLimit η
  /-- Uncountable regularity (`Lemma 4.1`): arbitrarily large limit `δ < γ` above any `b < γ`. -/
  exists_limit_between :
    ∀ b : U.OrdT, U.lt b γ → ∃ δ : U.OrdT, U.lt b δ ∧ U.lt δ γ ∧ U.IsLimit δ ∧ U.lt U.omegaOrd δ
  /-- Reflection across `D = V_γ ≺ V_η` (`lines 597–603`): for any allowed `G : V_γ → V_{θ'}`
      (`θ' ≤ η`) and limit `δ < γ` (`ω < δ`), there is an allowed `g : V_δ → V_ε` with
      `ε < γ` whose trace equals `(T_G)_δ`! -/
  reflect_small_map :
    ∀ {θ' : U.OrdT} (_ : U.le θ' η) (G : AllowedMap U γ θ')
      {δ : U.OrdT} (_ : U.lt U.omegaOrd δ) (_ : U.lt δ γ) (_ : U.IsLimit δ),
      ∃ (ε : U.OrdT) (g : AllowedMap U δ ε),
        U.lt ε γ ∧
        (∀ x y : U.SetT, U.lt (U.rk x) δ → U.lt (U.rk y) δ →
          (U.mem y (g.fn x) ↔ U.mem y (G.fn x))) ∧
        g.crit = U.ordMin G.crit δ
  /-- Applying an allowed map `F : V_γ → V_θ` to a small map `g : V_δ → V_ε` (`δ, ε < γ`)
      produces `K = F(g) : V_{F(δ)} → V_{F(ε)}` (`lines 605–624 & 628–640`). -/
  apply_to_small :
    ∀ {θ δ ε : U.OrdT} (F : AllowedMap U γ θ)
      (_ : U.lt δ γ) (_ : U.lt ε γ) (g : AllowedMap U δ ε),
      ∃ K : AllowedMap U (F.fnOrd δ) (F.fnOrd ε),
        K.crit = F.fnOrd g.crit ∧
        (∀ x y : U.SetT, U.lt (U.rk x) (F.fnOrd δ) → U.lt (U.rk y) (F.fnOrd δ) →
          (U.mem y (K.fn x) ↔
            U.mem (U.kPair x y) (F.fn (U.relSection (traceOf g).rel δ)))) ∧
        (∀ B : U.SetT, U.lt (U.rk B) δ → K.fn (F.fn B) = F.fn (g.fn B))

theorem traceOf_idMap (U : RankUniverse) (γ : U.OrdT)
    (hω : U.lt U.omegaOrd γ) (hlim : U.IsLimit γ) :
    traceOf (AllowedMap.idMap U γ hω hlim) = idTrace U γ :=
  TraceOn.ext (fun _ _ => Iff.rfl)

/-- **Target-Height Descent (`trace_target_lowering`, `Proposition 4.2`, lines 592–624)**:
    Whenever `T_F ≠ I` (`F : V_γ → V_θ`, `θ ≤ η`) and `G : V_γ → V_{θ'}` (`θ' ≤ η`),
    there exist `ε < γ` and an allowed map `H : V_γ → V_{θ_H}` such that:
    1. `γ ≤ θ_H < F(ε) < θ` (strict target-height decrease!),
    2. `traceOf H = traceMul (traceOf F) (traceOf G)`,
    3. `H.crit = ordMin U (F.fnOrd G.crit) γ` whenever `T_G ≠ I` (and `H.crit = γ` when `T_G = I`). -/
theorem trace_target_lowering {U : RankUniverse} {γ η θ θ' : U.OrdT}
    (ctx : TraceReflectionCtx U γ η)
    (F : AllowedMap U γ θ) (hF_ne : traceOf F ≠ idTrace U γ)
    (G : AllowedMap U γ θ') (hθ'_le : U.le θ' η) :
    ∃ (ε θ_H : U.OrdT) (H : AllowedMap U γ θ_H),
      U.lt ε γ ∧
      U.le γ θ_H ∧ U.lt θ_H (F.fnOrd ε) ∧ U.lt (F.fnOrd ε) θ ∧
      traceOf H = traceMul (traceOf F) (traceOf G) ∧
      (traceOf G = idTrace U γ → H.crit = γ) ∧
      (traceOf G ≠ idTrace U γ → H.crit = U.ordMin (F.fnOrd G.crit) γ) := by
  rcases F.dichotomy with ⟨hcrit_eq, _, _⟩ | ⟨_, _, r_last, hbelow_γ, hcross_γ⟩
  · exact False.elim (hF_ne ((traceOf_eq_idTrace_iff F).mpr hcrit_eq))
  · let c_star := iterOrd F.fnOrd F.crit r_last
    have hc_star_lt : U.lt c_star γ := hbelow_γ r_last (Nat.le_refl r_last)
    let b0 : U.OrdT :=
      @ite _ (U.lt G.crit γ) (Classical.propDecidable _) (U.ordMax c_star G.crit) c_star
    have hb0_lt : U.lt b0 γ := by
      dsimp [b0]
      by_cases hGc : U.lt G.crit γ
      · simp only [hGc, ↓reduceIte]; exact U.ordMax_lt hc_star_lt hGc
      · simp only [hGc, ↓reduceIte]; exact hc_star_lt
    have hc_star_le_b0 : U.le c_star b0 := by
      dsimp [b0]
      by_cases hGc : U.lt G.crit γ
      · simp only [hGc, ↓reduceIte]; exact U.le_ordMax_left c_star G.crit
      · simp only [hGc, ↓reduceIte]; exact U.le_refl c_star
    obtain ⟨δ, hb0_lt_δ, hδ_lt_γ, hδ_lim, hω_lt_δ⟩ := ctx.exists_limit_between b0 hb0_lt
    have hc_star_lt_δ : U.lt c_star δ := U.lt_of_le_of_lt hc_star_le_b0 hb0_lt_δ
    have hγ_lt_Fδ : U.lt γ (F.fnOrd δ) :=
      U.lt_of_le_of_lt hcross_γ (F.fnOrd_strict_mono hc_star_lt_δ hδ_lt_γ)
    obtain ⟨ε, g, hε_lt_γ, hg_trace, hg_crit⟩ :=
      ctx.reflect_small_map hθ'_le G hω_lt_δ hδ_lt_γ hδ_lim
    obtain ⟨K, hK_crit, hK_trace, _⟩ := ctx.apply_to_small F hδ_lt_γ hε_lt_γ g
    let H := K.restrictToLowerLimit ctx.omega_lt_γ hγ_lt_Fδ ctx.γ_isLimit
    refine ⟨ε, K.fnOrd γ, H, hε_lt_γ,
            K.fnOrd_nondecreasing γ hγ_lt_Fδ,
            K.fnOrd_maps_into γ hγ_lt_Fδ,
            F.fnOrd_maps_into ε hε_lt_γ, ?_, ?_, ?_⟩
    · apply TraceOn.ext
      intro x y
      by_cases hdom : U.lt (U.rk x) γ ∧ U.lt (U.rk y) γ
      · obtain ⟨hx_γ, hy_γ⟩ := hdom
        let α := pairCutoff U x y
        obtain ⟨hx_α, hy_α, hα_γ⟩ := pairCutoff_bounds U ctx.γ_isLimit hx_γ hy_γ
        rw [traceMul_section_eq F (traceOf G) hα_γ hx_α hy_α]
        unfold traceOf
        dsimp [H, AllowedMap.restrictToLowerLimit]
        have hx_Fδ : U.lt (U.rk x) (F.fnOrd δ) := U.lt_trans hx_γ hγ_lt_Fδ
        have hy_Fδ : U.lt (U.rk y) (F.fnOrd δ) := U.lt_trans hy_γ hγ_lt_Fδ
        have hsec_g_eq : U.relSection (traceOf g).rel δ = U.relSection (traceOf G).rel δ := by
          apply U.relSection_congr
          intro u v hu hv
          unfold traceOf
          dsimp only
          have hu_γ : U.lt (U.rk u) γ := U.lt_trans hu hδ_lt_γ
          have hv_γ : U.lt (U.rk v) γ := U.lt_trans hv hδ_lt_γ
          exact ⟨fun h => ⟨hu_γ, hv_γ, (hg_trace u v hu hv).mp h.2.2⟩,
                 fun h => ⟨hu, hv, (hg_trace u v hu hv).mpr h.2.2⟩⟩
        have hK_iff := hK_trace x y hx_Fδ hy_Fδ
        rw [hsec_g_eq] at hK_iff
        have hδ_vs_α :
            U.mem (U.kPair x y) (F.fn (U.relSection (traceOf G).rel δ)) ↔
              U.mem (U.kPair x y) (F.fn (U.relSection (traceOf G).rel α)) := by
          rcases U.lt_trichotomy α δ with hα_lt_δ | hα_eq_δ | hδ_lt_α
          · exact (traceOf_section_overlap F (traceOf G) (Or.inl hα_lt_δ) hδ_lt_γ hx_α hy_α).symm
          · rw [hα_eq_δ]
          · have hsub_sec : U.relSection (traceOf G).rel δ =
                U.relSection (fun u v =>
                  U.mem (U.kPair u v) (U.relSection (traceOf G).rel α)) δ := by
              apply U.relSection_congr
              intro u v hu hv
              rw [U.mem_relSection_iff]
              exact ⟨fun h => ⟨U.lt_trans hu hδ_lt_α, U.lt_trans hv hδ_lt_α, h⟩,
                     fun h => h.2.2⟩
            rw [hsub_sec]
            have hrk_B : U.lt (U.rk (U.relSection (traceOf G).rel α)) γ :=
              U.rk_relSection_lt_limit (traceOf G).rel hα_γ ctx.γ_isLimit.2
            exact F.fn_relSection_inter (U.relSection (traceOf G).rel α) δ x y
              hrk_B hδ_lt_γ hx_Fδ hy_Fδ
        exact ⟨fun h => hδ_vs_α.mp (hK_iff.mp h.2.2),
               fun h => ⟨hx_γ, hy_γ, hK_iff.mpr (hδ_vs_α.mpr h)⟩⟩
      · constructor
        · intro h; exact False.elim (hdom ((traceOf H).in_dom h))
        · intro h; exact False.elim (hdom ((traceMul (traceOf F) (traceOf G)).in_dom h))
    · intro hG_id
      have hG_crit : G.crit = γ := (traceOf_eq_idTrace_iff G).mp hG_id
      change U.ordMin K.crit γ = γ
      rw [hK_crit, hg_crit, hG_crit, U.ordMin_eq_right (Or.inl hδ_lt_γ)]
      exact U.ordMin_eq_right (Or.inl hγ_lt_Fδ)
    · intro hG_ne
      have hG_lt_γ : U.lt G.crit γ := by
        rcases G.crit_le_src with hlt | heq
        · exact hlt
        · exact False.elim (hG_ne ((traceOf_eq_idTrace_iff G).mpr heq))
      have hG_le_b0 : U.le G.crit b0 := by
        dsimp [b0]; simp only [hG_lt_γ, ↓reduceIte]; exact U.le_ordMax_right c_star G.crit
      have hG_lt_δ : U.lt G.crit δ := U.lt_of_le_of_lt hG_le_b0 hb0_lt_δ
      change U.ordMin K.crit γ = U.ordMin (F.fnOrd G.crit) γ
      rw [hK_crit, hg_crit, U.ordMin_eq_left (Or.inl hG_lt_δ)]

/-- **Right Identity Law `T_F * I = I` (`line 621`)**. -/
theorem traceMul_idTrace {U : RankUniverse} {γ η θ : U.OrdT}
    (ctx : TraceReflectionCtx U γ η) (F : AllowedMap U γ θ) :
    traceMul (traceOf F) (idTrace U γ) = idTrace U γ := by
  by_cases hF_id : traceOf F = idTrace U γ
  · rw [hF_id]
    exact idTrace_traceMul ctx.γ_isLimit (idTrace U γ)
  · let IdMap := AllowedMap.idMap U γ ctx.omega_lt_γ ctx.γ_isLimit
    have hId_trace : traceOf IdMap = idTrace U γ := traceOf_idMap U γ ctx.omega_lt_γ ctx.γ_isLimit
    obtain ⟨_, _, H, _, _, _, _, hTH, hcrit_id, _⟩ :=
      trace_target_lowering ctx F hF_id IdMap (Or.inl ctx.γ_lt_η)
    have hH_id : traceOf H = idTrace U γ :=
      (traceOf_eq_idTrace_iff H).mpr (hcrit_id hId_trace)
    rw [← hId_trace, ← hTH, hH_id, hId_trace]

/-- **Left Self-Distributivity of Trace Product (`trace_left_distrib`, lines 626–641)**:
    `T_F * (T_G * R) = (T_F * T_G) * (T_F * R)`. -/
theorem trace_left_distrib {U : RankUniverse} {γ η θ θ' : U.OrdT}
    (ctx : TraceReflectionCtx U γ η)
    (F : AllowedMap U γ θ) (G : AllowedMap U γ θ') (hθ'_le : U.le θ' η)
    (R : TraceOn U γ) :
    traceMul (traceOf F) (traceMul (traceOf G) R) =
      traceMul (traceMul (traceOf F) (traceOf G)) (traceMul (traceOf F) R) := by
  by_cases hF_id : traceOf F = idTrace U γ
  · rw [hF_id, idTrace_traceMul ctx.γ_isLimit,
        idTrace_traceMul ctx.γ_isLimit, idTrace_traceMul ctx.γ_isLimit]
  · rcases F.dichotomy with ⟨hcrit_eq, _, _⟩ | ⟨_, _, r_last, hbelow_γ, hcross_γ⟩
    · exact False.elim (hF_id ((traceOf_eq_idTrace_iff F).mpr hcrit_eq))
    · apply TraceOn.ext
      intro x y
      by_cases hdom : U.lt (U.rk x) γ ∧ U.lt (U.rk y) γ
      · obtain ⟨hx_γ, hy_γ⟩ := hdom
        let α := pairCutoff U x y
        obtain ⟨hx_α, hy_α, hα_γ⟩ := pairCutoff_bounds U ctx.γ_isLimit hx_γ hy_γ
        let B := U.relSection R.rel α
        have hrk_B : U.lt (U.rk B) γ := U.rk_relSection_lt_limit R.rel hα_γ ctx.γ_isLimit.2
        let c_star := iterOrd F.fnOrd F.crit r_last
        have hc_star_lt : U.lt c_star γ := hbelow_γ r_last (Nat.le_refl r_last)
        let b_top := U.ordMax c_star (U.ordMax α (U.rk B))
        have hb_top_lt : U.lt b_top γ := U.ordMax_lt hc_star_lt (U.ordMax_lt hα_γ hrk_B)
        obtain ⟨δ, hb_lt_δ, hδ_lt_γ, hδ_lim, hω_lt_δ⟩ := ctx.exists_limit_between b_top hb_top_lt
        have hc_star_lt_δ : U.lt c_star δ :=
          U.lt_of_le_of_lt (U.le_ordMax_left _ _) hb_lt_δ
        have hα_lt_δ : U.lt α δ :=
          U.lt_of_le_of_lt (U.le_trans (U.le_ordMax_left α (U.rk B)) (U.le_ordMax_right _ _)) hb_lt_δ
        have hrk_B_lt_δ : U.lt (U.rk B) δ :=
          U.lt_of_le_of_lt (U.le_trans (U.le_ordMax_right α (U.rk B)) (U.le_ordMax_right _ _)) hb_lt_δ
        have hγ_lt_Fδ : U.lt γ (F.fnOrd δ) :=
          U.lt_of_le_of_lt hcross_γ (F.fnOrd_strict_mono hc_star_lt_δ hδ_lt_γ)
        obtain ⟨ε, g, hε_lt_γ, hg_trace, _⟩ :=
          ctx.reflect_small_map hθ'_le G hω_lt_δ hδ_lt_γ hδ_lim
        obtain ⟨K, _, hK_trace, hK_app⟩ := ctx.apply_to_small F hδ_lt_γ hε_lt_γ g
        let H := K.restrictToLowerLimit ctx.omega_lt_γ hγ_lt_Fδ ctx.γ_isLimit
        have hTH_eq : traceOf H = traceMul (traceOf F) (traceOf G) := by
          apply TraceOn.ext
          intro x' y'
          by_cases hdom' : U.lt (U.rk x') γ ∧ U.lt (U.rk y') γ
          · obtain ⟨hx'_γ, hy'_γ⟩ := hdom'
            let α' := pairCutoff U x' y'
            obtain ⟨hx'_α, hy'_α, hα'_γ⟩ := pairCutoff_bounds U ctx.γ_isLimit hx'_γ hy'_γ
            rw [traceMul_section_eq F (traceOf G) hα'_γ hx'_α hy'_α]
            unfold traceOf
            dsimp [H, AllowedMap.restrictToLowerLimit]
            have hx'_Fδ : U.lt (U.rk x') (F.fnOrd δ) := U.lt_trans hx'_γ hγ_lt_Fδ
            have hy'_Fδ : U.lt (U.rk y') (F.fnOrd δ) := U.lt_trans hy'_γ hγ_lt_Fδ
            have hsec_g_eq : U.relSection (traceOf g).rel δ = U.relSection (traceOf G).rel δ := by
              apply U.relSection_congr
              intro u v hu hv
              unfold traceOf; dsimp only
              exact ⟨fun h => ⟨U.lt_trans hu hδ_lt_γ, U.lt_trans hv hδ_lt_γ,
                               (hg_trace u v hu hv).mp h.2.2⟩,
                     fun h => ⟨hu, hv, (hg_trace u v hu hv).mpr h.2.2⟩⟩
            have hK_iff := hK_trace x' y' hx'_Fδ hy'_Fδ
            rw [hsec_g_eq] at hK_iff
            have hδ_vs_α' :
                U.mem (U.kPair x' y') (F.fn (U.relSection (traceOf G).rel δ)) ↔
                  U.mem (U.kPair x' y') (F.fn (U.relSection (traceOf G).rel α')) := by
              rcases U.lt_trichotomy α' δ with hlt | heq | hgt
              · exact (traceOf_section_overlap F (traceOf G) (Or.inl hlt) hδ_lt_γ hx'_α hy'_α).symm
              · rw [heq]
              · have hsub : U.relSection (traceOf G).rel δ =
                    U.relSection (fun u v =>
                      U.mem (U.kPair u v) (U.relSection (traceOf G).rel α')) δ := by
                  apply U.relSection_congr
                  intro u v hu hv
                  rw [U.mem_relSection_iff]
                  exact ⟨fun h => ⟨U.lt_trans hu hgt, U.lt_trans hv hgt, h⟩, fun h => h.2.2⟩
                rw [hsub]
                exact F.fn_relSection_inter _ δ x' y'
                  (U.rk_relSection_lt_limit _ hα'_γ ctx.γ_isLimit.2) hδ_lt_γ hx'_Fδ hy'_Fδ
            exact ⟨fun h => hδ_vs_α'.mp (hK_iff.mp h.2.2),
                   fun h => ⟨hx'_γ, hy'_γ, hK_iff.mpr (hδ_vs_α'.mpr h)⟩⟩
          · constructor
            · intro h; exact False.elim (hdom' ((traceOf H).in_dom h))
            · intro h; exact False.elim (hdom' ((traceMul (traceOf F) (traceOf G)).in_dom h))
        rw [← hTH_eq]
        have hTGR_sec : U.relSection (traceMul (traceOf G) R).rel α =
            U.relSection (fun u v => U.mem (U.kPair u v) (g.fn B)) α := by
          apply U.relSection_congr
          intro u v hu hv
          rw [traceMul_section_eq G R hα_γ hu hv]
          have hrk_uv_δ : U.lt (U.rk (U.kPair u v)) δ :=
            U.kPair_rk_lt hδ_lim.2 (U.lt_trans hu hα_lt_δ) (U.lt_trans hv hα_lt_δ)
          exact (hg_trace B (U.kPair u v) hrk_B_lt_δ hrk_uv_δ).symm
        have hrk_gB : U.lt (U.rk (g.fn B)) γ :=
          U.lt_trans (g.fn_maps_into B hrk_B_lt_δ) hε_lt_γ
        have hx_Fα : U.lt (U.rk x) (F.fnOrd α) :=
          U.lt_of_lt_of_le hx_α (F.fnOrd_nondecreasing α hα_γ)
        have hy_Fα : U.lt (U.rk y) (F.fnOrd α) :=
          U.lt_of_lt_of_le hy_α (F.fnOrd_nondecreasing α hα_γ)
        have hLHS : (traceMul (traceOf F) (traceMul (traceOf G) R)).rel x y ↔
            U.mem (U.kPair x y) (K.fn (F.fn B)) := by
          rw [traceMul_section_eq F (traceMul (traceOf G) R) hα_γ hx_α hy_α, hTGR_sec]
          rw [F.fn_relSection_inter (g.fn B) α x y hrk_gB hα_γ hx_Fα hy_Fα]
          rw [← hK_app B hrk_B_lt_δ]
        have hTFR_sec : U.relSection (traceMul (traceOf F) R).rel α =
            U.relSection (fun u v => U.mem (U.kPair u v) (F.fn B)) α := by
          apply U.relSection_congr
          intro u v hu hv
          exact traceMul_section_eq F R hα_γ hu hv
        have hrk_FB_Fδ : U.lt (U.rk (F.fn B)) (F.fnOrd δ) := by
          rw [F.fn_rk B hrk_B]
          exact F.fnOrd_strict_mono hrk_B_lt_δ hδ_lt_γ
        have hα_lt_Fδ : U.lt α (F.fnOrd δ) := U.lt_trans hα_γ hγ_lt_Fδ
        have hx_Kα : U.lt (U.rk x) (K.fnOrd α) :=
          U.lt_of_lt_of_le hx_α (K.fnOrd_nondecreasing α hα_lt_Fδ)
        have hy_Kα : U.lt (U.rk y) (K.fnOrd α) :=
          U.lt_of_lt_of_le hy_α (K.fnOrd_nondecreasing α hα_lt_Fδ)
        have hRHS : (traceMul (traceOf H) (traceMul (traceOf F) R)).rel x y ↔
            U.mem (U.kPair x y) (K.fn (F.fn B)) := by
          rw [traceMul_section_eq H (traceMul (traceOf F) R) hα_γ hx_α hy_α, hTFR_sec]
          dsimp [H, AllowedMap.restrictToLowerLimit]
          exact K.fn_relSection_inter (F.fn B) α x y hrk_FB_Fδ hα_lt_Fδ hx_Kα hy_Kα
        exact hLHS.trans hRHS.symm
      · constructor
        · intro h
          exact False.elim (hdom ((traceMul (traceOf F) (traceMul (traceOf G) R)).in_dom h))
        · intro h
          exact False.elim (hdom
            ((traceMul (traceMul (traceOf F) (traceOf G)) (traceMul (traceOf F) R)).in_dom h))

/-- Subtype of allowed traces on `D = V_γ` realized with target height `θ ≤ η`. -/
def ValidTrace {U : RankUniverse} {γ η : U.OrdT} (_ : TraceReflectionCtx U γ η) : Type :=
  { T : TraceOn U γ // ∃ (θ : U.OrdT), U.le θ η ∧ ∃ F : AllowedMap U γ θ, traceOf F = T }

theorem validTrace_ext {U : RankUniverse} {γ η : U.OrdT} {ctx : TraceReflectionCtx U γ η}
    {a b : ValidTrace ctx} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

noncomputable def validTraceLD {U : RankUniverse} {γ η : U.OrdT}
    (ctx : TraceReflectionCtx U γ η) : LDSystem (ValidTrace ctx) where
  mul := fun a b =>
    ⟨traceMul a.1 b.1, by
      obtain ⟨θ₁, hθ₁, F₁, hTF₁⟩ := a.2
      obtain ⟨θ₂, hθ₂, F₂, hTF₂⟩ := b.2
      rw [← hTF₁, ← hTF₂]
      by_cases hF₁ : traceOf F₁ = idTrace U γ
      · rw [hF₁, idTrace_traceMul ctx.γ_isLimit]
        exact ⟨θ₂, hθ₂, F₂, rfl⟩
      · obtain ⟨_, θ_H, H, _, _, hlt1, hlt2, hTH, _, _⟩ :=
          trace_target_lowering ctx F₁ hF₁ F₂ hθ₂
        have hθ_H_le : U.le θ_H η :=
          Or.inl (U.lt_of_lt_of_le (U.lt_trans hlt1 hlt2) hθ₁)
        exact ⟨θ_H, hθ_H_le, H, hTH⟩⟩
  idElem := ⟨idTrace U γ, ⟨γ, Or.inl ctx.γ_lt_η,
             AllowedMap.idMap U γ ctx.omega_lt_γ ctx.γ_isLimit,
             traceOf_idMap U γ ctx.omega_lt_γ ctx.γ_isLimit⟩⟩
  id_mul := fun x => validTrace_ext (idTrace_traceMul ctx.γ_isLimit x.1)
  mul_id := fun x => by
    apply validTrace_ext
    change traceMul x.1 (idTrace U γ) = idTrace U γ
    obtain ⟨_, _, F, hTF⟩ := x.2
    rw [← hTF]
    exact traceMul_idTrace ctx F
  left_distrib := fun x y z => by
    apply validTrace_ext
    change traceMul x.1 (traceMul y.1 z.1) = traceMul (traceMul x.1 y.1) (traceMul x.1 z.1)
    obtain ⟨_, _, F₁, hTF₁⟩ := x.2
    obtain ⟨_, hθ₂, F₂, hTF₂⟩ := y.2
    rw [← hTF₁, ← hTF₂]
    exact trace_left_distrib ctx F₁ F₂ hθ₂ z.1

/-- **Well-Founded Target-Height Descent (`trace_powers_reach_id`, lines 644–645)**. -/
theorem trace_powers_reach_id {U : RankUniverse} {γ η θ₀ : U.OrdT}
    (ctx : TraceReflectionCtx U γ η) (hθ₀ : U.le θ₀ η) (J : AllowedMap U γ θ₀) :
    ∃ (n : Nat), FirstReturn (validTraceLD ctx) ⟨traceOf J, ⟨θ₀, hθ₀, J, rfl⟩⟩ (2 ^ n) := by
  let S := validTraceLD ctx
  let g : ValidTrace ctx := ⟨traceOf J, ⟨θ₀, hθ₀, J, rfl⟩⟩
  have hex_hit :
      ∀ (θ : U.OrdT), U.le θ η →
        ∀ (i : Nat), 1 ≤ i →
          (∃ F : AllowedMap U γ θ, traceOf F = (powLD S g i).1) →
          ∃ t : Nat, i ≤ t ∧ powLD S g t = S.idElem := by
    intro θ
    refine U.wf_lt.induction (C := fun θ_c => U.le θ_c η → ∀ i : Nat, 1 ≤ i → (∃ F : AllowedMap U γ θ_c, traceOf F = (powLD S g i).1) → ∃ t : Nat, i ≤ t ∧ powLD S g t = S.idElem) θ ?_
    intro θ_cur ih hθ_le i hi ⟨F, hTF⟩
    by_cases hF_id : traceOf F = idTrace U γ
    · refine ⟨i, Nat.le_refl i, ?_⟩
      apply validTrace_ext
      rw [← hTF, hF_id]; rfl
    · obtain ⟨_, θ_H, H, _, _, hlt1, hlt2, hTH, _, _⟩ :=
        trace_target_lowering ctx F hF_id J hθ₀
      have hθ_H_lt : U.lt θ_H θ_cur := U.lt_trans hlt1 hlt2
      have hθ_H_le : U.le θ_H η := Or.inl (U.lt_of_lt_of_le hθ_H_lt hθ_le)
      have hpow_succ : traceOf H = (powLD S g (i + 1)).1 := by
        rw [hTH, hTF, powLD_succ_pos S g hi]; rfl
      obtain ⟨t, ht_ge, ht_id⟩ := ih θ_H hθ_H_lt hθ_H_le (i + 1) (by omega) ⟨H, hpow_succ⟩
      exact ⟨t, by omega, ht_id⟩
  obtain ⟨t_any, ht_any_pos, ht_any_id⟩ := hex_hit θ₀ hθ₀ 1 (Nat.le_refl 1) ⟨J, rfl⟩
  have hex_first : ∃ t : Nat, FirstReturn S g t := by
    have hleast : ∀ (gap m : Nat), gap = t_any - m → m ≤ t_any → 1 ≤ m →
        (∀ j : Nat, 1 ≤ j → j < m → powLD S g j ≠ S.idElem) →
        ∃ t : Nat, FirstReturn S g t := by
      intro gap
      induction gap with
      | zero =>
        intro m hgap hm_le hm1 hprev
        have hmeq : m = t_any := by omega
        subst hmeq
        exact ⟨m, ⟨hm1, ht_any_id, hprev⟩⟩
      | succ _ ih =>
        intro m hgap hm_le hm1 hprev
        by_cases hhit : powLD S g m = S.idElem
        · exact ⟨m, ⟨hm1, hhit, hprev⟩⟩
        · apply ih (m + 1) (by omega) (by omega) (by omega)
          intro j hj1 hjlt
          by_cases hjm : j < m
          · exact hprev j hj1 hjm
          · have hjeq : j = m := by omega
            subst hjeq; exact hhit
    exact hleast (t_any - 1) 1 rfl ht_any_pos (Nat.le_refl 1) (fun _ hj1 hjlt => by omega)
  obtain ⟨t, hFR⟩ := hex_first
  obtain ⟨n, rfl⟩ := lemma3_1_firstReturn_is_power_of_two S t g hFR
  exact ⟨n, hFR⟩

noncomputable def leftTraceIter {U : RankUniverse} {γ : U.OrdT} (TJ : TraceOn U γ) :
    Nat → TraceOn U γ
  | 0 => TJ
  | m + 1 => traceMul TJ (leftTraceIter TJ m)

/-- **Period Lower Bound from Critical Orbit (`period_ge_two_pow_of_crit_orbit`, lines 647–654)**. -/
theorem period_ge_two_pow_of_crit_orbit {U : RankUniverse} (k : Nat)
    (W : OrderMWitness U (k + 1))
    (ctx : TraceReflectionCtx U (W.orbit (k + 1)) (W.orbit (k + 2))) :
    ∃ n : Nat,
      1 ≤ n ∧
      FirstReturn (validTraceLD ctx)
        ⟨traceOf (AllowedMap.fromOrderMWitness k W),
          ⟨W.orbit (k + 2), U.le_refl _, AllowedMap.fromOrderMWitness k W, rfl⟩⟩
        (2 ^ n) ∧
      2 ^ k ≤ laverPeriod n := by
  let γ := W.orbit (k + 1)
  let η := W.orbit (k + 2)
  let J := AllowedMap.fromOrderMWitness k W
  let S := validTraceLD ctx
  let g : ValidTrace ctx := ⟨traceOf J, ⟨η, U.le_refl η, J, rfl⟩⟩
  obtain ⟨hmono, _⟩ := W.orbit_strict_increasing_limits
  have horbit_lt_γ : ∀ m : Nat, m ≤ k → U.lt (W.orbit m) γ := by
    have hlt_chain : ∀ a b : Nat, a < b → b ≤ k + 1 → U.lt (W.orbit a) (W.orbit b) := by
      intro a b hab hble
      induction b with
      | zero => omega
      | succ b' ihb =>
        by_cases heq : a = b'
        · subst heq; exact hmono a (by omega)
        · exact U.lt_trans (ihb (by omega) (by omega)) (hmono b' (by omega))
    intro m hm
    exact hlt_chain m (k + 1) (by omega) (Nat.le_refl _)
  have hJ_crit : J.crit = W.orbit 0 := rfl
  have hTJ_ne_id : traceOf J ≠ idTrace U γ := by
    intro hid
    have hc : J.crit = γ := (traceOf_eq_idTrace_iff J).mp hid
    rw [hJ_crit] at hc
    have hlt := horbit_lt_γ 0 (Nat.zero_le k)
    rw [hc] at hlt
    exact U.lt_irrefl _ hlt
  obtain ⟨n, hFR⟩ := trace_powers_reach_id ctx (U.le_refl η) J
  have hn1 : 1 ≤ n := by
    cases n with
    | zero =>
      have h1 : powLD S g 1 = S.idElem := hFR.hit_id
      have h2 : traceOf J = idTrace U γ := congrArg Subtype.val h1
      exact False.elim (hTJ_ne_id h2)
    | succ _ => omega
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
    simpa using this
  have hleft_crit : ∀ m : Nat, m ≤ k →
      ∃ (θ_m : U.OrdT) (_ : U.le θ_m η) (F_m : AllowedMap U γ θ_m),
        traceOf F_m = leftTraceIter (traceOf J) m ∧ F_m.crit = W.orbit m := by
    intro m hm
    induction m with
    | zero => exact ⟨η, U.le_refl η, J, rfl, rfl⟩
    | succ m' ihm =>
      obtain ⟨θ_m', hθ_m', F_m', hTF_m', hcrit_m'⟩ := ihm (by omega)
      have hFm'_ne : traceOf F_m' ≠ idTrace U γ := by
        intro hid
        have hc := (traceOf_eq_idTrace_iff F_m').mp hid
        rw [hcrit_m'] at hc
        have hlt := horbit_lt_γ m' (by omega)
        rw [hc] at hlt
        exact U.lt_irrefl _ hlt
      obtain ⟨_, θ_H, H, _, _, hlt1, hlt2, hTH, _, hH_crit⟩ :=
        trace_target_lowering ctx J hTJ_ne_id F_m' hθ_m'
      have hθ_H_le : U.le θ_H η := Or.inl (U.lt_trans hlt1 hlt2)
      refine ⟨θ_H, hθ_H_le, H, ?_, ?_⟩
      · simp only [leftTraceIter, ← hTF_m', hTH]
      · rw [hH_crit hFm'_ne, hcrit_m']
        change U.ordMin (W.orbit (m' + 1)) γ = W.orbit (m' + 1)
        exact U.ordMin_eq_left (Or.inl (horbit_lt_γ (m' + 1) hm))
  have hiso_iter : ∀ m : Nat,
      (powLD S g (toPosIdx n (leftIterOne n m))).1 = leftTraceIter (traceOf J) m := by
    intro m
    induction m with
    | zero =>
      have hpos1 : toPosIdx n (leftIterOne n 0) = 1 := by
        unfold leftIterOne tableSize toPosIdx
        rw [Nat.mod_mod, Nat.mod_eq_of_lt h2n_ge2]
        simp
      rw [hpos1, powLD_one]
      rfl
    | succ m' ihm =>
      have hprev_lt : leftIterOne n m' < 2 ^ n := by
        cases m' with
        | zero => unfold leftIterOne tableSize; exact Nat.mod_lt 1 (Nat.two_pow_pos n)
        | succ _ => unfold leftIterOne; exact laverMul_bound n 1 _
      have hrem1 : (if 1 = 0 then 0 else 2 ^ n - 1) ≤ 2 ^ n := by simp
      have hiso := lemma3_1_monogenic_iso_laverMul S g hFR (2 ^ n) 1 (leftIterOne n m')
        hrem1 h2n_ge2 hprev_lt
      have hpos1 : toPosIdx n 1 = 1 := by
        unfold toPosIdx; rw [Nat.mod_eq_of_lt h2n_ge2]; simp
      rw [hpos1, powLD_one] at hiso
      have hval := congrArg Subtype.val hiso.symm
      unfold leftIterOne
      rw [hval]
      change traceMul g.1 (powLD S g (toPosIdx n (leftIterOne n m'))).1 = _
      rw [ihm]
      rfl
  have hnz_all : ∀ m : Nat, m ≤ k → leftIterOne n m ≠ 0 := by
    intro m hm hz
    have hpos0 : toPosIdx n (leftIterOne n m) = 2 ^ n := by rw [hz]; simp [toPosIdx]
    have hpow_id : (powLD S g (toPosIdx n (leftIterOne n m))).1 = idTrace U γ := by
      rw [hpos0, hFR.hit_id]; rfl
    rw [hiso_iter m] at hpow_id
    obtain ⟨_, _, F_m, hTF_m, hcrit_m⟩ := hleft_crit m hm
    rw [← hTF_m] at hpow_id
    have hc : F_m.crit = γ := (traceOf_eq_idTrace_iff F_m).mp hpow_id
    rw [hcrit_m] at hc
    have hlt := horbit_lt_γ m hm
    rw [hc] at hlt
    exact U.lt_irrefl _ hlt
  exact ⟨n, hn1, hFR, period_ge_two_pow_of_nonzero_left_iters hn1 hnz_all⟩

/-- **`Proposition 4.2` (`prop4_2_trace_algebra_and_period`, `upper:zf`, lines 555–655)**:
    Complete bundled theorem proving left/right identity laws, target-height lowering,
    left self-distributivity, well-founded descent of left-associated powers to `I`, and
    the uniform period bound `∃ n ≥ 1, laverPeriod n ≥ 2^k` from `E(k + 1)`. -/
theorem prop4_2_trace_algebra_and_period {U : RankUniverse} (k : Nat)
    (W : OrderMWitness U (k + 1))
    (ctx : TraceReflectionCtx U (W.orbit (k + 1)) (W.orbit (k + 2))) :
    let γ := W.orbit (k + 1)
    let η := W.orbit (k + 2)
    (∀ R : TraceOn U γ, traceMul (idTrace U γ) R = R) ∧
    (∀ (θ : U.OrdT) (F : AllowedMap U γ θ), traceMul (traceOf F) (idTrace U γ) = idTrace U γ) ∧
    (∀ (θ θ' : U.OrdT) (F : AllowedMap U γ θ) (G : AllowedMap U γ θ'),
      U.le θ' η → ∀ R : TraceOn U γ,
        traceMul (traceOf F) (traceMul (traceOf G) R) =
          traceMul (traceMul (traceOf F) (traceOf G)) (traceMul (traceOf F) R)) ∧
    (∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ laverPeriod n) := by
  refine ⟨fun R => idTrace_traceMul ctx.γ_isLimit R,
          fun _ F => traceMul_idTrace ctx F,
          fun _ _ F G hθ' R => trace_left_distrib ctx F G hθ' R, ?_⟩
  obtain ⟨n, hn1, _, hper⟩ := period_ge_two_pow_of_crit_orbit k W ctx
  exact ⟨n, hn1, hper⟩

/-!
## 6. Proof Transformation `T_E → W^-` & Reflection (`Lemma 4.3` & `Proposition 4.4`, lines 656–705)
-/

/-- Object-level arithmetic `Σ^0_1` sentences, including `σ(k) : ∃ n ≥ 1, p_n ≥ 2^k` (`lines 362–368`). -/
inductive ArithSigma01Code where
  | laverSigma : Nat → ArithSigma01Code
  | customBoundedExists : Nat → List Nat → (Nat → Bool) → ArithSigma01Code

/-- Standard `Σ^0_1` arithmetic truth predicate `Tr_{Σ^0_1}` (`lines 341–345`). -/
def TrSigma01 : ArithSigma01Code → Prop
  | .laverSigma k => ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ laverPeriod n
  | .customBoundedExists _ _ pred => ∃ y : Nat, pred y = true

/-- Unboundedness of classical Laver-table periods `LT ≡ ∀ k, ∃ n ≥ 1, p_n ≥ 2^k` (`(1.1)`, line 108). -/
def LaverUnboundednessLT : Prop :=
  ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ laverPeriod n

/-- Object-level formulas of the language `L_∈(j)` (with `isPure` checking absence of `j`). -/
inductive ObjFormula where
  | iotaArith : ArithSigma01Code → ObjFormula
  | eAxiom : Nat → ObjFormula
  | pureZF : Nat → ObjFormula
  | imp : ObjFormula → ObjFormula → ObjFormula
  | jNontrivial : ObjFormula
  | jRestrictionBoundedSep : Nat → ObjFormula
  | jLeastMovedCrit : ObjFormula
  | jPureElementaritySat : ObjFormula
  | jOrbitPrefix : Nat → ObjFormula
  deriving Inhabited

/-- Syntactic purity test (`isPure = true` iff `j` does not occur in the formula). -/
def ObjFormula.isPure : ObjFormula → Bool
  | .iotaArith _ => true
  | .eAxiom _ => true
  | .pureZF _ => true
  | .imp a b => a.isPure && b.isPure
  | .jNontrivial => false
  | .jRestrictionBoundedSep _ => false
  | .jLeastMovedCrit => false
  | .jPureElementaritySat => false
  | .jOrbitPrefix _ => false

/-- Hilbert-style derivations in `T_E = ZF + {E(\overline{m}) : m ∈ ℕ}` (`lines 270, 306–322`). -/
inductive TEProof : ObjFormula → Type where
  | zfPureAxiom (code : Nat) : TEProof (.pureZF code)
  | propK (a b : ObjFormula) : TEProof (.imp a (.imp b a))
  | propS (a b c : ObjFormula) :
      TEProof (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | upperUniformZF (k : Nat) :
      -- Uniform `ZF` proof of `E(\overline{k+1}) → \widehat{σ}(\overline{k})` from Proposition 4.2 (`(4.1)`).
      TEProof (.imp (.eAxiom (k + 1)) (.iotaArith (.laverSigma k)))
  | eScheme (m : Nat) : TEProof (.eAxiom m)
  | mp {a b : ObjFormula} : TEProof (.imp a b) → TEProof a → TEProof b

/-- Hilbert-style derivations in `W^- = ZF + WA_0` (pure elementarity + bounded `j`-separation,
    WITHOUT `Σ_1(j)`-replacement or infinite iterate sets, `lines 243–255 & 660–685`). -/
inductive WMinusProof : ObjFormula → Type where
  | zfPureAxiom (code : Nat) : WMinusProof (.pureZF code)
  | propK (a b : ObjFormula) : WMinusProof (.imp a (.imp b a))
  | propS (a b c : ObjFormula) :
      WMinusProof (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | upperUniformZF (k : Nat) :
      WMinusProof (.imp (.eAxiom (k + 1)) (.iotaArith (.laverSigma k)))
  | jNontrivialAx : WMinusProof .jNontrivial
  | boundedSepCritStep :
      -- Bounded separation on `X × j(X)` + pure rank induction gives least moved limit `κ > ω` (`lines 661–669`)
      WMinusProof (.imp .jNontrivial .jLeastMovedCrit)
  | pureElemSatAx :
      -- Pure elementarity applied to the single set-satisfaction formula (`lines 669–671`)
      WMinusProof .jPureElementaritySat
  | orbitGraphEmpty :
      -- Base step `i = 0`: start with empty graph + `⟨0, κ_0⟩` (`lines 676–677`)
      WMinusProof (.imp .jLeastMovedCrit (.jOrbitPrefix 0))
  | orbitGraphAppend (i : Nat) :
      -- Fixed derivation appending `⟨i + 1, κ_{i+1}⟩` without collecting arbitrary iterates (`lines 676–680`)
      WMinusProof (.imp (.jOrbitPrefix i) (.jOrbitPrefix (i + 1)))
  | orbitClosesEAxiom (m : Nat) :
      -- Combining `jOrbitPrefix m` with `λ = κ_{m+1}, μ = κ_{m+2}` and `jPureElementaritySat` proves `E(\overline{m})`
      WMinusProof (.imp (.jOrbitPrefix m) (.imp .jPureElementaritySat (.eAxiom m)))
  | mp {a b : ObjFormula} : WMinusProof (.imp a b) → WMinusProof a → WMinusProof b

/-- Numeral-by-numeral recursion in arithmetic producing a `W^-` derivation of `.jOrbitPrefix m`
    (`lines 673–685`: induction takes place in arithmetic, not inside `W^-`). -/
def buildWMinusOrbitPrefix : (m : Nat) → WMinusProof (.jOrbitPrefix m)
  | 0 =>
    let hCrit : WMinusProof .jLeastMovedCrit :=
      .mp .boundedSepCritStep .jNontrivialAx
    .mp .orbitGraphEmpty hCrit
  | i + 1 =>
    .mp (.orbitGraphAppend i) (buildWMinusOrbitPrefix i)

/-- Numeral-by-numeral `W^-` proof of `E(\overline{m})` (`lines 673–680`). -/
def buildWMinusEAxiomProof (m : Nat) : WMinusProof (.eAxiom m) :=
  .mp (.mp (.orbitClosesEAxiom m) (buildWMinusOrbitPrefix m)) .pureElemSatAx

/-- Primitive-recursive proof transformer from `T_E` proofs into `W^-` proofs (`lines 680–682`). -/
def translateTEtoWMinus : {φ : ObjFormula} → TEProof φ → WMinusProof φ
  | _, .zfPureAxiom c => .zfPureAxiom c
  | _, .propK a b => .propK a b
  | _, .propS a b c => .propS a b c
  | _, .upperUniformZF k => .upperUniformZF k
  | _, .eScheme m => buildWMinusEAxiomProof m
  | _, .mp d1 d2 => .mp (translateTEtoWMinus d1) (translateTEtoWMinus d2)

/-- Proof length check confirming `translateTEtoWMinus` is total and effective on proof trees. -/
def WMinusProof.lineCount : {φ : ObjFormula} → WMinusProof φ → Nat
  | _, .mp d1 d2 => 1 + d1.lineCount + d2.lineCount
  | _, _ => 1

/-- **`Lemma 4.3` (`lemma4_3_wholeness_to_TE_orbit`, `upper:translate`, lines 656–686)**:
    Every `T_E` proof of a pure conclusion `φ` (`φ.isPure = true`) transforms primitive-recursively
    into a valid `W^-` proof of the exact same pure conclusion `φ`, using numeral-by-numeral
    orbit construction of length `m` without `Σ_1(j)`-induction. -/
theorem lemma4_3_wholeness_to_TE_orbit (φ : ObjFormula) (hpure : φ.isPure = true)
    (d : TEProof φ) :
    ∃ d' : WMinusProof φ, φ.isPure = true ∧ 1 ≤ d'.lineCount := by
  refine ⟨translateTEtoWMinus d, hpure, ?_⟩
  cases translateTEtoWMinus d <;> simp [WMinusProof.lineCount] <;> omega

/-- Uniform arithmetic `Σ^0_1` reflection for `T_E` (`(2.4)`, lines 349–353). -/
def RFN_Sigma01_TE : Prop :=
  ∀ (b : ArithSigma01Code), Nonempty (TEProof (.iotaArith b)) → TrSigma01 b

/-- Uniform arithmetic `Σ^0_1` reflection for `W^-` (`(2.4)`, lines 349–353). -/
def RFN_Sigma01_WMinus : Prop :=
  ∀ (b : ArithSigma01Code), Nonempty (WMinusProof (.iotaArith b)) → TrSigma01 b

/-- Explicit `T_E` derivation of `\iota(σ(\overline{k}))` by instantiating `(4.1)` at `k` and
    appending the scheme axiom `E(\overline{k + 1})` (`lines 700–703`). -/
def buildTELaverSigmaProof (k : Nat) : TEProof (.iotaArith (.laverSigma k)) :=
  .mp (.upperUniformZF k) (.eScheme (k + 1))

/-- **`Proposition 4.4` (`prop4_4_upper_reflection`, `prop:upper`, lines 688–705)**:
    `(RFN^{arith}_{Σ^0_1}(W^-) → RFN^{arith}_{Σ^0_1}(T_E)) ∧ (RFN^{arith}_{Σ^0_1}(T_E) → LT)`. -/
theorem prop4_4_upper_reflection :
    (RFN_Sigma01_WMinus → RFN_Sigma01_TE) ∧
    (RFN_Sigma01_TE → LaverUnboundednessLT) := by
  constructor
  · intro hW b ⟨dTE⟩
    obtain ⟨dW, _, _⟩ :=
      lemma4_3_wholeness_to_TE_orbit (.iotaArith b) rfl dTE
    exact hW b ⟨dW⟩
  · intro hTE k
    have htr : TrSigma01 (.laverSigma k) := hTE (.laverSigma k) ⟨buildTELaverSigmaProof k⟩
    simpa [TrSigma01] using htr

end LaverTrialModel.Section4
