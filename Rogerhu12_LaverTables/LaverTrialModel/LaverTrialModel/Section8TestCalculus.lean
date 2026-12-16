/-
Copyright (c) 2026 Formal Audit Package. All rights reserved.
Standalone zero-Mathlib (`Init`-only) Lean 4 formalization of Section 8.1
("A structure from arbitrarily long failing trials — Decisions with finite support",
`selection.tex`, lines 1505–1626) of `lt-n-huge-en.tex`, including the structural
trial, slot `(5.4)`, prefix-test, command-compression (`Lemma 5.2`, `Lemma 5.3`),
label preorder (`Lemma 6.1`), formula sign-duality (`Lemma 6.2`), and synchronized
record (`Proposition 7.4`) machinery, realization invariances, the three open-extension
lemmas, stage-by-stage greedy request completion, common realizations, and Decision
Equivalence `(8.2)`.
-/

namespace LaverTrialModel.Section8

/-!
## 1. Bounded Arithmetic Syntax (`Tr_bd`) & Failing-Trial Negation `(8.1)` (`bad`)
-/

inductive BoundedTerm where
  | var : Nat → BoundedTerm
  | zero : BoundedTerm
  | succ : BoundedTerm → BoundedTerm
  | add : BoundedTerm → BoundedTerm → BoundedTerm
  | mul : BoundedTerm → BoundedTerm → BoundedTerm
  | exp : BoundedTerm → BoundedTerm → BoundedTerm
  deriving DecidableEq, Repr

inductive BoundedArithCode where
  | eq : BoundedTerm → BoundedTerm → BoundedArithCode
  | lt : BoundedTerm → BoundedTerm → BoundedArithCode
  | neg : BoundedArithCode → BoundedArithCode
  | conj : BoundedArithCode → BoundedArithCode → BoundedArithCode
  | bEx : Nat → BoundedTerm → BoundedArithCode → BoundedArithCode
  deriving DecidableEq, Repr

def updateNatEnv (env : Nat → Nat) (v val : Nat) : Nat → Nat :=
  fun w => if w = v then val else env w

def evalBoundedTerm (env : Nat → Nat) : BoundedTerm → Nat
  | .var v => env v
  | .zero => 0
  | .succ t => evalBoundedTerm env t + 1
  | .add t₁ t₂ => evalBoundedTerm env t₁ + evalBoundedTerm env t₂
  | .mul t₁ t₂ => evalBoundedTerm env t₁ * evalBoundedTerm env t₂
  | .exp t₁ t₂ => (evalBoundedTerm env t₁) ^ (evalBoundedTerm env t₂)

def evalBoundedCode : BoundedArithCode → (Nat → Nat) → Bool
  | .eq t₁ t₂, env => decide (evalBoundedTerm env t₁ = evalBoundedTerm env t₂)
  | .lt t₁ t₂, env => decide (evalBoundedTerm env t₁ < evalBoundedTerm env t₂)
  | .neg δ, env => !(evalBoundedCode δ env)
  | .conj δ₁ δ₂, env => evalBoundedCode δ₁ env && evalBoundedCode δ₂ env
  | .bEx v bound ψ, env =>
    let bnd := evalBoundedTerm env bound
    let rec checkBelow : Nat → Bool
      | 0 => false
      | k + 1 => evalBoundedCode ψ (updateNatEnv env v k) || checkBelow k
    checkBelow bnd

theorem evalBoundedCode_bEx_iff (v : Nat) (bound : BoundedTerm) (ψ : BoundedArithCode)
    (env : Nat → Nat) :
    evalBoundedCode (.bEx v bound ψ) env = true ↔
      ∃ i : Nat, i < evalBoundedTerm env bound ∧
        evalBoundedCode ψ (updateNatEnv env v i) = true := by
  conv => lhs; unfold evalBoundedCode
  suffices h : ∀ m : Nat,
      evalBoundedCode.checkBelow v ψ env m = true ↔
        ∃ i : Nat, i < m ∧ evalBoundedCode ψ (updateNatEnv env v i) = true from
    h (evalBoundedTerm env bound)
  intro m
  induction m with
  | zero => simp [evalBoundedCode.checkBelow]
  | succ k ih =>
    simp only [evalBoundedCode.checkBelow, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hhere | ⟨i, hi, hψ⟩
      · exact ⟨k, by omega, hhere⟩
      · exact ⟨i, by omega, hψ⟩
    · intro ⟨i, hi, hψ⟩
      by_cases hik : i = k
      · subst hik; exact Or.inl hψ
      · exact Or.inr ⟨i, by omega, hψ⟩

def mkThetaEnv (params : List Nat) (x : Nat) (ys : List Nat) : Nat → Nat :=
  fun idx =>
    if idx < params.length then
      params[idx]!
    else if idx = params.length then
      x
    else
      let wIdx := idx - (params.length + 1)
      if wIdx < ys.length then ys[wIdx]! else 0

def TrBoundedMatrix (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (x : Nat) (ys : List Nat) : Prop :=
  ys.length = arityY ∧ evalBoundedCode θ (mkThetaEnv params x ys) = true

/-- Failing-trial property `(8.1)` (`bad`, lines 1510–1513):
    `¬ ∃ \vec y < s, Tr_bd(θ, \vec a, x, \vec y)`. -/
def IsBadInputAtLevel (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (s x : Nat) : Prop :=
  ¬ ∃ ys : List Nat,
      (∀ y : Nat, y ∈ ys → y < s) ∧ TrBoundedMatrix θ params arityY x ys

/-!
## 2. Columns, Edges `(5.1)`, Row System `M`, Cells, Short Edges `Lemma 5.2`, and Slots `(5.4)`
-/

def IsColumn (s H : Nat) (S : Nat → Nat) : Prop :=
  (∀ i : Nat, i < H → S i < S (i + 1)) ∧ S H < s

theorem IsColumn.entry_lt_of_lt {s H : Nat} {S : Nat → Nat} (hcol : IsColumn s H S) :
    ∀ {i j : Nat}, i < j → j ≤ H → S i < S j := by
  intro i j hij hjH
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him; exact hcol.1 i (by omega)
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hcol.1 m (by omega))

theorem IsColumn.entry_le_of_le {s H : Nat} {S : Nat → Nat} (hcol : IsColumn s H S)
    {i j : Nat} (hij : i ≤ j) (hjH : j ≤ H) : S i ≤ S j := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (hcol.entry_lt_of_lt (by omega) hjH)

theorem IsColumn.entry_lt_s {s H : Nat} {S : Nat → Nat} (hcol : IsColumn s H S)
    {i : Nat} (hi : i ≤ H) : S i < s :=
  Nat.lt_of_le_of_lt (hcol.entry_le_of_le hi (Nat.le_refl H)) hcol.2

theorem IsColumn.dropTop {s H : Nat} {S : Nat → Nat} (hH : 1 ≤ H) (hcol : IsColumn s H S) :
    IsColumn s (H - 1) S :=
  ⟨fun i hi => hcol.1 i (by omega), hcol.entry_lt_s (by omega)⟩

abbrev fin0_6 : Fin 6 := ⟨0, by decide⟩
abbrev fin5_6 : Fin 6 := ⟨5, by decide⟩

/-- Cells (`lines 775–782`): bottom cell `\mathbf{0}` or positive cell `(p_c, A^c_0..5)`. -/
inductive CellVal where
  | bottom : CellVal
  | pos : Nat → (Fin 6 → Nat) → CellVal

def CellVal.WellFormedAt (baseTop t : Nat) : CellVal → Prop
  | .bottom => True
  | .pos p A =>
    baseTop < p ∧
    p < A fin0_6 ∧
    (∀ i : Nat, (hi : i + 1 < 6) → A ⟨i, by omega⟩ < A ⟨i + 1, hi⟩) ∧
    A fin5_6 < t

theorem CellVal.WellFormedAt.mono_time {baseTop t₁ t₂ : Nat} {c : CellVal}
    (hle : t₁ ≤ t₂) (hwf : c.WellFormedAt baseTop t₁) : c.WellFormedAt baseTop t₂ := by
  cases c with
  | bottom => trivial
  | pos _ _ => exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, Nat.lt_of_lt_of_le hwf.2.2.2 hle⟩

theorem CellVal.pos_coord_lt_last {baseTop t p : Nat} {A : Fin 6 → Nat}
    (hwf : (CellVal.pos p A).WellFormedAt baseTop t) :
    ∀ idx : Fin 6, p < A idx ∧ A idx ≤ A fin5_6 := by
  obtain ⟨_, hp0, hstep, _⟩ := hwf
  have hchain : ∀ k : Nat, (hk : k < 6) → p < A ⟨k, hk⟩ ∧
      (∀ m : Nat, (hm : m < 6) → k ≤ m → A ⟨k, hk⟩ ≤ A ⟨m, hm⟩) := by
    intro k hk
    have hp_lt : p < A ⟨k, hk⟩ := by
      induction k with
      | zero => exact hp0
      | succ k' ihk => exact Nat.lt_trans (ihk (by omega)) (hstep k' hk)
    refine ⟨hp_lt, ?_⟩
    intro m hm hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; exact Nat.le_refl _
    | succ m' ihm =>
      by_cases hkm' : k = m' + 1
      · subst hkm'; exact Nat.le_refl _
      · have h1 := ihm (by omega) (by omega)
        have h2 := hstep m' hm
        omega
  intro ⟨k, hk⟩
  obtain ⟨h1, h2⟩ := hchain k hk
  exact ⟨h1, h2 5 (by decide) (by omega)⟩

def CellLt : CellVal → CellVal → Prop
  | .bottom, .pos _ _ => True
  | .pos _ Ab, .pos pc _ => Ab fin5_6 < pc
  | _, .bottom => False

def CellLe (b c : CellVal) : Prop :=
  b = c ∨ CellLt b c

theorem CellLt.irrefl (bTop t : Nat) : ∀ c : CellVal, c.WellFormedAt bTop t → ¬ CellLt c c
  | .bottom, _, h => h
  | .pos _ _, hwf, h => by
    dsimp [CellLt] at h
    have hp_lt := (CellVal.pos_coord_lt_last hwf fin5_6).1
    omega

theorem CellLt.trans (bTop t : Nat) {a b c : CellVal}
    (hbwf : b.WellFormedAt bTop t)
    (hab : CellLt a b) (hbc : CellLt b c) : CellLt a c := by
  cases a with
  | bottom =>
    cases c with
    | bottom => cases b <;> exact hbc
    | pos _ _ => trivial
  | pos _ _ =>
    cases b with
    | bottom => exact False.elim hab
    | pos _ _ =>
      cases c with
      | bottom => exact False.elim hbc
      | pos _ _ =>
        dsimp [CellLt] at hab hbc ⊢
        have hpb_lt := (CellVal.pos_coord_lt_last hbwf fin5_6).1
        omega

/-- Permitted row system `\mathcal{M} = \{J : Fix(J, B_H + 1)\}` at table level `s` (`Section 3.1 & 5.1`),
    extended by identity outside `[0, s]` so `actPos idRow t = t` holds everywhere. -/
structure RowActionSystem (s : Nat) where
  baseTop : Nat
  baseTop_lt_s : baseTop < s
  Row : Type
  idRow : Row
  comp : Row → Row → Row
  rack : Row → Row → Row
  actPos : Row → Nat → Nat
  act_id : ∀ t : Nat, actPos idRow t = t
  act_comp : ∀ (K J : Row) (t : Nat), actPos (comp K J) t = actPos K (actPos J t)
  act_rack_eq : ∀ (J K : Row) (t : Nat), actPos (rack J K) (actPos J t) = actPos J (actPos K t)
  comp_id_left : ∀ J : Row, comp idRow J = J
  comp_id_right : ∀ J : Row, comp J idRow = J
  comp_assoc : ∀ L K J : Row, comp (comp L K) J = comp L (comp K J)
  rack_comp_left : ∀ (J K P : Row), rack (comp J K) P = rack J (rack K P)
  comp_rack_self : ∀ (J K : Row), comp (rack J K) J = comp J K
  act_nondecreasing : ∀ (J : Row) (t : Nat), t ≤ actPos J t
  act_bound : ∀ (J : Row) (t : Nat), t ≤ s → actPos J t ≤ s
  act_strict_mono :
    ∀ (J : Row) {t₁ t₂ : Nat}, t₁ < t₂ → actPos J t₂ < s → actPos J t₁ < actPos J t₂
  fix_base : ∀ (J : Row) (t : Nat), t ≤ baseTop → actPos J t = t

namespace RowActionSystem

def Fix {s : Nat} (R : RowActionSystem s) (J : R.Row) (u : Nat) : Prop :=
  ∀ t : Nat, t < u → R.actPos J t = t

theorem fix_idRow {s : Nat} (R : RowActionSystem s) (u : Nat) : R.Fix R.idRow u :=
  fun t _ => R.act_id t

theorem act_mono_le {s : Nat} (R : RowActionSystem s) (J : R.Row) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ s) : R.actPos J t₁ ≤ R.actPos J t₂ := by
  by_cases heq : t₁ = t₂
  · subst heq; exact Nat.le_refl _
  · by_cases hsat : R.actPos J t₂ < s
    · exact Nat.le_of_lt (R.act_strict_mono J (by omega) hsat)
    · have hb2 := R.act_bound J t₂ ht₂
      have hb1 := R.act_bound J t₁ (by omega)
      omega

theorem act_lt_s_mono {s : Nat} (R : RowActionSystem s) (J : R.Row) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (hunsat : R.actPos J t₂ < s) : R.actPos J t₁ ≤ R.actPos J t₂ := by
  have ht₂_le_s : t₂ ≤ s := Nat.le_of_lt (Nat.lt_of_le_of_lt (R.act_nondecreasing J t₂) hunsat)
  exact R.act_mono_le J hle ht₂_le_s

def actCol {s : Nat} (R : RowActionSystem s) (J : R.Row) (S : Nat → Nat) : Nat → Nat :=
  fun i => R.actPos J (S i)

theorem actCol_id {s : Nat} (R : RowActionSystem s) (S : Nat → Nat) :
    R.actCol R.idRow S = S := by
  funext i; exact R.act_id (S i)

theorem actCol_comp {s : Nat} (R : RowActionSystem s) (K J : R.Row) (S : Nat → Nat) :
    R.actCol K (R.actCol J S) = R.actCol (R.comp K J) S := by
  funext i; exact (R.act_comp K J (S i)).symm

theorem actCol_isColumn {s H : Nat} (R : RowActionSystem s) (J : R.Row) {S : Nat → Nat}
    (hcol : IsColumn s H S) (hunsat : R.actPos J (S H) < s) :
    IsColumn s H (R.actCol J S) := by
  refine ⟨fun i hi => ?_, hunsat⟩
  have h1 : S i < S (i + 1) := hcol.1 i hi
  have h2 : R.actPos J (S (i + 1)) ≤ R.actPos J (S H) :=
    R.act_lt_s_mono J (hcol.entry_le_of_le (by omega) (Nat.le_refl H)) hunsat
  exact R.act_strict_mono J h1 (Nat.lt_of_le_of_lt h2 hunsat)

def actCell {s : Nat} (R : RowActionSystem s) (J : R.Row) : CellVal → CellVal
  | .bottom => .bottom
  | .pos p A => .pos (R.actPos J p) (fun idx => R.actPos J (A idx))

theorem actCell_id {s : Nat} (R : RowActionSystem s) :
    ∀ c : CellVal, R.actCell R.idRow c = c
  | .bottom => rfl
  | .pos p A => by
    dsimp [actCell]
    have hA : (fun idx : Fin 6 => R.actPos R.idRow (A idx)) = A := by
      funext idx; exact R.act_id (A idx)
    rw [R.act_id p, hA]

theorem actCell_comp {s : Nat} (R : RowActionSystem s) (K J : R.Row) :
    ∀ c : CellVal, R.actCell K (R.actCell J c) = R.actCell (R.comp K J) c
  | .bottom => rfl
  | .pos p A => by
    dsimp [actCell]
    have hA : (fun idx : Fin 6 => R.actPos K (R.actPos J (A idx))) =
        (fun idx : Fin 6 => R.actPos (R.comp K J) (A idx)) := by
      funext idx; exact (R.act_comp K J (A idx)).symm
    rw [← R.act_comp K J p, hA]

theorem actCell_rack_eq {s : Nat} (R : RowActionSystem s) (J P : R.Row) :
    ∀ c : CellVal, R.actCell (R.rack J P) (R.actCell J c) = R.actCell J (R.actCell P c)
  | .bottom => rfl
  | .pos p A => by
    dsimp [actCell]
    have hA : (fun idx : Fin 6 => R.actPos (R.rack J P) (R.actPos J (A idx))) =
        (fun idx : Fin 6 => R.actPos J (R.actPos P (A idx))) := by
      funext idx; exact R.act_rack_eq J P (A idx)
    rw [R.act_rack_eq J P p, hA]

theorem actCell_fix_of_wf {s : Nat} (R : RowActionSystem s) (J : R.Row) {t : Nat}
    (hfix : R.Fix J t) :
    ∀ c : CellVal, c.WellFormedAt R.baseTop t → R.actCell J c = c
  | .bottom, _ => rfl
  | .pos p A, hwf => by
    dsimp [actCell]
    have hA5 : A fin5_6 < t := hwf.2.2.2
    have hp_lt : p < t := by
      have := (CellVal.pos_coord_lt_last hwf fin5_6).1
      omega
    have hA : (fun idx : Fin 6 => R.actPos J (A idx)) = A := by
      funext idx
      have := (CellVal.pos_coord_lt_last hwf idx).2
      exact hfix (A idx) (by omega)
    rw [hfix p hp_lt, hA]

theorem actCell_fixes_below {s : Nat} (R : RowActionSystem s) (P : R.Row)
    {b : CellVal} {pc : Nat} {Ac : Fin 6 → Nat} {t : Nat}
    (hbwf : b.WellFormedAt R.baseTop t)
    (hfix : R.Fix P pc) (hlt : CellLt b (.pos pc Ac)) :
    R.actCell P b = b := by
  cases b with
  | bottom => rfl
  | pos pb Ab =>
    dsimp [CellLt] at hlt
    exact R.actCell_fix_of_wf P hfix (.pos pb Ab)
      ⟨hbwf.1, hbwf.2.1, hbwf.2.2.1, hlt⟩

theorem actCell_wf {s : Nat} (R : RowActionSystem s) (J : R.Row) {t : Nat}
    (hJt_lt : R.actPos J t < s) :
    ∀ {c : CellVal}, c.WellFormedAt R.baseTop t →
      (R.actCell J c).WellFormedAt R.baseTop (R.actPos J t)
  | .bottom, _ => trivial
  | .pos p A, hwf => by
    have ⟨hbp, hp0, hstep, hA5⟩ := hwf
    have hJA5_lt : R.actPos J (A fin5_6) < R.actPos J t :=
      R.act_strict_mono J hA5 hJt_lt
    have hJA5_s : R.actPos J (A fin5_6) < s := Nat.lt_trans hJA5_lt hJt_lt
    have hfixB : R.actPos J R.baseTop = R.baseTop := R.fix_base J R.baseTop (Nat.le_refl _)
    have hJA0_s : R.actPos J (A fin0_6) < s :=
      Nat.lt_of_le_of_lt
        (R.act_lt_s_mono J (CellVal.pos_coord_lt_last hwf fin0_6).2 hJA5_s) hJA5_s
    have hJp_lt_JA0 : R.actPos J p < R.actPos J (A fin0_6) :=
      R.act_strict_mono J hp0 hJA0_s
    have hb_lt_Jp : R.baseTop < R.actPos J p := by
      have h := R.act_strict_mono J hbp (Nat.lt_trans hJp_lt_JA0 hJA0_s)
      rwa [hfixB] at h
    refine ⟨hb_lt_Jp, hJp_lt_JA0, ?_, hJA5_lt⟩
    intro i hi
    have hJAi1_s : R.actPos J (A ⟨i + 1, hi⟩) < s :=
      Nat.lt_of_le_of_lt
        (R.act_lt_s_mono J (CellVal.pos_coord_lt_last hwf ⟨i + 1, hi⟩).2 hJA5_s) hJA5_s
    exact R.act_strict_mono J (hstep i hi) hJAi1_s

theorem actCell_inj_iff {s : Nat} (R : RowActionSystem s) (J : R.Row) {t : Nat}
    (hJt_lt : R.actPos J t < s) {c₁ c₂ : CellVal}
    (hwf1 : c₁.WellFormedAt R.baseTop t) (hwf2 : c₂.WellFormedAt R.baseTop t) :
    R.actCell J c₁ = R.actCell J c₂ ↔ c₁ = c₂ := by
  constructor
  · intro heq
    have hinj : ∀ {u v : Nat}, u < t → v < t → R.actPos J u = R.actPos J v → u = v := by
      intro u v hu hv huv
      by_cases hlt : u < v
      · have hv_s : R.actPos J v < s :=
          Nat.lt_of_le_of_lt (R.act_lt_s_mono J (Nat.le_of_lt hv) hJt_lt) hJt_lt
        have := R.act_strict_mono J hlt hv_s
        omega
      · by_cases hgt : v < u
        · have hu_s : R.actPos J u < s :=
            Nat.lt_of_le_of_lt (R.act_lt_s_mono J (Nat.le_of_lt hu) hJt_lt) hJt_lt
          have := R.act_strict_mono J hgt hu_s
          omega
        · omega
    cases c₁ with
    | bottom =>
      cases c₂ with
      | bottom => rfl
      | pos _ _ => cases heq
    | pos p₁ A₁ =>
      cases c₂ with
      | bottom => cases heq
      | pos p₂ A₂ =>
        dsimp [actCell] at heq
        injection heq with hp hA
        have hp1_lt : p₁ < t := by
          have := (CellVal.pos_coord_lt_last hwf1 fin5_6).1
          have := hwf1.2.2.2; omega
        have hp2_lt : p₂ < t := by
          have := (CellVal.pos_coord_lt_last hwf2 fin5_6).1
          have := hwf2.2.2.2; omega
        have hp_eq : p₁ = p₂ := hinj hp1_lt hp2_lt hp
        have hA_eq : A₁ = A₂ := by
          funext idx
          have h1 : A₁ idx < t := by
            have := (CellVal.pos_coord_lt_last hwf1 idx).2
            have := hwf1.2.2.2; omega
          have h2 : A₂ idx < t := by
            have := (CellVal.pos_coord_lt_last hwf2 idx).2
            have := hwf2.2.2.2; omega
          exact hinj h1 h2 (congrFun hA idx)
        rw [hp_eq, hA_eq]
  · intro h; rw [h]

theorem actCell_lt_iff {s : Nat} (R : RowActionSystem s) (J : R.Row) {t : Nat}
    (hJt_lt : R.actPos J t < s) {c₁ c₂ : CellVal}
    (hwf1 : c₁.WellFormedAt R.baseTop t) (hwf2 : c₂.WellFormedAt R.baseTop t) :
    CellLt (R.actCell J c₁) (R.actCell J c₂) ↔ CellLt c₁ c₂ := by
  cases c₁ with
  | bottom =>
    cases c₂ <;> simp [actCell, CellLt]
  | pos p₁ A₁ =>
    cases c₂ with
    | bottom => simp [actCell, CellLt]
    | pos p₂ A₂ =>
      dsimp [actCell, CellLt]
      have hA5_lt : A₁ fin5_6 < t := hwf1.2.2.2
      have hp2_lt : p₂ < t := by
        have := (CellVal.pos_coord_lt_last hwf2 fin5_6).1
        have := hwf2.2.2.2; omega
      have hJA5_s : R.actPos J (A₁ fin5_6) < s :=
        Nat.lt_of_le_of_lt (R.act_lt_s_mono J (Nat.le_of_lt hA5_lt) hJt_lt) hJt_lt
      have hJp2_s : R.actPos J p₂ < s :=
        Nat.lt_of_le_of_lt (R.act_lt_s_mono J (Nat.le_of_lt hp2_lt) hJt_lt) hJt_lt
      constructor
      · intro hJlt
        by_cases hlt : A₁ fin5_6 < p₂
        · exact hlt
        · have hge : p₂ ≤ A₁ fin5_6 := by omega
          have hJge : R.actPos J p₂ ≤ R.actPos J (A₁ fin5_6) := R.act_lt_s_mono J hge hJA5_s
          omega
      · intro hlt
        exact R.act_strict_mono J hlt hJp2_s

/-- Edge `S → T` of height `H` (`(5.1)`, lines 740–744). -/
def IsEdge {s : Nat} (R : RowActionSystem s) (H : Nat) (S T : Nat → Nat) : Prop :=
  IsColumn s H S ∧
  IsColumn s H T ∧
  S H < T 0 ∧
  ∀ r : Nat, 1 ≤ r → r ≤ H →
    ∃ Q : R.Row,
      R.Fix Q (S 0) ∧
      (∀ i : Nat, i < r → R.actPos Q (S i) = T i) ∧
      R.actPos Q (T (r - 1)) ≤ T r

theorem edge_comp {s H : Nat} (R : RowActionSystem s)
    (hfix_rack : ∀ (J K : R.Row) (u : Nat), R.Fix K u → R.Fix (R.rack J K) (R.actPos J u))
    {S T V : Nat → Nat}
    (hST : R.IsEdge H S T) (hTV : R.IsEdge H T V) :
    R.IsEdge H S V := by
  obtain ⟨hcolS, hcolT, hST_gap, hwitST⟩ := hST
  obtain ⟨_, hcolV, hTV_gap, hwitTV⟩ := hTV
  refine ⟨hcolS, hcolV, ?_, ?_⟩
  · have hT0_le_TH : T 0 ≤ T H := hcolT.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
    omega
  · intro r hr1 hrH
    obtain ⟨Q, hfixQ, hmapQ, hlastQ⟩ := hwitST r hr1 hrH
    obtain ⟨D, hfixD, hmapD, hlastD⟩ := hwitTV r hr1 hrH
    refine ⟨R.rack D Q, ?_, ?_, ?_⟩
    · have hS0_lt_T0 : S 0 < T 0 := by
        have := hcolS.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        omega
      have hDS0 : R.actPos D (S 0) = S 0 := hfixD (S 0) hS0_lt_T0
      have hfr := hfix_rack D Q (S 0) hfixQ
      rwa [hDS0] at hfr
    · intro i hi
      have hSi_lt_T0 : S i < T 0 := by
        have := hcolS.entry_le_of_le (by omega : i ≤ H) (Nat.le_refl H)
        omega
      calc
        R.actPos (R.rack D Q) (S i) = R.actPos (R.rack D Q) (R.actPos D (S i)) := by
          rw [hfixD (S i) hSi_lt_T0]
        _ = R.actPos D (R.actPos Q (S i)) := R.act_rack_eq D Q (S i)
        _ = R.actPos D (T i) := by rw [hmapQ i hi]
        _ = V i := hmapD i hi
    · have hDVr1 : V (r - 1) = R.actPos D (T (r - 1)) := (hmapD (r - 1) (by omega)).symm
      have hVr_lt_s : V r < s := hcolV.entry_lt_s hrH
      have hDVr1_s : R.actPos D (V (r - 1)) < s := Nat.lt_of_le_of_lt hlastD hVr_lt_s
      have hTr_le_Vr1 : T r ≤ V (r - 1) := by
        have h1 : T r ≤ T H := hcolT.entry_le_of_le hrH (Nat.le_refl H)
        have h2 : V 0 ≤ V (r - 1) := hcolV.entry_le_of_le (Nat.zero_le _) (by omega)
        omega
      have hDTr_s : R.actPos D (T r) < s :=
        Nat.lt_of_le_of_lt (R.act_lt_s_mono D hTr_le_Vr1 hDVr1_s) hDVr1_s
      calc
        R.actPos (R.rack D Q) (V (r - 1))
          = R.actPos (R.rack D Q) (R.actPos D (T (r - 1))) := by rw [hDVr1]
        _ = R.actPos D (R.actPos Q (T (r - 1))) := R.act_rack_eq D Q (T (r - 1))
        _ ≤ R.actPos D (T r) := R.act_lt_s_mono D hlastQ hDTr_s
        _ ≤ R.actPos D (V (r - 1)) := R.act_lt_s_mono D hTr_le_Vr1 hDVr1_s
        _ ≤ V r := hlastD

theorem edge_act {s H : Nat} (R : RowActionSystem s)
    (hfix_rack : ∀ (J K : R.Row) (u : Nat), R.Fix K u → R.Fix (R.rack J K) (R.actPos J u))
    (J : R.Row) {S T : Nat → Nat}
    (hST : R.IsEdge H S T) (hunsat : R.actPos J (T H) < s) :
    R.IsEdge H (R.actCol J S) (R.actCol J T) := by
  obtain ⟨hcolS, hcolT, hST_gap, hwitST⟩ := hST
  have hJT0_le : R.actPos J (T 0) ≤ R.actPos J (T H) :=
    R.act_lt_s_mono J (hcolT.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hunsat
  have hJT0_s : R.actPos J (T 0) < s := Nat.lt_of_le_of_lt hJT0_le hunsat
  have hJSH_lt : R.actPos J (S H) < R.actPos J (T 0) :=
    R.act_strict_mono J hST_gap hJT0_s
  have hJSH_s : R.actPos J (S H) < s := Nat.lt_trans hJSH_lt hJT0_s
  refine ⟨R.actCol_isColumn J hcolS hJSH_s,
          R.actCol_isColumn J hcolT hunsat, hJSH_lt, ?_⟩
  intro r hr1 hrH
  obtain ⟨Q, hfixQ, hmapQ, hlastQ⟩ := hwitST r hr1 hrH
  refine ⟨R.rack J Q, hfix_rack J Q (S 0) hfixQ, ?_, ?_⟩
  · intro i hi
    dsimp [actCol]
    rw [R.act_rack_eq J Q (S i), hmapQ i hi]
  · dsimp [actCol]
    rw [R.act_rack_eq J Q (T (r - 1))]
    have hJTr_s : R.actPos J (T r) < s :=
      Nat.lt_of_le_of_lt (R.act_lt_s_mono J (hcolT.entry_le_of_le hrH (Nat.le_refl H)) hunsat) hunsat
    exact R.act_lt_s_mono J hlastQ hJTr_s

theorem edge_chain_comp {s H : Nat} (R : RowActionSystem s)
    (hfix_rack : ∀ (J K : R.Row) (u : Nat), R.Fix K u → R.Fix (R.rack J K) (R.actPos J u))
    (cols : Nat → (Nat → Nat)) {a b : Nat} (hab : a < b)
    (hstep : ∀ i : Nat, a ≤ i → i < b → R.IsEdge H (cols i) (cols (i + 1))) :
    R.IsEdge H (cols a) (cols b) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases ham : a = m
    · subst ham; exact hstep a (Nat.le_refl a) (by omega)
    · exact R.edge_comp hfix_rack
        (ih (by omega) (fun i h1 h2 => hstep i h1 (by omega)))
        (hstep m (by omega) (by omega))

end RowActionSystem

/-!
## 3. Auxiliary Atoms, Formulas, Two-Sorted Variable Substitution, Commands `(5.6)` & `(6.3)` Sign Tests
-/

inductive ParamSort where
  | cellSort : ParamSort
  | labelSort : ParamSort
  | bottomSort : ParamSort
  deriving DecidableEq, Repr

inductive AuxAtom where
  | cellEq : Nat → Nat → AuxAtom
  | cellLt : Nat → Nat → AuxAtom
  | cellIsBottom : Nat → AuxAtom
  | labelHasCell : Nat → Nat → AuxAtom
  | labelCellLt : Nat → Nat → AuxAtom
  | readAtom : Nat → Nat → Nat → AuxAtom
  | numEq : Nat → Nat → AuxAtom
  | numLt : Nat → Nat → AuxAtom
  | isZero : Nat → AuxAtom
  | succAtom : Nat → Nat → AuxAtom
  | addAtom : Nat → Nat → Nat → AuxAtom
  | mulAtom : Nat → Nat → Nat → AuxAtom
  | expAtom : Nat → Nat → Nat → AuxAtom
  | boundedPred : BoundedArithCode → List Nat → AuxAtom
  deriving DecidableEq, Repr

def AuxAtom.rank : AuxAtom → Nat
  | .readAtom _ _ _ => 2
  | _ => 0

def AuxAtom.maxVar : AuxAtom → Nat
  | .cellEq a b => max a b
  | .cellLt a b => max a b
  | .cellIsBottom a => a
  | .labelHasCell a b => max a b
  | .labelCellLt a b => max a b
  | .readAtom a b c => max a (max b c)
  | .numEq a b => max a b
  | .numLt a b => max a b
  | .isZero a => a
  | .succAtom a b => max a b
  | .addAtom a b c => max a (max b c)
  | .mulAtom a b c => max a (max b c)
  | .expAtom a b c => max a (max b c)
  | .boundedPred _ args => args.foldl max 0

theorem foldl_max_le_iff (args : List Nat) (init bound : Nat) :
    args.foldl max init ≤ bound ↔ init ≤ bound ∧ ∀ v : Nat, v ∈ args → v ≤ bound := by
  induction args generalizing init with
  | nil =>
    simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
    constructor
    · intro ⟨⟨hinit, hhd⟩, htl⟩
      refine ⟨hinit, fun v hv => ?_⟩
      rcases hv with rfl | hmem
      · exact hhd
      · exact htl v hmem
    · intro ⟨hinit, hall⟩
      exact ⟨⟨hinit, hall hd (Or.inl rfl)⟩, fun v hv => hall v (Or.inr hv)⟩

/-- Two-sorted variable substitution on `AuxAtom`: `σc` maps cell variables,
    `σl` maps label/number variables. -/
def AuxAtom.substVars (σc σl : Nat → Nat) : AuxAtom → AuxAtom
  | .cellEq a b => .cellEq (σc a) (σc b)
  | .cellLt a b => .cellLt (σc a) (σc b)
  | .cellIsBottom a => .cellIsBottom (σc a)
  | .labelHasCell a b => .labelHasCell (σl a) (σc b)
  | .labelCellLt a b => .labelCellLt (σl a) (σc b)
  | .readAtom a b c => .readAtom (σl a) (σl b) (σl c)
  | .numEq a b => .numEq (σl a) (σl b)
  | .numLt a b => .numLt (σl a) (σl b)
  | .isZero a => .isZero (σl a)
  | .succAtom a b => .succAtom (σl a) (σl b)
  | .addAtom a b c => .addAtom (σl a) (σl b) (σl c)
  | .mulAtom a b c => .mulAtom (σl a) (σl b) (σl c)
  | .expAtom a b c => .expAtom (σl a) (σl b) (σl c)
  | .boundedPred δ args => .boundedPred δ (args.map σl)

theorem AuxAtom.substVars_rank (σc σl : Nat → Nat) (at_ : AuxAtom) :
    (at_.substVars σc σl).rank = at_.rank := by
  cases at_ <;> rfl

inductive AuxFormula where
  | atom : AuxAtom → AuxFormula
  | neg : AuxFormula → AuxFormula
  | conj : AuxFormula → AuxFormula → AuxFormula
  | exCell : Nat → AuxFormula → AuxFormula
  | exLabel : Nat → AuxFormula → AuxFormula
  | exNum : Nat → AuxFormula → AuxFormula
  deriving DecidableEq, Repr

def AuxFormula.maxVar : AuxFormula → Nat
  | .atom at_ => at_.maxVar
  | .neg ψ => ψ.maxVar
  | .conj ψ₁ ψ₂ => max ψ₁.maxVar ψ₂.maxVar
  | .exCell v ψ => max v ψ.maxVar
  | .exLabel v ψ => max v ψ.maxVar
  | .exNum v ψ => max v ψ.maxVar

def updateVarMap (σ : Nat → Nat) (v w : Nat) : Nat → Nat :=
  fun u => if u = v then w else σ u

def maxImgBelow (σ : Nat → Nat) : Nat → Nat
  | 0 => σ 0
  | k + 1 => max (σ (k + 1)) (maxImgBelow σ k)

theorem le_maxImgBelow (σ : Nat → Nat) : ∀ {M u : Nat}, u ≤ M → σ u ≤ maxImgBelow σ M
  | 0, u, hu => by
    have h0 : u = 0 := by omega
    subst h0; exact Nat.le_refl _
  | k + 1, u, hu => by
    dsimp [maxImgBelow]
    by_cases huk : u = k + 1
    · subst huk; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxImgBelow σ (by omega)) (Nat.le_max_right _ _)

/-- Capture-avoiding two-sorted variable substitution on `AuxFormula` (`line 1650`). -/
def AuxFormula.substFree (σc σl : Nat → Nat) : AuxFormula → AuxFormula
  | .atom at_ => .atom (at_.substVars σc σl)
  | .neg ψ => .neg (ψ.substFree σc σl)
  | .conj ψ₁ ψ₂ => .conj (ψ₁.substFree σc σl) (ψ₂.substFree σc σl)
  | .exCell v ψ =>
    let M := max v ψ.maxVar
    let v' := 1 + max M (maxImgBelow σc M)
    .exCell v' (ψ.substFree (updateVarMap σc v v') σl)
  | .exLabel v ψ =>
    let M := max v ψ.maxVar
    let v' := 1 + max M (maxImgBelow σl M)
    .exLabel v' (ψ.substFree σc (updateVarMap σl v v'))
  | .exNum v ψ =>
    let M := max v ψ.maxVar
    let v' := 1 + max M (maxImgBelow σl M)
    .exNum v' (ψ.substFree σc (updateVarMap σl v v'))

def AuxFormula.depth : AuxFormula → Nat
  | .atom _ => 0
  | .neg ψ => ψ.depth
  | .conj ψ₁ ψ₂ => 1 + max ψ₁.depth ψ₂.depth
  | .exCell _ ψ => 1 + ψ.depth
  | .exLabel _ ψ => 1 + ψ.depth
  | .exNum _ ψ => 1 + ψ.depth

theorem AuxFormula.substFree_depth (φ : AuxFormula) (σc σl : Nat → Nat) :
    (φ.substFree σc σl).depth = φ.depth := by
  induction φ generalizing σc σl with
  | atom _ => rfl
  | neg ψ ih => exact ih σc σl
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp [AuxFormula.substFree, AuxFormula.depth]
    rw [ih₁ σc σl, ih₂ σc σl]
  | exCell v ψ ih =>
    dsimp [AuxFormula.substFree, AuxFormula.depth]
    rw [ih _ _]
  | exLabel v ψ ih =>
    dsimp [AuxFormula.substFree, AuxFormula.depth]
    rw [ih _ _]
  | exNum v ψ ih =>
    dsimp [AuxFormula.substFree, AuxFormula.depth]
    rw [ih _ _]

def signDualCost : Nat → Nat
  | 0 => 1
  | e + 1 => 4 * signDualCost e + 5

inductive CondTest where
  | atomSign : Bool → AuxAtom → CondTest
  | command : List (Nat × ParamSort) → List CondTest → CondTest
  deriving Repr

def rejectTest (A : CondTest) : CondTest :=
  .command [] [A]

def bindingQualRank : List (Nat × ParamSort) → Nat
  | [] => 0
  | (_, .bottomSort) :: rest => bindingQualRank rest
  | (_, .cellSort) :: _ => 6
  | (_, .labelSort) :: _ => 6

def maxTestRankList : List CondTest → Nat
  | [] => 0
  | A :: rest => max (CondTest.rankAux A) (maxTestRankList rest)
where
  CondTest.rankAux : CondTest → Nat
    | .atomSign _ at_ => at_.rank
    | .command bindings Δ => 1 + max (bindingQualRank bindings) (maxTestRankList Δ)

abbrev CondTest.rk (A : CondTest) : Nat := maxTestRankList.CondTest.rankAux A

def maxBindingVar : List (Nat × ParamSort) → Nat
  | [] => 0
  | (v, _) :: rest => max v (maxBindingVar rest)

def maxTestVarList : List CondTest → Nat
  | [] => 0
  | A :: rest => max (CondTest.maxVarAux A) (maxTestVarList rest)
where
  CondTest.maxVarAux : CondTest → Nat
    | .atomSign _ at_ => at_.maxVar
    | .command bindings Δ => max (maxBindingVar bindings) (maxTestVarList Δ)

abbrev CondTest.maxVar (A : CondTest) : Nat := maxTestVarList.CondTest.maxVarAux A

theorem rejectTest_rk (A : CondTest) : (rejectTest A).rk = A.rk + 1 := by
  dsimp [rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux, bindingQualRank, maxTestRankList]
  have h1 : max 0 (max A.rk 0) = A.rk := by
    rw [Nat.max_zero, Nat.zero_max]
  change 1 + max 0 (max A.rk 0) = A.rk + 1
  rw [h1, Nat.add_comm]

theorem command_qual_rk_lt (bindings : List (Nat × ParamSort)) (Δ : List CondTest) :
    bindingQualRank bindings < (CondTest.command bindings Δ).rk := by
  dsimp [CondTest.rk, maxTestRankList.CondTest.rankAux]
  have h := Nat.le_max_left (bindingQualRank bindings) (maxTestRankList Δ)
  omega

theorem command_mem_rk_lt (bindings : List (Nat × ParamSort)) (Δ : List CondTest) :
    ∀ B : CondTest, B ∈ Δ → B.rk < (CondTest.command bindings Δ).rk := by
  suffices h : ∀ (L : List CondTest) (B : CondTest), B ∈ L → B.rk ≤ maxTestRankList L by
    intro B hB
    dsimp [CondTest.rk, maxTestRankList.CondTest.rankAux]
    have h1 := h Δ B hB
    have h2 := Nat.le_max_right (bindingQualRank bindings) (maxTestRankList Δ)
    have h3 := Nat.le_trans h1 h2
    change B.rk < 1 + max (bindingQualRank bindings) (maxTestRankList Δ)
    omega
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro B hB
    dsimp [maxTestRankList]
    rcases List.mem_cons.mp hB with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih B hmem) (Nat.le_max_right _ _)

theorem command_mem_maxVar_le (bindings : List (Nat × ParamSort)) (Δ : List CondTest) :
    ∀ B : CondTest, B ∈ Δ → B.maxVar ≤ (CondTest.command bindings Δ).maxVar := by
  suffices h : ∀ (L : List CondTest) (B : CondTest), B ∈ L → B.maxVar ≤ maxTestVarList L by
    intro B hB
    dsimp [CondTest.maxVar, maxTestVarList.CondTest.maxVarAux]
    exact Nat.le_trans (h Δ B hB) (Nat.le_max_right _ _)
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro B hB
    dsimp [maxTestVarList]
    rcases List.mem_cons.mp hB with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih B hmem) (Nat.le_max_right _ _)

def freshBindingsAux (M : Nat) (σc σl : Nat → Nat) :
    List (Nat × ParamSort) → List (Nat × ParamSort) × (Nat → Nat) × (Nat → Nat)
  | [] => ([], σc, σl)
  | (v, .cellSort) :: rest =>
    let v' := 1 + max M (maxImgBelow σc M)
    let res := freshBindingsAux M (updateVarMap σc v v') σl rest
    ((v', .cellSort) :: res.1, res.2.1, res.2.2)
  | (v, .labelSort) :: rest =>
    let v' := 1 + max M (maxImgBelow σl M)
    let res := freshBindingsAux M σc (updateVarMap σl v v') rest
    ((v', .labelSort) :: res.1, res.2.1, res.2.2)
  | (v, .bottomSort) :: rest =>
    let v' := 1 + max M (maxImgBelow σl M)
    let res := freshBindingsAux M σc (updateVarMap σl v v') rest
    ((v', .bottomSort) :: res.1, res.2.1, res.2.2)

theorem freshBindingsAux_qualRank (M : Nat) (σc σl : Nat → Nat)
    (bs : List (Nat × ParamSort)) :
    bindingQualRank (freshBindingsAux M σc σl bs).1 = bindingQualRank bs := by
  induction bs generalizing σc σl with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨v, srt⟩
    cases srt with
    | cellSort => rfl
    | labelSort => rfl
    | bottomSort =>
      dsimp [freshBindingsAux, bindingQualRank]
      exact ih σc _

/-- Capture-avoiding two-sorted substitution on `CondTest`. -/
def CondTest.substFree (σc σl : Nat → Nat) : CondTest → CondTest
  | .atomSign sign at_ => .atomSign sign (at_.substVars σc σl)
  | .command bindings Δ =>
    let M := max (maxBindingVar bindings) (maxTestVarList Δ)
    let fb := freshBindingsAux M σc σl bindings
    let rec mapList (τc τl : Nat → Nat) : List CondTest → List CondTest
      | [] => []
      | B :: rest => B.substFree τc τl :: mapList τc τl rest
    .command fb.1 (mapList fb.2.1 fb.2.2 Δ)

theorem CondTest.substFree_rk :
    ∀ (A : CondTest) (σc σl : Nat → Nat), (A.substFree σc σl).rk = A.rk := by
  intro A
  refine @WellFounded.induction CondTest _ (measure (sizeOf : CondTest → Nat)).wf
    (fun A => ∀ (σc σl : Nat → Nat), (A.substFree σc σl).rk = A.rk) A ?_
  intro A ih σc σl
  cases A with
  | atomSign sign at_ =>
    dsimp [CondTest.substFree, CondTest.rk, maxTestRankList.CondTest.rankAux]
    exact at_.substVars_rank σc σl
  | command bindings Δ =>
    let M := max (maxBindingVar bindings) (maxTestVarList Δ)
    let fb := freshBindingsAux M σc σl bindings
    dsimp [CondTest.substFree, CondTest.rk, maxTestRankList.CondTest.rankAux]
    rw [freshBindingsAux_qualRank M σc σl bindings]
    suffices hL : ∀ (L : List CondTest),
        (∀ B : CondTest, B ∈ L → sizeOf B < sizeOf (CondTest.command bindings Δ)) →
        maxTestRankList (CondTest.substFree.mapList fb.2.1 fb.2.2 L) = maxTestRankList L by
      rw [hL Δ (fun B hB => by
        have := List.sizeOf_lt_of_mem hB
        simp only [CondTest.command.sizeOf_spec]; omega)]
    intro L
    induction L with
    | nil => intro _; rfl
    | cons B rest ihL =>
      intro hm
      dsimp [CondTest.substFree.mapList, maxTestRankList]
      have hrkB := ih B (hm B (List.mem_cons_self ..)) fb.2.1 fb.2.2
      have hrest := ihL (fun B' hB' => hm B' (List.mem_cons_of_mem B hB'))
      change max (B.substFree _ _).rk _ = max B.rk _
      rw [hrkB, hrest]

/-- `(6.3)` (`signs`, lines 1042–1055) translation of an `AuxFormula` into `D_φ^+, D_φ^-`. -/
def formulaSignTest : Bool → AuxFormula → CondTest
  | sign, .atom at_ => .atomSign sign at_
  | sign, .neg ψ => formulaSignTest (!sign) ψ
  | true, .conj ψ₁ ψ₂ =>
    rejectTest (.command [] [formulaSignTest true ψ₁, formulaSignTest true ψ₂])
  | false, .conj ψ₁ ψ₂ =>
    .command [] [rejectTest (formulaSignTest false ψ₁), rejectTest (formulaSignTest false ψ₂)]
  | true, .exCell v ψ =>
    rejectTest (.command [(v, .cellSort)] [formulaSignTest true ψ])
  | false, .exCell v ψ =>
    .command [(v, .cellSort)] [rejectTest (formulaSignTest false ψ)]
  | true, .exLabel v ψ =>
    rejectTest (.command [(v, .labelSort)] [formulaSignTest true ψ])
  | false, .exLabel v ψ =>
    .command [(v, .labelSort)] [rejectTest (formulaSignTest false ψ)]
  | true, .exNum v ψ =>
    rejectTest (.command [(v, .bottomSort)] [formulaSignTest true ψ])
  | false, .exNum v ψ =>
    .command [(v, .bottomSort)] [rejectTest (formulaSignTest false ψ)]

theorem rejectTest_maxVar (A : CondTest) : (rejectTest A).maxVar = A.maxVar := by
  dsimp [rejectTest, CondTest.maxVar, maxTestVarList.CondTest.maxVarAux, maxBindingVar, maxTestVarList]
  change max 0 (max A.maxVar 0) = A.maxVar
  rw [Nat.max_zero, Nat.zero_max]

theorem formulaSignTest_maxVar_eq (sign : Bool) (φ : AuxFormula) :
    (formulaSignTest sign φ).maxVar = φ.maxVar := by
  induction φ generalizing sign with
  | atom _ => rfl
  | neg ψ ih => exact ih (!sign)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    cases sign
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      change max 0 (max (rejectTest (formulaSignTest false ψ₁)).maxVar
        (max (rejectTest (formulaSignTest false ψ₂)).maxVar 0)) =
        max ψ₁.maxVar ψ₂.maxVar
      rw [Nat.zero_max, Nat.max_zero, rejectTest_maxVar, rejectTest_maxVar, ih₁ false, ih₂ false]
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      rw [rejectTest_maxVar]
      change max 0 (max (formulaSignTest true ψ₁).maxVar
        (max (formulaSignTest true ψ₂).maxVar 0)) =
        max ψ₁.maxVar ψ₂.maxVar
      rw [Nat.zero_max, Nat.max_zero, ih₁ true, ih₂ true]
  | exCell v ψ ih =>
    cases sign
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      change max (max v 0) (max (rejectTest (formulaSignTest false ψ)).maxVar 0) =
        max v ψ.maxVar
      rw [Nat.max_zero, Nat.max_zero, rejectTest_maxVar, ih false]
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      rw [rejectTest_maxVar]
      change max (max v 0) (max (formulaSignTest true ψ).maxVar 0) =
        max v ψ.maxVar
      rw [Nat.max_zero, Nat.max_zero, ih true]
  | exLabel v ψ ih =>
    cases sign
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      change max (max v 0) (max (rejectTest (formulaSignTest false ψ)).maxVar 0) =
        max v ψ.maxVar
      rw [Nat.max_zero, Nat.max_zero, rejectTest_maxVar, ih false]
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      rw [rejectTest_maxVar]
      change max (max v 0) (max (formulaSignTest true ψ).maxVar 0) =
        max v ψ.maxVar
      rw [Nat.max_zero, Nat.max_zero, ih true]
  | exNum v ψ ih =>
    cases sign
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      change max (max v 0) (max (rejectTest (formulaSignTest false ψ)).maxVar 0) =
        max v ψ.maxVar
      rw [Nat.max_zero, Nat.max_zero, rejectTest_maxVar, ih false]
    · dsimp [formulaSignTest, AuxFormula.maxVar]
      rw [rejectTest_maxVar]
      change max (max v 0) (max (formulaSignTest true ψ).maxVar 0) =
        max v ψ.maxVar
      rw [Nat.max_zero, Nat.max_zero, ih true]

theorem formulaSignTest_maxVar_le (sign : Bool) (φ : AuxFormula) :
    (formulaSignTest sign φ).maxVar ≤ φ.maxVar :=
  Nat.le_of_eq (formulaSignTest_maxVar_eq sign φ)

theorem formulaSignTest_substFree (sign : Bool) (φ : AuxFormula) (σc σl : Nat → Nat) :
    (formulaSignTest sign φ).substFree σc σl = formulaSignTest sign (φ.substFree σc σl) := by
  induction φ generalizing sign σc σl with
  | atom _ => rfl
  | neg ψ ih => exact ih (!sign) σc σl
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    cases sign
    · simp only [formulaSignTest, AuxFormula.substFree, CondTest.substFree,
                 CondTest.substFree.mapList, freshBindingsAux, rejectTest]
      rw [ih₁ false σc σl, ih₂ false σc σl]
    · simp only [formulaSignTest, AuxFormula.substFree, CondTest.substFree,
                 CondTest.substFree.mapList, freshBindingsAux, rejectTest]
      rw [ih₁ true σc σl, ih₂ true σc σl]
  | exCell v ψ ih =>
    cases sign
    · have hM : max (maxBindingVar [(v, ParamSort.cellSort)])
          (maxTestVarList [rejectTest (formulaSignTest false ψ)]) = max v ψ.maxVar := by
        dsimp [maxBindingVar, maxTestVarList]
        change max (max v 0) (max (rejectTest (formulaSignTest false ψ)).maxVar 0) = max v ψ.maxVar
        rw [Nat.max_zero, Nat.max_zero, rejectTest_maxVar, formulaSignTest_maxVar_eq false ψ]
      dsimp [formulaSignTest, AuxFormula.substFree, CondTest.substFree, CondTest.substFree.mapList]
      rw [hM]
      dsimp [freshBindingsAux, rejectTest, CondTest.substFree, CondTest.substFree.mapList]
      rw [ih false _ _]
    · have hM : max (maxBindingVar [(v, ParamSort.cellSort)])
          (maxTestVarList [formulaSignTest true ψ]) = max v ψ.maxVar := by
        dsimp [maxBindingVar, maxTestVarList]
        change max (max v 0) (max (formulaSignTest true ψ).maxVar 0) = max v ψ.maxVar
        rw [Nat.max_zero, Nat.max_zero, formulaSignTest_maxVar_eq true ψ]
      dsimp [formulaSignTest, AuxFormula.substFree, rejectTest, CondTest.substFree,
             CondTest.substFree.mapList]
      rw [hM]
      dsimp [freshBindingsAux]
      rw [ih true _ _]
  | exLabel v ψ ih =>
    cases sign
    · have hM : max (maxBindingVar [(v, ParamSort.labelSort)])
          (maxTestVarList [rejectTest (formulaSignTest false ψ)]) = max v ψ.maxVar := by
        dsimp [maxBindingVar, maxTestVarList]
        change max (max v 0) (max (rejectTest (formulaSignTest false ψ)).maxVar 0) = max v ψ.maxVar
        rw [Nat.max_zero, Nat.max_zero, rejectTest_maxVar, formulaSignTest_maxVar_eq false ψ]
      dsimp [formulaSignTest, AuxFormula.substFree, CondTest.substFree, CondTest.substFree.mapList]
      rw [hM]
      dsimp [freshBindingsAux, rejectTest, CondTest.substFree, CondTest.substFree.mapList]
      rw [ih false _ _]
    · have hM : max (maxBindingVar [(v, ParamSort.labelSort)])
          (maxTestVarList [formulaSignTest true ψ]) = max v ψ.maxVar := by
        dsimp [maxBindingVar, maxTestVarList]
        change max (max v 0) (max (formulaSignTest true ψ).maxVar 0) = max v ψ.maxVar
        rw [Nat.max_zero, Nat.max_zero, formulaSignTest_maxVar_eq true ψ]
      dsimp [formulaSignTest, AuxFormula.substFree, rejectTest, CondTest.substFree,
             CondTest.substFree.mapList]
      rw [hM]
      dsimp [freshBindingsAux]
      rw [ih true _ _]
  | exNum v ψ ih =>
    cases sign
    · have hM : max (maxBindingVar [(v, ParamSort.bottomSort)])
          (maxTestVarList [rejectTest (formulaSignTest false ψ)]) = max v ψ.maxVar := by
        dsimp [maxBindingVar, maxTestVarList]
        change max (max v 0) (max (rejectTest (formulaSignTest false ψ)).maxVar 0) = max v ψ.maxVar
        rw [Nat.max_zero, Nat.max_zero, rejectTest_maxVar, formulaSignTest_maxVar_eq false ψ]
      dsimp [formulaSignTest, AuxFormula.substFree, CondTest.substFree, CondTest.substFree.mapList]
      rw [hM]
      dsimp [freshBindingsAux, rejectTest, CondTest.substFree, CondTest.substFree.mapList]
      rw [ih false _ _]
    · have hM : max (maxBindingVar [(v, ParamSort.bottomSort)])
          (maxTestVarList [formulaSignTest true ψ]) = max v ψ.maxVar := by
        dsimp [maxBindingVar, maxTestVarList]
        change max (max v 0) (max (formulaSignTest true ψ).maxVar 0) = max v ψ.maxVar
        rw [Nat.max_zero, Nat.max_zero, formulaSignTest_maxVar_eq true ψ]
      dsimp [formulaSignTest, AuxFormula.substFree, rejectTest, CondTest.substFree,
             CondTest.substFree.mapList]
      rw [hM]
      dsimp [freshBindingsAux]
      rw [ih true _ _]

/-- Uniform syntactic bounds for `Section 7` (`(7.2)` and `Proposition 7.4`, lines 1137 & 1498). -/
def recordSourceRank (φ : AuxFormula) : Nat :=
  8 + max (formulaSignTest true φ).rk (formulaSignTest false φ).rk

def recordQualEdges (φ : AuxFormula) : Nat :=
  signDualCost φ.depth + 8

def recordClashEdges (φ : AuxFormula) : Nat :=
  signDualCost φ.depth + 4

theorem recordSourceRank_ge_eight (φ : AuxFormula) : 8 ≤ recordSourceRank φ := by
  dsimp [recordSourceRank]; omega

theorem recordQualEdges_ge_two (φ : AuxFormula) : 2 ≤ recordQualEdges φ := by
  dsimp [recordQualEdges]; omega

theorem recordClashEdges_ge_one (φ : AuxFormula) : 1 ≤ recordClashEdges φ := by
  dsimp [recordClashEdges]; omega

/-!
## 4. Trial Level Environment
-/

structure TrialLevelEnv (s : Nat) where
  sys : RowActionSystem s
  fix_rack_law :
    ∀ (J K : sys.Row) (u : Nat), sys.Fix K u → sys.Fix (sys.rack J K) (sys.actPos J u)
  baseCol : Nat → (Nat → Nat)
  baseCol_isCol : ∀ H : Nat, 6 ≤ H → baseCol H H = sys.baseTop → True
  baseCol_fixed : ∀ (H : Nat) (J : sys.Row), sys.actCol J (baseCol H) = baseCol H
  avail_gt_baseTop :
    ∀ {H : Nat} {T : Nat → Nat}, sys.IsEdge H (baseCol H) T → sys.baseTop < T 0
  eNum : Nat → Nat
  eNum_zero_le_base : eNum 0 ≤ sys.baseTop
  eNum_mono : ∀ {m n : Nat}, m ≤ n → eNum m ≤ eNum n
  eNum_self_le : ∀ n : Nat, eNum n < s → n ≤ eNum n
  short_edge_chain :
    ∀ {H n : Nat} {T : Nat → Nat},
      2 ≤ H → sys.IsEdge H (baseCol H) T → eNum n < T 0 →
      (∃ Z : Nat → (Nat → Nat),
        Z 0 = T ∧
        (∀ k : Nat, k < n → sys.IsEdge (H - 1) (Z k) (Z (k + 1))) ∧
        IsColumn s (H - 1) (Z n) ∧
        Z n (H - 1) < T H) ∧
      eNum (n + 1) < T H
  Label : Type
  labelTime : Label → Nat
  labelCell : Label → CellVal
  labelCell_wf : ∀ X : Label, (labelCell X).WellFormedAt sys.baseTop (labelTime X)
  beta : Nat → Nat → Label
  beta_time : ∀ n t : Nat, labelTime (beta n t) = t
  beta_cell : ∀ n t : Nat, labelCell (beta n t) = .bottom
  beta_inj : ∀ {n₁ n₂ t : Nat}, beta n₁ t = beta n₂ t → n₁ = n₂
  bottom_is_beta :
    ∀ X : Label, labelCell X = .bottom → labelTime X < s →
      ∃ n : Nat, eNum n < labelTime X ∧ X = beta n (labelTime X)
  slot : Label → Nat → sys.Row → Label
  slot_time : ∀ (X : Label) (v : Nat) (J : sys.Row), labelTime (slot X v J) = v
  slot_cell :
    ∀ (X : Label) (v : Nat) (J : sys.Row),
      sys.actPos J (labelTime X) ≤ v → v < s →
      labelCell (slot X v J) = sys.actCell J (labelCell X)
  slot_self : ∀ X : Label, slot X (labelTime X) sys.idRow = X
  slot_comp :
    ∀ (X : Label) (v w : Nat) (J K : sys.Row),
      sys.actPos J (labelTime X) ≤ v →
      sys.actPos K v ≤ w → w < s →
      slot (slot X v J) w K = slot X w (sys.comp K J)
  slot_fix :
    ∀ (X : Label) (v : Nat) (J : sys.Row),
      sys.Fix J (labelTime X) → labelTime X ≤ v → v < s →
      slot X v J = slot X v sys.idRow
  slot_beta :
    ∀ (n t v : Nat) (J : sys.Row),
      sys.actPos J t ≤ v → v < s →
      slot (beta n t) v J = beta n v
  labelLe : Label → Label → Prop
  labelLe_refl : ∀ X : Label, labelLe X X
  labelLe_trans : ∀ {X Y Z : Label}, labelLe X Y → labelLe Y Z → labelLe X Z
  labelLe_bottom_eq :
    ∀ {X Y : Label}, labelTime X = labelTime Y →
      labelCell X = .bottom → labelCell Y = .bottom → labelLe X Y → X = Y
  labelLe_slot :
    ∀ {X Y : Label} (v : Nat) (J : sys.Row),
      labelTime X = labelTime Y → labelCell X = labelCell Y →
      sys.actPos J (labelTime X) ≤ v → v < s →
      labelLe X Y → labelLe (slot X v J) (slot Y v J)
  lemma6_1_back_order :
    ∀ (X : Label) (L : sys.Row) (pc : Nat) (Ac : Fin 6 → Nat),
      let t := labelTime X
      CellLt (labelCell X) (.pos pc Ac) →
      sys.Fix L pc →
      sys.actPos L t < s →
      labelLe (slot X (sys.actPos L t) L) (slot X (sys.actPos L t) sys.idRow)
  fullQual : Nat → Label → (Nat → Nat) → Prop
  fullQual_prefix6 :
    ∀ {H₁ H₂ : Nat} {X : Label} {T₁ T₂ : Nat → Nat},
      6 ≤ H₁ → 6 ≤ H₂ → (∀ i : Nat, i ≤ 6 → T₁ i = T₂ i) →
      (fullQual H₁ X T₁ ↔ fullQual H₂ X T₂)
  fullQual_beta :
    ∀ (H n : Nat) (T : Nat → Nat),
      6 ≤ H → IsColumn s H T → eNum n < T 0 → fullQual H (beta n (T 0)) T
  fullQual_covariant :
    ∀ {H : Nat} {X : Label} {T : Nat → Nat} (J : sys.Row),
      6 ≤ H → labelTime X = T 0 → sys.actPos J (T 6) < s →
      fullQual H X T →
      fullQual H (slot X (sys.actPos J (T 0)) J) (sys.actCol J T)
  fullQual_edge :
    ∀ {H : Nat} {X : Label} {S T : Nat → Nat},
      6 ≤ H → labelTime X = S 0 → sys.IsEdge H S T →
      fullQual H X S → fullQual H (slot X (T 0) sys.idRow) T
  readSign : Bool → Label → Label → Label → (Nat → Nat) → Prop
  readSign_prefix2 :
    ∀ (sign : Bool) (Z x y : Label) (T₁ T₂ : Nat → Nat),
      T₁ 0 = T₂ 0 → T₁ 1 = T₂ 1 → T₁ 2 = T₂ 2 →
      (readSign sign Z x y T₁ ↔ readSign sign Z x y T₂)
  readSign_outside_range :
    ∀ (Z x y : Label) (T : Nat → Nat),
      (¬ CellLt (labelCell x) (labelCell Z) ∨ ¬ CellLt (labelCell y) (labelCell Z)) →
      readSign true Z x y T = False ∧ readSign false Z x y T = True
  readSign_covariant :
    ∀ (sign : Bool) {Z x y : Label} {T : Nat → Nat} (J : sys.Row),
      labelTime Z = T 0 → labelTime x = T 0 → labelTime y = T 0 →
      sys.actPos J (T 2) < s →
      readSign sign Z x y T →
      readSign sign
        (slot Z (sys.actPos J (T 0)) J)
        (slot x (sys.actPos J (T 0)) J)
        (slot y (sys.actPos J (T 0)) J)
        (sys.actCol J T)
  readSign_raise_t2 :
    ∀ (sign : Bool) {Z x y : Label} {T T' : Nat → Nat},
      T' 0 = T 0 → T' 1 = T 1 → T 2 ≤ T' 2 → T' 2 < s →
      readSign sign Z x y T → readSign sign Z x y T'
  readSign_monotone :
    ∀ (sign : Bool) {Z₁ Z₂ x₁ x₂ y₁ y₂ : Label} {T : Nat → Nat},
      labelTime Z₁ = T 0 → labelTime Z₂ = T 0 → labelCell Z₁ = labelCell Z₂ →
      labelTime x₁ = T 0 → labelTime x₂ = T 0 → labelCell x₁ = labelCell x₂ →
      labelTime y₁ = T 0 → labelTime y₂ = T 0 → labelCell y₁ = labelCell y₂ →
      labelLe Z₁ Z₂ → labelLe x₁ x₂ → labelLe y₁ y₂ →
      readSign sign Z₁ x₁ y₁ T → readSign sign Z₂ x₂ y₂ T
  readSign_no_double_true :
    ∀ {H : Nat} {Z x y : Label} {S T : Nat → Nat},
      6 ≤ H → sys.IsEdge H S T →
      labelTime Z = S 0 → labelTime x = S 0 → labelTime y = S 0 →
      fullQual H Z S → fullQual H x S → fullQual H y S →
      readSign true Z x y S → readSign false Z x y S → False
  readSign_no_double_rej :
    ∀ {H : Nat} {Z x y : Label} {S : Nat → Nat},
      6 ≤ H → sys.IsEdge H (baseCol H) S →
      labelTime Z = S 0 → labelTime x = S 0 → labelTime y = S 0 →
      fullQual H Z S → fullQual H x S → fullQual H y S →
      (∀ J : sys.Row, sys.actPos J (S 3) < s →
        ¬ readSign true
            (slot Z (sys.actPos J (S 0)) J)
            (slot x (sys.actPos J (S 0)) J)
            (slot y (sys.actPos J (S 0)) J) (sys.actCol J S)) →
      (∀ J : sys.Row, sys.actPos J (S 3) < s →
        ¬ readSign false
            (slot Z (sys.actPos J (S 0)) J)
            (slot x (sys.actPos J (S 0)) J)
            (slot y (sys.actPos J (S 0)) J) (sys.actCol J S)) →
      False
  RecordSource : Type
  actRecordSource : sys.Row → RecordSource → RecordSource
  actRecordSource_id : ∀ lam : RecordSource, actRecordSource sys.idRow lam = lam
  actRecordSource_comp :
    ∀ (K J : sys.Row) (lam : RecordSource),
      actRecordSource K (actRecordSource J lam) = actRecordSource (sys.comp K J) lam
  recordCutoff : RecordSource → Nat
  recordCutoff_act :
    ∀ (J : sys.Row) (lam : RecordSource),
      recordCutoff (actRecordSource J lam) = sys.actPos J (recordCutoff lam)
  mkRecordLabel : RecordSource → Nat → Label
  mkRecordLabel_time : ∀ (lam : RecordSource) (v : Nat), labelTime (mkRecordLabel lam v) = v
  mkRecordLabel_slot :
    ∀ (lam : RecordSource) (v w : Nat) (J : sys.Row),
      recordCutoff lam < v → sys.actPos J v ≤ w → w < s →
      slot (mkRecordLabel lam v) w J = mkRecordLabel (actRecordSource J lam) w
  mkTargetSource :
    AuxFormula → Nat → Nat → (Nat → Nat) → (Nat → Nat) → sys.Row →
    List (Nat × CellVal) → List (Nat × Label) → CellVal → CellVal → RecordSource
  actRecordSource_target :
    ∀ (L : sys.Row) (φ : AuxFormula) (uVar yVar : Nat)
      (O PO : Nat → Nat) (P : sys.Row)
      (pCells : List (Nat × CellVal)) (pLabels : List (Nat × Label))
      (dVal cVal : CellVal),
      actRecordSource L (mkTargetSource φ uVar yVar O PO P pCells pLabels dVal cVal) =
        mkTargetSource φ uVar yVar
          (sys.actCol L O) (sys.actCol L PO) (sys.rack L P)
          (pCells.map (fun p => (p.1, sys.actCell L p.2)))
          (pLabels.map (fun p => (p.1, slot p.2 (sys.actPos L (O 0)) L)))
          (sys.actCell L dVal) (sys.actCell L cVal)
  recordCutoff_target :
    ∀ (φ : AuxFormula) (uVar yVar : Nat)
      (O PO : Nat → Nat) (P : sys.Row)
      (pCells : List (Nat × CellVal)) (pLabels : List (Nat × Label))
      (dVal cVal : CellVal),
      recordCutoff (mkTargetSource φ uVar yVar O PO P pCells pLabels dVal cVal) =
        PO (recordSourceRank φ - 1)
  mkRecordLabel_cell :
    ∀ (φ : AuxFormula) (uVar yVar : Nat)
      (O PO : Nat → Nat) (P : sys.Row)
      (pCells : List (Nat × CellVal)) (pLabels : List (Nat × Label))
      (dVal cVal : CellVal) (v : Nat),
      let lam := mkTargetSource φ uVar yVar O PO P pCells pLabels dVal cVal
      recordCutoff lam < v → v < s →
      labelCell (mkRecordLabel lam v) = cVal
  mkRecordLabel_outside_range :
    ∀ (φ : AuxFormula) (uVar yVar : Nat)
      (O PO : Nat → Nat) (P : sys.Row)
      (pCells : List (Nat × CellVal)) (pLabels : List (Nat × Label))
      (dVal cVal : CellVal) (X Y : Label) (U : Nat → Nat),
      let lam := mkTargetSource φ uVar yVar O PO P pCells pLabels dVal cVal
      let Z := mkRecordLabel lam (U 0)
      (¬ CellLe (labelCell X) dVal ∨ ¬ CellLt (labelCell Y) cVal) →
      readSign true Z X Y U = False ∧ readSign false Z X Y U = True

namespace TrialLevelEnv

def extLabel {s : Nat} (E : TrialLevelEnv s) (X : E.Label) (v : Nat) : E.Label :=
  E.slot X v E.sys.idRow

theorem avail_act {s H : Nat} (E : TrialLevelEnv s) (J : E.sys.Row) {T : Nat → Nat}
    (hav : E.sys.IsEdge H (E.baseCol H) T) (hunsat : E.sys.actPos J (T H) < s) :
    E.sys.IsEdge H (E.baseCol H) (E.sys.actCol J T) := by
  have h := E.sys.edge_act E.fix_rack_law J hav hunsat
  rwa [E.baseCol_fixed H J] at h

def CellEligible {s : Nat} (E : TrialLevelEnv s) (H : Nat) (c : CellVal) (T : Nat → Nat) : Prop :=
  match c with
  | .bottom => True
  | .pos p A =>
    6 ≤ H ∧
    (CellVal.pos p A).WellFormedAt E.sys.baseTop (T 0) ∧
    ∃ Q : E.sys.Row,
      E.sys.Fix Q (A fin0_6) ∧
      (∀ i : Fin 6, E.sys.actPos Q (A i) = T i.1) ∧
      E.sys.actPos Q (T 5) ≤ T 6

theorem cellEligible_wf {s H : Nat} (E : TrialLevelEnv s) {c : CellVal} {T : Nat → Nat}
    (h : E.CellEligible H c T) : c.WellFormedAt E.sys.baseTop (T 0) := by
  cases c with
  | bottom => trivial
  | pos _ _ => exact h.2.1

theorem cellEligible_prefix6 {s H₁ H₂ : Nat} (E : TrialLevelEnv s) {c : CellVal}
    {T₁ T₂ : Nat → Nat} (hH1 : 6 ≤ H₁) (hH2 : 6 ≤ H₂)
    (heq : ∀ i : Nat, i ≤ 6 → T₁ i = T₂ i) :
    E.CellEligible H₁ c T₁ ↔ E.CellEligible H₂ c T₂ := by
  cases c with
  | bottom => exact Iff.rfl
  | pos p A =>
    dsimp [CellEligible]
    rw [heq 0 (by decide), heq 5 (by decide), heq 6 (by decide)]
    have hmap : ∀ Q : E.sys.Row,
        ((∀ i : Fin 6, E.sys.actPos Q (A i) = T₁ i.1) ↔
         (∀ i : Fin 6, E.sys.actPos Q (A i) = T₂ i.1)) := by
      intro Q
      constructor <;> intro hm idx <;> rw [hm idx]
      · exact heq idx.1 (by omega)
      · exact (heq idx.1 (by omega)).symm
    constructor
    · intro ⟨_, hwf, Q, hf, hm, hl⟩
      exact ⟨hH2, hwf, Q, hf, (hmap Q).mp hm, hl⟩
    · intro ⟨_, hwf, Q, hf, hm, hl⟩
      exact ⟨hH1, hwf, Q, hf, (hmap Q).mpr hm, hl⟩

theorem cellEligible_covariant {s H : Nat} (E : TrialLevelEnv s)
    (J : E.sys.Row) {c : CellVal} {T : Nat → Nat}
    (hcol : IsColumn s H T) (hunsat : E.sys.actPos J (T 6) < s)
    (helig : E.CellEligible H c T) :
    E.CellEligible H (E.sys.actCell J c) (E.sys.actCol J T) := by
  cases c with
  | bottom => trivial
  | pos p A =>
    obtain ⟨hH6, hwf, Q, hfixQ, hmapQ, hlastQ⟩ := helig
    have hJT0_lt : E.sys.actPos J (T 0) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono J (hcol.entry_le_of_le (Nat.zero_le 6) hH6) hunsat) hunsat
    refine ⟨hH6, E.sys.actCell_wf J hJT0_lt hwf,
            E.sys.rack J Q, E.fix_rack_law J Q (A fin0_6) hfixQ, ?_, ?_⟩
    · intro idx
      dsimp [RowActionSystem.actCol]
      rw [E.sys.act_rack_eq J Q (A idx), hmapQ idx]
    · dsimp [RowActionSystem.actCol]
      rw [E.sys.act_rack_eq J Q (T 5)]
      exact E.sys.act_lt_s_mono J hlastQ hunsat

theorem cellEligible_edge {s H : Nat} (E : TrialLevelEnv s)
    {c : CellVal} {S T : Nat → Nat}
    (hST : E.sys.IsEdge H S T) (helig : E.CellEligible H c S) :
    E.CellEligible H c T := by
  cases c with
  | bottom => trivial
  | pos p A =>
    obtain ⟨hH6, hwfS, Q, hfixQ, hmapQ, hlastQ⟩ := helig
    obtain ⟨hcolS, hcolT, _, hwitST⟩ := hST
    obtain ⟨D, hfixD, hmapD, hlastD⟩ := hwitST 6 (by decide) hH6
    have hS0_le_T0 : S 0 ≤ T 0 := by
      have := hcolS.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H); omega
    refine ⟨hH6, hwfS.mono_time hS0_le_T0, E.sys.rack D Q, ?_, ?_, ?_⟩
    · have hA0_lt_S0 : A fin0_6 < S 0 := by
        have := (CellVal.pos_coord_lt_last hwfS fin0_6).2
        have := hwfS.2.2.2; omega
      have hDA0 : E.sys.actPos D (A fin0_6) = A fin0_6 := hfixD _ hA0_lt_S0
      have hfr := E.fix_rack_law D Q (A fin0_6) hfixQ
      rwa [hDA0] at hfr
    · intro idx
      have hAi_lt_S0 : A idx < S 0 := by
        have := (CellVal.pos_coord_lt_last hwfS idx).2
        have := hwfS.2.2.2; omega
      calc
        E.sys.actPos (E.sys.rack D Q) (A idx)
          = E.sys.actPos (E.sys.rack D Q) (E.sys.actPos D (A idx)) := by rw [hfixD _ hAi_lt_S0]
        _ = E.sys.actPos D (E.sys.actPos Q (A idx)) := E.sys.act_rack_eq D Q (A idx)
        _ = E.sys.actPos D (S idx.1) := by rw [hmapQ idx]
        _ = T idx.1 := hmapD idx.1 idx.2
    · have hDT5 : T 5 = E.sys.actPos D (S 5) := (hmapD 5 (by decide)).symm
      have hT6_s : T 6 < s := hcolT.entry_lt_s hH6
      have hDT5_s : E.sys.actPos D (T 5) < s := Nat.lt_of_le_of_lt hlastD hT6_s
      have hS6_le_T5 : S 6 ≤ T 5 := by
        have := hcolS.entry_le_of_le hH6 (Nat.le_refl H)
        have := hcolT.entry_le_of_le (Nat.zero_le 5) (by omega)
        omega
      have hDS6_s : E.sys.actPos D (S 6) < s :=
        Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono D hS6_le_T5 hDT5_s) hDT5_s
      calc
        E.sys.actPos (E.sys.rack D Q) (T 5)
          = E.sys.actPos (E.sys.rack D Q) (E.sys.actPos D (S 5)) := by rw [hDT5]
        _ = E.sys.actPos D (E.sys.actPos Q (S 5)) := E.sys.act_rack_eq D Q (S 5)
        _ ≤ E.sys.actPos D (S 6) := E.sys.act_lt_s_mono D hlastQ hDS6_s
        _ ≤ E.sys.actPos D (T 5) := E.sys.act_lt_s_mono D hS6_le_T5 hDT5_s
        _ ≤ T 6 := hlastD

theorem strict_upper_cell_two_edges {s H : Nat} (E : TrialLevelEnv s)
    {O U T : Nat → Nat} (hH6 : 6 ≤ H)
    (hbO : E.sys.baseTop < O 0)
    (hOU : E.sys.IsEdge H O U) (hUT : E.sys.IsEdge H U T) :
    let cTop := CellVal.pos (O 0) (fun idx : Fin 6 => U idx.1)
    E.CellEligible H cTop T ∧
    ∀ b : CellVal, b.WellFormedAt E.sys.baseTop (O 0) → CellLt b cTop := by
  obtain ⟨hcolO, hcolU, _, _⟩ := hOU
  obtain ⟨_, _, _, hwitUT⟩ := hUT
  obtain ⟨Q6, hfixQ6, hmapQ6, hlastQ6⟩ := hwitUT 6 (by decide) hH6
  have hO0_lt_U0 : O 0 < U 0 := by
    have := hcolO.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H); omega
  have hU5_lt_T0 : U 5 < T 0 := by
    have := hcolU.entry_le_of_le (by omega : 5 ≤ H) (Nat.le_refl H); omega
  refine ⟨⟨hH6, ⟨hbO, hO0_lt_U0, fun i hi => hcolU.1 i (by omega), hU5_lt_T0⟩,
          Q6, hfixQ6, fun idx => hmapQ6 idx.1 idx.2, hlastQ6⟩, ?_⟩
  intro b hbwf
  cases b with
  | bottom => trivial
  | pos _ _ => exact hbwf.2.2.2

end TrialLevelEnv

/-!
## 5. Assignments, Evaluation of `CondTest`, Substitution, Covariance & Edge Persistence
-/

/-- Nondecreasing prefix of length `r` bounded below `s` (`lines 853–855`). -/
def IsMonoPrefix (s r : Nat) (T : Nat → Nat) : Prop :=
  (∀ i j : Nat, i ≤ j → j ≤ r → T i ≤ T j) ∧ T r < s

theorem IsColumn.isMonoPrefix {s H r : Nat} {T : Nat → Nat}
    (hcol : IsColumn s H T) (hr : r ≤ H) : IsMonoPrefix s r T :=
  ⟨fun _ _ hij hjr => hcol.entry_le_of_le hij (Nat.le_trans hjr hr), hcol.entry_lt_s hr⟩

theorem IsMonoPrefix.le {s r₁ r₂ : Nat} {T : Nat → Nat}
    (h : IsMonoPrefix s r₂ T) (hle : r₁ ≤ r₂) : IsMonoPrefix s r₁ T :=
  ⟨fun i j hij hj1 => h.1 i j hij (Nat.le_trans hj1 hle),
   Nat.lt_of_le_of_lt (h.1 r₁ r₂ hle (Nat.le_refl r₂)) h.2⟩

theorem IsMonoPrefix.actCol {s r : Nat} (R : RowActionSystem s) (J : R.Row) {T : Nat → Nat}
    (h : IsMonoPrefix s r T) (hJr : R.actPos J (T r) < s) :
    IsMonoPrefix s r (R.actCol J T) := by
  refine ⟨fun i j hij hjr => ?_, hJr⟩
  have hTj_s : R.actPos J (T j) < s :=
    Nat.lt_of_le_of_lt (R.act_lt_s_mono J (h.1 j r hjr (Nat.le_refl r)) hJr) hJr
  exact R.act_lt_s_mono J (h.1 i j hij hjr) hTj_s

theorem IsMonoPrefix.actPos_zero_lt_s {s r : Nat} (R : RowActionSystem s) (J : R.Row)
    {T : Nat → Nat} (h : IsMonoPrefix s r T) (hJr : R.actPos J (T r) < s) :
    R.actPos J (T 0) < s :=
  Nat.lt_of_le_of_lt (R.act_lt_s_mono J (h.1 0 r (Nat.zero_le r) (Nat.le_refl r)) hJr) hJr

structure NameAssignment {s : Nat} (E : TrialLevelEnv s) where
  cellVal : Nat → CellVal
  labelVal : Nat → E.Label

def NameAssignment.bindCell {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (v : Nat) (c : CellVal) : NameAssignment E where
  cellVal := fun w => if w = v then c else asg.cellVal w
  labelVal := asg.labelVal

def NameAssignment.bindLabel {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (v : Nat) (X : E.Label) : NameAssignment E where
  cellVal := asg.cellVal
  labelVal := fun w => if w = v then X else asg.labelVal w

def NameAssignment.compVars {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (σc σl : Nat → Nat) : NameAssignment E where
  cellVal := fun w => asg.cellVal (σc w)
  labelVal := fun w => asg.labelVal (σl w)

def NameAssignment.extendTo {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (v : Nat) : NameAssignment E where
  cellVal := asg.cellVal
  labelVal := fun w => E.extLabel (asg.labelVal w) v

def NameAssignment.actBy {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (J : E.sys.Row) (t : Nat) : NameAssignment E where
  cellVal := fun w => E.sys.actCell J (asg.cellVal w)
  labelVal := fun w => E.slot (asg.labelVal w) (E.sys.actPos J t) J

def NameAssignment.ValidAtTime {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (t : Nat) : Prop :=
  (∀ w : Nat, (asg.cellVal w).WellFormedAt E.sys.baseTop t) ∧
  (∀ w : Nat, E.labelTime (asg.labelVal w) = t)

def NameAssignment.AgreeBelow {s : Nat} {E : TrialLevelEnv s}
    (asg₁ asg₂ : NameAssignment E) (N : Nat) : Prop :=
  (∀ w : Nat, w < N → asg₁.cellVal w = asg₂.cellVal w) ∧
  (∀ w : Nat, w < N → asg₁.labelVal w = asg₂.labelVal w)

theorem NameAssignment.AgreeBelow.actBy {s : Nat} {E : TrialLevelEnv s}
    {asg₁ asg₂ : NameAssignment E} {N : Nat} (h : asg₁.AgreeBelow asg₂ N)
    (J : E.sys.Row) (t : Nat) :
    (asg₁.actBy J t).AgreeBelow (asg₂.actBy J t) N :=
  ⟨fun w hw => by dsimp [NameAssignment.actBy]; rw [h.1 w hw],
   fun w hw => by dsimp [NameAssignment.actBy]; rw [h.2 w hw]⟩

theorem NameAssignment.AgreeBelow.bindCell {s : Nat} {E : TrialLevelEnv s}
    {asg₁ asg₂ : NameAssignment E} {N : Nat} (h : asg₁.AgreeBelow asg₂ N)
    (v : Nat) (c : CellVal) :
    (asg₁.bindCell v c).AgreeBelow (asg₂.bindCell v c) N :=
  ⟨fun w hw => by
    dsimp [NameAssignment.bindCell]
    by_cases hwv : w = v
    · simp [hwv]
    · simp [hwv, h.1 w hw],
   fun w hw => h.2 w hw⟩

theorem NameAssignment.AgreeBelow.bindLabel {s : Nat} {E : TrialLevelEnv s}
    {asg₁ asg₂ : NameAssignment E} {N : Nat} (h : asg₁.AgreeBelow asg₂ N)
    (v : Nat) (X : E.Label) :
    (asg₁.bindLabel v X).AgreeBelow (asg₂.bindLabel v X) N :=
  ⟨fun w hw => h.1 w hw,
   fun w hw => by
    dsimp [NameAssignment.bindLabel]
    by_cases hwv : w = v
    · simp [hwv]
    · simp [hwv, h.2 w hw]⟩

theorem NameAssignment.actBy_id {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t : Nat} (hv : asg.ValidAtTime t) :
    asg.actBy E.sys.idRow t = asg := by
  cases asg with
  | mk cv lv =>
    dsimp [NameAssignment.actBy]
    congr
    · funext w; exact E.sys.actCell_id (cv w)
    · funext w
      rw [E.sys.act_id t, ← hv.2 w]
      exact E.slot_self (lv w)

theorem NameAssignment.actBy_comp {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t : Nat} (hv : asg.ValidAtTime t)
    (K J : E.sys.Row) (hKJs : E.sys.actPos (E.sys.comp K J) t < s) :
    (asg.actBy J t).actBy K (E.sys.actPos J t) = asg.actBy (E.sys.comp K J) t := by
  cases asg with
  | mk cv lv =>
    dsimp [NameAssignment.actBy]
    congr
    · funext w; exact E.sys.actCell_comp K J (cv w)
    · funext w
      have htime : E.labelTime (lv w) = t := hv.2 w
      have hKJ_eq : E.sys.actPos K (E.sys.actPos J t) = E.sys.actPos (E.sys.comp K J) t :=
        (E.sys.act_comp K J t).symm
      rw [hKJ_eq]
      exact E.slot_comp (lv w) (E.sys.actPos J t) (E.sys.actPos (E.sys.comp K J) t) J K
        (by rw [htime]; exact Nat.le_refl _) (by rw [hKJ_eq]; exact Nat.le_refl _) hKJs

theorem NameAssignment.extendTo_comp {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t v w : Nat} (hv : asg.ValidAtTime t)
    (htv : t ≤ v) (hvw : v ≤ w) (hw_s : w < s) :
    (asg.extendTo v).extendTo w = asg.extendTo w := by
  cases asg with
  | mk cv lv =>
    dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
    congr
    funext u
    have htu : E.labelTime (lv u) = t := hv.2 u
    rw [E.slot_comp (lv u) v w E.sys.idRow E.sys.idRow
          (by rw [E.sys.act_id, htu]; exact htv)
          (by rw [E.sys.act_id]; exact hvw) hw_s,
        E.sys.comp_id_left]

theorem NameAssignment.actBy_fix_eq_extendTo {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t : Nat} (hv : asg.ValidAtTime t)
    (Q : E.sys.Row) (hfix : E.sys.Fix Q t) (hQt_s : E.sys.actPos Q t < s) :
    asg.actBy Q t = asg.extendTo (E.sys.actPos Q t) := by
  cases asg with
  | mk cv lv =>
    dsimp [NameAssignment.actBy, NameAssignment.extendTo, TrialLevelEnv.extLabel]
    congr
    · funext w; exact E.sys.actCell_fix_of_wf Q hfix (cv w) (hv.1 w)
    · funext w
      have htime : E.labelTime (lv w) = t := hv.2 w
      have hfix' : E.sys.Fix Q (E.labelTime (lv w)) := by rwa [htime]
      have hle : E.labelTime (lv w) ≤ E.sys.actPos Q t := by
        rw [htime]; exact E.sys.act_nondecreasing Q t
      exact E.slot_fix (lv w) (E.sys.actPos Q t) Q hfix' hle hQt_s

theorem NameAssignment.extendTo_actBy_eq {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t v : Nat} (hv : asg.ValidAtTime t)
    (htv : t ≤ v) (J : E.sys.Row) (hJv_s : E.sys.actPos J v < s) :
    (asg.extendTo v).actBy J v =
      (asg.actBy J t).extendTo (E.sys.actPos J v) := by
  cases asg with
  | mk cv lv =>
    dsimp [NameAssignment.extendTo, NameAssignment.actBy, TrialLevelEnv.extLabel]
    congr
    funext w
    have htw : E.labelTime (lv w) = t := hv.2 w
    have hJt_le_Jv : E.sys.actPos J t ≤ E.sys.actPos J v :=
      E.sys.act_lt_s_mono J htv hJv_s
    rw [E.slot_comp (lv w) v (E.sys.actPos J v) E.sys.idRow J
          (by rw [E.sys.act_id, htw]; exact htv) (Nat.le_refl _) hJv_s,
        E.slot_comp (lv w) (E.sys.actPos J t) (E.sys.actPos J v) J E.sys.idRow
          (by rw [htw]; exact Nat.le_refl _) (by rw [E.sys.act_id]; exact hJt_le_Jv) hJv_s,
        E.sys.comp_id_right, E.sys.comp_id_left]

theorem NameAssignment.validAtTime_actBy {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t : Nat} (hv : asg.ValidAtTime t)
    (J : E.sys.Row) (hJt_s : E.sys.actPos J t < s) :
    (asg.actBy J t).ValidAtTime (E.sys.actPos J t) :=
  ⟨fun w => E.sys.actCell_wf J hJt_s (hv.1 w), fun _ => E.slot_time _ _ _⟩

theorem NameAssignment.validAtTime_extendTo {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) {t v : Nat} (hv : asg.ValidAtTime t) (htv : t ≤ v) :
    (asg.extendTo v).ValidAtTime v :=
  ⟨fun w => (hv.1 w).mono_time htv, fun _ => E.slot_time _ _ _⟩

theorem NameAssignment.compVars_id {s : Nat} {E : TrialLevelEnv s} (asg : NameAssignment E) :
    asg.compVars id id = asg := by
  cases asg; rfl

theorem NameAssignment.compVars_actBy {s : Nat} {E : TrialLevelEnv s}
    (asg : NameAssignment E) (σc σl : Nat → Nat) (J : E.sys.Row) (t : Nat) :
    (asg.compVars σc σl).actBy J t = (asg.actBy J t).compVars σc σl := rfl

theorem NameAssignment.agreeBelow_fresh_bindCell {s : Nat} {E : TrialLevelEnv s}
    {baseL baseR : NameAssignment E} {M : Nat} (τc τl : Nat → Nat)
    (hagr : (baseL.compVars τc τl).AgreeBelow baseR (M + 1))
    (v : Nat) (c : CellVal) :
    let v' := 1 + max M (maxImgBelow τc M)
    ((baseL.bindCell v' c).compVars (updateVarMap τc v v') τl).AgreeBelow
      (baseR.bindCell v c) (M + 1) := by
  intro v'
  refine ⟨fun w hw => ?_, fun w hw => hagr.2 w hw⟩
  dsimp [NameAssignment.bindCell, NameAssignment.compVars, updateVarMap]
  by_cases hwv : w = v
  · subst hwv; simp
  · have hle : τc w ≤ maxImgBelow τc M := le_maxImgBelow τc (by omega)
    have hne' : τc w ≠ v' := by dsimp [v']; omega
    simp [hwv, hne']
    exact hagr.1 w hw

theorem NameAssignment.agreeBelow_fresh_bindLabel {s : Nat} {E : TrialLevelEnv s}
    {baseL baseR : NameAssignment E} {M : Nat} (τc τl : Nat → Nat)
    (hagr : (baseL.compVars τc τl).AgreeBelow baseR (M + 1))
    (v : Nat) (X : E.Label) :
    let v' := 1 + max M (maxImgBelow τl M)
    ((baseL.bindLabel v' X).compVars τc (updateVarMap τl v v')).AgreeBelow
      (baseR.bindLabel v X) (M + 1) := by
  intro v'
  refine ⟨fun w hw => hagr.1 w hw, fun w hw => ?_⟩
  dsimp [NameAssignment.bindLabel, NameAssignment.compVars, updateVarMap]
  by_cases hwv : w = v
  · subst hwv; simp
  · have hle : τl w ≤ maxImgBelow τl M := le_maxImgBelow τl (by omega)
    have hne' : τl w ≠ v' := by dsimp [v']; omega
    simp [hwv, hne']
    exact hagr.2 w hw

theorem NameAssignment.bindCell_eq_compVars_update {s : Nat} {E : TrialLevelEnv s}
    (orig : NameAssignment E) (σc σl : Nat → Nat) (v w : Nat) :
    (orig.compVars σc σl).bindCell v (orig.cellVal w) =
      orig.compVars (updateVarMap σc v w) σl := by
  cases orig
  dsimp [NameAssignment.bindCell, NameAssignment.compVars, updateVarMap]
  congr
  funext u
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

theorem NameAssignment.bindLabel_eq_compVars_update {s : Nat} {E : TrialLevelEnv s}
    (orig : NameAssignment E) (σc σl : Nat → Nat) (v w : Nat) :
    (orig.compVars σc σl).bindLabel v (orig.labelVal w) =
      orig.compVars σc (updateVarMap σl v w) := by
  cases orig
  dsimp [NameAssignment.bindLabel, NameAssignment.compVars, updateVarMap]
  congr
  funext u
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

noncomputable def TrialLevelEnv.bottomNumOf? {s : Nat} (E : TrialLevelEnv s) (X : E.Label) :
    Option Nat :=
  letI := Classical.propDecidable (E.labelCell X = .bottom ∧ E.labelTime X < s)
  if h : E.labelCell X = .bottom ∧ E.labelTime X < s then
    some (Classical.choose (E.bottom_is_beta X h.1 h.2))
  else
    none

theorem TrialLevelEnv.bottomNumOf?_beta {s : Nat} (E : TrialLevelEnv s)
    (n t : Nat) (ht : t < s) (_he : E.eNum n < t) :
    E.bottomNumOf? (E.beta n t) = some n := by
  unfold TrialLevelEnv.bottomNumOf?
  split
  case isTrue h =>
    rw [Option.some.injEq]
    let m := Classical.choose (E.bottom_is_beta (E.beta n t) h.1 h.2)
    have hspec : E.beta n t = E.beta m (E.labelTime (E.beta n t)) :=
      (Classical.choose_spec (E.bottom_is_beta (E.beta n t) h.1 h.2)).2
    change m = n
    rw [E.beta_time n t] at hspec
    exact (E.beta_inj hspec).symm
  case isFalse h =>
    exact False.elim (h ⟨E.beta_cell n t, by rw [E.beta_time]; exact ht⟩)

theorem TrialLevelEnv.bottomNumOf?_slot {s : Nat} (E : TrialLevelEnv s)
    (X : E.Label) (v : Nat) (J : E.sys.Row)
    (ht_s : E.labelTime X < s) (hJv : E.sys.actPos J (E.labelTime X) ≤ v) (hv_s : v < s) :
    E.bottomNumOf? (E.slot X v J) = E.bottomNumOf? X := by
  by_cases hbot : E.labelCell X = .bottom
  · obtain ⟨n, hen, hXeq⟩ := E.bottom_is_beta X hbot ht_s
    let t := E.labelTime X
    have hXeq' : X = E.beta n t := hXeq
    have hslot_eq : E.slot X v J = E.beta n v := by
      rw [hXeq']; exact E.slot_beta n t v J hJv hv_s
    have hen_v : E.eNum n < v :=
      Nat.lt_of_lt_of_le hen (Nat.le_trans (E.sys.act_nondecreasing J t) hJv)
    rw [hslot_eq, E.bottomNumOf?_beta n v hv_s hen_v, hXeq', E.bottomNumOf?_beta n t ht_s hen]
  · have hbot_slot : E.labelCell (E.slot X v J) ≠ .bottom := by
      rw [E.slot_cell X v J hJv hv_s]
      cases hc : E.labelCell X with
      | bottom => exact False.elim (hbot hc)
      | pos _ _ => simp [RowActionSystem.actCell]
    have hnone1 : E.bottomNumOf? (E.slot X v J) = none := by
      unfold TrialLevelEnv.bottomNumOf?; split
      · next h => exact False.elim (hbot_slot h.1)
      · rfl
    have hnone2 : E.bottomNumOf? X = none := by
      unfold TrialLevelEnv.bottomNumOf?; split
      · next h => exact False.elim (hbot h.1)
      · rfl
    rw [hnone1, hnone2]

def EvalAtomSign {s : Nat} (E : TrialLevelEnv s)
    (sign : Bool) (atom : AuxAtom) (asg : NameAssignment E) (T : Nat → Nat) : Prop :=
  match atom with
  | .cellEq c₁ c₂ =>
    if sign then asg.cellVal c₁ = asg.cellVal c₂ else asg.cellVal c₁ ≠ asg.cellVal c₂
  | .cellLt c₁ c₂ =>
    if sign then CellLt (asg.cellVal c₁) (asg.cellVal c₂)
    else ¬ CellLt (asg.cellVal c₁) (asg.cellVal c₂)
  | .cellIsBottom c =>
    if sign then asg.cellVal c = .bottom else asg.cellVal c ≠ .bottom
  | .labelHasCell x c =>
    if sign then E.labelCell (asg.labelVal x) = asg.cellVal c
    else E.labelCell (asg.labelVal x) ≠ asg.cellVal c
  | .labelCellLt x c =>
    if sign then CellLt (E.labelCell (asg.labelVal x)) (asg.cellVal c)
    else ¬ CellLt (E.labelCell (asg.labelVal x)) (asg.cellVal c)
  | .readAtom z x y =>
    E.readSign sign (asg.labelVal z) (asg.labelVal x) (asg.labelVal y) T
  | .numEq x y =>
    let p := match E.bottomNumOf? (asg.labelVal x), E.bottomNumOf? (asg.labelVal y) with
      | some m, some n => m = n
      | _, _ => False
    if sign then p else ¬ p
  | .numLt x y =>
    let p := match E.bottomNumOf? (asg.labelVal x), E.bottomNumOf? (asg.labelVal y) with
      | some m, some n => m < n
      | _, _ => False
    if sign then p else ¬ p
  | .isZero x =>
    let p := E.bottomNumOf? (asg.labelVal x) = some 0
    if sign then p else ¬ p
  | .succAtom x y =>
    let p := match E.bottomNumOf? (asg.labelVal x), E.bottomNumOf? (asg.labelVal y) with
      | some m, some n => n = m + 1
      | _, _ => False
    if sign then p else ¬ p
  | .addAtom x y z =>
    let p :=
      match E.bottomNumOf? (asg.labelVal x),
            E.bottomNumOf? (asg.labelVal y),
            E.bottomNumOf? (asg.labelVal z) with
      | some m, some n, some k => m + n = k
      | _, _, _ => False
    if sign then p else ¬ p
  | .mulAtom x y z =>
    let p :=
      match E.bottomNumOf? (asg.labelVal x),
            E.bottomNumOf? (asg.labelVal y),
            E.bottomNumOf? (asg.labelVal z) with
      | some m, some n, some k => m * n = k
      | _, _, _ => False
    if sign then p else ¬ p
  | .expAtom x y z =>
    let p :=
      match E.bottomNumOf? (asg.labelVal x),
            E.bottomNumOf? (asg.labelVal y),
            E.bottomNumOf? (asg.labelVal z) with
      | some m, some n, some k => m ^ n = k
      | _, _, _ => False
    if sign then p else ¬ p
  | .boundedPred δ args =>
    let p :=
      (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg.labelVal v)).isSome) ∧
      evalBoundedCode δ (fun idx =>
        if idx < args.length then
          (E.bottomNumOf? (asg.labelVal args[idx]!)).getD 0
        else 0) = true
    if sign then p else ¬ p

theorem evalAtomSign_agree_below {s : Nat} (E : TrialLevelEnv s)
    (sign : Bool) (at_ : AuxAtom) {asg₁ asg₂ : NameAssignment E} {N : Nat}
    (hmax : at_.maxVar < N) (hagr : asg₁.AgreeBelow asg₂ N) (T : Nat → Nat) :
    EvalAtomSign E sign at_ asg₁ T ↔ EvalAtomSign E sign at_ asg₂ T := by
  cases at_ with
  | cellEq a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.1 a ha, hagr.1 b hb]
  | cellLt a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.1 a ha, hagr.1 b hb]
  | cellIsBottom a =>
    dsimp [AuxAtom.maxVar] at hmax
    dsimp [EvalAtomSign]; rw [hagr.1 a hmax]
  | labelHasCell a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.1 b hb]
  | labelCellLt a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.1 b hb]
  | readAtom a b c =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a _) hmax
    have hbc : max b c < N := Nat.lt_of_le_of_lt (Nat.le_max_right a _) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_left b c) hbc
    have hc : c < N := Nat.lt_of_le_of_lt (Nat.le_max_right b c) hbc
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb, hagr.2 c hc]
  | numEq a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb]
  | numLt a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb]
  | isZero a =>
    dsimp [AuxAtom.maxVar] at hmax
    dsimp [EvalAtomSign]; rw [hagr.2 a hmax]
  | succAtom a b =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a b) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_right a b) hmax
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb]
  | addAtom a b c =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a _) hmax
    have hbc : max b c < N := Nat.lt_of_le_of_lt (Nat.le_max_right a _) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_left b c) hbc
    have hc : c < N := Nat.lt_of_le_of_lt (Nat.le_max_right b c) hbc
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb, hagr.2 c hc]
  | mulAtom a b c =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a _) hmax
    have hbc : max b c < N := Nat.lt_of_le_of_lt (Nat.le_max_right a _) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_left b c) hbc
    have hc : c < N := Nat.lt_of_le_of_lt (Nat.le_max_right b c) hbc
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb, hagr.2 c hc]
  | expAtom a b c =>
    dsimp [AuxAtom.maxVar] at hmax
    have ha : a < N := Nat.lt_of_le_of_lt (Nat.le_max_left a _) hmax
    have hbc : max b c < N := Nat.lt_of_le_of_lt (Nat.le_max_right a _) hmax
    have hb : b < N := Nat.lt_of_le_of_lt (Nat.le_max_left b c) hbc
    have hc : c < N := Nat.lt_of_le_of_lt (Nat.le_max_right b c) hbc
    dsimp [EvalAtomSign]; rw [hagr.2 a ha, hagr.2 b hb, hagr.2 c hc]
  | boundedPred δ args =>
    dsimp [AuxAtom.maxVar] at hmax
    have hall : ∀ v : Nat, v ∈ args → v < N := by
      have hle : args.foldl max 0 ≤ N - 1 := by omega
      have hiff := (foldl_max_le_iff args 0 (N - 1)).mp hle
      intro v hv
      have := hiff.2 v hv
      omega
    dsimp [EvalAtomSign]
    have h1 : (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg₁.labelVal v)).isSome) ↔
        (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg₂.labelVal v)).isSome) := by
      constructor <;> intro h v hv <;>
        (have heq := hagr.2 v (hall v hv); simpa [heq] using h v hv)
    have h2 : (fun idx : Nat =>
        if idx < args.length then (E.bottomNumOf? (asg₁.labelVal args[idx]!)).getD 0 else 0) =
      (fun idx : Nat =>
        if idx < args.length then (E.bottomNumOf? (asg₂.labelVal args[idx]!)).getD 0 else 0) := by
      funext idx
      by_cases hlt : idx < args.length
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt)),
            getElem!_pos args idx hlt]
        have hmem : args[idx] ∈ args := List.getElem_mem hlt
        rw [hagr.2 args[idx] (hall args[idx] hmem)]
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hlt hp)),
            ite_eq_right_iff.mpr (fun hp => False.elim (hlt hp))]
    rw [h2]
    cases sign
    · exact ⟨fun h hc => h ⟨h1.mpr hc.1, hc.2⟩, fun h hc => h ⟨h1.mp hc.1, hc.2⟩⟩
    · exact ⟨fun h => ⟨h1.mp h.1, h.2⟩, fun h => ⟨h1.mpr h.1, h.2⟩⟩

theorem evalAtomSign_subst {s : Nat} (E : TrialLevelEnv s)
    (sign : Bool) (at_ : AuxAtom) (σc σl : Nat → Nat)
    (asg : NameAssignment E) (T : Nat → Nat) :
    EvalAtomSign E sign (at_.substVars σc σl) asg T ↔
      EvalAtomSign E sign at_ (asg.compVars σc σl) T := by
  cases at_ with
  | boundedPred δ args =>
    dsimp [AuxAtom.substVars, EvalAtomSign, NameAssignment.compVars]
    have hmem : (∀ v : Nat, v ∈ args.map σl → (E.bottomNumOf? (asg.labelVal v)).isSome) ↔
        (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg.labelVal (σl v))).isSome) := by
      simp
    have hidx : (fun idx : Nat =>
        if idx < (args.map σl).length then
          (E.bottomNumOf? (asg.labelVal (args.map σl)[idx]!)).getD 0
        else 0) =
      (fun idx : Nat =>
        if idx < args.length then
          (E.bottomNumOf? (asg.labelVal (σl args[idx]!))).getD 0
        else 0) := by
      funext idx
      rw [List.length_map]
      by_cases hlt : idx < args.length
      · have hlt_m : idx < (args.map σl).length := by rw [List.length_map]; exact hlt
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt)),
            getElem!_pos (args.map σl) idx hlt_m,
            getElem!_pos args idx hlt,
            List.getElem_map]
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hlt hp)),
            ite_eq_right_iff.mpr (fun hp => False.elim (hlt hp))]
    rw [hidx]
    cases sign
    · exact ⟨fun h hc => h ⟨hmem.mpr hc.1, hc.2⟩, fun h hc => h ⟨hmem.mp hc.1, hc.2⟩⟩
    · exact ⟨fun h => ⟨hmem.mp h.1, h.2⟩, fun h => ⟨hmem.mpr h.1, h.2⟩⟩
  | _ => exact Iff.rfl

def ValidBindingStep {s : Nat} (E : TrialLevelEnv s) (H : Nat)
    (C : Nat → Nat) (asg : NameAssignment E) :
    List (Nat × ParamSort) → (NameAssignment E → Prop) → Prop
  | [], kont => kont asg
  | (v, .cellSort) :: rest, kont =>
    ∃ c : CellVal, E.CellEligible H c C ∧ ValidBindingStep E H C (asg.bindCell v c) rest kont
  | (v, .labelSort) :: rest, kont =>
    ∃ X : E.Label, E.labelTime X = C 0 ∧ E.fullQual H X C ∧
      ValidBindingStep E H C (asg.bindLabel v X) rest kont
  | (v, .bottomSort) :: rest, kont =>
    ∃ n : Nat, E.eNum n < C 0 ∧
      ValidBindingStep E H C (asg.bindLabel v (E.beta n (C 0))) rest kont

theorem validBindingStep_mono {s H : Nat} (E : TrialLevelEnv s)
    (C : Nat → Nat) (bs : List (Nat × ParamSort)) (asg : NameAssignment E)
    {k₁ k₂ : NameAssignment E → Prop} (hk : ∀ a', k₁ a' → k₂ a') :
    ValidBindingStep E H C asg bs k₁ → ValidBindingStep E H C asg bs k₂ := by
  induction bs generalizing asg with
  | nil => exact hk asg
  | cons b rest ih =>
    rcases b with ⟨v, srt⟩
    cases srt with
    | cellSort =>
      intro ⟨c, he, hr⟩; exact ⟨c, he, ih (asg.bindCell v c) hr⟩
    | labelSort =>
      intro ⟨X, ht, hq, hr⟩; exact ⟨X, ht, hq, ih (asg.bindLabel v X) hr⟩
    | bottomSort =>
      intro ⟨n, hen, hr⟩; exact ⟨n, hen, ih (asg.bindLabel v (E.beta n (C 0))) hr⟩

def EvalCondTest {s : Nat} (E : TrialLevelEnv s) (H : Nat) :
    CondTest → NameAssignment E → (Nat → Nat) → Prop
  | .atomSign sign atom, asg, T => EvalAtomSign E sign atom asg T
  | .command bindings Δ, asg, T =>
    let r := (CondTest.command bindings Δ).rk
    let rec evalAll : List CondTest → NameAssignment E → (Nat → Nat) → Prop
      | [], _, _ => True
      | B :: rest, a', C => EvalCondTest E H B a' C ∧ evalAll rest a' C
    ∀ J : E.sys.Row, E.sys.actPos J (T r) < s →
      ¬ ValidBindingStep E H (E.sys.actCol J T) (asg.actBy J (T 0)) bindings
          (fun a' => evalAll Δ a' (E.sys.actCol J T))

theorem evalCondTest_agree_below {s H : Nat} (E : TrialLevelEnv s) :
    ∀ (A : CondTest) {asg₁ asg₂ : NameAssignment E} {N : Nat},
      A.maxVar < N → asg₁.AgreeBelow asg₂ N → ∀ (T : Nat → Nat),
        EvalCondTest E H A asg₁ T ↔ EvalCondTest E H A asg₂ T := by
  intro A
  refine @WellFounded.induction CondTest _ (measure (sizeOf : CondTest → Nat)).wf
    (fun A => ∀ {asg₁ asg₂ : NameAssignment E} {N : Nat},
      A.maxVar < N → asg₁.AgreeBelow asg₂ N → ∀ (T : Nat → Nat),
        EvalCondTest E H A asg₁ T ↔ EvalCondTest E H A asg₂ T) A ?_
  intro A ih asg₁ asg₂ N hmax hagr T
  cases A with
  | atomSign sign at_ => exact evalAtomSign_agree_below E sign at_ hmax hagr T
  | command bindings Δ =>
    have hall_iff : ∀ (L : List CondTest),
        (∀ B : CondTest, B ∈ L → sizeOf B < sizeOf (CondTest.command bindings Δ) ∧ B.maxVar < N) →
        ∀ {a₁ a₂ : NameAssignment E} (C : Nat → Nat), a₁.AgreeBelow a₂ N →
          (EvalCondTest.evalAll E H L a₁ C ↔ EvalCondTest.evalAll E H L a₂ C) := by
      intro L
      induction L with
      | nil => intro _ _ _ _ _; exact Iff.rfl
      | cons B rest ihL =>
        intro hm a₁ a₂ C ha
        dsimp [EvalCondTest.evalAll]
        obtain ⟨hszB, hmaxB⟩ := hm B (List.mem_cons_self ..)
        have hB := ih B hszB hmaxB ha C
        have hR := ihL (fun B' hB' => hm B' (List.mem_cons_of_mem B hB')) C ha
        exact ⟨fun ⟨h1, h2⟩ => ⟨hB.mp h1, hR.mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨hB.mpr h1, hR.mpr h2⟩⟩
    have hvb_iff : ∀ (bs : List (Nat × ParamSort)) {a₁ a₂ : NameAssignment E}
        (C : Nat → Nat) {k₁ k₂ : NameAssignment E → Prop},
        a₁.AgreeBelow a₂ N →
        (∀ b₁ b₂ : NameAssignment E, b₁.AgreeBelow b₂ N → (k₁ b₁ ↔ k₂ b₂)) →
        (ValidBindingStep E H C a₁ bs k₁ ↔ ValidBindingStep E H C a₂ bs k₂) := by
      intro bs
      induction bs with
      | nil => intro a₁ a₂ _ _ _ ha hk; exact hk a₁ a₂ ha
      | cons b rest ihb =>
        intro a₁ a₂ C _ _ ha hk
        rcases b with ⟨v, srt⟩
        cases srt with
        | cellSort =>
          dsimp [ValidBindingStep]
          exact ⟨fun ⟨c, he, hr⟩ => ⟨c, he, (ihb C (ha.bindCell v c) hk).mp hr⟩,
                 fun ⟨c, he, hr⟩ => ⟨c, he, (ihb C (ha.bindCell v c) hk).mpr hr⟩⟩
        | labelSort =>
          dsimp [ValidBindingStep]
          exact ⟨fun ⟨X, ht, hq, hr⟩ => ⟨X, ht, hq, (ihb C (ha.bindLabel v X) hk).mp hr⟩,
                 fun ⟨X, ht, hq, hr⟩ => ⟨X, ht, hq, (ihb C (ha.bindLabel v X) hk).mpr hr⟩⟩
        | bottomSort =>
          dsimp [ValidBindingStep]
          exact ⟨fun ⟨n, hen, hr⟩ => ⟨n, hen, (ihb C (ha.bindLabel v _) hk).mp hr⟩,
                 fun ⟨n, hen, hr⟩ => ⟨n, hen, (ihb C (ha.bindLabel v _) hk).mpr hr⟩⟩
    have hΔ : ∀ B : CondTest, B ∈ Δ →
        sizeOf B < sizeOf (CondTest.command bindings Δ) ∧ B.maxVar < N := by
      intro B hB
      have hsz_lt := List.sizeOf_lt_of_mem hB
      have hmv := command_mem_maxVar_le bindings Δ B hB
      refine ⟨?_, Nat.lt_of_le_of_lt hmv hmax⟩
      simp only [CondTest.command.sizeOf_spec]; omega
    dsimp [EvalCondTest]
    constructor
    · intro h1 J hJr hvb
      apply h1 J hJr
      exact (hvb_iff bindings (E.sys.actCol J T) (hagr.actBy J (T 0))
        (fun b₁ b₂ hb => hall_iff Δ hΔ (E.sys.actCol J T) hb)).mpr hvb
    · intro h2 J hJr hvb
      apply h2 J hJr
      exact (hvb_iff bindings (E.sys.actCol J T) (hagr.actBy J (T 0))
        (fun b₁ b₂ hb => hall_iff Δ hΔ (E.sys.actCol J T) hb)).mp hvb

theorem evalCondTest_substFree {s H : Nat} (E : TrialLevelEnv s) :
    ∀ (A : CondTest) (σc σl : Nat → Nat) (asg : NameAssignment E) (T : Nat → Nat),
      EvalCondTest E H (A.substFree σc σl) asg T ↔
        EvalCondTest E H A (asg.compVars σc σl) T := by
  intro A
  refine @WellFounded.induction CondTest _ (measure (sizeOf : CondTest → Nat)).wf
    (fun A => ∀ (σc σl : Nat → Nat) (asg : NameAssignment E) (T : Nat → Nat),
      EvalCondTest E H (A.substFree σc σl) asg T ↔
        EvalCondTest E H A (asg.compVars σc σl) T) A ?_
  intro A ih σc σl asg T
  cases A with
  | atomSign sign at_ => exact evalAtomSign_subst E sign at_ σc σl asg T
  | command bindings Δ =>
    let M := max (maxBindingVar bindings) (maxTestVarList Δ)
    let fb := freshBindingsAux M σc σl bindings
    have hmap_iff : ∀ (L : List CondTest),
        (∀ B : CondTest, B ∈ L → sizeOf B < sizeOf (CondTest.command bindings Δ) ∧ B.maxVar < M + 1) →
        ∀ (τc τl : Nat → Nat) {aL aR : NameAssignment E} (C : Nat → Nat),
          (aL.compVars τc τl).AgreeBelow aR (M + 1) →
          (EvalCondTest.evalAll E H (CondTest.substFree.mapList τc τl L) aL C ↔
            EvalCondTest.evalAll E H L aR C) := by
      intro L
      induction L with
      | nil => intro _ _ _ _ _ _ _; exact Iff.rfl
      | cons B rest ihL =>
        intro hm τc τl aL aR C hagr
        dsimp [CondTest.substFree.mapList, EvalCondTest.evalAll]
        obtain ⟨hszB, hmaxB⟩ := hm B (List.mem_cons_self ..)
        have hB1 := ih B hszB τc τl aL C
        have hB2 := evalCondTest_agree_below (H := H) E B hmaxB hagr C
        have hB := hB1.trans hB2
        have hR := ihL (fun B' hB' => hm B' (List.mem_cons_of_mem B hB')) τc τl C hagr
        exact ⟨fun ⟨h1, h2⟩ => ⟨hB.mp h1, hR.mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨hB.mpr h1, hR.mpr h2⟩⟩
    have hvb_iff : ∀ (bs : List (Nat × ParamSort)) (τc τl : Nat → Nat)
        {baseL baseR : NameAssignment E} (C : Nat → Nat)
        {kL kR : NameAssignment E → Prop},
        (baseL.compVars τc τl).AgreeBelow baseR (M + 1) →
        (∀ aL aR : NameAssignment E,
          (aL.compVars (freshBindingsAux M τc τl bs).2.1 (freshBindingsAux M τc τl bs).2.2).AgreeBelow
            aR (M + 1) → (kL aL ↔ kR aR)) →
        (ValidBindingStep E H C baseL (freshBindingsAux M τc τl bs).1 kL ↔
          ValidBindingStep E H C baseR bs kR) := by
      intro bs
      induction bs with
      | nil =>
        intro τc τl baseL baseR _ kL kR hagr hk
        exact hk baseL baseR hagr
      | cons b rest ihb =>
        intro τc τl baseL baseR C kL kR hagr hk
        rcases b with ⟨v, srt⟩
        cases srt with
        | cellSort =>
          dsimp [freshBindingsAux, ValidBindingStep]
          exact ⟨fun ⟨c, he, hr⟩ =>
                  ⟨c, he, (ihb _ _ C (NameAssignment.agreeBelow_fresh_bindCell τc τl hagr v c) hk).mp hr⟩,
                 fun ⟨c, he, hr⟩ =>
                  ⟨c, he, (ihb _ _ C (NameAssignment.agreeBelow_fresh_bindCell τc τl hagr v c) hk).mpr hr⟩⟩
        | labelSort =>
          dsimp [freshBindingsAux, ValidBindingStep]
          exact ⟨fun ⟨X, ht, hq, hr⟩ =>
                  ⟨X, ht, hq, (ihb _ _ C (NameAssignment.agreeBelow_fresh_bindLabel τc τl hagr v X) hk).mp hr⟩,
                 fun ⟨X, ht, hq, hr⟩ =>
                  ⟨X, ht, hq, (ihb _ _ C (NameAssignment.agreeBelow_fresh_bindLabel τc τl hagr v X) hk).mpr hr⟩⟩
        | bottomSort =>
          dsimp [freshBindingsAux, ValidBindingStep]
          exact ⟨fun ⟨n, hen, hr⟩ =>
                  ⟨n, hen, (ihb _ _ C (NameAssignment.agreeBelow_fresh_bindLabel τc τl hagr v _) hk).mp hr⟩,
                 fun ⟨n, hen, hr⟩ =>
                  ⟨n, hen, (ihb _ _ C (NameAssignment.agreeBelow_fresh_bindLabel τc τl hagr v _) hk).mpr hr⟩⟩
    have hrk_eq : (CondTest.command fb.1 (CondTest.substFree.mapList fb.2.1 fb.2.2 Δ)).rk =
        (CondTest.command bindings Δ).rk := (CondTest.command bindings Δ).substFree_rk σc σl
    have hΔ_props : ∀ B : CondTest, B ∈ Δ →
        sizeOf B < sizeOf (CondTest.command bindings Δ) ∧ B.maxVar < M + 1 := by
      intro B hB
      have hsz_lt := List.sizeOf_lt_of_mem hB
      have hmv : B.maxVar ≤ M := command_mem_maxVar_le bindings Δ B hB
      refine ⟨?_, by omega⟩
      simp only [CondTest.command.sizeOf_spec]; omega
    dsimp [CondTest.substFree, EvalCondTest]
    change (∀ J : E.sys.Row,
        E.sys.actPos J (T (CondTest.command fb.1 (CondTest.substFree.mapList fb.2.1 fb.2.2 Δ)).rk) < s → _) ↔ _
    rw [hrk_eq]
    have hrefl_agr : ∀ J : E.sys.Row,
        ((asg.actBy J (T 0)).compVars σc σl).AgreeBelow ((asg.compVars σc σl).actBy J (T 0)) (M + 1) :=
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    constructor
    · intro h1 J hJ hvb
      apply h1 J hJ
      exact (hvb_iff bindings σc σl (E.sys.actCol J T) (hrefl_agr J)
        (fun aL aR ha => hmap_iff Δ hΔ_props fb.2.1 fb.2.2 (E.sys.actCol J T) ha)).mpr hvb
    · intro h2 J hJ hvb
      apply h2 J hJ
      exact (hvb_iff bindings σc σl (E.sys.actCol J T) (hrefl_agr J)
        (fun aL aR ha => hmap_iff Δ hΔ_props fb.2.1 fb.2.2 (E.sys.actCol J T) ha)).mp hvb

def EvalCommandAtBound {s : Nat} (E : TrialLevelEnv s) (H : Nat)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest)
    (asg : NameAssignment E) (T : Nat → Nat) (w : Nat) : Prop :=
  ∀ J : E.sys.Row, E.sys.actPos J w < s →
    ¬ ValidBindingStep E H (E.sys.actCol J T) (asg.actBy J (T 0)) bindings
        (fun a' => EvalCondTest.evalAll E H Δ a' (E.sys.actCol J T))

theorem evalAtomSign_prefix {s : Nat} (E : TrialLevelEnv s)
    (sign : Bool) (atom : AuxAtom) (asg : NameAssignment E)
    {T₁ T₂ : Nat → Nat}
    (heq : ∀ i : Nat, i ≤ atom.rank → T₁ i = T₂ i) :
    EvalAtomSign E sign atom asg T₁ ↔ EvalAtomSign E sign atom asg T₂ := by
  cases atom with
  | readAtom z x y =>
    exact E.readSign_prefix2 sign (asg.labelVal z) (asg.labelVal x) (asg.labelVal y) T₁ T₂
      (heq 0 (by simp [AuxAtom.rank]))
      (heq 1 (by simp [AuxAtom.rank]))
      (heq 2 (by simp [AuxAtom.rank]))
  | _ => exact Iff.rfl

theorem bindingQualRank_le_six : ∀ bs : List (Nat × ParamSort), bindingQualRank bs ≤ 6
  | [] => Nat.zero_le 6
  | (_, .bottomSort) :: tl => bindingQualRank_le_six tl
  | (_, .cellSort) :: _ => Nat.le_refl 6
  | (_, .labelSort) :: _ => Nat.le_refl 6

theorem validBindingStep_prefix {s H₁ H₂ r : Nat} (E : TrialLevelEnv s)
    (bindings : List (Nat × ParamSort))
    (hr_qual : bindingQualRank bindings ≤ r)
    (hH1 : r ≤ H₁) (hH2 : r ≤ H₂)
    {C₁ C₂ : Nat → Nat} (heq : ∀ i : Nat, i ≤ r → C₁ i = C₂ i)
    (asg : NameAssignment E)
    {k₁ k₂ : NameAssignment E → Prop} (hk : ∀ a', k₁ a' ↔ k₂ a') :
    ValidBindingStep E H₁ C₁ asg bindings k₁ ↔
      ValidBindingStep E H₂ C₂ asg bindings k₂ := by
  induction bindings generalizing asg with
  | nil => exact hk asg
  | cons hd tl ih =>
    rcases hd with ⟨v, srt⟩
    cases srt with
    | cellSort =>
      dsimp [bindingQualRank] at hr_qual
      dsimp [ValidBindingStep]
      have helig_iff : ∀ c : CellVal, E.CellEligible H₁ c C₁ ↔ E.CellEligible H₂ c C₂ :=
        fun c => E.cellEligible_prefix6 (by omega) (by omega) (fun i hi => heq i (by omega))
      have htail_r : bindingQualRank tl ≤ r := Nat.le_trans (bindingQualRank_le_six tl) hr_qual
      exact ⟨fun ⟨c, he, hr⟩ => ⟨c, (helig_iff c).mp he, (ih htail_r _).mp hr⟩,
             fun ⟨c, he, hr⟩ => ⟨c, (helig_iff c).mpr he, (ih htail_r _).mpr hr⟩⟩
    | labelSort =>
      dsimp [bindingQualRank] at hr_qual
      dsimp [ValidBindingStep]
      have hqual_iff : ∀ X : E.Label, E.fullQual H₁ X C₁ ↔ E.fullQual H₂ X C₂ :=
        fun X => E.fullQual_prefix6 (by omega) (by omega) (fun i hi => heq i (by omega))
      have htail_r : bindingQualRank tl ≤ r := Nat.le_trans (bindingQualRank_le_six tl) hr_qual
      rw [heq 0 (Nat.zero_le r)]
      exact ⟨fun ⟨X, ht, hq, hr⟩ => ⟨X, ht, (hqual_iff X).mp hq, (ih htail_r _).mp hr⟩,
             fun ⟨X, ht, hq, hr⟩ => ⟨X, ht, (hqual_iff X).mpr hq, (ih htail_r _).mpr hr⟩⟩
    | bottomSort =>
      dsimp [bindingQualRank] at hr_qual
      dsimp [ValidBindingStep]
      rw [heq 0 (Nat.zero_le r)]
      exact ⟨fun ⟨n, hen, hr⟩ => ⟨n, hen, (ih hr_qual _).mp hr⟩,
             fun ⟨n, hen, hr⟩ => ⟨n, hen, (ih hr_qual _).mpr hr⟩⟩

theorem evalCondTest_prefix_height {s : Nat} (E : TrialLevelEnv s) :
    ∀ (A : CondTest) {H₁ H₂ : Nat} (asg : NameAssignment E) {T₁ T₂ : Nat → Nat},
      A.rk ≤ H₁ → A.rk ≤ H₂ →
      (∀ i : Nat, i ≤ A.rk → T₁ i = T₂ i) →
      (EvalCondTest E H₁ A asg T₁ ↔ EvalCondTest E H₂ A asg T₂) := by
  intro A
  refine @WellFounded.induction CondTest _ (measure (sizeOf : CondTest → Nat)).wf
    (fun A => ∀ {H₁ H₂ : Nat} (asg : NameAssignment E) {T₁ T₂ : Nat → Nat},
      A.rk ≤ H₁ → A.rk ≤ H₂ →
      (∀ i : Nat, i ≤ A.rk → T₁ i = T₂ i) →
      (EvalCondTest E H₁ A asg T₁ ↔ EvalCondTest E H₂ A asg T₂)) A ?_
  intro A ih H₁ H₂ asg T₁ T₂ hH1 hH2 heq
  cases A with
  | atomSign sign atom =>
    exact evalAtomSign_prefix E sign atom asg heq
  | command bindings Δ =>
    let r := (CondTest.command bindings Δ).rk
    have hr_qual : bindingQualRank bindings ≤ r - 1 := by
      have := command_qual_rk_lt bindings Δ; omega
    have hevalAll_iff : ∀ (L : List CondTest),
        (∀ B : CondTest, B ∈ L → sizeOf B < sizeOf (CondTest.command bindings Δ) ∧ B.rk ≤ r - 1) →
        ∀ (a' : NameAssignment E) (J : E.sys.Row),
          EvalCondTest.evalAll E H₁ L a' (E.sys.actCol J T₁) ↔
            EvalCondTest.evalAll E H₂ L a' (E.sys.actCol J T₂) := by
      intro L
      induction L with
      | nil => intro _ _ _; exact Iff.rfl
      | cons B rest ihL =>
        intro hmem a' J
        dsimp [EvalCondTest.evalAll]
        obtain ⟨hszB, hrkB⟩ := hmem B (List.mem_cons_self ..)
        have hB_iff := ih B hszB a' (H₁ := H₁) (H₂ := H₂) (by omega) (by omega)
          (fun i hi => congrArg (E.sys.actPos J) (heq i (by omega)))
        have hrest_iff := ihL (fun B' hB' => hmem B' (List.mem_cons_of_mem B hB')) a' J
        exact ⟨fun ⟨h1, h2⟩ => ⟨hB_iff.mp h1, hrest_iff.mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨hB_iff.mpr h1, hrest_iff.mpr h2⟩⟩
    have hΔ_props : ∀ B : CondTest, B ∈ Δ →
        sizeOf B < sizeOf (CondTest.command bindings Δ) ∧ B.rk ≤ r - 1 := by
      intro B hB
      have hlt_rk := command_mem_rk_lt bindings Δ B hB
      have hsz_lt : sizeOf B < sizeOf Δ := List.sizeOf_lt_of_mem hB
      refine ⟨?_, by omega⟩
      simp only [CondTest.command.sizeOf_spec]; omega
    dsimp [EvalCondTest]
    have hTr : T₁ r = T₂ r := heq r (Nat.le_refl r)
    have hT0 : T₁ 0 = T₂ 0 := heq 0 (Nat.zero_le r)
    constructor
    · intro h1 J hJ hvb
      rw [← hTr] at hJ
      apply h1 J hJ
      rw [hT0]
      exact (validBindingStep_prefix E bindings hr_qual (by omega) (by omega)
        (fun i hi => congrArg (E.sys.actPos J) (heq i (by omega)))
        (asg.actBy J (T₂ 0)) (fun a' => hevalAll_iff Δ hΔ_props a' J)).mpr hvb
    · intro h2 J hJ hvb
      rw [hTr] at hJ
      apply h2 J hJ
      rw [← hT0]
      exact (validBindingStep_prefix E bindings hr_qual (by omega) (by omega)
        (fun i hi => congrArg (E.sys.actPos J) (heq i (by omega)))
        (asg.actBy J (T₁ 0)) (fun a' => hevalAll_iff Δ hΔ_props a' J)).mp hvb

theorem evalAtomSign_covariant {s : Nat} (E : TrialLevelEnv s)
    (sign : Bool) (atom : AuxAtom) (asg : NameAssignment E) (T : Nat → Nat)
    (hv : asg.ValidAtTime (T 0)) (hT0_s : T 0 < s)
    (J : E.sys.Row) (hcol_le : T 0 ≤ T atom.rank)
    (hunsat : E.sys.actPos J (T atom.rank) < s) :
    EvalAtomSign E sign atom asg T →
      EvalAtomSign E sign atom (asg.actBy J (T 0)) (E.sys.actCol J T) := by
  have hJT0_s : E.sys.actPos J (T 0) < s :=
    Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J hcol_le hunsat) hunsat
  have hbot_eq : ∀ w : Nat,
      E.bottomNumOf? ((asg.actBy J (T 0)).labelVal w) = E.bottomNumOf? (asg.labelVal w) := by
    intro w
    dsimp [NameAssignment.actBy]
    have htw : E.labelTime (asg.labelVal w) = T 0 := hv.2 w
    exact E.bottomNumOf?_slot (asg.labelVal w) (E.sys.actPos J (T 0)) J
      (by omega) (by rw [htw]; exact Nat.le_refl _) hJT0_s
  cases atom with
  | cellEq c₁ c₂ =>
    dsimp [EvalAtomSign, NameAssignment.actBy]
    have hiff := E.sys.actCell_inj_iff J hJT0_s (hv.1 c₁) (hv.1 c₂)
    cases sign <;> simp [hiff]
  | cellLt c₁ c₂ =>
    dsimp [EvalAtomSign, NameAssignment.actBy]
    have hiff := E.sys.actCell_lt_iff J hJT0_s (hv.1 c₁) (hv.1 c₂)
    cases sign <;> simp [hiff]
  | cellIsBottom c =>
    dsimp [EvalAtomSign, NameAssignment.actBy]
    have hiff : E.sys.actCell J (asg.cellVal c) = .bottom ↔ asg.cellVal c = .bottom := by
      cases asg.cellVal c <;> simp [RowActionSystem.actCell]
    cases sign <;> simp [hiff]
  | labelHasCell x c =>
    dsimp [EvalAtomSign, NameAssignment.actBy]
    have htw : E.labelTime (asg.labelVal x) = T 0 := hv.2 x
    rw [E.slot_cell (asg.labelVal x) (E.sys.actPos J (T 0)) J
          (by rw [htw]; exact Nat.le_refl _) hJT0_s]
    have hwf_lx : (E.labelCell (asg.labelVal x)).WellFormedAt E.sys.baseTop (T 0) := by
      rw [← htw]; exact E.labelCell_wf _
    have hiff := E.sys.actCell_inj_iff J hJT0_s hwf_lx (hv.1 c)
    cases sign <;> simp [hiff]
  | labelCellLt x c =>
    dsimp [EvalAtomSign, NameAssignment.actBy]
    have htw : E.labelTime (asg.labelVal x) = T 0 := hv.2 x
    rw [E.slot_cell (asg.labelVal x) (E.sys.actPos J (T 0)) J
          (by rw [htw]; exact Nat.le_refl _) hJT0_s]
    have hwf_lx : (E.labelCell (asg.labelVal x)).WellFormedAt E.sys.baseTop (T 0) := by
      rw [← htw]; exact E.labelCell_wf _
    have hiff := E.sys.actCell_lt_iff J hJT0_s hwf_lx (hv.1 c)
    cases sign <;> simp [hiff]
  | readAtom z x y =>
    dsimp [EvalAtomSign, NameAssignment.actBy]
    exact E.readSign_covariant sign J (hv.2 z) (hv.2 x) (hv.2 y) hunsat
  | numEq x y => dsimp [EvalAtomSign]; rw [hbot_eq x, hbot_eq y]; exact id
  | numLt x y => dsimp [EvalAtomSign]; rw [hbot_eq x, hbot_eq y]; exact id
  | isZero x => dsimp [EvalAtomSign]; rw [hbot_eq x]; exact id
  | succAtom x y => dsimp [EvalAtomSign]; rw [hbot_eq x, hbot_eq y]; exact id
  | addAtom x y z => dsimp [EvalAtomSign]; rw [hbot_eq x, hbot_eq y, hbot_eq z]; exact id
  | mulAtom x y z => dsimp [EvalAtomSign]; rw [hbot_eq x, hbot_eq y, hbot_eq z]; exact id
  | expAtom x y z => dsimp [EvalAtomSign]; rw [hbot_eq x, hbot_eq y, hbot_eq z]; exact id
  | boundedPred δ args =>
    dsimp [EvalAtomSign]
    have h1 : (∀ v : Nat, v ∈ args → (E.bottomNumOf? ((asg.actBy J (T 0)).labelVal v)).isSome) ↔
        (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg.labelVal v)).isSome) := by
      constructor <;> intro h v hv_in <;> simpa [hbot_eq v] using h v hv_in
    have h2 : (fun idx : Nat =>
        if idx < args.length then
          (E.bottomNumOf? ((asg.actBy J (T 0)).labelVal args[idx]!)).getD 0
        else 0) =
      (fun idx : Nat =>
        if idx < args.length then
          (E.bottomNumOf? (asg.labelVal args[idx]!)).getD 0
        else 0) := by
      funext idx; rw [hbot_eq args[idx]!]
    rw [h2]
    cases sign
    · intro h hc; exact h ⟨h1.mp hc.1, hc.2⟩
    · intro h; exact ⟨h1.mpr h.1, h.2⟩

theorem evalCondTest_covariant {s H : Nat} (E : TrialLevelEnv s)
    (A : CondTest) (asg : NameAssignment E) (T : Nat → Nat)
    (hv : asg.ValidAtTime (T 0)) (hcol : IsColumn s H T) (hrk : A.rk ≤ H)
    (J : E.sys.Row) (hunsat : E.sys.actPos J (T A.rk) < s)
    (hA : EvalCondTest E H A asg T) :
    EvalCondTest E H A (asg.actBy J (T 0)) (E.sys.actCol J T) := by
  cases A with
  | atomSign sign atom =>
    exact evalAtomSign_covariant E sign atom asg T hv
      (hcol.entry_lt_s (Nat.zero_le H)) J
      (hcol.entry_le_of_le (Nat.zero_le _) hrk) hunsat hA
  | command bindings Δ =>
    dsimp [EvalCondTest] at hA ⊢
    let r := (CondTest.command bindings Δ).rk
    intro K hK hvb
    dsimp [RowActionSystem.actCol] at hK hvb
    have hKJ_r : E.sys.actPos (E.sys.comp K J) (T r) < s := by
      rwa [E.sys.act_comp K J (T r)]
    have hKJ_0 : E.sys.actPos (E.sys.comp K J) (T 0) < s := by
      have hle : T 0 ≤ T r := hcol.entry_le_of_le (Nat.zero_le r) hrk
      exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono (E.sys.comp K J) hle hKJ_r) hKJ_r
    have hcomp_asg := asg.actBy_comp hv K J hKJ_0
    have hcomp_col := E.sys.actCol_comp K J T
    change ValidBindingStep E H (E.sys.actCol K (E.sys.actCol J T))
      ((asg.actBy J (T 0)).actBy K (E.sys.actPos J (T 0))) bindings
      (fun a' => EvalCondTest.evalAll E H Δ a' (E.sys.actCol K (E.sys.actCol J T))) at hvb
    rw [hcomp_asg, hcomp_col] at hvb
    exact hA (E.sys.comp K J) hKJ_r hvb

theorem evalCommandAtBound_covariant {s H : Nat} (E : TrialLevelEnv s)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest)
    (asg : NameAssignment E) (T : Nat → Nat) (w : Nat)
    (hv : asg.ValidAtTime (T 0)) (hT0_le_w : T 0 ≤ w)
    (L : E.sys.Row) (_hLw_s : E.sys.actPos L w < s)
    (hcmd : EvalCommandAtBound E H bindings Δ asg T w) :
    EvalCommandAtBound E H bindings Δ (asg.actBy L (T 0)) (E.sys.actCol L T) (E.sys.actPos L w) := by
  intro J hJLw hvb
  have hcomp_w : E.sys.actPos (E.sys.comp J L) w < s := by rwa [E.sys.act_comp J L w]
  have hcomp_0 : E.sys.actPos (E.sys.comp J L) (T 0) < s :=
    Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono (E.sys.comp J L) hT0_le_w hcomp_w) hcomp_w
  change ValidBindingStep E H (E.sys.actCol J (E.sys.actCol L T))
    ((asg.actBy L (T 0)).actBy J (E.sys.actPos L (T 0))) bindings
    (fun a' => EvalCondTest.evalAll E H Δ a' (E.sys.actCol J (E.sys.actCol L T))) at hvb
  rw [asg.actBy_comp hv J L hcomp_0, E.sys.actCol_comp J L T] at hvb
  exact hcmd (E.sys.comp J L) hcomp_w hvb

theorem evalCommandAtBound_prefix {s H : Nat} (E : TrialLevelEnv s)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest)
    (hrk : (CondTest.command bindings Δ).rk ≤ H)
    (asg : NameAssignment E) {T₁ T₂ : Nat → Nat} (w : Nat)
    (heq : ∀ i : Nat, i < (CondTest.command bindings Δ).rk → T₁ i = T₂ i) :
    EvalCommandAtBound E H bindings Δ asg T₁ w ↔
      EvalCommandAtBound E H bindings Δ asg T₂ w := by
  let r := (CondTest.command bindings Δ).rk
  have hr_pos : 1 ≤ r := by dsimp [r, CondTest.rk, maxTestRankList.CondTest.rankAux]; omega
  have hr_qual : bindingQualRank bindings ≤ r - 1 := by
    have := command_qual_rk_lt bindings Δ; omega
  have hT0 : T₁ 0 = T₂ 0 := heq 0 hr_pos
  have hevalAll : ∀ (a' : NameAssignment E) (J : E.sys.Row),
      EvalCondTest.evalAll E H Δ a' (E.sys.actCol J T₁) ↔
        EvalCondTest.evalAll E H Δ a' (E.sys.actCol J T₂) := by
    intro a' J
    have hL : ∀ (L : List CondTest),
        (∀ B : CondTest, B ∈ L → B.rk ≤ r - 1) →
        (EvalCondTest.evalAll E H L a' (E.sys.actCol J T₁) ↔
          EvalCondTest.evalAll E H L a' (E.sys.actCol J T₂)) := by
      intro L
      induction L with
      | nil => intro _; exact Iff.rfl
      | cons B rest ihL =>
        intro hm
        dsimp [EvalCondTest.evalAll]
        have hBrk : B.rk ≤ r - 1 := hm B (List.mem_cons_self ..)
        have hB := evalCondTest_prefix_height E B a' (H₁ := H) (H₂ := H) (by omega) (by omega)
          (fun i hi => congrArg (E.sys.actPos J) (heq i (by omega)))
        have hR := ihL (fun B' hB' => hm B' (List.mem_cons_of_mem B hB'))
        exact ⟨fun ⟨h1, h2⟩ => ⟨hB.mp h1, hR.mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨hB.mpr h1, hR.mpr h2⟩⟩
    exact hL Δ (fun B hB => by have := command_mem_rk_lt bindings Δ B hB; omega)
  unfold EvalCommandAtBound
  constructor
  · intro h1 J hJw hvb
    apply h1 J hJw
    rw [hT0]
    exact (validBindingStep_prefix E bindings hr_qual (by omega) (by omega)
      (fun i hi => congrArg (E.sys.actPos J) (heq i (by omega)))
      (asg.actBy J (T₂ 0)) (fun a' => hevalAll a' J)).mpr hvb
  · intro h2 J hJw hvb
    apply h2 J hJw
    rw [← hT0]
    exact (validBindingStep_prefix E bindings hr_qual (by omega) (by omega)
      (fun i hi => congrArg (E.sys.actPos J) (heq i (by omega)))
      (asg.actBy J (T₁ 0)) (fun a' => hevalAll a' J)).mp hvb

theorem evalCommandAtBound_raise {s H : Nat} (E : TrialLevelEnv s)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest)
    (asg : NameAssignment E) (T : Nat → Nat) {w₁ w₂ : Nat}
    (hle : w₁ ≤ w₂)
    (hcmd : EvalCommandAtBound E H bindings Δ asg T w₁) :
    EvalCommandAtBound E H bindings Δ asg T w₂ := by
  intro J hJw2
  exact hcmd J (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J hle hJw2) hJw2)

theorem evalCommand_enlarged_edge_pass {s H : Nat} (E : TrialLevelEnv s)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest)
    {S T : Nat → Nat} (asg : NameAssignment E)
    (hv : asg.ValidAtTime (S 0))
    (hrk : (CondTest.command bindings Δ).rk ≤ H)
    (hST : E.sys.IsEdge H S T)
    {w : Nat} (hS0_le_w : S 0 ≤ w) (hw_lt_T0 : w < T 0)
    (hstart : EvalCommandAtBound E H bindings Δ asg S w) :
    EvalCondTest E H (.command bindings Δ) (asg.extendTo (T 0)) T := by
  let r := (CondTest.command bindings Δ).rk
  have hr1 : 1 ≤ r := by dsimp [r, CondTest.rk, maxTestRankList.CondTest.rankAux]; omega
  obtain ⟨_, hcolT, _, hwitST⟩ := hST
  obtain ⟨Q, hfixQ, hmapQ, hlastQ⟩ := hwitST r hr1 hrk
  have hQS0 : E.sys.actPos Q (S 0) = T 0 := hmapQ 0 hr1
  have hT0_s : T 0 < s := hcolT.entry_lt_s (Nat.zero_le H)
  have hTr_s : T r < s := hcolT.entry_lt_s hrk
  have hQTr1_s : E.sys.actPos Q (T (r - 1)) < s := Nat.lt_of_le_of_lt hlastQ hTr_s
  have hT0_le_Tr1 : T 0 ≤ T (r - 1) := hcolT.entry_le_of_le (Nat.zero_le _) (by omega)
  have hQw_lt_QTr1 : E.sys.actPos Q w < E.sys.actPos Q (T (r - 1)) :=
    E.sys.act_strict_mono Q (by omega) hQTr1_s
  have hQw_le_Tr : E.sys.actPos Q w ≤ T r := Nat.le_trans (Nat.le_of_lt hQw_lt_QTr1) hlastQ
  have hQw_s : E.sys.actPos Q w < s := Nat.lt_of_le_of_lt hQw_le_Tr hTr_s
  have h1 := evalCommandAtBound_covariant E bindings Δ asg S w hv hS0_le_w Q hQw_s hstart
  have hasg_eq : asg.actBy Q (S 0) = asg.extendTo (T 0) := by
    rw [asg.actBy_fix_eq_extendTo hv Q hfixQ (by rw [hQS0]; exact hT0_s), hQS0]
  rw [hasg_eq] at h1
  have h2 := (evalCommandAtBound_prefix E bindings Δ hrk (asg.extendTo (T 0))
    (E.sys.actPos Q w) hmapQ).mp h1
  exact evalCommandAtBound_raise E bindings Δ (asg.extendTo (T 0)) T hQw_le_Tr h2

theorem evalCondTest_edge {s H : Nat} (E : TrialLevelEnv s)
    (A : CondTest) {S T : Nat → Nat} (asg : NameAssignment E)
    (hv : asg.ValidAtTime (S 0)) (hrk : A.rk ≤ H)
    (hST : E.sys.IsEdge H S T)
    (hA : EvalCondTest E H A asg S) :
    EvalCondTest E H A (asg.extendTo (T 0)) T := by
  have ⟨hcolS, hcolT, hST_gap, hwitST⟩ := hST
  have hS0_s : S 0 < s := hcolS.entry_lt_s (Nat.zero_le H)
  have hT0_s : T 0 < s := hcolT.entry_lt_s (Nat.zero_le H)
  cases A with
  | command bindings Δ =>
    have hSr_ge : S 0 ≤ S (CondTest.command bindings Δ).rk :=
      hcolS.entry_le_of_le (Nat.zero_le _) hrk
    have hSr_lt_T0 : S (CondTest.command bindings Δ).rk < T 0 := by
      have := hcolS.entry_le_of_le hrk (Nat.le_refl H); omega
    exact evalCommand_enlarged_edge_pass E bindings Δ asg hv hrk hST hSr_ge hSr_lt_T0 hA
  | atomSign sign atom =>
    have hS0_le_T0 : S 0 ≤ T 0 := by
      have := hcolS.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H); omega
    have hbot_ext : ∀ w : Nat,
        E.bottomNumOf? ((asg.extendTo (T 0)).labelVal w) = E.bottomNumOf? (asg.labelVal w) := by
      intro w
      dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
      have htw : E.labelTime (asg.labelVal w) = S 0 := hv.2 w
      exact E.bottomNumOf?_slot (asg.labelVal w) (T 0) E.sys.idRow (by omega)
        (by rw [E.sys.act_id, htw]; exact hS0_le_T0) hT0_s
    have hcell_ext : ∀ w : Nat,
        E.labelCell ((asg.extendTo (T 0)).labelVal w) = E.labelCell (asg.labelVal w) := by
      intro w
      dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
      have htw : E.labelTime (asg.labelVal w) = S 0 := hv.2 w
      rw [E.slot_cell (asg.labelVal w) (T 0) E.sys.idRow
            (by rw [E.sys.act_id, htw]; exact hS0_le_T0) hT0_s,
          E.sys.actCell_id]
    cases atom with
    | cellEq _ _ | cellLt _ _ | cellIsBottom _ => exact hA
    | labelHasCell x c => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hcell_ext x]
    | labelCellLt x c => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hcell_ext x]
    | numEq x y => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x, hbot_ext y]
    | numLt x y => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x, hbot_ext y]
    | isZero x => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x]
    | succAtom x y => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x, hbot_ext y]
    | addAtom x y z => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x, hbot_ext y, hbot_ext z]
    | mulAtom x y z => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x, hbot_ext y, hbot_ext z]
    | expAtom x y z => dsimp [EvalCondTest, EvalAtomSign] at hA ⊢; rwa [hbot_ext x, hbot_ext y, hbot_ext z]
    | boundedPred δ args =>
      dsimp [EvalCondTest, EvalAtomSign] at hA ⊢
      have h1 : (∀ v : Nat, v ∈ args → (E.bottomNumOf? ((asg.extendTo (T 0)).labelVal v)).isSome) ↔
          (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg.labelVal v)).isSome) := by
        constructor <;> intro h v hv_in <;> simpa [hbot_ext v] using h v hv_in
      have h2 : (fun idx : Nat =>
          if idx < args.length then
            (E.bottomNumOf? ((asg.extendTo (T 0)).labelVal args[idx]!)).getD 0
          else 0) =
        (fun idx : Nat =>
          if idx < args.length then
            (E.bottomNumOf? (asg.labelVal args[idx]!)).getD 0
          else 0) := by
        funext idx; rw [hbot_ext args[idx]!]
      rw [h2]
      cases sign
      · intro hc; exact hA ⟨h1.mp hc.1, hc.2⟩
      · exact ⟨h1.mpr hA.1, hA.2⟩
    | readAtom z x y =>
      dsimp [CondTest.rk, maxTestRankList.CondTest.rankAux, AuxAtom.rank] at hrk
      obtain ⟨Q, hfixQ, hmapQ, hlastQ⟩ := hwitST 2 (by decide) hrk
      have hQS0 : E.sys.actPos Q (S 0) = T 0 := hmapQ 0 (by decide)
      have hQS1 : E.sys.actPos Q (S 1) = T 1 := hmapQ 1 (by decide)
      have hT2_s : T 2 < s := hcolT.entry_lt_s hrk
      have hQT1_s : E.sys.actPos Q (T 1) < s := Nat.lt_of_le_of_lt hlastQ hT2_s
      have hS2_lt_T1 : S 2 < T 1 := by
        have := hcolS.entry_le_of_le hrk (Nat.le_refl H)
        have := hcolT.entry_le_of_le (Nat.zero_le 1) (by omega)
        omega
      have hQS2_le_T2 : E.sys.actPos Q (S 2) ≤ T 2 :=
        Nat.le_trans (Nat.le_of_lt (E.sys.act_strict_mono Q hS2_lt_T1 hQT1_s)) hlastQ
      have hQS2_s : E.sys.actPos Q (S 2) < s := Nat.lt_of_le_of_lt hQS2_le_T2 hT2_s
      have hcov := E.readSign_covariant sign Q (hv.2 z) (hv.2 x) (hv.2 y) hQS2_s hA
      have hasg_eq := asg.actBy_fix_eq_extendTo hv Q hfixQ (by rw [hQS0]; exact hT0_s)
      have hslot_eq : ∀ w : Nat,
          E.slot (asg.labelVal w) (E.sys.actPos Q (S 0)) Q =
            (asg.extendTo (T 0)).labelVal w := by
        intro w
        have hfw := congrFun (congrArg NameAssignment.labelVal hasg_eq) w
        simpa [NameAssignment.actBy, NameAssignment.extendTo, hQS0] using hfw
      rw [hslot_eq z, hslot_eq x, hslot_eq y] at hcov
      exact E.readSign_raise_t2 sign hQS0.symm hQS1.symm hQS2_le_T2 hT2_s hcov

/-- **Sign Monotonicity in Labels at Fixed Cell (`line 1055 & 1673`)**:
    Replacing any free label `x` in `asg₁` by `asg₂` where `cellVal` agrees everywhere and
    `labelLe (asg₁.labelVal w) (asg₂.labelVal w)` at identical cells preserves `EvalCondTest`
    for every formula sign `formulaSignTest sign φ`! -/
def NameAssignment.LabelMonoAt {s : Nat} {E : TrialLevelEnv s}
    (asg₁ asg₂ : NameAssignment E) (t : Nat) : Prop :=
  asg₁.cellVal = asg₂.cellVal ∧
  asg₁.ValidAtTime t ∧ asg₂.ValidAtTime t ∧
  ∀ w : Nat,
    E.labelCell (asg₁.labelVal w) = E.labelCell (asg₂.labelVal w) ∧
    E.labelLe (asg₁.labelVal w) (asg₂.labelVal w)

theorem NameAssignment.LabelMonoAt.actBy {s : Nat} {E : TrialLevelEnv s}
    {asg₁ asg₂ : NameAssignment E} {t : Nat}
    (hm : asg₁.LabelMonoAt asg₂ t) (J : E.sys.Row) (hJt_s : E.sys.actPos J t < s) :
    (asg₁.actBy J t).LabelMonoAt (asg₂.actBy J t) (E.sys.actPos J t) := by
  obtain ⟨hcv, hv1, hv2, hlbl⟩ := hm
  refine ⟨by dsimp [NameAssignment.actBy]; rw [hcv],
          asg₁.validAtTime_actBy hv1 J hJt_s,
          asg₂.validAtTime_actBy hv2 J hJt_s, fun w => ?_⟩
  obtain ⟨hcw, hlew⟩ := hlbl w
  have ht1 := hv1.2 w
  have ht2 := hv2.2 w
  refine ⟨?_, E.labelLe_slot (E.sys.actPos J t) J (ht1.trans ht2.symm) hcw
                (by rw [ht1]; exact Nat.le_refl _) hJt_s hlew⟩
  dsimp [NameAssignment.actBy]
  rw [E.slot_cell _ _ _ (by rw [ht1]; exact Nat.le_refl _) hJt_s,
      E.slot_cell _ _ _ (by rw [ht2]; exact Nat.le_refl _) hJt_s, hcw]

theorem NameAssignment.LabelMonoAt.bindCell {s : Nat} {E : TrialLevelEnv s}
    {asg₁ asg₂ : NameAssignment E} {t : Nat} (hm : asg₁.LabelMonoAt asg₂ t)
    (v : Nat) (c : CellVal) (hcwf : c.WellFormedAt E.sys.baseTop t) :
    (asg₁.bindCell v c).LabelMonoAt (asg₂.bindCell v c) t := by
  obtain ⟨hcv, hv1, hv2, hlbl⟩ := hm
  refine ⟨by dsimp [NameAssignment.bindCell]; rw [hcv],
          ⟨fun w => by dsimp [NameAssignment.bindCell]; by_cases h : w = v <;> simp [h, hcwf, hv1.1 w], hv1.2⟩,
          ⟨fun w => by dsimp [NameAssignment.bindCell]; by_cases h : w = v <;> simp [h, hcwf, hv2.1 w], hv2.2⟩,
          hlbl⟩

theorem NameAssignment.LabelMonoAt.bindLabel {s : Nat} {E : TrialLevelEnv s}
    {asg₁ asg₂ : NameAssignment E} {t : Nat} (hm : asg₁.LabelMonoAt asg₂ t)
    (v : Nat) (X : E.Label) (htX : E.labelTime X = t) :
    (asg₁.bindLabel v X).LabelMonoAt (asg₂.bindLabel v X) t := by
  obtain ⟨hcv, hv1, hv2, hlbl⟩ := hm
  refine ⟨hcv,
          ⟨hv1.1, fun w => by dsimp [NameAssignment.bindLabel]; by_cases h : w = v <;> simp [h, htX, hv1.2 w]⟩,
          ⟨hv2.1, fun w => by dsimp [NameAssignment.bindLabel]; by_cases h : w = v <;> simp [h, htX, hv2.2 w]⟩,
          fun w => by
            dsimp [NameAssignment.bindLabel]
            by_cases h : w = v
            · simp [h, E.labelLe_refl X]
            · simp [h, hlbl w]⟩

theorem formulaSignTest_monotone_prefix {s H : Nat} (E : TrialLevelEnv s) :
    ∀ (φ : AuxFormula) (sign : Bool) {asg₁ asg₂ : NameAssignment E} {T : Nat → Nat},
      IsMonoPrefix s (formulaSignTest sign φ).rk T →
      (formulaSignTest sign φ).rk ≤ H →
      asg₁.LabelMonoAt asg₂ (T 0) →
      EvalCondTest E H (formulaSignTest sign φ) asg₁ T →
      EvalCondTest E H (formulaSignTest sign φ) asg₂ T := by
  intro φ
  induction φ with
  | atom at_ =>
    intro sign asg₁ asg₂ T _ _ hm h1
    obtain ⟨hcv, hv1, hv2, hlbl⟩ := hm
    have hbot_same : ∀ w : Nat,
        E.bottomNumOf? (asg₁.labelVal w) = E.bottomNumOf? (asg₂.labelVal w) := by
      intro w
      obtain ⟨hcw, hlew⟩ := hlbl w
      by_cases hb : E.labelCell (asg₁.labelVal w) = .bottom
      · have heq := E.labelLe_bottom_eq ((hv1.2 w).trans (hv2.2 w).symm) hb (hb ▸ hcw).symm hlew
        rw [heq]
      · have hb2 : E.labelCell (asg₂.labelVal w) ≠ .bottom := by rwa [← hcw]
        have hn1 : E.bottomNumOf? (asg₁.labelVal w) = none := by
          unfold TrialLevelEnv.bottomNumOf?; split
          · next h => exact False.elim (hb h.1)
          · rfl
        have hn2 : E.bottomNumOf? (asg₂.labelVal w) = none := by
          unfold TrialLevelEnv.bottomNumOf?; split
          · next h => exact False.elim (hb2 h.1)
          · rfl
        rw [hn1, hn2]
    cases at_ with
    | cellEq c₁ c₂ => dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢; rwa [← hcv]
    | cellLt c₁ c₂ => dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢; rwa [← hcv]
    | cellIsBottom c => dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢; rwa [← hcv]
    | labelHasCell x c =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← (hlbl x).1, ← hcv]
    | labelCellLt x c =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← (hlbl x).1, ← hcv]
    | readAtom z x y =>
      exact E.readSign_monotone sign
        (hv1.2 z) (hv2.2 z) (hlbl z).1
        (hv1.2 x) (hv2.2 x) (hlbl x).1
        (hv1.2 y) (hv2.2 y) (hlbl y).1
        (hlbl z).2 (hlbl x).2 (hlbl y).2 h1
    | numEq x y =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x, ← hbot_same y]
    | numLt x y =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x, ← hbot_same y]
    | isZero x =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x]
    | succAtom x y =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x, ← hbot_same y]
    | addAtom x y z =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x, ← hbot_same y, ← hbot_same z]
    | mulAtom x y z =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x, ← hbot_same y, ← hbot_same z]
    | expAtom x y z =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      rwa [← hbot_same x, ← hbot_same y, ← hbot_same z]
    | boundedPred δ args =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at h1 ⊢
      have harg1 : (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg₂.labelVal v)).isSome) ↔
          (∀ v : Nat, v ∈ args → (E.bottomNumOf? (asg₁.labelVal v)).isSome) := by
        constructor <;> intro h v hv_in <;> simpa [hbot_same v] using h v hv_in
      have harg2 : (fun idx : Nat =>
          if idx < args.length then (E.bottomNumOf? (asg₂.labelVal args[idx]!)).getD 0 else 0) =
        (fun idx : Nat =>
          if idx < args.length then (E.bottomNumOf? (asg₁.labelVal args[idx]!)).getD 0 else 0) := by
        funext idx; rw [hbot_same args[idx]!]
      rw [harg2]
      cases sign
      · intro hc; exact h1 ⟨harg1.mp hc.1, hc.2⟩
      · exact ⟨harg1.mpr h1.1, h1.2⟩
  | neg ψ ih =>
    intro sign _ _ _ hmp hrk hm h1
    exact ih (!sign) hmp hrk hm h1
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro sign asg₁ asg₂ T hmp hrk hm h1
    cases sign
    · let r := (formulaSignTest false (.conj ψ₁ ψ₂)).rk
      have hr1_lt : (rejectTest (formulaSignTest false ψ₁)).rk < r :=
        command_mem_rk_lt []
          [rejectTest (formulaSignTest false ψ₁), rejectTest (formulaSignTest false ψ₂)]
          (rejectTest (formulaSignTest false ψ₁)) (List.mem_cons_self ..)
      have hr2_lt : (rejectTest (formulaSignTest false ψ₂)).rk < r :=
        command_mem_rk_lt []
          [rejectTest (formulaSignTest false ψ₁), rejectTest (formulaSignTest false ψ₂)]
          (rejectTest (formulaSignTest false ψ₂))
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hr1_eq : (rejectTest (formulaSignTest false ψ₁)).rk =
          (formulaSignTest false ψ₁).rk + 1 := rejectTest_rk _
      have hr2_eq : (rejectTest (formulaSignTest false ψ₂)).rk =
          (formulaSignTest false ψ₂).rk + 1 := rejectTest_rk _
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨hrej1, hrej2, _⟩
      have hmpJ : IsMonoPrefix s r (E.sys.actCol J T) := hmp.actCol E.sys J hJr
      have hmJ := hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)
      apply h1 J hJr
      refine ⟨?_, ?_, trivial⟩
      · intro K hK ⟨hψ1, _⟩
        have hmpJ1 := hmpJ.le (Nat.le_of_lt hr1_lt)
        have hmpKJ : IsMonoPrefix s (formulaSignTest false ψ₁).rk (E.sys.actCol K (E.sys.actCol J T)) :=
          (hmpJ1.actCol E.sys K hK).le (by omega)
        have hmKJ := hmJ.actBy K (hmpJ1.actPos_zero_lt_s E.sys K hK)
        exact hrej1 K hK ⟨ih₁ false hmpKJ (by omega) hmKJ hψ1, trivial⟩
      · intro K hK ⟨hψ2, _⟩
        have hmpJ2 := hmpJ.le (Nat.le_of_lt hr2_lt)
        have hmpKJ : IsMonoPrefix s (formulaSignTest false ψ₂).rk (E.sys.actCol K (E.sys.actCol J T)) :=
          (hmpJ2.actCol E.sys K hK).le (by omega)
        have hmKJ := hmJ.actBy K (hmpJ2.actPos_zero_lt_s E.sys K hK)
        exact hrej2 K hK ⟨ih₂ false hmpKJ (by omega) hmKJ hψ2, trivial⟩
    · let cmd := CondTest.command [] [formulaSignTest true ψ₁, formulaSignTest true ψ₂]
      let r := (formulaSignTest true (.conj ψ₁ ψ₂)).rk
      have hr_eq : r = cmd.rk + 1 := rejectTest_rk cmd
      have hr1_lt : (formulaSignTest true ψ₁).rk < cmd.rk :=
        command_mem_rk_lt [] [formulaSignTest true ψ₁, formulaSignTest true ψ₂]
          (formulaSignTest true ψ₁) (List.mem_cons_self ..)
      have hr2_lt : (formulaSignTest true ψ₂).rk < cmd.rk :=
        command_mem_rk_lt [] [formulaSignTest true ψ₁, formulaSignTest true ψ₂]
          (formulaSignTest true ψ₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨hcmd2, _⟩
      have hmpJ : IsMonoPrefix s cmd.rk (E.sys.actCol J T) :=
        (hmp.actCol E.sys J hJr).le (by omega)
      have hmJ := hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)
      apply h1 J hJr
      refine ⟨?_, trivial⟩
      intro K hK ⟨hψ1, hψ2, _⟩
      have hmpKJ : IsMonoPrefix s cmd.rk (E.sys.actCol K (E.sys.actCol J T)) :=
        hmpJ.actCol E.sys K hK
      have hmKJ := hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)
      exact hcmd2 K hK ⟨ih₁ true (hmpKJ.le (by omega)) (by omega) hmKJ hψ1,
                        ih₂ true (hmpKJ.le (by omega)) (by omega) hmKJ hψ2,
                        trivial⟩
  | exCell v ψ ih =>
    intro sign asg₁ asg₂ T hmp hrk hm h1
    cases sign
    · let r := (formulaSignTest false (.exCell v ψ)).rk
      have hr_lt : (rejectTest (formulaSignTest false ψ)).rk < r :=
        command_mem_rk_lt [(v, .cellSort)] [rejectTest (formulaSignTest false ψ)]
          (rejectTest (formulaSignTest false ψ)) (List.mem_cons_self ..)
      have hr_eq : (rejectTest (formulaSignTest false ψ)).rk =
          (formulaSignTest false ψ).rk + 1 := rejectTest_rk _
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨c, hcelig, hrej2, _⟩
      have hmpJ := (hmp.actCol E.sys J hJr).le (Nat.le_of_lt hr_lt)
      have hmJ := (hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)).bindCell v c
        (E.cellEligible_wf hcelig)
      apply h1 J hJr
      refine ⟨c, hcelig, ?_, trivial⟩
      intro K hK ⟨hψ, _⟩
      have hmpKJ : IsMonoPrefix s (formulaSignTest false ψ).rk (E.sys.actCol K (E.sys.actCol J T)) :=
        (hmpJ.actCol E.sys K hK).le (by omega)
      have hmKJ := hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)
      exact hrej2 K hK ⟨ih false hmpKJ (by omega) hmKJ hψ, trivial⟩
    · let cmd := CondTest.command [(v, .cellSort)] [formulaSignTest true ψ]
      let r := (formulaSignTest true (.exCell v ψ)).rk
      have hr_eq : r = cmd.rk + 1 := rejectTest_rk cmd
      have hr_lt : (formulaSignTest true ψ).rk < cmd.rk :=
        command_mem_rk_lt [(v, .cellSort)] [formulaSignTest true ψ]
          (formulaSignTest true ψ) (List.mem_cons_self ..)
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨hcmd2, _⟩
      have hmpJ : IsMonoPrefix s cmd.rk (E.sys.actCol J T) :=
        (hmp.actCol E.sys J hJr).le (by omega)
      have hmJ := hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)
      apply h1 J hJr
      refine ⟨?_, trivial⟩
      intro K hK ⟨c, hcelig, hψ, _⟩
      have hmpKJ : IsMonoPrefix s (formulaSignTest true ψ).rk (E.sys.actCol K (E.sys.actCol J T)) := (hmpJ.actCol E.sys K hK).le (by omega)
      have hmKJ := (hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)).bindCell v c
        (E.cellEligible_wf hcelig)
      exact hcmd2 K hK ⟨c, hcelig, ih true hmpKJ (by omega) hmKJ hψ, trivial⟩
  | exLabel v ψ ih =>
    intro sign asg₁ asg₂ T hmp hrk hm h1
    cases sign
    · let r := (formulaSignTest false (.exLabel v ψ)).rk
      have hr_lt : (rejectTest (formulaSignTest false ψ)).rk < r :=
        command_mem_rk_lt [(v, .labelSort)] [rejectTest (formulaSignTest false ψ)]
          (rejectTest (formulaSignTest false ψ)) (List.mem_cons_self ..)
      have hr_eq : (rejectTest (formulaSignTest false ψ)).rk =
          (formulaSignTest false ψ).rk + 1 := rejectTest_rk _
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨X, htX, hqX, hrej2, _⟩
      have hmpJ := (hmp.actCol E.sys J hJr).le (Nat.le_of_lt hr_lt)
      have hmJ := (hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)).bindLabel v X htX
      apply h1 J hJr
      refine ⟨X, htX, hqX, ?_, trivial⟩
      intro K hK ⟨hψ, _⟩
      have hmpKJ : IsMonoPrefix s (formulaSignTest false ψ).rk (E.sys.actCol K (E.sys.actCol J T)) :=
        (hmpJ.actCol E.sys K hK).le (by omega)
      have hmKJ := hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)
      exact hrej2 K hK ⟨ih false hmpKJ (by omega) hmKJ hψ, trivial⟩
    · let cmd := CondTest.command [(v, .labelSort)] [formulaSignTest true ψ]
      let r := (formulaSignTest true (.exLabel v ψ)).rk
      have hr_eq : r = cmd.rk + 1 := rejectTest_rk cmd
      have hr_lt : (formulaSignTest true ψ).rk < cmd.rk :=
        command_mem_rk_lt [(v, .labelSort)] [formulaSignTest true ψ]
          (formulaSignTest true ψ) (List.mem_cons_self ..)
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨hcmd2, _⟩
      have hmpJ : IsMonoPrefix s cmd.rk (E.sys.actCol J T) :=
        (hmp.actCol E.sys J hJr).le (by omega)
      have hmJ := hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)
      apply h1 J hJr
      refine ⟨?_, trivial⟩
      intro K hK ⟨X, htX, hqX, hψ, _⟩
      have hmpKJ : IsMonoPrefix s (formulaSignTest true ψ).rk (E.sys.actCol K (E.sys.actCol J T)) := (hmpJ.actCol E.sys K hK).le (by omega)
      have hmKJ := (hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)).bindLabel v X htX
      exact hcmd2 K hK ⟨X, htX, hqX, ih true hmpKJ (by omega) hmKJ hψ, trivial⟩
  | exNum v ψ ih =>
    intro sign asg₁ asg₂ T hmp hrk hm h1
    cases sign
    · let r := (formulaSignTest false (.exNum v ψ)).rk
      have hr_lt : (rejectTest (formulaSignTest false ψ)).rk < r :=
        command_mem_rk_lt [(v, .bottomSort)] [rejectTest (formulaSignTest false ψ)]
          (rejectTest (formulaSignTest false ψ)) (List.mem_cons_self ..)
      have hr_eq : (rejectTest (formulaSignTest false ψ)).rk =
          (formulaSignTest false ψ).rk + 1 := rejectTest_rk _
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨n, hen, hrej2, _⟩
      have hmpJ := (hmp.actCol E.sys J hJr).le (Nat.le_of_lt hr_lt)
      have hmJ := (hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)).bindLabel v
        (E.beta n ((E.sys.actCol J T) 0)) (E.beta_time _ _)
      apply h1 J hJr
      refine ⟨n, hen, ?_, trivial⟩
      intro K hK ⟨hψ, _⟩
      have hmpKJ : IsMonoPrefix s (formulaSignTest false ψ).rk (E.sys.actCol K (E.sys.actCol J T)) :=
        (hmpJ.actCol E.sys K hK).le (by omega)
      have hmKJ := hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)
      exact hrej2 K hK ⟨ih false hmpKJ (by omega) hmKJ hψ, trivial⟩
    · let cmd := CondTest.command [(v, .bottomSort)] [formulaSignTest true ψ]
      let r := (formulaSignTest true (.exNum v ψ)).rk
      have hr_eq : r = cmd.rk + 1 := rejectTest_rk cmd
      have hr_lt : (formulaSignTest true ψ).rk < cmd.rk :=
        command_mem_rk_lt [(v, .bottomSort)] [formulaSignTest true ψ]
          (formulaSignTest true ψ) (List.mem_cons_self ..)
      dsimp [formulaSignTest, rejectTest, EvalCondTest, ValidBindingStep, EvalCondTest.evalAll] at h1 ⊢
      intro J hJr ⟨hcmd2, _⟩
      have hmpJ : IsMonoPrefix s cmd.rk (E.sys.actCol J T) :=
        (hmp.actCol E.sys J hJr).le (by omega)
      have hmJ := hm.actBy J (hmp.actPos_zero_lt_s E.sys J hJr)
      apply h1 J hJr
      refine ⟨?_, trivial⟩
      intro K hK ⟨n, hen, hψ, _⟩
      have hmpKJ : IsMonoPrefix s (formulaSignTest true ψ).rk (E.sys.actCol K (E.sys.actCol J T)) := (hmpJ.actCol E.sys K hK).le (by omega)
      have hmKJ := (hmJ.actBy K (hmpJ.actPos_zero_lt_s E.sys K hK)).bindLabel v
        (E.beta n ((E.sys.actCol K (E.sys.actCol J T)) 0)) (E.beta_time _ _)
      exact hcmd2 K hK ⟨n, hen, ih true hmpKJ (by omega) hmKJ hψ, trivial⟩

theorem formulaSignTest_monotone {s H : Nat} (E : TrialLevelEnv s)
    (φ : AuxFormula) (sign : Bool) {asg₁ asg₂ : NameAssignment E} {T : Nat → Nat}
    (hcol : IsColumn s H T)
    (hrk : (formulaSignTest sign φ).rk ≤ H)
    (hm : asg₁.LabelMonoAt asg₂ (T 0))
    (h1 : EvalCondTest E H (formulaSignTest sign φ) asg₁ T) :
    EvalCondTest E H (formulaSignTest sign φ) asg₂ T :=
  formulaSignTest_monotone_prefix E φ sign (hcol.isMonoPrefix hrk) hrk hm h1

/-- **`Proposition 7.4` (`qualification`, lines 1332–1343) & label cell eligibility (`G_X`, line 960)**
    bundled as a level-invariant property of `E : TrialLevelEnv s`. -/
structure Prop74Valid {s : Nat} (E : TrialLevelEnv s) : Prop where
  fullQual_cellEligible :
    ∀ {H : Nat} {X : E.Label} {T : Nat → Nat},
      6 ≤ H → IsColumn s H T → E.labelTime X = T 0 →
      E.fullQual H X T → E.CellEligible H (E.labelCell X) T
  prop7_4_record_qual :
    ∀ {H : Nat} (φ : AuxFormula) (uVar yVar : Nat)
      (cols : Nat → (Nat → Nat)) (P : E.sys.Row)
      (pCells : List (Nat × CellVal)) (pLabels : List (Nat × E.Label))
      (dVal cVal : CellVal),
      recordSourceRank φ ≤ H →
      E.sys.IsEdge H (E.baseCol H) (cols 0) →
      (∀ i : Nat, i < recordQualEdges φ → E.sys.IsEdge H (cols i) (cols (i + 1))) →
      (∀ i : Nat, i < recordQualEdges φ → E.sys.actCol P (cols i) = cols (i + 1)) →
      E.CellEligible H dVal (cols 0) →
      E.CellEligible H cVal (cols 0) →
      CellLt dVal cVal →
      CellLt (E.sys.actCell P dVal) cVal →
      (∀ p : Nat × E.Label, p ∈ pLabels →
        E.labelTime p.2 = cols 0 0 ∧ E.fullQual H p.2 (cols 0)) →
      let lam := E.mkTargetSource φ uVar yVar (cols 0) (cols 1) P pCells pLabels dVal cVal
      let K := recordQualEdges φ
      E.fullQual H (E.mkRecordLabel lam (cols K 0)) (cols K)
  prop7_4_reading_clash :
    ∀ {H : Nat} (φ : AuxFormula) (uVar yVar : Nat)
      (O : Nat → Nat) (cols : Nat → (Nat → Nat)) (P : E.sys.Row)
      (pCells : List (Nat × CellVal)) (pLabels : List (Nat × E.Label))
      (dVal cVal : CellVal) (X Y : E.Label) (asgPU : NameAssignment E) (sign : Bool),
      recordSourceRank φ ≤ H →
      uVar ≠ yVar →
      E.sys.IsEdge H (E.baseCol H) O →
      E.sys.IsEdge H O (E.sys.actCol P O) →
      E.sys.IsEdge H (E.sys.actCol P O) (cols 0) →
      (∀ i : Nat, i < recordClashEdges φ → E.sys.IsEdge H (cols i) (cols (i + 1))) →
      (∀ i : Nat, i < recordClashEdges φ → E.sys.actCol P (cols i) = cols (i + 1)) →
      E.CellEligible H dVal O →
      E.CellEligible H cVal O →
      CellLt dVal cVal →
      CellLt (E.sys.actCell P dVal) cVal →
      (∀ p : Nat × E.Label, p ∈ pLabels →
        E.labelTime p.2 = O 0 ∧ E.fullQual H p.2 O) →
      let lam := E.mkTargetSource φ uVar yVar O (E.sys.actCol P O) P pCells pLabels dVal cVal
      let Z := E.mkRecordLabel lam (cols 0 0)
      E.fullQual H Z (cols 0) →
      E.labelTime X = cols 0 0 → E.fullQual H X (cols 0) →
      E.labelTime Y = cols 0 0 → E.fullQual H Y (cols 0) →
      CellLe (E.labelCell X) dVal →
      CellLt (E.labelCell Y) cVal →
      asgPU.ValidAtTime (cols 1 0) →
      (∀ p : Nat × CellVal, p ∈ pCells → asgPU.cellVal p.1 = p.2) →
      (∀ p : Nat × E.Label, p ∈ pLabels → asgPU.labelVal p.1 = E.extLabel p.2 (cols 1 0)) →
      asgPU.labelVal uVar = E.slot X (cols 1 0) P →
      asgPU.labelVal yVar = E.extLabel Y (cols 1 0) →
      E.readSign sign Z X Y (cols 0) →
      EvalCondTest E H (formulaSignTest (!sign) φ) asgPU (cols 1) →
      False


end LaverTrialModel.Section8
