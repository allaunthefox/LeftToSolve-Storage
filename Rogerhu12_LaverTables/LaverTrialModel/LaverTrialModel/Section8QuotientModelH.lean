/-
Copyright (c) 2026 Formal Audit Package. All rights reserved.
Standalone zero-Mathlib (`Init`-only) Lean 4 formalization of Sections 8.2–8.3
("Equality and the elementary map" and "Induction in the bottom cell",
`selection.tex`, lines 1627–1762) and the completion of `Theorem 5.1`
(`finite:witness`, lines 717–730 & 1993–2027) of `lt-n-huge-en.tex`.
-/
import LaverTrialModel.Section8OpenConditions

namespace LaverTrialModel.Section8

/-!
## 8.1 Edge-Bounded Non-Clash of Formula Signs (`Lemma 6.2`, lines 1064–1079)
-/

/-- Runtime qualification check at `(asg, T)` for all unbound `readAtom` label variables in `φ`. -/
def FormulaReadQual {s : Nat} (E : TrialLevelEnv s) (H : Nat)
    (asg : NameAssignment E) (T : Nat → Nat) (boundLabels : List Nat) : AuxFormula → Prop
  | .atom (.readAtom z x y) =>
    (z ∈ boundLabels ∨ (E.labelTime (asg.labelVal z) = T 0 ∧ E.fullQual H (asg.labelVal z) T)) ∧
    (x ∈ boundLabels ∨ (E.labelTime (asg.labelVal x) = T 0 ∧ E.fullQual H (asg.labelVal x) T)) ∧
    (y ∈ boundLabels ∨ (E.labelTime (asg.labelVal y) = T 0 ∧ E.fullQual H (asg.labelVal y) T))
  | .atom _ => True
  | .neg ψ => FormulaReadQual E H asg T boundLabels ψ
  | .conj ψ₁ ψ₂ =>
    FormulaReadQual E H asg T boundLabels ψ₁ ∧
    FormulaReadQual E H asg T boundLabels ψ₂
  | .exCell _ ψ => FormulaReadQual E H asg T boundLabels ψ
  | .exLabel v ψ => FormulaReadQual E H asg T (v :: boundLabels) ψ
  | .exNum v ψ => FormulaReadQual E H asg T (v :: boundLabels) ψ

theorem formulaReadQual_covariant {s H : Nat} (E : TrialLevelEnv s)
    (J : E.sys.Row) {T : Nat → Nat} (hH6 : 6 ≤ H) (hJT6_s : E.sys.actPos J (T 6) < s) :
    ∀ (φ : AuxFormula) (bL : List Nat) (asg : NameAssignment E),
      FormulaReadQual E H asg T bL φ →
      FormulaReadQual E H (asg.actBy J (T 0)) (E.sys.actCol J T) bL φ
  | .atom at_, bL, asg, hq => by
    cases at_ with
    | readAtom z x y =>
      dsimp [FormulaReadQual] at hq ⊢
      have htr : ∀ w : Nat,
          w ∈ bL ∨ (E.labelTime (asg.labelVal w) = T 0 ∧ E.fullQual H (asg.labelVal w) T) →
          w ∈ bL ∨
            (E.labelTime ((asg.actBy J (T 0)).labelVal w) = (E.sys.actCol J T) 0 ∧
             E.fullQual H ((asg.actBy J (T 0)).labelVal w) (E.sys.actCol J T)) := by
        intro w hw
        rcases hw with hm | ⟨ht, hfq⟩
        · exact Or.inl hm
        · exact Or.inr ⟨E.slot_time _ _ _, E.fullQual_covariant J hH6 ht hJT6_s hfq⟩
      exact ⟨htr z hq.1, htr x hq.2.1, htr y hq.2.2⟩
    | _ => trivial
  | .neg ψ, bL, asg, hq =>
    formulaReadQual_covariant E J hH6 hJT6_s ψ bL asg hq
  | .conj ψ₁ ψ₂, bL, asg, ⟨h1, h2⟩ =>
    ⟨formulaReadQual_covariant E J hH6 hJT6_s ψ₁ bL asg h1,
     formulaReadQual_covariant E J hH6 hJT6_s ψ₂ bL asg h2⟩
  | .exCell _ ψ, bL, asg, hq =>
    formulaReadQual_covariant E J hH6 hJT6_s ψ bL asg hq
  | .exLabel v ψ, bL, asg, hq =>
    formulaReadQual_covariant E J hH6 hJT6_s ψ (v :: bL) asg hq
  | .exNum v ψ, bL, asg, hq =>
    formulaReadQual_covariant E J hH6 hJT6_s ψ (v :: bL) asg hq

theorem formulaReadQual_edge {s H : Nat} (E : TrialLevelEnv s)
    {S T : Nat → Nat} (hH6 : 6 ≤ H) (hST : E.sys.IsEdge H S T) :
    ∀ (φ : AuxFormula) (bL : List Nat) (asg : NameAssignment E),
      FormulaReadQual E H asg S bL φ →
      FormulaReadQual E H (asg.extendTo (T 0)) T bL φ
  | .atom at_, bL, asg, hq => by
    cases at_ with
    | readAtom z x y =>
      dsimp [FormulaReadQual] at hq ⊢
      have htr : ∀ w : Nat,
          w ∈ bL ∨ (E.labelTime (asg.labelVal w) = S 0 ∧ E.fullQual H (asg.labelVal w) S) →
          w ∈ bL ∨
            (E.labelTime ((asg.extendTo (T 0)).labelVal w) = T 0 ∧
             E.fullQual H ((asg.extendTo (T 0)).labelVal w) T) := by
        intro w hw
        rcases hw with hm | ⟨ht, hfq⟩
        · exact Or.inl hm
        · exact Or.inr ⟨E.slot_time _ _ _, E.fullQual_edge hH6 ht hST hfq⟩
      exact ⟨htr z hq.1, htr x hq.2.1, htr y hq.2.2⟩
    | _ => trivial
  | .neg ψ, bL, asg, hq => formulaReadQual_edge E hH6 hST ψ bL asg hq
  | .conj ψ₁ ψ₂, bL, asg, ⟨h1, h2⟩ =>
    ⟨formulaReadQual_edge E hH6 hST ψ₁ bL asg h1,
     formulaReadQual_edge E hH6 hST ψ₂ bL asg h2⟩
  | .exCell _ ψ, bL, asg, hq => formulaReadQual_edge E hH6 hST ψ bL asg hq
  | .exLabel v ψ, bL, asg, hq => formulaReadQual_edge E hH6 hST ψ (v :: bL) asg hq
  | .exNum v ψ, bL, asg, hq => formulaReadQual_edge E hH6 hST ψ (v :: bL) asg hq

theorem formulaReadQual_bindCell {s H : Nat} (E : TrialLevelEnv s)
    (v : Nat) (c : CellVal) (T : Nat → Nat) :
    ∀ (φ : AuxFormula) (bL : List Nat) (asg : NameAssignment E),
      FormulaReadQual E H asg T bL φ →
      FormulaReadQual E H (asg.bindCell v c) T bL φ
  | .atom at_, _, _, hq => by cases at_ <;> exact hq
  | .neg ψ, bL, asg, hq => formulaReadQual_bindCell E v c T ψ bL asg hq
  | .conj ψ₁ ψ₂, bL, asg, ⟨h1, h2⟩ =>
    ⟨formulaReadQual_bindCell E v c T ψ₁ bL asg h1,
     formulaReadQual_bindCell E v c T ψ₂ bL asg h2⟩
  | .exCell _ ψ, bL, asg, hq => formulaReadQual_bindCell E v c T ψ bL asg hq
  | .exLabel w ψ, bL, asg, hq => formulaReadQual_bindCell E v c T ψ (w :: bL) asg hq
  | .exNum w ψ, bL, asg, hq => formulaReadQual_bindCell E v c T ψ (w :: bL) asg hq

theorem formulaReadQual_bindLabel {s H : Nat} (E : TrialLevelEnv s)
    (v : Nat) {X : E.Label} {T : Nat → Nat}
    (htX : E.labelTime X = T 0) (hqX : E.fullQual H X T) :
    ∀ (φ : AuxFormula) (bL : List Nat) (asg : NameAssignment E),
      FormulaReadQual E H asg T (v :: bL) φ →
      FormulaReadQual E H (asg.bindLabel v X) T bL φ := by
  suffices hgen : ∀ (φ : AuxFormula) (bL₁ bL₂ : List Nat) (asg : NameAssignment E),
      (∀ u : Nat, u ∈ bL₁ → u = v ∨ u ∈ bL₂) →
      FormulaReadQual E H asg T bL₁ φ →
      FormulaReadQual E H (asg.bindLabel v X) T bL₂ φ from
    fun φ bL asg hq => hgen φ (v :: bL) bL asg
      (fun u hu => List.mem_cons.mp hu) hq
  intro φ
  induction φ with
  | atom at_ =>
    intro bL₁ bL₂ asg hsub hq
    cases at_ with
    | readAtom z x y =>
      dsimp [FormulaReadQual] at hq ⊢
      have hstep : ∀ w : Nat,
          w ∈ bL₁ ∨ (E.labelTime (asg.labelVal w) = T 0 ∧ E.fullQual H (asg.labelVal w) T) →
          w ∈ bL₂ ∨
            (E.labelTime ((asg.bindLabel v X).labelVal w) = T 0 ∧
             E.fullQual H ((asg.bindLabel v X).labelVal w) T) := by
        intro w hw
        dsimp [NameAssignment.bindLabel]
        by_cases hwv : w = v
        · subst hwv
          simp only [↓reduceIte]
          exact Or.inr ⟨htX, hqX⟩
        · simp only [hwv, ↓reduceIte]
          rcases hw with hm | hfq
          · rcases hsub w hm with heq | hm2
            · exact False.elim (hwv heq)
            · exact Or.inl hm2
          · exact Or.inr hfq
      exact ⟨hstep z hq.1, hstep x hq.2.1, hstep y hq.2.2⟩
    | _ => trivial
  | neg ψ ih =>
    intro bL₁ bL₂ asg hsub hq
    exact ih bL₁ bL₂ asg hsub hq
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro bL₁ bL₂ asg hsub ⟨h1, h2⟩
    exact ⟨ih₁ bL₁ bL₂ asg hsub h1, ih₂ bL₁ bL₂ asg hsub h2⟩
  | exCell _ ψ ih =>
    intro bL₁ bL₂ asg hsub hq
    exact ih bL₁ bL₂ asg hsub hq
  | exLabel w ψ ih =>
    intro bL₁ bL₂ asg hsub hq
    refine ih (w :: bL₁) (w :: bL₂) asg (fun u hu => ?_) hq
    rcases List.mem_cons.mp hu with heq | htl
    · rw [heq]; exact Or.inr (List.mem_cons_self ..)
    · rcases hsub u htl with heq | hm2
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem _ hm2)
  | exNum w ψ ih =>
    intro bL₁ bL₂ asg hsub hq
    refine ih (w :: bL₁) (w :: bL₂) asg (fun u hu => ?_) hq
    rcases List.mem_cons.mp hu with heq | htl
    · rw [heq]; exact Or.inr (List.mem_cons_self ..)
    · rcases hsub u htl with heq | hm2
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem _ hm2)

theorem formulaReadQual_substFree {s H : Nat} (E : TrialLevelEnv s)
    (asg : NameAssignment E) (T : Nat → Nat) :
    ∀ (φ : AuxFormula) (bL : List Nat) (σc σl : Nat → Nat),
      (∀ u : Nat, σl u ∈ bL ∨ (E.labelTime (asg.labelVal (σl u)) = T 0 ∧ E.fullQual H (asg.labelVal (σl u)) T)) →
      FormulaReadQual E H asg T bL (φ.substFree σc σl)
  | .atom at_, bL, σc, σl, hσ => by
    cases at_ with
    | readAtom z x y =>
      dsimp [AuxFormula.substFree, AuxAtom.substVars, FormulaReadQual]
      exact ⟨hσ z, hσ x, hσ y⟩
    | _ => trivial
  | .neg ψ, bL, σc, σl, hσ =>
    formulaReadQual_substFree E asg T ψ bL σc σl hσ
  | .conj ψ₁ ψ₂, bL, σc, σl, hσ =>
    ⟨formulaReadQual_substFree E asg T ψ₁ bL σc σl hσ,
     formulaReadQual_substFree E asg T ψ₂ bL σc σl hσ⟩
  | .exCell _ ψ, bL, σc, σl, hσ => by
    dsimp [AuxFormula.substFree, FormulaReadQual]
    exact formulaReadQual_substFree E asg T ψ bL _ σl hσ
  | .exLabel v ψ, bL, σc, σl, hσ => by
    dsimp [AuxFormula.substFree, FormulaReadQual]
    refine formulaReadQual_substFree E asg T ψ _ σc _ (fun u => ?_)
    dsimp [updateVarMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases hσ u with hm | hq
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr hq
  | .exNum v ψ, bL, σc, σl, hσ => by
    dsimp [AuxFormula.substFree, FormulaReadQual]
    refine formulaReadQual_substFree E asg T ψ _ σc _ (fun u => ?_)
    dsimp [updateVarMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases hσ u with hm | hq
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr hq

theorem chain_edge_between {s H M : Nat} (E : TrialLevelEnv s)
    {cols : Nat → (Nat → Nat)}
    (hedges : ∀ i : Nat, i < M → E.sys.IsEdge H (cols i) (cols (i + 1))) :
    ∀ {a b : Nat}, a < b → b ≤ M → E.sys.IsEdge H (cols a) (cols b) := by
  intro a b hab hbM
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hak : a = k
    · subst hak; exact hedges a (by omega)
    · exact E.sys.edge_comp E.fix_rack_law (ih (by omega) (by omega)) (hedges k (by omega))

theorem chain_top_mono {s H M : Nat} (E : TrialLevelEnv s)
    {cols : Nat → (Nat → Nat)}
    (hedges : ∀ i : Nat, i < M → E.sys.IsEdge H (cols i) (cols (i + 1))) :
    ∀ {a b : Nat}, a ≤ b → b ≤ M → cols a H ≤ cols b H := by
  intro a b hab hbM
  by_cases hlt : a < b
  · have he := chain_edge_between E hedges hlt hbM
    have h0H := he.2.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
    have hgap := he.2.2.1
    omega
  · have heq : a = b := by omega
    subst heq; exact Nat.le_refl _

theorem NameAssignment.ext_eq {s : Nat} {E : TrialLevelEnv s}
    {a₁ a₂ : NameAssignment E}
    (hc : a₁.cellVal = a₂.cellVal) (hl : a₁.labelVal = a₂.labelVal) : a₁ = a₂ := by
  cases a₁; cases a₂; dsimp at hc hl; subst hc; subst hl; rfl

/-- **`Lemma 6.2` Non-Clash of Formula Signs (`sign:dual`, lines 1064–1079)**:
    With fully qualified `readAtom` parameters, `D_φ^+` and `D_φ^-` cannot BOTH hold at `cols 0`
    of any `(2 * e + 1)`-edge chain of height `H ≥ max 7 (max (D_φ^+).rk (D_φ^-).rk)`. -/
theorem lemma6_2_no_both_signs :
    ∀ (e : Nat) {s H : Nat} (E : TrialLevelEnv s) (φ : AuxFormula)
      (asg : NameAssignment E) (cols : Nat → (Nat → Nat)),
      φ.depth ≤ e →
      asg.ValidAtTime (cols 0 0) →
      FormulaReadQual E H asg (cols 0) [] φ →
      (∀ i : Nat, i < 2 * e + 1 → E.sys.IsEdge H (cols i) (cols (i + 1))) →
      7 ≤ H →
      (formulaSignTest true φ).rk ≤ H →
      (formulaSignTest false φ).rk ≤ H →
      EvalCondTest E H (formulaSignTest true φ) asg (cols 0) →
      EvalCondTest E H (formulaSignTest false φ) asg (cols 0) →
      False
  | e, s, H, E, .atom at_, asg, cols, _, _, hqual, hedges, hH7, _, _, hpos, hneg => by
    have h01 : E.sys.IsEdge H (cols 0) (cols 1) := hedges 0 (by omega)
    cases at_ with
    | readAtom z x y =>
      simp only [FormulaReadQual, List.not_mem_nil, false_or] at hqual
      obtain ⟨⟨htz, hqz⟩, ⟨htx, hqx⟩, ⟨hty, hqy⟩⟩ := hqual
      exact E.readSign_no_double_true (by omega) h01 htz htx hty hqz hqx hqy hpos hneg
    | cellEq _ _ | cellLt _ _ | cellIsBottom _ | labelHasCell _ _ | labelCellLt _ _
    | numEq _ _ | numLt _ _ | isZero _ | succAtom _ _
    | addAtom _ _ _ | mulAtom _ _ | expAtom _ _ _ | boundedPred _ _ =>
      dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at hpos hneg
      exact hneg hpos
  | e, s, H, E, .neg ψ, asg, cols, hdep, hv, hqual, hedges, hH7, hrkP, hrkN, hpos, hneg =>
    lemma6_2_no_both_signs e E ψ asg cols hdep hv hqual hedges hH7 hrkN hrkP hneg hpos
  | 0, _, _, _, .conj _ _, _, _, hdep, _, _, _, _, _, _, _, _ => by
    dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, s, H, E, .conj ψ₁ ψ₂, asg, cols, hdep, hv, ⟨hq1, hq2⟩, hedges, hH7, hrkP, hrkN, hpos, hneg => by
    dsimp [AuxFormula.depth] at hdep
    let M := 2 * e + 1
    let cmd_pos := CondTest.command [] [formulaSignTest true ψ₁, formulaSignTest true ψ₂]
    have hrk_cmd_pos : cmd_pos.rk ≤ H := by
      dsimp [formulaSignTest, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
             maxTestRankList] at hrkP
      dsimp [cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList]
      omega
    have h0_M2 : E.sys.IsEdge H (cols 0) (cols (M + 2)) :=
      chain_edge_between E hedges (by omega : 0 < M + 2) (by dsimp [M]; omega)
    have hpos_M2 : EvalCondTest E H (rejectTest cmd_pos)
        (asg.extendTo (cols (M + 2) 0)) (cols (M + 2)) :=
      evalCondTest_edge E (rejectTest cmd_pos) asg hv hrkP h0_M2 hpos
    have hcol_M2 : IsColumn s H (cols (M + 2)) := h0_M2.2.1
    have hid_M2 : E.sys.actPos E.sys.idRow (cols (M + 2) (rejectTest cmd_pos).rk) < s := by
      rw [E.sys.act_id]; exact hcol_M2.entry_lt_s hrkP
    have hv_M2 : (asg.extendTo (cols (M + 2) 0)).ValidAtTime (cols (M + 2) 0) :=
      asg.validAtTime_extendTo hv (by
        have := h0_M2.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0_M2.2.2.1; omega)
    apply hpos_M2 E.sys.idRow hid_M2
    rw [(asg.extendTo (cols (M + 2) 0)).actBy_id hv_M2, E.sys.actCol_id]
    refine ⟨?_, trivial⟩
    intro J₁ hJ₁ ⟨hψ1_at, hψ2_at, _⟩
    let r₁ := cmd_pos.rk
    have hr₁_le_H : r₁ ≤ H := hrk_cmd_pos
    have hr₁_ge1 : 1 ≤ r₁ := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux]; omega
    obtain ⟨Q₁, hfixQ₁, hmapQ₁, hlastQ₁⟩ := h0_M2.2.2.2 r₁ hr₁_ge1 hrk_cmd_pos
    have hCM1_lt : cols (M + 1) H < cols (M + 2) (r₁ - 1) := by
      have hgap : cols (M + 1) H < cols (M + 2) 0 := (hedges (M + 1) (by dsimp [M]; omega)).2.2.1
      have hle := hcol_M2.entry_le_of_le (Nat.zero_le _) (by omega : r₁ - 1 ≤ H)
      omega
    have hQ1_CM1 : E.sys.actPos Q₁ (cols (M + 1) H) ≤ cols (M + 2) r₁ :=
      Nat.le_trans
        (Nat.le_of_lt (E.sys.act_strict_mono Q₁ hCM1_lt
          (Nat.lt_of_le_of_lt hlastQ₁ (hcol_M2.entry_lt_s hrk_cmd_pos))))
        hlastQ₁
    let L₁ := E.sys.comp J₁ Q₁
    have hL1_CM1_s : E.sys.actPos L₁ (cols (M + 1) H) < s := by
      dsimp [L₁]; rw [E.sys.act_comp J₁ Q₁]
      exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₁ hQ1_CM1 hJ₁) hJ₁
    let cols' := fun k => E.sys.actCol L₁ (cols k)
    have hedges' : ∀ k : Nat, k < M + 1 → E.sys.IsEdge H (cols' k) (cols' (k + 1)) := by
      intro k hk
      have hk_bound : k < 2 * (e + 1) + 1 := by dsimp [M] at hk; omega
      have htop_le : cols (k + 1) H ≤ cols (M + 1) H :=
        chain_top_mono E hedges (by omega) (by dsimp [M]; omega)
      exact E.sys.edge_act E.fix_rack_law L₁ (hedges k hk_bound)
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ htop_le hL1_CM1_s) hL1_CM1_s)
    have hcol0 : IsColumn s H (cols 0) := (hedges 0 (by omega)).1
    have hL1_C0H_s : E.sys.actPos L₁ (cols 0 H) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (chain_top_mono E hedges (Nat.zero_le _) (by dsimp [M]; omega)) hL1_CM1_s)
        hL1_CM1_s
    have hL1_C06_s : E.sys.actPos L₁ (cols 0 6) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (by omega) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    have hL1_C00_s : E.sys.actPos L₁ (cols 0 0) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    let asg' := asg.actBy L₁ (cols 0 0)
    have hv' : asg'.ValidAtTime (cols' 0 0) := asg.validAtTime_actBy hv L₁ hL1_C00_s
    have hQ1_0 : E.sys.actPos Q₁ (cols 0 0) = cols (M + 2) 0 := hmapQ₁ 0 hr₁_ge1
    have hasg'_eq : asg' = (asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0) := by
      dsimp [asg', L₁]
      rw [← asg.actBy_comp hv J₁ Q₁ hL1_C00_s,
          asg.actBy_fix_eq_extendTo hv Q₁ hfixQ₁ (by rw [hQ1_0]; exact hcol_M2.entry_lt_s (Nat.zero_le H)),
          hQ1_0]
    have hpref' : ∀ i : Nat, i ≤ r₁ - 1 → cols' 0 i = (E.sys.actCol J₁ (cols (M + 2))) i := by
      intro i hi
      dsimp [cols', L₁, RowActionSystem.actCol]
      rw [E.sys.act_comp J₁ Q₁, hmapQ₁ i (by omega)]
    have hrk1P : (formulaSignTest true ψ₁).rk ≤ r₁ - 1 := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList, bindingQualRank]
      have := Nat.le_max_left (formulaSignTest true ψ₁).rk (max (formulaSignTest true ψ₂).rk 0)
      omega
    have hrk2P : (formulaSignTest true ψ₂).rk ≤ r₁ - 1 := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList, bindingQualRank]
      have h1 := Nat.le_max_right (formulaSignTest true ψ₁).rk (max (formulaSignTest true ψ₂).rk 0)
      have h2 := Nat.le_max_left (formulaSignTest true ψ₂).rk 0
      omega
    have hψ1_0 : EvalCondTest E H (formulaSignTest true ψ₁) asg' (cols' 0) :=
      hasg'_eq ▸ (evalCondTest_prefix_height E (formulaSignTest true ψ₁) _
        (Nat.le_trans hrk1P (by omega)) (Nat.le_trans hrk1P (by omega))
        (fun i hi => hpref' i (Nat.le_trans hi hrk1P))).mpr hψ1_at
    have hψ2_0 : EvalCondTest E H (formulaSignTest true ψ₂) asg' (cols' 0) :=
      hasg'_eq ▸ (evalCondTest_prefix_height E (formulaSignTest true ψ₂) _
        (Nat.le_trans hrk2P (by omega)) (Nat.le_trans hrk2P (by omega))
        (fun i hi => hpref' i (Nat.le_trans hi hrk2P))).mpr hψ2_at
    have hneg_0 : EvalCondTest E H (formulaSignTest false (.conj ψ₁ ψ₂)) asg' (cols' 0) :=
      evalCondTest_covariant E _ asg (cols 0) hv hcol0 hrkN L₁
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le hrkN (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s)
        hneg
    have h0'_M1 : E.sys.IsEdge H (cols' 0) (cols' (M + 1)) :=
      chain_edge_between E hedges' (by omega : 0 < M + 1) (Nat.le_refl _)
    have hneg_M1 : EvalCondTest E H (formulaSignTest false (.conj ψ₁ ψ₂))
        (asg'.extendTo (cols' (M + 1) 0)) (cols' (M + 1)) :=
      evalCondTest_edge E _ asg' hv' hrkN h0'_M1 hneg_0
    have hq1' : FormulaReadQual E H asg' (cols' 0) [] ψ₁ :=
      formulaReadQual_covariant E L₁ (by omega) hL1_C06_s ψ₁ [] asg hq1
    have hq2' : FormulaReadQual E H asg' (cols' 0) [] ψ₂ :=
      formulaReadQual_covariant E L₁ (by omega) hL1_C06_s ψ₂ [] asg hq2
    have hinner : ∀ (ψ : AuxFormula),
        ψ.depth ≤ e →
        (formulaSignTest true ψ).rk ≤ H →
        (rejectTest (formulaSignTest false ψ)).rk ≤ H →
        FormulaReadQual E H asg' (cols' 0) [] ψ →
        EvalCondTest E H (formulaSignTest true ψ) asg' (cols' 0) →
        EvalCondTest E H (rejectTest (formulaSignTest false ψ))
          (asg'.extendTo (cols' (M + 1) 0)) (cols' (M + 1)) := by
      intro ψ hdepψ hrkψP hrkKψN hqψ hψ_pos J₂ hJ₂ ⟨hψ_neg_at, _⟩
      let r₂ := (rejectTest (formulaSignTest false ψ)).rk
      have hr₂_def : r₂ = (rejectTest (formulaSignTest false ψ)).rk := rfl
      have hr₂_eq : r₂ = (formulaSignTest false ψ).rk + 1 := by
        dsimp [r₂, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
               maxTestRankList, bindingQualRank]
        have := Nat.max_zero (formulaSignTest false ψ).rk
        omega
      obtain ⟨Q₂, hfixQ₂, hmapQ₂, hlastQ₂⟩ := h0'_M1.2.2.2 r₂ (by omega) hrkKψN
      have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
      have hC'M_lt : cols' M H < cols' (M + 1) (r₂ - 1) := by
        have hgap := (hedges' M (by omega)).2.2.1
        have hle := hcol'_M1.entry_le_of_le (Nat.zero_le _) (by omega : r₂ - 1 ≤ H)
        omega
      have hQ2_CM : E.sys.actPos Q₂ (cols' M H) ≤ cols' (M + 1) r₂ :=
        Nat.le_trans
          (Nat.le_of_lt (E.sys.act_strict_mono Q₂ hC'M_lt
            (Nat.lt_of_le_of_lt hlastQ₂ (hcol'_M1.entry_lt_s hrkKψN))))
          hlastQ₂
      let L₂ := E.sys.comp J₂ Q₂
      have hL2_CM_s : E.sys.actPos L₂ (cols' M H) < s := by
        dsimp [L₂]; rw [E.sys.act_comp J₂ Q₂]
        exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₂ hQ2_CM hJ₂) hJ₂
      let cols'' := fun k => E.sys.actCol L₂ (cols' k)
      have hedges'' : ∀ k : Nat, k < M → E.sys.IsEdge H (cols'' k) (cols'' (k + 1)) := by
        intro k hk
        have htop_le : cols' (k + 1) H ≤ cols' M H :=
          chain_top_mono E hedges' (by omega) (by omega)
        exact E.sys.edge_act E.fix_rack_law L₂ (hedges' k (by omega))
          (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₂ htop_le hL2_CM_s) hL2_CM_s)
      have hcol'0 : IsColumn s H (cols' 0) := h0'_M1.1
      have hL2_C0H_s : E.sys.actPos L₂ (cols' 0 H) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (chain_top_mono E hedges' (Nat.zero_le _) (by omega)) hL2_CM_s)
          hL2_CM_s
      have hL2_C06_s : E.sys.actPos L₂ (cols' 0 6) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (by omega) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      have hL2_C00_s : E.sys.actPos L₂ (cols' 0 0) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      let asg'' := asg'.actBy L₂ (cols' 0 0)
      have hQ2_0 : E.sys.actPos Q₂ (cols' 0 0) = cols' (M + 1) 0 := hmapQ₂ 0 (by omega)
      have hasg''_eq : asg'' = (asg'.extendTo (cols' (M + 1) 0)).actBy J₂ (cols' (M + 1) 0) := by
        dsimp [asg'', L₂]
        rw [← asg'.actBy_comp hv' J₂ Q₂ hL2_C00_s,
            asg'.actBy_fix_eq_extendTo hv' Q₂ hfixQ₂
              (by rw [hQ2_0]; exact hcol'_M1.entry_lt_s (Nat.zero_le H)),
            hQ2_0]
      have hψ_pos'' : EvalCondTest E H (formulaSignTest true ψ) asg'' (cols'' 0) :=
        evalCondTest_covariant E _ asg' (cols' 0) hv' hcol'0 hrkψP L₂
          (Nat.lt_of_le_of_lt
            (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le hrkψP (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s)
          hψ_pos
      have hpref'' : ∀ i : Nat, i ≤ (formulaSignTest false ψ).rk →
          cols'' 0 i = (E.sys.actCol J₂ (cols' (M + 1))) i := by
        intro i hi
        dsimp [cols'', L₂, RowActionSystem.actCol]
        rw [E.sys.act_comp J₂ Q₂, hmapQ₂ i (by omega)]
      have hψ_neg'' : EvalCondTest E H (formulaSignTest false ψ) asg'' (cols'' 0) :=
        hasg''_eq ▸ (evalCondTest_prefix_height E (formulaSignTest false ψ) _
          (by omega) (by omega) hpref'').mpr hψ_neg_at
      exact lemma6_2_no_both_signs e E ψ asg'' cols'' hdepψ
        (asg'.validAtTime_actBy hv' L₂ hL2_C00_s)
        (formulaReadQual_covariant E L₂ (by omega) hL2_C06_s ψ [] asg' hqψ)
        hedges'' hH7 hrkψP (by omega) hψ_pos'' hψ_neg''
    have hrkN_unfold :
        1 + max 0 (max (rejectTest (formulaSignTest false ψ₁)).rk
          (max (rejectTest (formulaSignTest false ψ₂)).rk 0)) ≤ H := hrkN
    have hrkK1N : (rejectTest (formulaSignTest false ψ₁)).rk ≤ H := by
      have h0 := Nat.le_max_right 0 (max (rejectTest (formulaSignTest false ψ₁)).rk
        (max (rejectTest (formulaSignTest false ψ₂)).rk 0))
      have h1 := Nat.le_max_left (rejectTest (formulaSignTest false ψ₁)).rk
        (max (rejectTest (formulaSignTest false ψ₂)).rk 0)
      omega
    have hrkK2N : (rejectTest (formulaSignTest false ψ₂)).rk ≤ H := by
      have h0 := Nat.le_max_right 0 (max (rejectTest (formulaSignTest false ψ₁)).rk
        (max (rejectTest (formulaSignTest false ψ₂)).rk 0))
      have h1 := Nat.le_max_right (rejectTest (formulaSignTest false ψ₁)).rk
        (max (rejectTest (formulaSignTest false ψ₂)).rk 0)
      have h2 := Nat.le_max_left (rejectTest (formulaSignTest false ψ₂)).rk 0
      omega
    have hK1 := hinner ψ₁ (by have := Nat.le_max_left ψ₁.depth ψ₂.depth; omega)
      (Nat.le_trans hrk1P (by omega)) hrkK1N hq1' hψ1_0
    have hK2 := hinner ψ₂ (by have := Nat.le_max_right ψ₁.depth ψ₂.depth; omega)
      (Nat.le_trans hrk2P (by omega)) hrkK2N hq2' hψ2_0
    have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
    have hid'_M1 : E.sys.actPos E.sys.idRow
        (cols' (M + 1) (formulaSignTest false (.conj ψ₁ ψ₂)).rk) < s := by
      rw [E.sys.act_id]; exact hcol'_M1.entry_lt_s hrkN
    have hv'_M1 : (asg'.extendTo (cols' (M + 1) 0)).ValidAtTime (cols' (M + 1) 0) :=
      asg'.validAtTime_extendTo hv' (by
        have := h0'_M1.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0'_M1.2.2.1; omega)
    apply hneg_M1 E.sys.idRow hid'_M1
    rw [(asg'.extendTo (cols' (M + 1) 0)).actBy_id hv'_M1, E.sys.actCol_id]
    exact ⟨hK1, hK2, trivial⟩
  | 0, _, _, _, .exCell _ _, _, _, hdep, _, _, _, _, _, _, _, _ => by
    dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, s, H, E, .exCell v ψ, asg, cols, hdep, hv, hqual, hedges, hH7, hrkP, hrkN, hpos, hneg => by
    dsimp [AuxFormula.depth] at hdep
    let M := 2 * e + 1
    let cmd_pos := CondTest.command [(v, .cellSort)] [formulaSignTest true ψ]
    have hrk_cmd_pos : cmd_pos.rk ≤ H := by
      dsimp [formulaSignTest, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
             maxTestRankList] at hrkP
      dsimp [cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList]
      omega
    have h0_M2 : E.sys.IsEdge H (cols 0) (cols (M + 2)) :=
      chain_edge_between E hedges (by omega : 0 < M + 2) (by dsimp [M]; omega)
    have hpos_M2 := evalCondTest_edge E (rejectTest cmd_pos) asg hv hrkP h0_M2 hpos
    have hcol_M2 : IsColumn s H (cols (M + 2)) := h0_M2.2.1
    have hid_M2 : E.sys.actPos E.sys.idRow (cols (M + 2) (rejectTest cmd_pos).rk) < s := by
      rw [E.sys.act_id]; exact hcol_M2.entry_lt_s hrkP
    have hv_M2 : (asg.extendTo (cols (M + 2) 0)).ValidAtTime (cols (M + 2) 0) :=
      asg.validAtTime_extendTo hv (by
        have := h0_M2.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0_M2.2.2.1; omega)
    apply hpos_M2 E.sys.idRow hid_M2
    rw [(asg.extendTo (cols (M + 2) 0)).actBy_id hv_M2, E.sys.actCol_id]
    refine ⟨?_, trivial⟩
    intro J₁ hJ₁ ⟨cWit, hcElig_at, hψ_at, _⟩
    let r₁ := cmd_pos.rk
    have hr₁_le_H : r₁ ≤ H := hrk_cmd_pos
    have hr₁_ge7 : 7 ≤ r₁ := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, bindingQualRank]
      have := Nat.le_max_left 6 (maxTestRankList [formulaSignTest true ψ])
      omega
    obtain ⟨Q₁, hfixQ₁, hmapQ₁, hlastQ₁⟩ := h0_M2.2.2.2 r₁ (by omega) hrk_cmd_pos
    have hCM1_lt : cols (M + 1) H < cols (M + 2) (r₁ - 1) := by
      have hgap : cols (M + 1) H < cols (M + 2) 0 := (hedges (M + 1) (by dsimp [M]; omega)).2.2.1
      have hle := hcol_M2.entry_le_of_le (Nat.zero_le _) (by omega : r₁ - 1 ≤ H)
      omega
    have hQ1_CM1 : E.sys.actPos Q₁ (cols (M + 1) H) ≤ cols (M + 2) r₁ :=
      Nat.le_trans
        (Nat.le_of_lt (E.sys.act_strict_mono Q₁ hCM1_lt
          (Nat.lt_of_le_of_lt hlastQ₁ (hcol_M2.entry_lt_s hrk_cmd_pos))))
        hlastQ₁
    let L₁ := E.sys.comp J₁ Q₁
    have hL1_CM1_s : E.sys.actPos L₁ (cols (M + 1) H) < s := by
      dsimp [L₁]; rw [E.sys.act_comp J₁ Q₁]
      exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₁ hQ1_CM1 hJ₁) hJ₁
    let cols' := fun k => E.sys.actCol L₁ (cols k)
    have hedges' : ∀ k : Nat, k < M + 1 → E.sys.IsEdge H (cols' k) (cols' (k + 1)) := by
      intro k hk
      have hk_bound : k < 2 * (e + 1) + 1 := by dsimp [M] at hk; omega
      have htop_le : cols (k + 1) H ≤ cols (M + 1) H :=
        chain_top_mono E hedges (by omega) (by dsimp [M]; omega)
      exact E.sys.edge_act E.fix_rack_law L₁ (hedges k hk_bound)
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ htop_le hL1_CM1_s) hL1_CM1_s)
    have hcol0 : IsColumn s H (cols 0) := (hedges 0 (by omega)).1
    have hL1_C0H_s : E.sys.actPos L₁ (cols 0 H) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (chain_top_mono E hedges (Nat.zero_le _) (by dsimp [M]; omega)) hL1_CM1_s)
        hL1_CM1_s
    have hL1_C06_s : E.sys.actPos L₁ (cols 0 6) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (by omega) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    have hL1_C00_s : E.sys.actPos L₁ (cols 0 0) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    let asg' := asg.actBy L₁ (cols 0 0)
    have hv' : asg'.ValidAtTime (cols' 0 0) := asg.validAtTime_actBy hv L₁ hL1_C00_s
    have hQ1_0 : E.sys.actPos Q₁ (cols 0 0) = cols (M + 2) 0 := hmapQ₁ 0 (by omega)
    have hasg'_eq : asg' = (asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0) := by
      dsimp [asg', L₁]
      rw [← asg.actBy_comp hv J₁ Q₁ hL1_C00_s,
          asg.actBy_fix_eq_extendTo hv Q₁ hfixQ₁
            (by rw [hQ1_0]; exact hcol_M2.entry_lt_s (Nat.zero_le H)),
          hQ1_0]
    have hpref' : ∀ i : Nat, i ≤ r₁ - 1 → cols' 0 i = (E.sys.actCol J₁ (cols (M + 2))) i := by
      intro i hi
      dsimp [cols', L₁, RowActionSystem.actCol]
      rw [E.sys.act_comp J₁ Q₁, hmapQ₁ i (by omega)]
    have hcElig_0 : E.CellEligible H cWit (cols' 0) :=
      (E.cellEligible_prefix6 (by omega) (by omega) (fun i hi => hpref' i (by omega))).mpr hcElig_at
    let asg_c := asg'.bindCell v cWit
    have hv_c : asg_c.ValidAtTime (cols' 0 0) :=
      ⟨fun w => by
        dsimp [asg_c, NameAssignment.bindCell]
        by_cases hw : w = v <;> simp [hw, E.cellEligible_wf hcElig_0, hv'.1 w],
       hv'.2⟩
    have hrkψP_r1 : (formulaSignTest true ψ).rk ≤ r₁ - 1 := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList, bindingQualRank]
      have h1 := Nat.le_max_right 6 (max (formulaSignTest true ψ).rk 0)
      have h2 := Nat.le_max_left (formulaSignTest true ψ).rk 0
      omega
    have heq_bind_c : asg_c = ((asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0)).bindCell v cWit :=
      congrArg (fun a => NameAssignment.bindCell a v cWit) hasg'_eq
    have hψ_0 : EvalCondTest E H (formulaSignTest true ψ) asg_c (cols' 0) :=
      heq_bind_c.symm ▸ (evalCondTest_prefix_height E (formulaSignTest true ψ) _
        (Nat.le_trans hrkψP_r1 (by omega)) (Nat.le_trans hrkψP_r1 (by omega))
        (fun i hi => hpref' i (Nat.le_trans hi hrkψP_r1))).mpr hψ_at
    have h0'_M1 : E.sys.IsEdge H (cols' 0) (cols' (M + 1)) :=
      chain_edge_between E hedges' (by omega : 0 < M + 1) (Nat.le_refl _)
    have hneg_0 : EvalCondTest E H (formulaSignTest false (.exCell v ψ)) asg' (cols' 0) :=
      evalCondTest_covariant E _ asg (cols 0) hv hcol0 hrkN L₁
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le hrkN (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s)
        hneg
    have hneg_M1 := evalCondTest_edge E _ asg' hv' hrkN h0'_M1 hneg_0
    have hrkKψN : (rejectTest (formulaSignTest false ψ)).rk ≤ H := by
      have hrkN_u : 1 + max 6 (max (rejectTest (formulaSignTest false ψ)).rk 0) ≤ H := hrkN
      have h1 := Nat.le_max_right 6 (max (rejectTest (formulaSignTest false ψ)).rk 0)
      have h2 := Nat.le_max_left (rejectTest (formulaSignTest false ψ)).rk 0
      omega
    have hKψ_M1 : EvalCondTest E H (rejectTest (formulaSignTest false ψ))
        (asg_c.extendTo (cols' (M + 1) 0)) (cols' (M + 1)) := by
      intro J₂ hJ₂ ⟨hψ_neg_at, _⟩
      let r₂ := (rejectTest (formulaSignTest false ψ)).rk
      have hr₂_def : r₂ = (rejectTest (formulaSignTest false ψ)).rk := rfl
      have hr₂_eq : r₂ = (formulaSignTest false ψ).rk + 1 := by
        dsimp [r₂, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
               maxTestRankList, bindingQualRank]
        have := Nat.max_zero (formulaSignTest false ψ).rk; omega
      obtain ⟨Q₂, hfixQ₂, hmapQ₂, hlastQ₂⟩ := h0'_M1.2.2.2 r₂ (by omega) hrkKψN
      have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
      have hC'M_lt : cols' M H < cols' (M + 1) (r₂ - 1) := by
        have hgap := (hedges' M (by omega)).2.2.1
        have hle := hcol'_M1.entry_le_of_le (Nat.zero_le _) (by omega : r₂ - 1 ≤ H)
        omega
      have hQ2_CM : E.sys.actPos Q₂ (cols' M H) ≤ cols' (M + 1) r₂ :=
        Nat.le_trans
          (Nat.le_of_lt (E.sys.act_strict_mono Q₂ hC'M_lt
            (Nat.lt_of_le_of_lt hlastQ₂ (hcol'_M1.entry_lt_s hrkKψN))))
          hlastQ₂
      let L₂ := E.sys.comp J₂ Q₂
      have hL2_CM_s : E.sys.actPos L₂ (cols' M H) < s := by
        dsimp [L₂]; rw [E.sys.act_comp J₂ Q₂]
        exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₂ hQ2_CM hJ₂) hJ₂
      let cols'' := fun k => E.sys.actCol L₂ (cols' k)
      have hedges'' : ∀ k : Nat, k < M → E.sys.IsEdge H (cols'' k) (cols'' (k + 1)) := by
        intro k hk
        have htop_le : cols' (k + 1) H ≤ cols' M H :=
          chain_top_mono E hedges' (by omega) (by omega)
        exact E.sys.edge_act E.fix_rack_law L₂ (hedges' k (by omega))
          (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₂ htop_le hL2_CM_s) hL2_CM_s)
      have hcol'0 : IsColumn s H (cols' 0) := h0'_M1.1
      have hL2_C0H_s : E.sys.actPos L₂ (cols' 0 H) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (chain_top_mono E hedges' (Nat.zero_le _) (by omega)) hL2_CM_s)
          hL2_CM_s
      have hL2_C06_s : E.sys.actPos L₂ (cols' 0 6) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (by omega) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      have hL2_C00_s : E.sys.actPos L₂ (cols' 0 0) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      let asg'' := asg_c.actBy L₂ (cols' 0 0)
      have hQ2_0 : E.sys.actPos Q₂ (cols' 0 0) = cols' (M + 1) 0 := hmapQ₂ 0 (by omega)
      have hasg''_eq : asg'' = (asg_c.extendTo (cols' (M + 1) 0)).actBy J₂ (cols' (M + 1) 0) := by
        dsimp [asg'', L₂]
        rw [← asg_c.actBy_comp hv_c J₂ Q₂ hL2_C00_s,
            asg_c.actBy_fix_eq_extendTo hv_c Q₂ hfixQ₂
              (by rw [hQ2_0]; exact hcol'_M1.entry_lt_s (Nat.zero_le H)),
            hQ2_0]
      have hψ_pos'' := evalCondTest_covariant E _ asg_c (cols' 0) hv_c hcol'0
        (Nat.le_trans hrkψP_r1 (by omega)) L₂
        (Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂
            (hcol'0.entry_le_of_le (Nat.le_trans hrkψP_r1 (by omega)) (Nat.le_refl H)) hL2_C0H_s)
          hL2_C0H_s)
        hψ_0
      have hpref'' : ∀ i : Nat, i ≤ (formulaSignTest false ψ).rk →
          cols'' 0 i = (E.sys.actCol J₂ (cols' (M + 1))) i := by
        intro i hi
        dsimp [cols'', L₂, RowActionSystem.actCol]
        rw [E.sys.act_comp J₂ Q₂, hmapQ₂ i (by omega)]
      have hψ_neg'' : EvalCondTest E H (formulaSignTest false ψ) asg'' (cols'' 0) :=
        hasg''_eq ▸ (evalCondTest_prefix_height E (formulaSignTest false ψ) _
          (by omega) (by omega) hpref'').mpr hψ_neg_at
      have hq_c : FormulaReadQual E H asg_c (cols' 0) [] ψ :=
        formulaReadQual_bindCell E v cWit (cols' 0) ψ [] asg'
          (formulaReadQual_covariant E L₁ (by omega) hL1_C06_s ψ [] asg hqual)
      exact lemma6_2_no_both_signs e E ψ asg'' cols'' (by omega)
        (asg_c.validAtTime_actBy hv_c L₂ hL2_C00_s)
        (formulaReadQual_covariant E L₂ (by omega) hL2_C06_s ψ [] asg_c hq_c)
        hedges'' hH7 (Nat.le_trans hrkψP_r1 (by omega)) (by omega) hψ_pos'' hψ_neg''
    have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
    have hid'_M1 : E.sys.actPos E.sys.idRow
        (cols' (M + 1) (formulaSignTest false (.exCell v ψ)).rk) < s := by
      rw [E.sys.act_id]; exact hcol'_M1.entry_lt_s hrkN
    have hv'_M1 : (asg'.extendTo (cols' (M + 1) 0)).ValidAtTime (cols' (M + 1) 0) :=
      asg'.validAtTime_extendTo hv' (by
        have := h0'_M1.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0'_M1.2.2.1; omega)
    apply hneg_M1 E.sys.idRow hid'_M1
    rw [(asg'.extendTo (cols' (M + 1) 0)).actBy_id hv'_M1, E.sys.actCol_id]
    exact ⟨cWit, E.cellEligible_edge h0'_M1 hcElig_0, hKψ_M1, trivial⟩
  | 0, _, _, _, .exLabel _ _, _, _, hdep, _, _, _, _, _, _, _, _ => by
    dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, s, H, E, .exLabel v ψ, asg, cols, hdep, hv, hqual, hedges, hH7, hrkP, hrkN, hpos, hneg => by
    dsimp [AuxFormula.depth] at hdep
    let M := 2 * e + 1
    let cmd_pos := CondTest.command [(v, .labelSort)] [formulaSignTest true ψ]
    have hrk_cmd_pos : cmd_pos.rk ≤ H := by
      dsimp [formulaSignTest, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
             maxTestRankList] at hrkP
      dsimp [cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList]
      omega
    have h0_M2 : E.sys.IsEdge H (cols 0) (cols (M + 2)) :=
      chain_edge_between E hedges (by omega : 0 < M + 2) (by dsimp [M]; omega)
    have hpos_M2 := evalCondTest_edge E (rejectTest cmd_pos) asg hv hrkP h0_M2 hpos
    have hcol_M2 : IsColumn s H (cols (M + 2)) := h0_M2.2.1
    have hid_M2 : E.sys.actPos E.sys.idRow (cols (M + 2) (rejectTest cmd_pos).rk) < s := by
      rw [E.sys.act_id]; exact hcol_M2.entry_lt_s hrkP
    have hv_M2 : (asg.extendTo (cols (M + 2) 0)).ValidAtTime (cols (M + 2) 0) :=
      asg.validAtTime_extendTo hv (by
        have := h0_M2.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0_M2.2.2.1; omega)
    apply hpos_M2 E.sys.idRow hid_M2
    rw [(asg.extendTo (cols (M + 2) 0)).actBy_id hv_M2, E.sys.actCol_id]
    refine ⟨?_, trivial⟩
    intro J₁ hJ₁ ⟨XWit, htX_at, hqX_at, hψ_at, _⟩
    let r₁ := cmd_pos.rk
    have hr₁_le_H : r₁ ≤ H := hrk_cmd_pos
    have hr₁_ge7 : 7 ≤ r₁ := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, bindingQualRank]
      have := Nat.le_max_left 6 (maxTestRankList [formulaSignTest true ψ])
      omega
    obtain ⟨Q₁, hfixQ₁, hmapQ₁, hlastQ₁⟩ := h0_M2.2.2.2 r₁ (by omega) hrk_cmd_pos
    have hCM1_lt : cols (M + 1) H < cols (M + 2) (r₁ - 1) := by
      have hgap : cols (M + 1) H < cols (M + 2) 0 := (hedges (M + 1) (by dsimp [M]; omega)).2.2.1
      have hle := hcol_M2.entry_le_of_le (Nat.zero_le _) (by omega : r₁ - 1 ≤ H)
      omega
    have hQ1_CM1 : E.sys.actPos Q₁ (cols (M + 1) H) ≤ cols (M + 2) r₁ :=
      Nat.le_trans
        (Nat.le_of_lt (E.sys.act_strict_mono Q₁ hCM1_lt
          (Nat.lt_of_le_of_lt hlastQ₁ (hcol_M2.entry_lt_s hrk_cmd_pos))))
        hlastQ₁
    let L₁ := E.sys.comp J₁ Q₁
    have hL1_CM1_s : E.sys.actPos L₁ (cols (M + 1) H) < s := by
      dsimp [L₁]; rw [E.sys.act_comp J₁ Q₁]
      exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₁ hQ1_CM1 hJ₁) hJ₁
    let cols' := fun k => E.sys.actCol L₁ (cols k)
    have hedges' : ∀ k : Nat, k < M + 1 → E.sys.IsEdge H (cols' k) (cols' (k + 1)) := by
      intro k hk
      have hk_bound : k < 2 * (e + 1) + 1 := by dsimp [M] at hk; omega
      have htop_le : cols (k + 1) H ≤ cols (M + 1) H :=
        chain_top_mono E hedges (by omega) (by dsimp [M]; omega)
      exact E.sys.edge_act E.fix_rack_law L₁ (hedges k hk_bound)
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ htop_le hL1_CM1_s) hL1_CM1_s)
    have hcol0 : IsColumn s H (cols 0) := (hedges 0 (by omega)).1
    have hL1_C0H_s : E.sys.actPos L₁ (cols 0 H) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (chain_top_mono E hedges (Nat.zero_le _) (by dsimp [M]; omega)) hL1_CM1_s)
        hL1_CM1_s
    have hL1_C06_s : E.sys.actPos L₁ (cols 0 6) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (by omega) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    have hL1_C00_s : E.sys.actPos L₁ (cols 0 0) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    let asg' := asg.actBy L₁ (cols 0 0)
    have hv' : asg'.ValidAtTime (cols' 0 0) := asg.validAtTime_actBy hv L₁ hL1_C00_s
    have hQ1_0 : E.sys.actPos Q₁ (cols 0 0) = cols (M + 2) 0 := hmapQ₁ 0 (by omega)
    have hasg'_eq : asg' = (asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0) := by
      dsimp [asg', L₁]
      rw [← asg.actBy_comp hv J₁ Q₁ hL1_C00_s,
          asg.actBy_fix_eq_extendTo hv Q₁ hfixQ₁
            (by rw [hQ1_0]; exact hcol_M2.entry_lt_s (Nat.zero_le H)),
          hQ1_0]
    have hpref' : ∀ i : Nat, i ≤ r₁ - 1 → cols' 0 i = (E.sys.actCol J₁ (cols (M + 2))) i := by
      intro i hi
      dsimp [cols', L₁, RowActionSystem.actCol]
      rw [E.sys.act_comp J₁ Q₁, hmapQ₁ i (by omega)]
    have htX_0 : E.labelTime XWit = cols' 0 0 := by
      rw [hpref' 0 (by omega)]; exact htX_at
    have hqX_0 : E.fullQual H XWit (cols' 0) :=
      (E.fullQual_prefix6 (by omega) (by omega) (fun i hi => hpref' i (by omega))).mpr hqX_at
    let asg_X := asg'.bindLabel v XWit
    have hv_X : asg_X.ValidAtTime (cols' 0 0) :=
      ⟨hv'.1, fun w => by
        dsimp [asg_X, NameAssignment.bindLabel]
        by_cases hw : w = v <;> simp [hw, htX_0, hv'.2 w]⟩
    have hrkψP_r1 : (formulaSignTest true ψ).rk ≤ r₁ - 1 := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList, bindingQualRank]
      have h1 := Nat.le_max_right 6 (max (formulaSignTest true ψ).rk 0)
      have h2 := Nat.le_max_left (formulaSignTest true ψ).rk 0
      omega
    have heq_bind_X : asg_X = ((asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0)).bindLabel v XWit :=
      congrArg (fun a => NameAssignment.bindLabel a v XWit) hasg'_eq
    have hψ_0 : EvalCondTest E H (formulaSignTest true ψ) asg_X (cols' 0) :=
      heq_bind_X.symm ▸ (evalCondTest_prefix_height E (formulaSignTest true ψ) _
        (Nat.le_trans hrkψP_r1 (by omega)) (Nat.le_trans hrkψP_r1 (by omega))
        (fun i hi => hpref' i (Nat.le_trans hi hrkψP_r1))).mpr hψ_at
    have h0'_M1 : E.sys.IsEdge H (cols' 0) (cols' (M + 1)) :=
      chain_edge_between E hedges' (by omega : 0 < M + 1) (Nat.le_refl _)
    have hneg_0 : EvalCondTest E H (formulaSignTest false (.exLabel v ψ)) asg' (cols' 0) :=
      evalCondTest_covariant E _ asg (cols 0) hv hcol0 hrkN L₁
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le hrkN (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s)
        hneg
    have hneg_M1 := evalCondTest_edge E _ asg' hv' hrkN h0'_M1 hneg_0
    have hrkKψN : (rejectTest (formulaSignTest false ψ)).rk ≤ H := by
      have hrkN_u : 1 + max 6 (max (rejectTest (formulaSignTest false ψ)).rk 0) ≤ H := hrkN
      have h1 := Nat.le_max_right 6 (max (rejectTest (formulaSignTest false ψ)).rk 0)
      have h2 := Nat.le_max_left (rejectTest (formulaSignTest false ψ)).rk 0
      omega
    have hq_X : FormulaReadQual E H asg_X (cols' 0) [] ψ :=
      formulaReadQual_bindLabel E v htX_0 hqX_0 ψ [] asg'
        (formulaReadQual_covariant E L₁ (by omega) hL1_C06_s ψ (v :: []) asg hqual)
    have hKψ_M1 : EvalCondTest E H (rejectTest (formulaSignTest false ψ))
        (asg_X.extendTo (cols' (M + 1) 0)) (cols' (M + 1)) := by
      intro J₂ hJ₂ ⟨hψ_neg_at, _⟩
      let r₂ := (rejectTest (formulaSignTest false ψ)).rk
      have hr₂_def : r₂ = (rejectTest (formulaSignTest false ψ)).rk := rfl
      have hr₂_eq : r₂ = (formulaSignTest false ψ).rk + 1 := by
        dsimp [r₂, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
               maxTestRankList, bindingQualRank]
        have := Nat.max_zero (formulaSignTest false ψ).rk; omega
      obtain ⟨Q₂, hfixQ₂, hmapQ₂, hlastQ₂⟩ := h0'_M1.2.2.2 r₂ (by omega) hrkKψN
      have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
      have hC'M_lt : cols' M H < cols' (M + 1) (r₂ - 1) := by
        have hgap := (hedges' M (by omega)).2.2.1
        have hle := hcol'_M1.entry_le_of_le (Nat.zero_le _) (by omega : r₂ - 1 ≤ H)
        omega
      have hQ2_CM : E.sys.actPos Q₂ (cols' M H) ≤ cols' (M + 1) r₂ :=
        Nat.le_trans
          (Nat.le_of_lt (E.sys.act_strict_mono Q₂ hC'M_lt
            (Nat.lt_of_le_of_lt hlastQ₂ (hcol'_M1.entry_lt_s hrkKψN))))
          hlastQ₂
      let L₂ := E.sys.comp J₂ Q₂
      have hL2_CM_s : E.sys.actPos L₂ (cols' M H) < s := by
        dsimp [L₂]; rw [E.sys.act_comp J₂ Q₂]
        exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₂ hQ2_CM hJ₂) hJ₂
      let cols'' := fun k => E.sys.actCol L₂ (cols' k)
      have hedges'' : ∀ k : Nat, k < M → E.sys.IsEdge H (cols'' k) (cols'' (k + 1)) := by
        intro k hk
        have htop_le : cols' (k + 1) H ≤ cols' M H :=
          chain_top_mono E hedges' (by omega) (by omega)
        exact E.sys.edge_act E.fix_rack_law L₂ (hedges' k (by omega))
          (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₂ htop_le hL2_CM_s) hL2_CM_s)
      have hcol'0 : IsColumn s H (cols' 0) := h0'_M1.1
      have hL2_C0H_s : E.sys.actPos L₂ (cols' 0 H) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (chain_top_mono E hedges' (Nat.zero_le _) (by omega)) hL2_CM_s)
          hL2_CM_s
      have hL2_C06_s : E.sys.actPos L₂ (cols' 0 6) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (by omega) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      have hL2_C00_s : E.sys.actPos L₂ (cols' 0 0) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      let asg'' := asg_X.actBy L₂ (cols' 0 0)
      have hQ2_0 : E.sys.actPos Q₂ (cols' 0 0) = cols' (M + 1) 0 := hmapQ₂ 0 (by omega)
      have hasg''_eq : asg'' = (asg_X.extendTo (cols' (M + 1) 0)).actBy J₂ (cols' (M + 1) 0) := by
        dsimp [asg'', L₂]
        rw [← asg_X.actBy_comp hv_X J₂ Q₂ hL2_C00_s,
            asg_X.actBy_fix_eq_extendTo hv_X Q₂ hfixQ₂
              (by rw [hQ2_0]; exact hcol'_M1.entry_lt_s (Nat.zero_le H)),
            hQ2_0]
      have hψ_pos'' := evalCondTest_covariant E _ asg_X (cols' 0) hv_X hcol'0
        (Nat.le_trans hrkψP_r1 (by omega)) L₂
        (Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂
            (hcol'0.entry_le_of_le (Nat.le_trans hrkψP_r1 (by omega)) (Nat.le_refl H)) hL2_C0H_s)
          hL2_C0H_s)
        hψ_0
      have hpref'' : ∀ i : Nat, i ≤ (formulaSignTest false ψ).rk →
          cols'' 0 i = (E.sys.actCol J₂ (cols' (M + 1))) i := by
        intro i hi
        dsimp [cols'', L₂, RowActionSystem.actCol]
        rw [E.sys.act_comp J₂ Q₂, hmapQ₂ i (by omega)]
      have hψ_neg'' : EvalCondTest E H (formulaSignTest false ψ) asg'' (cols'' 0) :=
        hasg''_eq ▸ (evalCondTest_prefix_height E (formulaSignTest false ψ) _
          (by omega) (by omega) hpref'').mpr hψ_neg_at
      exact lemma6_2_no_both_signs e E ψ asg'' cols'' (by omega)
        (asg_X.validAtTime_actBy hv_X L₂ hL2_C00_s)
        (formulaReadQual_covariant E L₂ (by omega) hL2_C06_s ψ [] asg_X hq_X)
        hedges'' hH7 (Nat.le_trans hrkψP_r1 (by omega)) (by omega) hψ_pos'' hψ_neg''
    have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
    have hid'_M1 : E.sys.actPos E.sys.idRow
        (cols' (M + 1) (formulaSignTest false (.exLabel v ψ)).rk) < s := by
      rw [E.sys.act_id]; exact hcol'_M1.entry_lt_s hrkN
    have hv'_M1 : (asg'.extendTo (cols' (M + 1) 0)).ValidAtTime (cols' (M + 1) 0) :=
      asg'.validAtTime_extendTo hv' (by
        have := h0'_M1.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0'_M1.2.2.1; omega)
    apply hneg_M1 E.sys.idRow hid'_M1
    rw [(asg'.extendTo (cols' (M + 1) 0)).actBy_id hv'_M1, E.sys.actCol_id]
    let X_M1 := E.extLabel XWit (cols' (M + 1) 0)
    have hbind_ext : ((asg'.extendTo (cols' (M + 1) 0)).bindLabel v X_M1) =
        asg_X.extendTo (cols' (M + 1) 0) := by
      refine NameAssignment.ext_eq rfl (funext fun w => ?_)
      dsimp [asg_X, NameAssignment.bindLabel, NameAssignment.extendTo, X_M1]
      by_cases hw : w = v <;> simp [hw]
    refine ⟨X_M1, E.slot_time _ _ _, E.fullQual_edge (by omega) htX_0 h0'_M1 hqX_0, ?_, trivial⟩
    rw [hbind_ext]; exact hKψ_M1
  | 0, _, _, _, .exNum _ _, _, _, hdep, _, _, _, _, _, _, _, _ => by
    dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, s, H, E, .exNum v ψ, asg, cols, hdep, hv, hqual, hedges, hH7, hrkP, hrkN, hpos, hneg => by
    dsimp [AuxFormula.depth] at hdep
    let M := 2 * e + 1
    let cmd_pos := CondTest.command [(v, .bottomSort)] [formulaSignTest true ψ]
    have hrk_cmd_pos : cmd_pos.rk ≤ H := by
      dsimp [formulaSignTest, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
             maxTestRankList] at hrkP
      dsimp [cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList]
      omega
    have h0_M2 : E.sys.IsEdge H (cols 0) (cols (M + 2)) :=
      chain_edge_between E hedges (by omega : 0 < M + 2) (by dsimp [M]; omega)
    have hpos_M2 := evalCondTest_edge E (rejectTest cmd_pos) asg hv hrkP h0_M2 hpos
    have hcol_M2 : IsColumn s H (cols (M + 2)) := h0_M2.2.1
    have hid_M2 : E.sys.actPos E.sys.idRow (cols (M + 2) (rejectTest cmd_pos).rk) < s := by
      rw [E.sys.act_id]; exact hcol_M2.entry_lt_s hrkP
    have hv_M2 : (asg.extendTo (cols (M + 2) 0)).ValidAtTime (cols (M + 2) 0) :=
      asg.validAtTime_extendTo hv (by
        have := h0_M2.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
        have := h0_M2.2.2.1; omega)
    apply hpos_M2 E.sys.idRow hid_M2
    rw [(asg.extendTo (cols (M + 2) 0)).actBy_id hv_M2, E.sys.actCol_id]
    refine ⟨?_, trivial⟩
    intro J₁ hJ₁ ⟨nWit, hen_at, hψ_at, _⟩
    let r₁ := cmd_pos.rk
    have hr₁_le_H : r₁ ≤ H := hrk_cmd_pos
    have hr₁_ge1 : 1 ≤ r₁ := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux]; omega
    obtain ⟨Q₁, hfixQ₁, hmapQ₁, hlastQ₁⟩ := h0_M2.2.2.2 r₁ hr₁_ge1 hrk_cmd_pos
    have hCM1_lt : cols (M + 1) H < cols (M + 2) (r₁ - 1) := by
      have hgap : cols (M + 1) H < cols (M + 2) 0 := (hedges (M + 1) (by dsimp [M]; omega)).2.2.1
      have hle := hcol_M2.entry_le_of_le (Nat.zero_le _) (by omega : r₁ - 1 ≤ H)
      omega
    have hQ1_CM1 : E.sys.actPos Q₁ (cols (M + 1) H) ≤ cols (M + 2) r₁ :=
      Nat.le_trans
        (Nat.le_of_lt (E.sys.act_strict_mono Q₁ hCM1_lt
          (Nat.lt_of_le_of_lt hlastQ₁ (hcol_M2.entry_lt_s hrk_cmd_pos))))
        hlastQ₁
    let L₁ := E.sys.comp J₁ Q₁
    have hL1_CM1_s : E.sys.actPos L₁ (cols (M + 1) H) < s := by
      dsimp [L₁]; rw [E.sys.act_comp J₁ Q₁]
      exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₁ hQ1_CM1 hJ₁) hJ₁
    let cols' := fun k => E.sys.actCol L₁ (cols k)
    have hedges' : ∀ k : Nat, k < M + 1 → E.sys.IsEdge H (cols' k) (cols' (k + 1)) := by
      intro k hk
      have hk_bound : k < 2 * (e + 1) + 1 := by dsimp [M] at hk; omega
      have htop_le : cols (k + 1) H ≤ cols (M + 1) H :=
        chain_top_mono E hedges (by omega) (by dsimp [M]; omega)
      exact E.sys.edge_act E.fix_rack_law L₁ (hedges k hk_bound)
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ htop_le hL1_CM1_s) hL1_CM1_s)
    have hcol0 : IsColumn s H (cols 0) := (hedges 0 (by omega)).1
    have hL1_C0H_s : E.sys.actPos L₁ (cols 0 H) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (chain_top_mono E hedges (Nat.zero_le _) (by dsimp [M]; omega)) hL1_CM1_s)
        hL1_CM1_s
    have hL1_C06_s : E.sys.actPos L₁ (cols 0 6) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (by omega) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    have hL1_C00_s : E.sys.actPos L₁ (cols 0 0) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s
    let asg' := asg.actBy L₁ (cols 0 0)
    have hv' : asg'.ValidAtTime (cols' 0 0) := asg.validAtTime_actBy hv L₁ hL1_C00_s
    have hQ1_0 : E.sys.actPos Q₁ (cols 0 0) = cols (M + 2) 0 := hmapQ₁ 0 hr₁_ge1
    have hasg'_eq : asg' = (asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0) := by
      dsimp [asg', L₁]
      rw [← asg.actBy_comp hv J₁ Q₁ hL1_C00_s,
          asg.actBy_fix_eq_extendTo hv Q₁ hfixQ₁
            (by rw [hQ1_0]; exact hcol_M2.entry_lt_s (Nat.zero_le H)),
          hQ1_0]
    have hpref' : ∀ i : Nat, i ≤ r₁ - 1 → cols' 0 i = (E.sys.actCol J₁ (cols (M + 2))) i := by
      intro i hi
      dsimp [cols', L₁, RowActionSystem.actCol]
      rw [E.sys.act_comp J₁ Q₁, hmapQ₁ i (by omega)]
    have h0'_M1 : E.sys.IsEdge H (cols' 0) (cols' (M + 1)) :=
      chain_edge_between E hedges' (by omega : 0 < M + 1) (Nat.le_refl _)
    have hcol'0 : IsColumn s H (cols' 0) := h0'_M1.1
    have hen_0 : E.eNum nWit < cols' 0 0 := by
      rw [hpref' 0 (by omega)]; exact hen_at
    let XWit := E.beta nWit (cols' 0 0)
    have htX_0 : E.labelTime XWit = cols' 0 0 := E.beta_time nWit (cols' 0 0)
    have hqX_0 : E.fullQual H XWit (cols' 0) := E.fullQual_beta H nWit (cols' 0) (by omega) hcol'0 hen_0
    let asg_X := asg'.bindLabel v XWit
    have hv_X : asg_X.ValidAtTime (cols' 0 0) :=
      ⟨hv'.1, fun w => by
        dsimp [asg_X, NameAssignment.bindLabel]
        by_cases hw : w = v <;> simp [hw, htX_0, hv'.2 w]⟩
    have hrkψP_r1 : (formulaSignTest true ψ).rk ≤ r₁ - 1 := by
      dsimp [r₁, cmd_pos, CondTest.rk, maxTestRankList.CondTest.rankAux, maxTestRankList, bindingQualRank]
      have h1 := Nat.le_max_right 0 (max (formulaSignTest true ψ).rk 0)
      have h2 := Nat.le_max_left (formulaSignTest true ψ).rk 0
      omega
    have heq_bind_n : asg_X =
        ((asg.extendTo (cols (M + 2) 0)).actBy J₁ (cols (M + 2) 0)).bindLabel v
          (E.beta nWit ((E.sys.actCol J₁ (cols (M + 2))) 0)) := by
      have h0eq := hpref' 0 (by omega)
      dsimp [asg_X, XWit]
      rw [hasg'_eq, h0eq]
    have hψ_0 : EvalCondTest E H (formulaSignTest true ψ) asg_X (cols' 0) :=
      heq_bind_n.symm ▸ (evalCondTest_prefix_height E (formulaSignTest true ψ) _
        (Nat.le_trans hrkψP_r1 (by omega)) (Nat.le_trans hrkψP_r1 (by omega))
        (fun i hi => hpref' i (Nat.le_trans hi hrkψP_r1))).mpr hψ_at
    have hneg_0 : EvalCondTest E H (formulaSignTest false (.exNum v ψ)) asg' (cols' 0) :=
      evalCondTest_covariant E _ asg (cols 0) hv hcol0 hrkN L₁
        (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₁ (hcol0.entry_le_of_le hrkN (Nat.le_refl H)) hL1_C0H_s) hL1_C0H_s)
        hneg
    have hneg_M1 := evalCondTest_edge E _ asg' hv' hrkN h0'_M1 hneg_0
    have hrkKψN : (rejectTest (formulaSignTest false ψ)).rk ≤ H := by
      have hrkN_u : 1 + max 0 (max (rejectTest (formulaSignTest false ψ)).rk 0) ≤ H := hrkN
      have h1 := Nat.le_max_right 0 (max (rejectTest (formulaSignTest false ψ)).rk 0)
      have h2 := Nat.le_max_left (rejectTest (formulaSignTest false ψ)).rk 0
      omega
    have hq_X : FormulaReadQual E H asg_X (cols' 0) [] ψ :=
      formulaReadQual_bindLabel E v htX_0 hqX_0 ψ [] asg'
        (formulaReadQual_covariant E L₁ (by omega) hL1_C06_s ψ (v :: []) asg hqual)
    have hKψ_M1 : EvalCondTest E H (rejectTest (formulaSignTest false ψ))
        (asg_X.extendTo (cols' (M + 1) 0)) (cols' (M + 1)) := by
      intro J₂ hJ₂ ⟨hψ_neg_at, _⟩
      let r₂ := (rejectTest (formulaSignTest false ψ)).rk
      have hr₂_def : r₂ = (rejectTest (formulaSignTest false ψ)).rk := rfl
      have hr₂_eq : r₂ = (formulaSignTest false ψ).rk + 1 := by
        dsimp [r₂, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
               maxTestRankList, bindingQualRank]
        have := Nat.max_zero (formulaSignTest false ψ).rk; omega
      obtain ⟨Q₂, hfixQ₂, hmapQ₂, hlastQ₂⟩ := h0'_M1.2.2.2 r₂ (by omega) hrkKψN
      have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
      have hC'M_lt : cols' M H < cols' (M + 1) (r₂ - 1) := by
        have hgap := (hedges' M (by omega)).2.2.1
        have hle := hcol'_M1.entry_le_of_le (Nat.zero_le _) (by omega : r₂ - 1 ≤ H)
        omega
      have hQ2_CM : E.sys.actPos Q₂ (cols' M H) ≤ cols' (M + 1) r₂ :=
        Nat.le_trans
          (Nat.le_of_lt (E.sys.act_strict_mono Q₂ hC'M_lt
            (Nat.lt_of_le_of_lt hlastQ₂ (hcol'_M1.entry_lt_s hrkKψN))))
          hlastQ₂
      let L₂ := E.sys.comp J₂ Q₂
      have hL2_CM_s : E.sys.actPos L₂ (cols' M H) < s := by
        dsimp [L₂]; rw [E.sys.act_comp J₂ Q₂]
        exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J₂ hQ2_CM hJ₂) hJ₂
      let cols'' := fun k => E.sys.actCol L₂ (cols' k)
      have hedges'' : ∀ k : Nat, k < M → E.sys.IsEdge H (cols'' k) (cols'' (k + 1)) := by
        intro k hk
        have htop_le : cols' (k + 1) H ≤ cols' M H :=
          chain_top_mono E hedges' (by omega) (by omega)
        exact E.sys.edge_act E.fix_rack_law L₂ (hedges' k (by omega))
          (Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono L₂ htop_le hL2_CM_s) hL2_CM_s)
      have hL2_C0H_s : E.sys.actPos L₂ (cols' 0 H) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (chain_top_mono E hedges' (Nat.zero_le _) (by omega)) hL2_CM_s)
          hL2_CM_s
      have hL2_C06_s : E.sys.actPos L₂ (cols' 0 6) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (by omega) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      have hL2_C00_s : E.sys.actPos L₂ (cols' 0 0) < s :=
        Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂ (hcol'0.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)) hL2_C0H_s) hL2_C0H_s
      let asg'' := asg_X.actBy L₂ (cols' 0 0)
      have hQ2_0 : E.sys.actPos Q₂ (cols' 0 0) = cols' (M + 1) 0 := hmapQ₂ 0 (by omega)
      have hasg''_eq : asg'' = (asg_X.extendTo (cols' (M + 1) 0)).actBy J₂ (cols' (M + 1) 0) := by
        dsimp [asg'', L₂]
        rw [← asg_X.actBy_comp hv_X J₂ Q₂ hL2_C00_s,
            asg_X.actBy_fix_eq_extendTo hv_X Q₂ hfixQ₂
              (by rw [hQ2_0]; exact hcol'_M1.entry_lt_s (Nat.zero_le H)),
            hQ2_0]
      have hψ_pos'' := evalCondTest_covariant E _ asg_X (cols' 0) hv_X hcol'0
        (Nat.le_trans hrkψP_r1 (by omega)) L₂
        (Nat.lt_of_le_of_lt
          (E.sys.act_lt_s_mono L₂
            (hcol'0.entry_le_of_le (Nat.le_trans hrkψP_r1 (by omega)) (Nat.le_refl H)) hL2_C0H_s)
          hL2_C0H_s)
        hψ_0
      have hpref'' : ∀ i : Nat, i ≤ (formulaSignTest false ψ).rk →
          cols'' 0 i = (E.sys.actCol J₂ (cols' (M + 1))) i := by
        intro i hi
        dsimp [cols'', L₂, RowActionSystem.actCol]
        rw [E.sys.act_comp J₂ Q₂, hmapQ₂ i (by omega)]
      have hψ_neg'' : EvalCondTest E H (formulaSignTest false ψ) asg'' (cols'' 0) :=
        hasg''_eq ▸ (evalCondTest_prefix_height E (formulaSignTest false ψ) _
          (by omega) (by omega) hpref'').mpr hψ_neg_at
      exact lemma6_2_no_both_signs e E ψ asg'' cols'' (by omega)
        (asg_X.validAtTime_actBy hv_X L₂ hL2_C00_s)
        (formulaReadQual_covariant E L₂ (by omega) hL2_C06_s ψ [] asg_X hq_X)
        hedges'' hH7 (Nat.le_trans hrkψP_r1 (by omega)) (by omega) hψ_pos'' hψ_neg''
    have hcol'_M1 : IsColumn s H (cols' (M + 1)) := h0'_M1.2.1
    have hid'_M1 : E.sys.actPos E.sys.idRow
        (cols' (M + 1) (formulaSignTest false (.exNum v ψ)).rk) < s := by
      rw [E.sys.act_id]; exact hcol'_M1.entry_lt_s hrkN
    have hv0_le_M1 : cols' 0 0 ≤ cols' (M + 1) 0 := by
      have := h0'_M1.1.entry_le_of_le (Nat.zero_le H) (Nat.le_refl H)
      have := h0'_M1.2.2.1; omega
    have hv'_M1 : (asg'.extendTo (cols' (M + 1) 0)).ValidAtTime (cols' (M + 1) 0) :=
      asg'.validAtTime_extendTo hv' hv0_le_M1
    apply hneg_M1 E.sys.idRow hid'_M1
    rw [(asg'.extendTo (cols' (M + 1) 0)).actBy_id hv'_M1, E.sys.actCol_id]
    have hbind_ext :
        ((asg'.extendTo (cols' (M + 1) 0)).bindLabel v (E.beta nWit (cols' (M + 1) 0))) =
          asg_X.extendTo (cols' (M + 1) 0) := by
      refine NameAssignment.ext_eq rfl (funext fun w => ?_)
      dsimp [asg_X, XWit, NameAssignment.bindLabel, NameAssignment.extendTo, TrialLevelEnv.extLabel]
      by_cases hw : w = v
      · subst hw
        simp only [↓reduceIte]
        exact (E.slot_beta nWit (cols' 0 0) (cols' (M + 1) 0) E.sys.idRow
          (by rw [E.sys.act_id]; exact hv0_le_M1)
          (hcol'_M1.entry_lt_s (Nat.zero_le H))).symm
      · simp [hw]
    refine ⟨nWit, Nat.lt_of_lt_of_le hen_0 hv0_le_M1, ?_, trivial⟩
    rw [hbind_ext]; exact hKψ_M1

/-!
## 8.2 Initial Pinned Names, Congruence `≃`, Quotient Model `\mathcal{H}` & `Sat_{\mathcal{H}}`
(`selection.tex`, lines 1627–1654)
-/

theorem cBotName_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedCellName θ params arityY cBotName :=
  ⟨0, List.mem_cons_self ..⟩

theorem cCritName_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedCellName θ params arityY cCritName :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem dCritName_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedCellName θ params arityY dCritName :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩

theorem zeroLblName_selected_bottom (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedBottomName θ params arityY zeroLblName :=
  ⟨0, List.mem_cons_self ..⟩

theorem badInputLblName_selected_bottom (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedBottomName θ params arityY badInputLblName :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩

theorem zeroLblName_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedLabelName θ params arityY zeroLblName :=
  ⟨0, List.mem_cons_self ..⟩

theorem badInputLblName_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedLabelName θ params arityY badInputLblName :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩

theorem cBot_isBottom_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedTest θ params arityY (.atomSign true (.cellIsBottom cBotName)) :=
  ⟨0, List.mem_cons_self ..⟩

theorem cCrit_lt_dCrit_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedTest θ params arityY (.atomSign true (.cellLt cCritName dCritName)) :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem zeroLbl_isZero_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedTest θ params arityY (.atomSign true (.isZero zeroLblName)) :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩

theorem cBot_self_pairing_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedCellPairing θ params arityY cBotName cBotName :=
  ⟨0, List.mem_cons_self ..⟩

theorem cCrit_dCrit_pairing_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedCellPairing θ params arityY cCritName dCritName :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩

theorem zeroLbl_self_pairing_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedLabelPairing θ params arityY zeroLblName zeroLblName :=
  ⟨0, List.mem_cons_self ..⟩

theorem badInputLbl_self_pairing_selected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    SelectedLabelPairing θ params arityY badInputLblName badInputLblName :=
  ⟨0, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩

/-- Helper deriving a selected test from a finite list of selected hypotheses in a 1-edge realization. -/
theorem selected_of_common_eval
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (cs ls bs : List Nat) (ts : List CondTest) (B : CondTest)
    (hcs : ∀ c ∈ cs, SelectedCellName θ params arityY c)
    (hls : ∀ x ∈ ls, SelectedLabelName θ params arityY x)
    (hbs : ∀ b ∈ bs, SelectedBottomName θ params arityY b)
    (hts : ∀ A ∈ ts, SelectedTest θ params arityY A)
    (himp : ∀ (s : Nat) (E : TrialLevelEnv s)
      (tr : FailingTrial E θ params arityY 2) (asg : NameAssignment E),
      7 ≤ tr.H →
      RealizesCond E tr
        { cellNames := cs, labelNames := ls, bottomNames := bs, tests := ts,
          cellPairings := [], labelPairings := [], records := [], pinsInit := true } asg →
      EvalCondTest E tr.H B (asg.extendTo (tr.cols 1 0)) (tr.cols 1)) :
    SelectedTest θ params arityY B :=
  selected_consequence_closed hsupply
    { cellNames := cs, labelNames := ls, bottomNames := bs, tests := ts,
      cellPairings := [], labelPairings := [], records := [], pinsInit := true }
    hcs hls hbs hts
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    B 1 7 (Nat.le_refl 1) himp

/-- Semantic equivalence of tests implies equivalence of `SelectedTest`. -/
theorem selectedTest_iff_of_eval_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {A B : CondTest}
    (heq : ∀ (s H : Nat) (E : TrialLevelEnv s) (asg : NameAssignment E) (T : Nat → Nat),
      EvalCondTest E H A asg T ↔ EvalCondTest E H B asg T) :
    SelectedTest θ params arityY A ↔ SelectedTest θ params arityY B := by
  have hdir : ∀ {X Y : CondTest},
      (∀ (s H : Nat) (E : TrialLevelEnv s) (asg : NameAssignment E) (T : Nat → Nat),
        EvalCondTest E H X asg T → EvalCondTest E H Y asg T) →
      SelectedTest θ params arityY X → SelectedTest θ params arityY Y := by
    intro X Y hXY hX
    refine selected_of_common_eval hsupply [] [] [] [X] Y
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun Z hZ => by simp only [List.mem_singleton] at hZ; subst hZ; exact hX)
      ?_
    intro s E tr asg _ hr
    obtain ⟨hrk, hev⟩ := hr.2.2.2.2.2.1 X (List.mem_singleton.mpr rfl)
    exact hXY s tr.H E _ _ (evalCondTest_edge E X asg hr.1 hrk (tr.edges 0 (by decide)) hev)
  exact ⟨hdir (fun s H E asg T => (heq s H E asg T).mp),
         hdir (fun s H E asg T => (heq s H E asg T).mpr)⟩

theorem selectedTest_substFree_comp
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (A : CondTest) (σc₁ σl₁ σc₂ σl₂ : Nat → Nat) :
    SelectedTest θ params arityY ((A.substFree σc₁ σl₁).substFree σc₂ σl₂) ↔
      SelectedTest θ params arityY
        (A.substFree (fun u => σc₂ (σc₁ u)) (fun u => σl₂ (σl₁ u))) :=
  selectedTest_iff_of_eval_iff hsupply (fun _ H E asg T => by
    rw [evalCondTest_substFree E (A.substFree σc₁ σl₁) σc₂ σl₂ asg T,
        evalCondTest_substFree E A σc₁ σl₁ (asg.compVars σc₂ σl₂) T,
        evalCondTest_substFree E A (fun u => σc₂ (σc₁ u)) (fun u => σl₂ (σl₁ u)) asg T]
    exact Iff.rfl)

theorem selectedTest_substFree_agree
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (A : CondTest) {σc₁ σl₁ σc₂ σl₂ : Nat → Nat}
    (hc : ∀ u : Nat, u ≤ A.maxVar → σc₁ u = σc₂ u)
    (hl : ∀ u : Nat, u ≤ A.maxVar → σl₁ u = σl₂ u) :
    SelectedTest θ params arityY (A.substFree σc₁ σl₁) ↔
      SelectedTest θ params arityY (A.substFree σc₂ σl₂) :=
  selectedTest_iff_of_eval_iff hsupply (fun _ H E asg T => by
    rw [evalCondTest_substFree, evalCondTest_substFree]
    refine evalCondTest_agree_below E A (N := A.maxVar + 1) (Nat.lt_succ_self _) ?_ T
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · dsimp [NameAssignment.compVars]; rw [hc u (by omega)]
    · dsimp [NameAssignment.compVars]; rw [hl u (by omega)])

/-- Cell congruence (`line 1629`): `c₁ ≃_cell c₂` iff `\Vdash (c₁ = c₂)`. -/
def CellCongr (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (c₁ c₂ : Nat) : Prop :=
  SelectedTest θ params arityY (.atomSign true (.cellEq c₁ c₂))

theorem cellCongr_refl {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) (c : Nat) :
    CellCongr θ params arityY c c :=
  selected_of_common_eval hsupply [] [] [] [] (.atomSign true (.cellEq c c))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ _ _ _ _ _ => rfl)

theorem cellCongr_symm {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {c₁ c₂ : Nat}
    (h : CellCongr θ params arityY c₁ c₂) : CellCongr θ params arityY c₂ c₁ :=
  selected_of_common_eval hsupply [] [] [] [.atomSign true (.cellEq c₁ c₂)]
    (.atomSign true (.cellEq c₂ c₁))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact h)
    (fun _ _ _ _ _ hr => (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2.symm)

theorem cellCongr_trans {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {c₁ c₂ c₃ : Nat}
    (h12 : CellCongr θ params arityY c₁ c₂) (h23 : CellCongr θ params arityY c₂ c₃) :
    CellCongr θ params arityY c₁ c₃ :=
  selected_of_common_eval hsupply [] [] []
    [.atomSign true (.cellEq c₁ c₂), .atomSign true (.cellEq c₂ c₃)]
    (.atomSign true (.cellEq c₁ c₃))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hm => by
      rcases List.mem_cons.mp hm with rfl | h1
      · exact h12
      · simp only [List.mem_singleton] at h1; subst h1; exact h23)
    (fun _ _ _ _ _ hr =>
      let e12 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      let e23 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
      e12.trans e23)

theorem label_cell_unique {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x c₁ c₂ : Nat}
    (h1 : SelectedTest θ params arityY (.atomSign true (.labelHasCell x c₁)))
    (h2 : SelectedTest θ params arityY (.atomSign true (.labelHasCell x c₂))) :
    CellCongr θ params arityY c₁ c₂ :=
  selected_of_common_eval hsupply [] [] []
    [.atomSign true (.labelHasCell x c₁), .atomSign true (.labelHasCell x c₂)]
    (.atomSign true (.cellEq c₁ c₂))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hm => by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact h1
      · simp only [List.mem_singleton] at ht; subst ht; exact h2)
    (fun _ _ _ _ _ hr =>
      let e1 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      let e2 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
      e1.symm.trans e2)

/-- Label congruence `x ≃ y` (`lines 1630–1638`):
    equal cells, numerical equality if bottom, and 3-place `R`-interchangeability. -/
def LabelCongr (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (x y : Nat) : Prop :=
  (∀ c : Nat, SelectedCellName θ params arityY c →
    (SelectedTest θ params arityY (.atomSign true (.labelHasCell x c)) ↔
     SelectedTest θ params arityY (.atomSign true (.labelHasCell y c)))) ∧
  (∀ c : Nat, SelectedCellName θ params arityY c →
    SelectedTest θ params arityY (.atomSign true (.labelHasCell x c)) →
    SelectedTest θ params arityY (.atomSign true (.cellIsBottom c)) →
    SelectedTest θ params arityY (.atomSign true (.numEq x y))) ∧
  (∀ a b : Nat,
    SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
    (SelectedTest θ params arityY (.atomSign true (.readAtom x a b)) ↔
     SelectedTest θ params arityY (.atomSign true (.readAtom y a b)))) ∧
  (∀ a b : Nat,
    SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
    (SelectedTest θ params arityY (.atomSign true (.readAtom a x b)) ↔
     SelectedTest θ params arityY (.atomSign true (.readAtom a y b)))) ∧
  (∀ a b : Nat,
    SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
    (SelectedTest θ params arityY (.atomSign true (.readAtom a b x)) ↔
     SelectedTest θ params arityY (.atomSign true (.readAtom a b y))))

theorem labelCongr_refl {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x : Nat} :
    LabelCongr θ params arityY x x := by
  refine ⟨fun _ _ => Iff.rfl, fun c _ hxc hbot => ?_, fun _ _ _ _ => Iff.rfl,
          fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  refine selected_of_common_eval hsupply [] [] []
    [.atomSign true (.labelHasCell x c), .atomSign true (.cellIsBottom c)]
    (.atomSign true (.numEq x x))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hm => by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact hxc
      · simp only [List.mem_singleton] at ht; subst ht; exact hbot)
    ?_
  intro s E tr asg _ hr
  have h1 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
  have h2 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
  have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 (by decide)
  have hT1_s : tr.cols 1 0 < s := hcol1.entry_lt_s (Nat.zero_le tr.H)
  have h0_le_1 : tr.cols 0 0 ≤ tr.cols 1 0 := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide)
  let X1 := (asg.extendTo (tr.cols 1 0)).labelVal x
  have hcX1 : E.labelCell X1 = .bottom := by
    dsimp [X1, NameAssignment.extendTo, TrialLevelEnv.extLabel]
    rw [E.slot_cell _ _ _ (by rw [E.sys.act_id, hr.1.2 x]; exact h0_le_1) hT1_s,
        E.sys.actCell_id]
    dsimp [EvalCondTest, EvalAtomSign] at h1 h2
    exact h1.trans h2
  have htX1 : E.labelTime X1 = tr.cols 1 0 := E.slot_time _ _ _
  obtain ⟨n, hen, hX1_eq⟩ := E.bottom_is_beta X1 hcX1 (by rw [htX1]; exact hT1_s)
  dsimp [EvalCondTest, EvalAtomSign]
  change (match E.bottomNumOf? X1, E.bottomNumOf? X1 with
    | some m, some k => m = k
    | _, _ => False)
  rw [htX1] at hen hX1_eq
  rw [hX1_eq, E.bottomNumOf?_beta n (tr.cols 1 0) hT1_s hen]

theorem numEq_symm_selected {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x y : Nat}
    (h : SelectedTest θ params arityY (.atomSign true (.numEq x y))) :
    SelectedTest θ params arityY (.atomSign true (.numEq y x)) :=
  selected_of_common_eval hsupply [] [] [] [.atomSign true (.numEq x y)]
    (.atomSign true (.numEq y x))
    (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact h)
    (fun _ E tr asg _ hr => by
      have h1 := evalCondTest_edge E (.atomSign true (.numEq x y)) asg hr.1 (Nat.zero_le _)
        (tr.edges 0 (by decide)) (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
      dsimp [EvalCondTest, EvalAtomSign] at h1 ⊢
      cases hx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal x) <;>
        cases hy : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal y) <;>
        rw [hx, hy] at h1 <;> simp at h1 ⊢ <;> exact h1.symm)

theorem numEq_trans_selected {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x y z : Nat}
    (hxy : SelectedTest θ params arityY (.atomSign true (.numEq x y)))
    (hyz : SelectedTest θ params arityY (.atomSign true (.numEq y z))) :
    SelectedTest θ params arityY (.atomSign true (.numEq x z)) :=
  selected_of_common_eval hsupply [] [] []
    [.atomSign true (.numEq x y), .atomSign true (.numEq y z)]
    (.atomSign true (.numEq x z))
    (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact hxy
      · simp only [List.mem_singleton] at ht; subst ht; exact hyz)
    (fun _ E tr asg _ hr => by
      have h1 := evalCondTest_edge E (.atomSign true (.numEq x y)) asg hr.1 (Nat.zero_le _)
        (tr.edges 0 (by decide)) (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      have h2 := evalCondTest_edge E (.atomSign true (.numEq y z)) asg hr.1 (Nat.zero_le _)
        (tr.edges 0 (by decide))
        (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
      dsimp [EvalCondTest, EvalAtomSign] at h1 h2 ⊢
      cases hx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal x) <;>
        cases hy : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal y) <;>
        cases hz : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal z) <;>
        rw [hx, hy] at h1 <;> rw [hy, hz] at h2 <;> simp at h1 h2 ⊢ <;> omega)

theorem labelCongr_symm {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x y : Nat}
    (h : LabelCongr θ params arityY x y) : LabelCongr θ params arityY y x :=
  ⟨fun c hc => (h.1 c hc).symm,
   fun c hc hyc hbot => numEq_symm_selected hsupply (h.2.1 c hc ((h.1 c hc).mpr hyc) hbot),
   fun a b ha hb => (h.2.2.1 a b ha hb).symm,
   fun a b ha hb => (h.2.2.2.1 a b ha hb).symm,
   fun a b ha hb => (h.2.2.2.2 a b ha hb).symm⟩

theorem labelCongr_trans {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x y z : Nat}
    (hxy : LabelCongr θ params arityY x y) (hyz : LabelCongr θ params arityY y z) :
    LabelCongr θ params arityY x z :=
  ⟨fun c hc => (hxy.1 c hc).trans (hyz.1 c hc),
   fun c hc hxc hbot =>
     numEq_trans_selected hsupply
       (hxy.2.1 c hc hxc hbot)
       (hyz.2.1 c hc ((hxy.1 c hc).mp hxc) hbot),
   fun a b ha hb => (hxy.2.2.1 a b ha hb).trans (hyz.2.2.1 a b ha hb),
   fun a b ha hb => (hxy.2.2.2.1 a b ha hb).trans (hyz.2.2.2.1 a b ha hb),
   fun a b ha hb => (hxy.2.2.2.2 a b ha hb).trans (hyz.2.2.2.2 a b ha hb)⟩

theorem congr_equiv {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    Equivalence (CellCongr θ params arityY) ∧
    Equivalence (LabelCongr θ params arityY) :=
  ⟨{ refl := cellCongr_refl hsupply
     symm := cellCongr_symm hsupply
     trans := cellCongr_trans hsupply },
   { refl := fun _ => labelCongr_refl hsupply
     symm := labelCongr_symm hsupply
     trans := labelCongr_trans hsupply }⟩

theorem same_bottom_labelVal_of_numEq {s : Nat} (E : TrialLevelEnv s) {H : Nat}
    {asg : NameAssignment E} {T : Nat → Nat} {x y : Nat}
    (hv : asg.ValidAtTime (T 0)) (hT0_s : T 0 < s)
    (heq : EvalCondTest E H (.atomSign true (.numEq x y)) asg T) :
    asg.labelVal x = asg.labelVal y := by
  dsimp [EvalCondTest, EvalAtomSign] at heq
  cases hbx : E.bottomNumOf? (asg.labelVal x) with
  | none => rw [hbx] at heq; exact False.elim heq
  | some m =>
    cases hby : E.bottomNumOf? (asg.labelVal y) with
    | none => rw [hbx, hby] at heq; exact False.elim heq
    | some n =>
      rw [hbx, hby] at heq
      dsimp at heq
      subst heq
      have hcx : E.labelCell (asg.labelVal x) = .bottom := by
        unfold TrialLevelEnv.bottomNumOf? at hbx
        split at hbx
        · next h => exact h.1
        · cases hbx
      have hcy : E.labelCell (asg.labelVal y) = .bottom := by
        unfold TrialLevelEnv.bottomNumOf? at hby
        split at hby
        · next h => exact h.1
        · cases hby
      obtain ⟨mx, hemx, hxeq⟩ := E.bottom_is_beta (asg.labelVal x) hcx (by rw [hv.2 x]; exact hT0_s)
      obtain ⟨my, hemy, hyeq⟩ := E.bottom_is_beta (asg.labelVal y) hcy (by rw [hv.2 y]; exact hT0_s)
      rw [hv.2 x] at hemx hxeq
      rw [hv.2 y] at hemy hyeq
      rw [hxeq, E.bottomNumOf?_beta mx (T 0) hT0_s hemx] at hbx
      rw [hyeq, E.bottomNumOf?_beta my (T 0) hT0_s hemy] at hby
      injection hbx with emx
      injection hby with emy
      rw [hxeq, hyeq, emx, emy]

/-- Equal bottom values already imply full `LabelCongr` (`lines 1639–1641`). -/
theorem labelCongr_of_numEq {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x y : Nat}
    (hx : SelectedLabelName θ params arityY x)
    (hy : SelectedLabelName θ params arityY y)
    (hnum : SelectedTest θ params arityY (.atomSign true (.numEq x y))) :
    LabelCongr θ params arityY x y := by
  have hread_swap : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Nat),
      SelectedLabelName θ params arityY a₁ → SelectedLabelName θ params arityY b₁ →
      SelectedLabelName θ params arityY c₁ →
      SelectedLabelName θ params arityY a₂ → SelectedLabelName θ params arityY b₂ →
      SelectedLabelName θ params arityY c₂ →
      (∀ (s : Nat) (E : TrialLevelEnv s) (H : Nat) (asg : NameAssignment E) (T : Nat → Nat),
        asg.ValidAtTime (T 0) → T 0 < s →
        EvalCondTest E H (.atomSign true (.numEq x y)) asg T →
        asg.labelVal a₁ = asg.labelVal a₂ ∧
        asg.labelVal b₁ = asg.labelVal b₂ ∧
        asg.labelVal c₁ = asg.labelVal c₂) →
      SelectedTest θ params arityY (.atomSign true (.readAtom a₁ b₁ c₁)) →
      SelectedTest θ params arityY (.atomSign true (.readAtom a₂ b₂ c₂)) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha1 hb1 hc1 ha2 hb2 hc2 heqF hr1
    refine selected_of_common_eval hsupply [] [x, y, a₁, b₁, c₁, a₂, b₂, c₂] []
      [.atomSign true (.numEq x y), .atomSign true (.readAtom a₁ b₁ c₁)]
      (.atomSign true (.readAtom a₂ b₂ c₂))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun w hm => by
        rcases List.mem_cons.mp hm with rfl | h1
        · exact hx
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hy
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact ha1
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hb1
              · rcases List.mem_cons.mp h4 with rfl | h5
                · exact hc1
                · rcases List.mem_cons.mp h5 with rfl | h6
                  · exact ha2
                  · rcases List.mem_cons.mp h6 with rfl | h7
                    · exact hb2
                    · simp only [List.mem_singleton] at h7; subst h7; exact hc2)
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => by
        rcases List.mem_cons.mp hm with rfl | ht
        · exact hnum
        · simp only [List.mem_singleton] at ht; subst ht; exact hr1)
      ?_
    intro s E tr asg _ hr
    have h01 := tr.edges 0 (by decide)
    have hnum1 := evalCondTest_edge E (.atomSign true (.numEq x y)) asg hr.1 (Nat.zero_le _)
      h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
    have hrd1 := evalCondTest_edge E (.atomSign true (.readAtom a₁ b₁ c₁)) asg hr.1
      (by have := tr.hH6; dsimp [CondTest.rk, maxTestRankList.CondTest.rankAux, AuxAtom.rank]; omega)
      h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
    have hv1 : (asg.extendTo (tr.cols 1 0)).ValidAtTime (tr.cols 1 0) :=
      asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
    have hT1_s : tr.cols 1 0 < s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
    obtain ⟨ea, eb, ec⟩ := heqF s E tr.H _ (tr.cols 1) hv1 hT1_s hnum1
    dsimp [EvalCondTest, EvalAtomSign] at hrd1 ⊢
    rwa [← ea, ← eb, ← ec]
  refine ⟨fun c _ => ⟨fun hxc => ?_, fun hyc => ?_⟩,
          fun _ _ _ _ => hnum,
          fun a b ha hb => ⟨?_, ?_⟩,
          fun a b ha hb => ⟨?_, ?_⟩,
          fun a b ha hb => ⟨?_, ?_⟩⟩
  · refine selected_of_common_eval hsupply [] [] []
      [.atomSign true (.numEq x y), .atomSign true (.labelHasCell x c)]
      (.atomSign true (.labelHasCell y c))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => by
        rcases List.mem_cons.mp hm with rfl | ht
        · exact hnum
        · simp only [List.mem_singleton] at ht; subst ht; exact hxc) ?_
    intro s E tr asg _ hr
    have h01 := tr.edges 0 (by decide)
    have hn1 := evalCondTest_edge E (.atomSign true (.numEq x y)) asg hr.1 (Nat.zero_le _) h01
      (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
    have hc1 := evalCondTest_edge E (.atomSign true (.labelHasCell x c)) asg hr.1 (Nat.zero_le _) h01
      (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
    have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
    have heq := same_bottom_labelVal_of_numEq E hv1 (h01.2.1.entry_lt_s (Nat.zero_le tr.H)) hn1
    dsimp [EvalCondTest, EvalAtomSign] at hc1 ⊢; rwa [← heq]
  · refine selected_of_common_eval hsupply [] [] []
      [.atomSign true (.numEq x y), .atomSign true (.labelHasCell y c)]
      (.atomSign true (.labelHasCell x c))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => False.elim (List.not_mem_nil hm))
      (fun _ hm => by
        rcases List.mem_cons.mp hm with rfl | ht
        · exact hnum
        · simp only [List.mem_singleton] at ht; subst ht; exact hyc) ?_
    intro s E tr asg _ hr
    have h01 := tr.edges 0 (by decide)
    have hn1 := evalCondTest_edge E (.atomSign true (.numEq x y)) asg hr.1 (Nat.zero_le _) h01
      (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
    have hc1 := evalCondTest_edge E (.atomSign true (.labelHasCell y c)) asg hr.1 (Nat.zero_le _) h01
      (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
    have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
    have heq := same_bottom_labelVal_of_numEq E hv1 (h01.2.1.entry_lt_s (Nat.zero_le tr.H)) hn1
    dsimp [EvalCondTest, EvalAtomSign] at hc1 ⊢; rwa [heq]
  · exact hread_swap x a b y a b hx ha hb hy ha hb
      (fun _ E _ _ _ hv hT hn => ⟨same_bottom_labelVal_of_numEq E hv hT hn, rfl, rfl⟩)
  · exact hread_swap y a b x a b hy ha hb hx ha hb
      (fun _ E _ _ _ hv hT hn => ⟨(same_bottom_labelVal_of_numEq E hv hT hn).symm, rfl, rfl⟩)
  · exact hread_swap a x b a y b ha hx hb ha hy hb
      (fun _ E _ _ _ hv hT hn => ⟨rfl, same_bottom_labelVal_of_numEq E hv hT hn, rfl⟩)
  · exact hread_swap a y b a x b ha hy hb ha hx hb
      (fun _ E _ _ _ hv hT hn => ⟨rfl, (same_bottom_labelVal_of_numEq E hv hT hn).symm, rfl⟩)
  · exact hread_swap a b x a b y ha hb hx ha hb hy
      (fun _ E _ _ _ hv hT hn => ⟨rfl, rfl, same_bottom_labelVal_of_numEq E hv hT hn⟩)
  · exact hread_swap a b y a b x ha hb hy ha hb hx
      (fun _ E _ _ _ hv hT hn => ⟨rfl, rfl, (same_bottom_labelVal_of_numEq E hv hT hn).symm⟩)

/-- Satisfaction predicate `SatH` on the interpreted language (`lines 1643–1653`). -/
def IsSelectedAssignment (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (σc σl : Nat → Nat) : Prop :=
  (∀ v : Nat, SelectedCellName θ params arityY (σc v)) ∧
  (∀ v : Nat, SelectedLabelName θ params arityY (σl v))

def SatH (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (φ : AuxFormula) (σc σl : Nat → Nat) : Prop :=
  SelectedTest θ params arityY (formulaSignTest true (φ.substFree σc σl))

theorem formulaReadSelected_substFree_of_all
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} :
    ∀ (φ : AuxFormula) (bL : List Nat) (σc σl : Nat → Nat),
      (∀ u : Nat, σl u ∈ bL ∨ SelectedLabelName θ params arityY (σl u)) →
      FormulaReadSelected θ params arityY bL (φ.substFree σc σl)
  | .atom at_, bL, σc, σl, hσ => by
    cases at_ with
    | readAtom z x y =>
      dsimp [AuxFormula.substFree, AuxAtom.substVars, FormulaReadSelected]
      exact ⟨hσ z, hσ x, hσ y⟩
    | _ => trivial
  | .neg ψ, bL, σc, σl, hσ =>
    formulaReadSelected_substFree_of_all ψ bL σc σl hσ
  | .conj ψ₁ ψ₂, bL, σc, σl, hσ =>
    ⟨formulaReadSelected_substFree_of_all ψ₁ bL σc σl hσ,
     formulaReadSelected_substFree_of_all ψ₂ bL σc σl hσ⟩
  | .exCell _ ψ, bL, σc, σl, hσ => by
    dsimp [AuxFormula.substFree, FormulaReadSelected]
    exact formulaReadSelected_substFree_of_all ψ bL _ σl hσ
  | .exLabel v ψ, bL, σc, σl, hσ => by
    dsimp [AuxFormula.substFree, FormulaReadSelected]
    refine formulaReadSelected_substFree_of_all ψ _ σc _ (fun u => ?_)
    dsimp [updateVarMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases hσ u with hm | hs
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr hs
  | .exNum v ψ, bL, σc, σl, hσ => by
    dsimp [AuxFormula.substFree, FormulaReadSelected]
    refine formulaReadSelected_substFree_of_all ψ _ σc _ (fun u => ?_)
    dsimp [updateVarMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases hσ u with hm | hs
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr hs

theorem satH_atom_iff (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (at_ : AuxAtom) (σc σl : Nat → Nat) :
    SatH θ params arityY (.atom at_) σc σl ↔
      SelectedTest θ params arityY (.atomSign true (at_.substVars σc σl)) :=
  Iff.rfl

theorem satH_neg_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (ψ : AuxFormula) {σc σl : Nat → Nat}
    (hsel : ∀ u : Nat, SelectedLabelName θ params arityY (σl u)) :
    SatH θ params arityY (.neg ψ) σc σl ↔ ¬ SatH θ params arityY ψ σc σl :=
  selected_pos_neg_iff hsupply
    (formulaReadSelected_substFree_of_all ψ [] σc σl (fun u => Or.inr (hsel u)))

theorem satH_conj_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (ψ₁ ψ₂ : AuxFormula) (σc σl : Nat → Nat) :
    SatH θ params arityY (.conj ψ₁ ψ₂) σc σl ↔
      (SatH θ params arityY ψ₁ σc σl ∧ SatH θ params arityY ψ₂ σc σl) :=
  selected_pos_conj_iff hsupply (ψ₁.substFree σc σl) (ψ₂.substFree σc σl)

theorem satH_exCell_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (ψ : AuxFormula) (σc σl : Nat → Nat) :
    SatH θ params arityY (.exCell v ψ) σc σl ↔
      ∃ c : Nat, SelectedCellName θ params arityY c ∧
        SatH θ params arityY ψ (updateVarMap σc v c) σl := by
  dsimp [SatH, AuxFormula.substFree]
  rw [selected_pos_exCell_iff hsupply]
  let v' := 1 + max (max v ψ.maxVar) (maxImgBelow σc (max v ψ.maxVar))
  have hv'_gt : ∀ u : Nat, u ≤ ψ.maxVar → u ≠ v → σc u ≠ v' := by
    intro u hu _
    have hle : u ≤ max v ψ.maxVar := Nat.le_trans hu (Nat.le_max_right v ψ.maxVar)
    have himg : σc u ≤ maxImgBelow σc (max v ψ.maxVar) := le_maxImgBelow σc hle
    have hmx : maxImgBelow σc (max v ψ.maxVar) ≤
        max (max v ψ.maxVar) (maxImgBelow σc (max v ψ.maxVar)) := Nat.le_max_right _ _
    dsimp [v']; omega
  constructor
  · intro ⟨c, hc, h1⟩
    refine ⟨c, hc, ?_⟩
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree,
        selectedTest_substFree_comp hsupply] at h1
    rw [← formulaSignTest_substFree]
    exact (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun u hu => by
        rw [formulaSignTest_maxVar_eq] at hu
        dsimp [updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne := hv'_gt u hu huv
          dsimp [v'] at hne
          simp only [huv, hne, ↓reduceIte])
      (fun _ _ => rfl)).mp h1
  · intro ⟨c, hc, h1⟩
    refine ⟨c, hc, ?_⟩
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree,
        selectedTest_substFree_comp hsupply]
    rw [← formulaSignTest_substFree] at h1
    exact (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun u hu => by
        rw [formulaSignTest_maxVar_eq] at hu
        dsimp [updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne := hv'_gt u hu huv
          dsimp [v'] at hne
          simp only [huv, hne, ↓reduceIte])
      (fun _ _ => rfl)).mpr h1

theorem satH_exLabel_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (ψ : AuxFormula) (σc σl : Nat → Nat) :
    SatH θ params arityY (.exLabel v ψ) σc σl ↔
      ∃ x : Nat, SelectedLabelName θ params arityY x ∧
        SatH θ params arityY ψ σc (updateVarMap σl v x) := by
  dsimp [SatH, AuxFormula.substFree]
  rw [selected_pos_exLabel_iff hsupply]
  let v' := 1 + max (max v ψ.maxVar) (maxImgBelow σl (max v ψ.maxVar))
  have hv'_gt : ∀ u : Nat, u ≤ ψ.maxVar → u ≠ v → σl u ≠ v' := by
    intro u hu _
    have hle : u ≤ max v ψ.maxVar := Nat.le_trans hu (Nat.le_max_right v ψ.maxVar)
    have himg : σl u ≤ maxImgBelow σl (max v ψ.maxVar) := le_maxImgBelow σl hle
    have hmx : maxImgBelow σl (max v ψ.maxVar) ≤
        max (max v ψ.maxVar) (maxImgBelow σl (max v ψ.maxVar)) := Nat.le_max_right _ _
    dsimp [v']; omega
  constructor
  · intro ⟨x, hx, h1⟩
    refine ⟨x, hx, ?_⟩
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree, selectedTest_substFree_comp hsupply] at h1
    rw [← formulaSignTest_substFree]
    exact (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun _ _ => rfl)
      (fun u hu => by
        rw [formulaSignTest_maxVar_eq] at hu
        dsimp [updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne := hv'_gt u hu huv
          dsimp [v'] at hne
          simp only [huv, hne, ↓reduceIte])).mp h1
  · intro ⟨x, hx, h1⟩
    refine ⟨x, hx, ?_⟩
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree, selectedTest_substFree_comp hsupply]
    rw [← formulaSignTest_substFree] at h1
    exact (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun _ _ => rfl)
      (fun u hu => by
        rw [formulaSignTest_maxVar_eq] at hu
        dsimp [updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne := hv'_gt u hu huv
          dsimp [v'] at hne
          simp only [huv, hne, ↓reduceIte])).mpr h1

theorem satH_exNum_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (ψ : AuxFormula) (σc σl : Nat → Nat) :
    SatH θ params arityY (.exNum v ψ) σc σl ↔
      ∃ b : Nat, SelectedBottomName θ params arityY b ∧
        SatH θ params arityY ψ σc (updateVarMap σl v b) := by
  dsimp [SatH, AuxFormula.substFree]
  rw [selected_pos_exNum_iff hsupply]
  let v' := 1 + max (max v ψ.maxVar) (maxImgBelow σl (max v ψ.maxVar))
  have hv'_gt : ∀ u : Nat, u ≤ ψ.maxVar → u ≠ v → σl u ≠ v' := by
    intro u hu _
    have hle : u ≤ max v ψ.maxVar := Nat.le_trans hu (Nat.le_max_right v ψ.maxVar)
    have himg : σl u ≤ maxImgBelow σl (max v ψ.maxVar) := le_maxImgBelow σl hle
    have hmx : maxImgBelow σl (max v ψ.maxVar) ≤
        max (max v ψ.maxVar) (maxImgBelow σl (max v ψ.maxVar)) := Nat.le_max_right _ _
    dsimp [v']; omega
  constructor
  · intro ⟨b, hb, h1⟩
    refine ⟨b, hb, ?_⟩
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree, selectedTest_substFree_comp hsupply] at h1
    rw [← formulaSignTest_substFree]
    exact (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun _ _ => rfl)
      (fun u hu => by
        rw [formulaSignTest_maxVar_eq] at hu
        dsimp [updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne := hv'_gt u hu huv
          dsimp [v'] at hne
          simp only [huv, hne, ↓reduceIte])).mp h1
  · intro ⟨b, hb, h1⟩
    refine ⟨b, hb, ?_⟩
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree, selectedTest_substFree_comp hsupply]
    rw [← formulaSignTest_substFree] at h1
    exact (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun _ _ => rfl)
      (fun u hu => by
        rw [formulaSignTest_maxVar_eq] at hu
        dsimp [updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne := hv'_gt u hu huv
          dsimp [v'] at hne
          simp only [huv, hne, ↓reduceIte])).mpr h1

theorem satH_substFree_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ : AuxFormula) (τc τl σc σl : Nat → Nat) :
    SatH θ params arityY (φ.substFree τc τl) σc σl ↔
      SatH θ params arityY φ (fun u => σc (τc u)) (fun u => σl (τl u)) := by
  dsimp [SatH]
  rw [← formulaSignTest_substFree, ← formulaSignTest_substFree,
      ← formulaSignTest_substFree]
  exact selectedTest_substFree_comp hsupply (formulaSignTest true φ) τc τl σc σl

/-- Auxiliary formula constructors for `→`, `↔`, `∀_cell`, `∀_label`. -/
def impAux (φ₁ φ₂ : AuxFormula) : AuxFormula :=
  .neg (.conj φ₁ (.neg φ₂))

def iffAux (φ₁ φ₂ : AuxFormula) : AuxFormula :=
  .conj (impAux φ₁ φ₂) (impAux φ₂ φ₁)

def allCellAux (v : Nat) (φ : AuxFormula) : AuxFormula :=
  .neg (.exCell v (.neg φ))

def allLabelAux (v : Nat) (φ : AuxFormula) : AuxFormula :=
  .neg (.exLabel v (.neg φ))

theorem satH_impAux_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ₁ φ₂ : AuxFormula) {σc σl : Nat → Nat}
    (hsel : ∀ u : Nat, SelectedLabelName θ params arityY (σl u)) :
    SatH θ params arityY (impAux φ₁ φ₂) σc σl ↔
      (SatH θ params arityY φ₁ σc σl → SatH θ params arityY φ₂ σc σl) := by
  dsimp [impAux]
  rw [satH_neg_iff hsupply _ hsel, satH_conj_iff hsupply, satH_neg_iff hsupply _ hsel]
  exact ⟨fun h hp1 => Classical.byContradiction (fun hnp2 => h ⟨hp1, hnp2⟩),
         fun h ⟨hp1, hnp2⟩ => hnp2 (h hp1)⟩

theorem satH_iffAux_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ₁ φ₂ : AuxFormula) {σc σl : Nat → Nat}
    (hsel : ∀ u : Nat, SelectedLabelName θ params arityY (σl u)) :
    SatH θ params arityY (iffAux φ₁ φ₂) σc σl ↔
      (SatH θ params arityY φ₁ σc σl ↔ SatH θ params arityY φ₂ σc σl) := by
  dsimp [iffAux]
  rw [satH_conj_iff hsupply, satH_impAux_iff hsupply _ _ hsel, satH_impAux_iff hsupply _ _ hsel]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem satH_allCellAux_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (φ : AuxFormula) {σc σl : Nat → Nat}
    (hsel : ∀ u : Nat, SelectedLabelName θ params arityY (σl u)) :
    SatH θ params arityY (allCellAux v φ) σc σl ↔
      (∀ c : Nat, SelectedCellName θ params arityY c →
        SatH θ params arityY φ (updateVarMap σc v c) σl) := by
  dsimp [allCellAux]
  rw [satH_neg_iff hsupply _ hsel, satH_exCell_iff hsupply]
  constructor
  · intro hno c hc
    exact Classical.byContradiction (fun hn =>
      hno ⟨c, hc, (satH_neg_iff hsupply φ hsel).mpr hn⟩)
  · intro hall ⟨c, hc, hneg⟩
    exact ((satH_neg_iff hsupply φ hsel).mp hneg) (hall c hc)

theorem satH_allLabelAux_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (φ : AuxFormula) {σc σl : Nat → Nat}
    (hsel : ∀ u : Nat, SelectedLabelName θ params arityY (σl u)) :
    SatH θ params arityY (allLabelAux v φ) σc σl ↔
      (∀ x : Nat, SelectedLabelName θ params arityY x →
        SatH θ params arityY φ σc (updateVarMap σl v x)) := by
  dsimp [allLabelAux]
  rw [satH_neg_iff hsupply _ hsel, satH_exLabel_iff hsupply]
  have hsel_upd : ∀ {x : Nat}, SelectedLabelName θ params arityY x →
      ∀ u : Nat, SelectedLabelName θ params arityY (updateVarMap σl v x u) := by
    intro x hx u
    dsimp [updateVarMap]
    by_cases huv : u = v <;> simp [huv, hx, hsel u]
  constructor
  · intro hno x hx
    exact Classical.byContradiction (fun hn =>
      hno ⟨x, hx, (satH_neg_iff hsupply φ (hsel_upd hx)).mpr hn⟩)
  · intro hall ⟨x, hx, hneg⟩
    exact ((satH_neg_iff hsupply φ (hsel_upd hx)).mp hneg) (hall x hx)

/-- Explicit `AuxFormula` expressing `u ≃ x₀` with placeholder `u := x₀ + 1` and bound
    variables `v₁ := x₀ + 2`, `v₂ := x₀ + 3` (`lines 1637 & 1676–1677`). -/
def congrToFixedFormula (x₀ : Nat) : AuxFormula :=
  let u := x₀ + 1
  let v₁ := x₀ + 2
  let v₂ := x₀ + 3
  let eqCells := allCellAux v₁ (iffAux (.atom (.labelHasCell u v₁)) (.atom (.labelHasCell x₀ v₁)))
  let botNum := allCellAux v₁
    (impAux (.conj (.atom (.labelHasCell u v₁)) (.atom (.cellIsBottom v₁))) (.atom (.numEq u x₀)))
  let r1 := allLabelAux v₁ (allLabelAux v₂
    (iffAux (.atom (.readAtom u v₁ v₂)) (.atom (.readAtom x₀ v₁ v₂))))
  let r2 := allLabelAux v₁ (allLabelAux v₂
    (iffAux (.atom (.readAtom v₁ u v₂)) (.atom (.readAtom v₁ x₀ v₂))))
  let r3 := allLabelAux v₁ (allLabelAux v₂
    (iffAux (.atom (.readAtom v₁ v₂ u)) (.atom (.readAtom v₁ v₂ x₀))))
  .conj eqCells (.conj botNum (.conj r1 (.conj r2 r3)))

theorem congrToFixedFormula_readQual
    {s H : Nat} (E : TrialLevelEnv s) (asg : NameAssignment E) (T : Nat → Nat)
    (x₀ : Nat)
    (hx₀ : E.labelTime (asg.labelVal x₀) = T 0 ∧ E.fullQual H (asg.labelVal x₀) T)
    (hu : E.labelTime (asg.labelVal (x₀ + 1)) = T 0 ∧ E.fullQual H (asg.labelVal (x₀ + 1)) T) :
    FormulaReadQual E H asg T [] (congrToFixedFormula x₀) := by
  have hv1_in : (x₀ + 2) ∈ [x₀ + 3, x₀ + 2] :=
    List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  have hv2_in : (x₀ + 3) ∈ [x₀ + 3, x₀ + 2] := List.mem_cons_self ..
  dsimp [congrToFixedFormula, allCellAux, allLabelAux, iffAux, impAux, FormulaReadQual]
  refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
          ⟨⟨trivial, trivial⟩, trivial⟩,
          ⟨⟨⟨Or.inr hu, Or.inl hv1_in, Or.inl hv2_in⟩,
            ⟨Or.inr hx₀, Or.inl hv1_in, Or.inl hv2_in⟩⟩,
           ⟨⟨Or.inr hx₀, Or.inl hv1_in, Or.inl hv2_in⟩,
            ⟨Or.inr hu, Or.inl hv1_in, Or.inl hv2_in⟩⟩⟩,
          ⟨⟨⟨Or.inl hv1_in, Or.inr hu, Or.inl hv2_in⟩,
            ⟨Or.inl hv1_in, Or.inr hx₀, Or.inl hv2_in⟩⟩,
           ⟨⟨Or.inl hv1_in, Or.inr hx₀, Or.inl hv2_in⟩,
            ⟨Or.inl hv1_in, Or.inr hu, Or.inl hv2_in⟩⟩⟩,
          ⟨⟨⟨Or.inl hv1_in, Or.inl hv2_in, Or.inr hu⟩,
            ⟨Or.inl hv1_in, Or.inl hv2_in, Or.inr hx₀⟩⟩,
           ⟨⟨Or.inl hv1_in, Or.inl hv2_in, Or.inr hx₀⟩,
            ⟨Or.inl hv1_in, Or.inl hv2_in, Or.inr hu⟩⟩⟩⟩

theorem satH_congrToFixedFormula_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {x₀ w : Nat}
    (hx₀ : SelectedLabelName θ params arityY x₀)
    (hw : SelectedLabelName θ params arityY w) :
    SatH θ params arityY (congrToFixedFormula x₀) id
        (updateVarMap (fun _ => zeroLblName) (x₀ + 1) w |> fun f => updateVarMap f x₀ x₀) ↔
      LabelCongr θ params arityY w x₀ := by
  let σl₀ := updateVarMap (updateVarMap (fun _ => zeroLblName) (x₀ + 1) w) x₀ x₀
  have hsel₀ : ∀ z : Nat, SelectedLabelName θ params arityY (σl₀ z) := by
    intro z; dsimp [σl₀, updateVarMap]
    by_cases h1 : z = x₀
    · subst h1; simp only [↓reduceIte]; exact hx₀
    · by_cases h2 : z = x₀ + 1
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h1 hp)), ite_eq_left_iff.mpr (fun hn => False.elim (hn h2))]; exact hw
      · simp only [h1, h2, ↓reduceIte]; exact zeroLblName_selected θ params arityY
  have hσ_u : σl₀ (x₀ + 1) = w := by
    dsimp [σl₀, updateVarMap]
    have hne : x₀ + 1 ≠ x₀ := by omega
    simp only [hne, ↓reduceIte]
  have hσ_x0 : σl₀ x₀ = x₀ := by dsimp [σl₀, updateVarMap]; simp
  have hne_u1 : x₀ + 1 ≠ x₀ + 2 := by omega
  have hne_u2 : x₀ + 1 ≠ x₀ + 3 := by omega
  have hne_x1 : x₀ ≠ x₀ + 2 := by omega
  have hne_x2 : x₀ ≠ x₀ + 3 := by omega
  have hne_12 : x₀ + 2 ≠ x₀ + 3 := by omega
  change SatH θ params arityY (congrToFixedFormula x₀) id σl₀ ↔ LabelCongr θ params arityY w x₀
  unfold congrToFixedFormula
  dsimp only
  rw [satH_conj_iff hsupply, satH_conj_iff hsupply, satH_conj_iff hsupply, satH_conj_iff hsupply]
  have heq1 : SatH θ params arityY
      (allCellAux (x₀ + 2)
        (iffAux (.atom (.labelHasCell (x₀ + 1) (x₀ + 2))) (.atom (.labelHasCell x₀ (x₀ + 2)))))
      id σl₀ ↔
      (∀ c : Nat, SelectedCellName θ params arityY c →
        (SelectedTest θ params arityY (.atomSign true (.labelHasCell w c)) ↔
         SelectedTest θ params arityY (.atomSign true (.labelHasCell x₀ c)))) := by
    rw [satH_allCellAux_iff hsupply _ _ hsel₀]
    constructor <;> intro h c hc
    · have h1 := (satH_iffAux_iff hsupply _ _ hsel₀).mp (h c hc)
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h1
      simpa [hσ_u, hσ_x0] using h1
    · refine (satH_iffAux_iff hsupply _ _ hsel₀).mpr ?_
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
      simpa [hσ_u, hσ_x0] using h c hc
  have heq2 : SatH θ params arityY
      (allCellAux (x₀ + 2)
        (impAux (.conj (.atom (.labelHasCell (x₀ + 1) (x₀ + 2))) (.atom (.cellIsBottom (x₀ + 2))))
          (.atom (.numEq (x₀ + 1) x₀))))
      id σl₀ ↔
      (∀ c : Nat, SelectedCellName θ params arityY c →
        SelectedTest θ params arityY (.atomSign true (.labelHasCell w c)) →
        SelectedTest θ params arityY (.atomSign true (.cellIsBottom c)) →
        SelectedTest θ params arityY (.atomSign true (.numEq w x₀))) := by
    rw [satH_allCellAux_iff hsupply _ _ hsel₀]
    constructor <;> intro h c hc
    · intro hwc hbot
      have h1 := (satH_impAux_iff hsupply _ _ hsel₀).mp (h c hc)
      have h2 : SatH θ params arityY
          (.conj (.atom (.labelHasCell (x₀ + 1) (x₀ + 2))) (.atom (.cellIsBottom (x₀ + 2))))
          (updateVarMap id (x₀ + 2) c) σl₀ := by
        rw [satH_conj_iff hsupply]
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
        simpa [hσ_u] using ⟨hwc, hbot⟩
      have h3 := h1 h2
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars] at h3
      simpa [hσ_u, hσ_x0] using h3
    · refine (satH_impAux_iff hsupply _ _ hsel₀).mpr ?_
      rw [satH_conj_iff hsupply]
      intro ⟨h1, h2⟩
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h1 h2 ⊢
      rw [hσ_u] at h1
      simp only [↓reduceIte] at h1 h2
      rw [hσ_u, hσ_x0]
      exact h c hc h1 h2
  have hsel1 : ∀ {a : Nat}, SelectedLabelName θ params arityY a →
      ∀ z : Nat, SelectedLabelName θ params arityY (updateVarMap σl₀ (x₀ + 2) a z) := by
    intro a ha z; dsimp [updateVarMap]
    by_cases hz : z = x₀ + 2 <;> simp [hz, ha, hsel₀ z]
  have hsel2 : ∀ {a b : Nat},
      SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
      ∀ z : Nat, SelectedLabelName θ params arityY
        (updateVarMap (updateVarMap σl₀ (x₀ + 2) a) (x₀ + 3) b z) := by
    intro a b ha hb z
    by_cases hz : z = x₀ + 3
    · subst hz; dsimp [updateVarMap]; simp [hb]
    · have heq_z : updateVarMap (updateVarMap σl₀ (x₀ + 2) a) (x₀ + 3) b z = updateVarMap σl₀ (x₀ + 2) a z := by
        dsimp [updateVarMap]; simp [hz]
      rw [heq_z]; exact hsel1 ha z
  have heq3 : SatH θ params arityY
      (allLabelAux (x₀ + 2) (allLabelAux (x₀ + 3)
        (iffAux (.atom (.readAtom (x₀ + 1) (x₀ + 2) (x₀ + 3)))
                (.atom (.readAtom x₀ (x₀ + 2) (x₀ + 3)))))) id σl₀ ↔
      (∀ a b : Nat, SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
        (SelectedTest θ params arityY (.atomSign true (.readAtom w a b)) ↔
         SelectedTest θ params arityY (.atomSign true (.readAtom x₀ a b)))) := by
    rw [satH_allLabelAux_iff hsupply _ _ hsel₀]
    constructor <;> intro h a
    · intro b ha hb
      have h1 := (satH_allLabelAux_iff hsupply _ _ (hsel1 ha)).mp (h a ha) b hb
      have h2 := (satH_iffAux_iff hsupply _ _ (hsel2 ha hb)).mp h1
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h2
      simpa [hne_u1, hne_u2, hne_x1, hne_x2, hne_12, hσ_u, hσ_x0] using h2
    · intro ha
      refine (satH_allLabelAux_iff hsupply _ _ (hsel1 ha)).mpr (fun b hb => ?_)
      refine (satH_iffAux_iff hsupply _ _ (hsel2 ha hb)).mpr ?_
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
      simpa [hne_u1, hne_u2, hne_x1, hne_x2, hne_12, hσ_u, hσ_x0] using h a b ha hb
  have heq4 : SatH θ params arityY
      (allLabelAux (x₀ + 2) (allLabelAux (x₀ + 3)
        (iffAux (.atom (.readAtom (x₀ + 2) (x₀ + 1) (x₀ + 3)))
                (.atom (.readAtom (x₀ + 2) x₀ (x₀ + 3)))))) id σl₀ ↔
      (∀ a b : Nat, SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
        (SelectedTest θ params arityY (.atomSign true (.readAtom a w b)) ↔
         SelectedTest θ params arityY (.atomSign true (.readAtom a x₀ b)))) := by
    rw [satH_allLabelAux_iff hsupply _ _ hsel₀]
    constructor <;> intro h a
    · intro b ha hb
      have h1 := (satH_allLabelAux_iff hsupply _ _ (hsel1 ha)).mp (h a ha) b hb
      have h2 := (satH_iffAux_iff hsupply _ _ (hsel2 ha hb)).mp h1
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h2
      simpa [hne_u1, hne_u2, hne_x1, hne_x2, hne_12, hσ_u, hσ_x0] using h2
    · intro ha
      refine (satH_allLabelAux_iff hsupply _ _ (hsel1 ha)).mpr (fun b hb => ?_)
      refine (satH_iffAux_iff hsupply _ _ (hsel2 ha hb)).mpr ?_
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
      simpa [hne_u1, hne_u2, hne_x1, hne_x2, hne_12, hσ_u, hσ_x0] using h a b ha hb
  have heq5 : SatH θ params arityY
      (allLabelAux (x₀ + 2) (allLabelAux (x₀ + 3)
        (iffAux (.atom (.readAtom (x₀ + 2) (x₀ + 3) (x₀ + 1)))
                (.atom (.readAtom (x₀ + 2) (x₀ + 3) x₀))))) id σl₀ ↔
      (∀ a b : Nat, SelectedLabelName θ params arityY a → SelectedLabelName θ params arityY b →
        (SelectedTest θ params arityY (.atomSign true (.readAtom a b w)) ↔
         SelectedTest θ params arityY (.atomSign true (.readAtom a b x₀)))) := by
    rw [satH_allLabelAux_iff hsupply _ _ hsel₀]
    constructor <;> intro h a
    · intro b ha hb
      have h1 := (satH_allLabelAux_iff hsupply _ _ (hsel1 ha)).mp (h a ha) b hb
      have h2 := (satH_iffAux_iff hsupply _ _ (hsel2 ha hb)).mp h1
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h2
      simpa [hne_u1, hne_u2, hne_x1, hne_x2, hne_12, hσ_u, hσ_x0] using h2
    · intro ha
      refine (satH_allLabelAux_iff hsupply _ _ (hsel1 ha)).mpr (fun b hb => ?_)
      refine (satH_iffAux_iff hsupply _ _ (hsel2 ha hb)).mpr ?_
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
      simpa [hne_u1, hne_u2, hne_x1, hne_x2, hne_12, hσ_u, hσ_x0] using h a b ha hb
  rw [heq1, heq2, heq3, heq4, heq5]
  exact Iff.rfl

/-- Helper: whenever `bottomNumOf? (asg.labelVal w)` is `some _`, `E.labelCell (asg.labelVal w) = .bottom`. -/
theorem labelCell_bottom_of_isSome {s : Nat} (E : TrialLevelEnv s) (X : E.Label)
    (hs : (E.bottomNumOf? X).isSome = true) :
    E.labelCell X = .bottom := by
  unfold TrialLevelEnv.bottomNumOf? at hs
  split at hs
  · next h => exact h.1
  · cases hs

/-- Helper: if `x₁ ≃ x₂` and `x₁` has cell `.bottom` (i.e. `labelHasCell x₁ cBotName`), then `numEq x₁ x₂` is selected. -/
theorem numEq_of_congr_and_hasBotCell
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {x₁ x₂ : Nat} (hcong : LabelCongr θ params arityY x₁ x₂)
    (hbot : SelectedTest θ params arityY (.atomSign true (.labelHasCell x₁ cBotName))) :
    SelectedTest θ params arityY (.atomSign true (.numEq x₁ x₂)) :=
  hcong.2.1 cBotName (cBotName_selected θ params arityY) hbot
    (cBot_isBottom_selected θ params arityY)

/-- **Atom Congruence Invariance (`line 1638`)**:
    Replacing cell names by `CellCongr` and label names by `LabelCongr` preserves every atom! -/
theorem atom_congr_invariant
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (at_ : AuxAtom) {σc₁ σl₁ σc₂ σl₂ : Nat → Nat}
    (hsel₁ : IsSelectedAssignment θ params arityY σc₁ σl₁)
    (hsel₂ : IsSelectedAssignment θ params arityY σc₂ σl₂)
    (hcc : ∀ v : Nat, CellCongr θ params arityY (σc₁ v) (σc₂ v))
    (hlc : ∀ v : Nat, LabelCongr θ params arityY (σl₁ v) (σl₂ v)) :
    SatH θ params arityY (.atom at_) σc₁ σl₁ ↔
      SatH θ params arityY (.atom at_) σc₂ σl₂ := by
  have hdir : ∀ {τc₁ τl₁ τc₂ τl₂ : Nat → Nat},
      IsSelectedAssignment θ params arityY τc₁ τl₁ →
      IsSelectedAssignment θ params arityY τc₂ τl₂ →
      (∀ v : Nat, CellCongr θ params arityY (τc₁ v) (τc₂ v)) →
      (∀ v : Nat, LabelCongr θ params arityY (τl₁ v) (τl₂ v)) →
      SatH θ params arityY (.atom at_) τc₁ τl₁ →
      SatH θ params arityY (.atom at_) τc₂ τl₂ := by
    intro τc₁ τl₁ τc₂ τl₂ hs1 hs2 hcEq hlEq hat
    dsimp [SatH, formulaSignTest, AuxFormula.substFree] at hat ⊢
    cases at_ with
    | cellEq a b =>
      dsimp [AuxAtom.substVars] at hat ⊢
      exact cellCongr_trans hsupply (cellCongr_symm hsupply (hcEq a))
        (cellCongr_trans hsupply hat (hcEq b))
    | cellLt a b =>
      dsimp [AuxAtom.substVars] at hat ⊢
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.cellLt (τc₁ a) (τc₁ b)),
         .atomSign true (.cellEq (τc₁ a) (τc₂ a)),
         .atomSign true (.cellEq (τc₁ b) (τc₂ b))]
        (.atomSign true (.cellLt (τc₂ a) (τc₂ b)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hcEq a
            · simp only [List.mem_singleton] at h2; subst h2; exact hcEq b)
        (fun _ _ _ _ _ hr => by
          have e0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
          dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo] at e0 e1 e2 ⊢
          rwa [← e1, ← e2])
    | cellIsBottom a =>
      dsimp [AuxAtom.substVars] at hat ⊢
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.cellIsBottom (τc₁ a)),
         .atomSign true (.cellEq (τc₁ a) (τc₂ a))]
        (.atomSign true (.cellIsBottom (τc₂ a)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · simp only [List.mem_singleton] at h1; subst h1; exact hcEq a)
        (fun _ _ _ _ _ hr => by
          have e0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
          dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo] at e0 e1 ⊢
          rwa [← e1])
    | labelHasCell x c =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have h1 := ((hlEq x).1 (τc₁ c) (hs1.1 c)).mp hat
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.labelHasCell (τl₂ x) (τc₁ c)),
         .atomSign true (.cellEq (τc₁ c) (τc₂ c))]
        (.atomSign true (.labelHasCell (τl₂ x) (τc₂ c)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h2
          · exact h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hcEq c)
        (fun _ E tr asg _ hr => by
          have e0 := evalCondTest_edge E (.atomSign true (.labelHasCell (τl₂ x) (τc₁ c)))
            asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
            (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
          dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo] at e0 e1 ⊢
          exact e0.trans e1)
    | labelCellLt x c =>
      dsimp [AuxAtom.substVars] at hat ⊢
      obtain ⟨cx, hcx_sel, hcx1⟩ := selected_label_has_cell_name hsupply (hs1.2 x)
      have hcx2 := ((hlEq x).1 cx hcx_sel).mp hcx1
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.labelCellLt (τl₁ x) (τc₁ c)),
         .atomSign true (.labelHasCell (τl₁ x) cx),
         .atomSign true (.labelHasCell (τl₂ x) cx),
         .atomSign true (.cellEq (τc₁ c) (τc₂ c))]
        (.atomSign true (.labelCellLt (τl₂ x) (τc₂ c)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hcx1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hcx2
              · simp only [List.mem_singleton] at h3; subst h3; exact hcEq c)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.labelCellLt (τl₁ x) (τc₁ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.labelHasCell (τl₁ x) cx))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := evalCondTest_edge E (.atomSign true (.labelHasCell (τl₂ x) cx))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
          have e3 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))).2
          dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo] at e0 e1 e2 e3 ⊢
          rwa [e2, ← e1, ← e3])
    | readAtom z x y =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have h1 := ((hlEq z).2.2.1 (τl₁ x) (τl₁ y) (hs1.2 x) (hs1.2 y)).mp hat
      have h2 := ((hlEq x).2.2.2.1 (τl₂ z) (τl₁ y) (hs2.2 z) (hs1.2 y)).mp h1
      exact ((hlEq y).2.2.2.2 (τl₂ z) (τl₂ x) (hs2.2 z) (hs2.2 x)).mp h2
    | numEq a b =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.numEq (τl₁ a) (τl₁ b))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₁ b)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases hbx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [hbx] at e0; exact False.elim e0
            | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at hbx; rw [hbx]; rfl))
      have hbb : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ b) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.numEq (τl₁ a) (τl₁ b))]
          (.atomSign true (.labelHasCell (τl₁ b) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₁ b)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases hbx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [hbx] at e0; exact False.elim e0
            | some _ =>
              cases hby : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [hbx, hby] at e0; exact False.elim e0
              | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at hby; rw [hby]; rfl))
      exact numEq_trans_selected hsupply
        (numEq_symm_selected hsupply (numEq_of_congr_and_hasBotCell (hlEq a) hba))
        (numEq_trans_selected hsupply hat (numEq_of_congr_and_hasBotCell (hlEq b) hbb))
    | numLt a b =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.numLt (τl₁ a) (τl₁ b))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.numLt (τl₁ a) (τl₁ b)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases hbx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [hbx] at e0; exact False.elim e0
            | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at hbx; rw [hbx]; rfl))
      have hbb : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ b) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.numLt (τl₁ a) (τl₁ b))]
          (.atomSign true (.labelHasCell (τl₁ b) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.numLt (τl₁ a) (τl₁ b)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases hbx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [hbx] at e0; exact False.elim e0
            | some _ =>
              cases hby : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [hbx, hby] at e0; exact False.elim e0
              | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at hby; rw [hby]; rfl))
      have hna := numEq_of_congr_and_hasBotCell (hlEq a) hba
      have hnb := numEq_of_congr_and_hasBotCell (hlEq b) hbb
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.numLt (τl₁ a) (τl₁ b)),
         .atomSign true (.numEq (τl₁ a) (τl₂ a)),
         .atomSign true (.numEq (τl₁ b) (τl₂ b))]
        (.atomSign true (.numLt (τl₂ a) (τl₂ b)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hna
            · simp only [List.mem_singleton] at h2; subst h2; exact hnb)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.numLt (τl₁ a) (τl₁ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₂ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ b) (τl₂ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have hT1_s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
          have eqA := same_bottom_labelVal_of_numEq E hv1 hT1_s e1
          have eqB := same_bottom_labelVal_of_numEq E hv1 hT1_s e2
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          rwa [← eqA, ← eqB])
    | isZero a =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.isZero (τl₁ a))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.isZero (τl₁ a)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at e0; rw [e0]; rfl))
      have hna := numEq_of_congr_and_hasBotCell (hlEq a) hba
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.isZero (τl₁ a)), .atomSign true (.numEq (τl₁ a) (τl₂ a))]
        (.atomSign true (.isZero (τl₂ a)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · simp only [List.mem_singleton] at h1; subst h1; exact hna)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.isZero (τl₁ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₂ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have eqA := same_bottom_labelVal_of_numEq E hv1 (h01.2.1.entry_lt_s (Nat.zero_le tr.H)) e1
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          rwa [← eqA])
    | succAtom a b =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.succAtom (τl₁ a) (τl₁ b))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.succAtom (τl₁ a) (τl₁ b)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases hbx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [hbx] at e0; exact False.elim e0
            | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at hbx; rw [hbx]; rfl))
      have hbb : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ b) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.succAtom (τl₁ a) (τl₁ b))]
          (.atomSign true (.labelHasCell (τl₁ b) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.succAtom (τl₁ a) (τl₁ b)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases hbx : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [hbx] at e0; exact False.elim e0
            | some _ =>
              cases hby : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [hbx, hby] at e0; exact False.elim e0
              | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at hby; rw [hby]; rfl))
      have hna := numEq_of_congr_and_hasBotCell (hlEq a) hba
      have hnb := numEq_of_congr_and_hasBotCell (hlEq b) hbb
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.succAtom (τl₁ a) (τl₁ b)),
         .atomSign true (.numEq (τl₁ a) (τl₂ a)),
         .atomSign true (.numEq (τl₁ b) (τl₂ b))]
        (.atomSign true (.succAtom (τl₂ a) (τl₂ b)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hna
            · simp only [List.mem_singleton] at h2; subst h2; exact hnb)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.succAtom (τl₁ a) (τl₁ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₂ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ b) (τl₂ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have hT1_s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
          have eqA := same_bottom_labelVal_of_numEq E hv1 hT1_s e1
          have eqB := same_bottom_labelVal_of_numEq E hv1 hT1_s e2
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          rwa [← eqA, ← eqB])
    | addAtom a b c =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h1; rw [h1]; rfl))
      have hbb : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ b) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ b) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ =>
              cases h2 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [h1, h2] at e0; exact False.elim e0
              | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h2; rw [h2]; rfl))
      have hbc : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ c) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ c) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ =>
              cases h2 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [h1, h2] at e0; exact False.elim e0
              | some _ =>
                cases h3 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ c)) with
                | none => rw [h1, h2, h3] at e0; exact False.elim e0
                | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h3; rw [h3]; rfl))
      have hna := numEq_of_congr_and_hasBotCell (hlEq a) hba
      have hnb := numEq_of_congr_and_hasBotCell (hlEq b) hbb
      have hnc := numEq_of_congr_and_hasBotCell (hlEq c) hbc
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c)),
         .atomSign true (.numEq (τl₁ a) (τl₂ a)),
         .atomSign true (.numEq (τl₁ b) (τl₂ b)),
         .atomSign true (.numEq (τl₁ c) (τl₂ c))]
        (.atomSign true (.addAtom (τl₂ a) (τl₂ b) (τl₂ c)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hna
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hnb
              · simp only [List.mem_singleton] at h3; subst h3; exact hnc)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.addAtom (τl₁ a) (τl₁ b) (τl₁ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₂ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ b) (τl₂ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
          have e3 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ c) (τl₂ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have hT1_s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
          have eqA := same_bottom_labelVal_of_numEq E hv1 hT1_s e1
          have eqB := same_bottom_labelVal_of_numEq E hv1 hT1_s e2
          have eqC := same_bottom_labelVal_of_numEq E hv1 hT1_s e3
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          rwa [← eqA, ← eqB, ← eqC])
    | mulAtom a b c =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h1; rw [h1]; rfl))
      have hbb : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ b) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ b) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ =>
              cases h2 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [h1, h2] at e0; exact False.elim e0
              | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h2; rw [h2]; rfl))
      have hbc : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ c) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ c) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ =>
              cases h2 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [h1, h2] at e0; exact False.elim e0
              | some _ =>
                cases h3 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ c)) with
                | none => rw [h1, h2, h3] at e0; exact False.elim e0
                | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h3; rw [h3]; rfl))
      have hna := numEq_of_congr_and_hasBotCell (hlEq a) hba
      have hnb := numEq_of_congr_and_hasBotCell (hlEq b) hbb
      have hnc := numEq_of_congr_and_hasBotCell (hlEq c) hbc
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c)),
         .atomSign true (.numEq (τl₁ a) (τl₂ a)),
         .atomSign true (.numEq (τl₁ b) (τl₂ b)),
         .atomSign true (.numEq (τl₁ c) (τl₂ c))]
        (.atomSign true (.mulAtom (τl₂ a) (τl₂ b) (τl₂ c)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hna
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hnb
              · simp only [List.mem_singleton] at h3; subst h3; exact hnc)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.mulAtom (τl₁ a) (τl₁ b) (τl₁ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₂ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ b) (τl₂ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
          have e3 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ c) (τl₂ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have hT1_s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
          have eqA := same_bottom_labelVal_of_numEq E hv1 hT1_s e1
          have eqB := same_bottom_labelVal_of_numEq E hv1 hT1_s e2
          have eqC := same_bottom_labelVal_of_numEq E hv1 hT1_s e3
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          rwa [← eqA, ← eqB, ← eqC])
    | expAtom a b c =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have hba : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ a) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ a) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h1; rw [h1]; rfl))
      have hbb : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ b) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ b) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ =>
              cases h2 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [h1, h2] at e0; exact False.elim e0
              | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h2; rw [h2]; rfl))
      have hbc : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ c) cBotName)) :=
        selected_of_common_eval hsupply [] [] [] [.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c))]
          (.atomSign true (.labelHasCell (τl₁ c) cBotName))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
          (fun _ E tr asg _ hr => by
            have e0 := evalCondTest_edge E (.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c)))
              asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
              (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e0
            dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
            rw [(hr.2.1 rfl).1]
            cases h1 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ a)) with
            | none => rw [h1] at e0; exact False.elim e0
            | some _ =>
              cases h2 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ b)) with
              | none => rw [h1, h2] at e0; exact False.elim e0
              | some _ =>
                cases h3 : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal (τl₁ c)) with
                | none => rw [h1, h2, h3] at e0; exact False.elim e0
                | some _ => exact labelCell_bottom_of_isSome E _ (by dsimp [NameAssignment.extendTo] at h3; rw [h3]; rfl))
      have hna := numEq_of_congr_and_hasBotCell (hlEq a) hba
      have hnb := numEq_of_congr_and_hasBotCell (hlEq b) hbb
      have hnc := numEq_of_congr_and_hasBotCell (hlEq c) hbc
      refine selected_of_common_eval hsupply [] [] []
        [.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c)),
         .atomSign true (.numEq (τl₁ a) (τl₂ a)),
         .atomSign true (.numEq (τl₁ b) (τl₂ b)),
         .atomSign true (.numEq (τl₁ c) (τl₂ c))]
        (.atomSign true (.expAtom (τl₂ a) (τl₂ b) (τl₂ c)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact hat
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hna
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hnb
              · simp only [List.mem_singleton] at h3; subst h3; exact hnc)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.expAtom (τl₁ a) (τl₁ b) (τl₁ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e1 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ a) (τl₂ a)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
          have e2 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ b) (τl₂ b)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
          have e3 := evalCondTest_edge E (.atomSign true (.numEq (τl₁ c) (τl₂ c)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have hT1_s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
          have eqA := same_bottom_labelVal_of_numEq E hv1 hT1_s e1
          have eqB := same_bottom_labelVal_of_numEq E hv1 hT1_s e2
          have eqC := same_bottom_labelVal_of_numEq E hv1 hT1_s e3
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          rwa [← eqA, ← eqB, ← eqC])
    | boundedPred δ args =>
      dsimp [AuxAtom.substVars] at hat ⊢
      have harg_numEq : ∀ u ∈ args,
          SelectedTest θ params arityY (.atomSign true (.numEq (τl₁ u) (τl₂ u))) := by
        intro u hu
        have hbu : SelectedTest θ params arityY (.atomSign true (.labelHasCell (τl₁ u) cBotName)) :=
          selected_of_common_eval hsupply [] [] []
            [.atomSign true (.boundedPred δ (args.map τl₁))]
            (.atomSign true (.labelHasCell (τl₁ u) cBotName))
            (fun _ h => False.elim (List.not_mem_nil h))
            (fun _ h => False.elim (List.not_mem_nil h))
            (fun _ h => False.elim (List.not_mem_nil h))
            (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hat)
            (fun _ E tr asg _ hr => by
              have e0 := evalCondTest_edge E (.atomSign true (.boundedPred δ (args.map τl₁)))
                asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
                (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
              dsimp [EvalCondTest, EvalAtomSign] at e0
              dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo]
              rw [(hr.2.1 rfl).1]
              exact labelCell_bottom_of_isSome E _ (e0.1 (τl₁ u) (List.mem_map_of_mem hu)))
        exact numEq_of_congr_and_hasBotCell (hlEq u) hbu
      let eqTests := args.map (fun u => CondTest.atomSign true (.numEq (τl₁ u) (τl₂ u)))
      refine selected_of_common_eval hsupply [] [] []
        ((.atomSign true (.boundedPred δ (args.map τl₁))) :: eqTests)
        (.atomSign true (.boundedPred δ (args.map τl₂)))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | htl
          · exact hat
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp htl
            exact harg_numEq u hu)
        (fun _ E tr asg _ hr => by
          have h01 := tr.edges 0 (by decide)
          have e0 := evalCondTest_edge E (.atomSign true (.boundedPred δ (args.map τl₁)))
            asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have hv1 := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide))
          have hT1_s := h01.2.1.entry_lt_s (Nat.zero_le tr.H)
          let asg1 := asg.extendTo (tr.cols 1 0)
          have hval_eq : ∀ u ∈ args, asg1.labelVal (τl₁ u) = asg1.labelVal (τl₂ u) := by
            intro u hu
            have hmem : CondTest.atomSign true (.numEq (τl₁ u) (τl₂ u)) ∈
                ((.atomSign true (.boundedPred δ (args.map τl₁))) :: eqTests) :=
              List.mem_cons_of_mem _ (List.mem_map_of_mem hu)
            have eu := evalCondTest_edge E (.atomSign true (.numEq (τl₁ u) (τl₂ u)))
              asg hr.1 (Nat.zero_le _) h01 (hr.2.2.2.2.2.1 _ hmem).2
            exact same_bottom_labelVal_of_numEq E hv1 hT1_s eu
          dsimp [EvalCondTest, EvalAtomSign] at e0 ⊢
          refine ⟨fun w hw => ?_, ?_⟩
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            rw [← hval_eq u hu]
            exact e0.1 (τl₁ u) (List.mem_map_of_mem hu)
          · have hfun_eq :
                (fun idx =>
                  if idx < (args.map τl₂).length then
                    (E.bottomNumOf? (asg1.labelVal (args.map τl₂)[idx]!)).getD 0
                  else 0) =
                (fun idx =>
                  if idx < (args.map τl₁).length then
                    (E.bottomNumOf? (asg1.labelVal (args.map τl₁)[idx]!)).getD 0
                  else 0) := by
              funext idx
              simp only [List.length_map]
              by_cases hidx : idx < args.length
              · simp only [hidx, ↓reduceIte]
                have hget : ∀ (L : List Nat) (f₁ f₂ : Nat → Nat),
                    (∀ u ∈ L, asg1.labelVal (f₁ u) = asg1.labelVal (f₂ u)) →
                    ∀ i : Nat, i < L.length →
                      asg1.labelVal (L.map f₂)[i]! = asg1.labelVal (L.map f₁)[i]! := by
                  intro L f₁ f₂ hall
                  induction L with
                  | nil => intro _ hi; dsimp at hi; omega
                  | cons hd tl ih =>
                    intro i hi
                    cases i with
                    | zero =>
                      exact (hall hd (List.mem_cons_self ..)).symm
                    | succ j =>
                      dsimp at hi ⊢
                      exact ih (fun u hu => hall u (List.mem_cons_of_mem hd hu)) j (by omega)
                rw [hget args τl₁ τl₂ hval_eq idx hidx]
              · simp [hidx]
            rw [hfun_eq]
            exact e0.2)
  exact ⟨hdir hsel₁ hsel₂ hcc hlc,
         hdir hsel₂ hsel₁ (fun v => cellCongr_symm hsupply (hcc v))
           (fun v => labelCongr_symm hsupply (hlc v))⟩

/-- **Full Formula Congruence Invariance (`sat_congr_invariant`, lines 1646–1649)**:
    Changing representatives under `CellCongr` and `LabelCongr` leaves `SatH` invariant! -/
theorem sat_congr_invariant
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    ∀ (φ : AuxFormula) {σc₁ σl₁ σc₂ σl₂ : Nat → Nat},
      IsSelectedAssignment θ params arityY σc₁ σl₁ →
      IsSelectedAssignment θ params arityY σc₂ σl₂ →
      (∀ v : Nat, CellCongr θ params arityY (σc₁ v) (σc₂ v)) →
      (∀ v : Nat, LabelCongr θ params arityY (σl₁ v) (σl₂ v)) →
      (SatH θ params arityY φ σc₁ σl₁ ↔ SatH θ params arityY φ σc₂ σl₂)
  | .atom at_, _, _, _, _, hs1, hs2, hcc, hlc =>
    atom_congr_invariant hsupply at_ hs1 hs2 hcc hlc
  | .neg ψ, _, _, _, _, hs1, hs2, hcc, hlc => by
    rw [satH_neg_iff hsupply ψ hs1.2, satH_neg_iff hsupply ψ hs2.2,
        sat_congr_invariant hsupply ψ hs1 hs2 hcc hlc]
  | .conj ψ₁ ψ₂, _, _, _, _, hs1, hs2, hcc, hlc => by
    rw [satH_conj_iff hsupply, satH_conj_iff hsupply,
        sat_congr_invariant hsupply ψ₁ hs1 hs2 hcc hlc,
        sat_congr_invariant hsupply ψ₂ hs1 hs2 hcc hlc]
  | .exCell v ψ, σc₁, σl₁, σc₂, σl₂, hs1, hs2, hcc, hlc => by
    rw [satH_exCell_iff hsupply, satH_exCell_iff hsupply]
    have hupd_sel : ∀ {τc : Nat → Nat} {c : Nat},
        (∀ u, SelectedCellName θ params arityY (τc u)) →
        SelectedCellName θ params arityY c →
        ∀ u, SelectedCellName θ params arityY (updateVarMap τc v c u) := by
      intro τc c hτ hc u; dsimp [updateVarMap]
      by_cases hu : u = v <;> simp [hu, hc, hτ u]
    have hupd_cc : ∀ c : Nat,
        ∀ u : Nat, CellCongr θ params arityY
          (updateVarMap σc₁ v c u) (updateVarMap σc₂ v c u) := by
      intro c u; dsimp [updateVarMap]
      by_cases hu : u = v
      · subst hu; simp [cellCongr_refl hsupply c]
      · simp [hu, hcc u]
    constructor <;> intro ⟨c, hc, hsat⟩
    · exact ⟨c, hc, (sat_congr_invariant hsupply ψ
        ⟨hupd_sel hs1.1 hc, hs1.2⟩ ⟨hupd_sel hs2.1 hc, hs2.2⟩ (hupd_cc c) hlc).mp hsat⟩
    · exact ⟨c, hc, (sat_congr_invariant hsupply ψ
        ⟨hupd_sel hs1.1 hc, hs1.2⟩ ⟨hupd_sel hs2.1 hc, hs2.2⟩ (hupd_cc c) hlc).mpr hsat⟩
  | .exLabel v ψ, σc₁, σl₁, σc₂, σl₂, hs1, hs2, hcc, hlc => by
    rw [satH_exLabel_iff hsupply, satH_exLabel_iff hsupply]
    have hupd_sel : ∀ {τl : Nat → Nat} {x : Nat},
        (∀ u, SelectedLabelName θ params arityY (τl u)) →
        SelectedLabelName θ params arityY x →
        ∀ u, SelectedLabelName θ params arityY (updateVarMap τl v x u) := by
      intro τl x hτ hx u; dsimp [updateVarMap]
      by_cases hu : u = v <;> simp [hu, hx, hτ u]
    have hupd_lc : ∀ x : Nat,
        ∀ u : Nat, LabelCongr θ params arityY
          (updateVarMap σl₁ v x u) (updateVarMap σl₂ v x u) := by
      intro x u; dsimp [updateVarMap]
      by_cases hu : u = v
      · subst hu; simp [labelCongr_refl hsupply]
      · simp [hu, hlc u]
    constructor <;> intro ⟨x, hx, hsat⟩
    · exact ⟨x, hx, (sat_congr_invariant hsupply ψ
        ⟨hs1.1, hupd_sel hs1.2 hx⟩ ⟨hs2.1, hupd_sel hs2.2 hx⟩ hcc (hupd_lc x)).mp hsat⟩
    · exact ⟨x, hx, (sat_congr_invariant hsupply ψ
        ⟨hs1.1, hupd_sel hs1.2 hx⟩ ⟨hs2.1, hupd_sel hs2.2 hx⟩ hcc (hupd_lc x)).mpr hsat⟩
  | .exNum v ψ, σc₁, σl₁, σc₂, σl₂, hs1, hs2, hcc, hlc => by
    rw [satH_exNum_iff hsupply, satH_exNum_iff hsupply]
    have hupd_sel : ∀ {τl : Nat → Nat} {b : Nat},
        (∀ u, SelectedLabelName θ params arityY (τl u)) →
        SelectedBottomName θ params arityY b →
        ∀ u, SelectedLabelName θ params arityY (updateVarMap τl v b u) := by
      intro τl b hτ hb u; dsimp [updateVarMap]
      by_cases hu : u = v <;> simp [hu, selectedBottom_is_selectedLabel hb, hτ u]
    have hupd_lc : ∀ b : Nat,
        ∀ u : Nat, LabelCongr θ params arityY
          (updateVarMap σl₁ v b u) (updateVarMap σl₂ v b u) := by
      intro b u; dsimp [updateVarMap]
      by_cases hu : u = v
      · subst hu; simp [labelCongr_refl hsupply]
      · simp [hu, hlc u]
    constructor <;> intro ⟨b, hb, hsat⟩
    · exact ⟨b, hb, (sat_congr_invariant hsupply ψ
        ⟨hs1.1, hupd_sel hs1.2 hb⟩ ⟨hs2.1, hupd_sel hs2.2 hb⟩ hcc (hupd_lc b)).mp hsat⟩
    · exact ⟨b, hb, (sat_congr_invariant hsupply ψ
        ⟨hs1.1, hupd_sel hs1.2 hb⟩ ⟨hs2.1, hupd_sel hs2.2 hb⟩ hcc (hupd_lc b)).mpr hsat⟩

/-!
### Least-Numbered Canonical Representatives & Quotient Model `\mathcal{H}` (`lines 1643–1653`)
-/

noncomputable def findLeastUpTo (P : Nat → Prop) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, rem + 1 =>
    letI := Classical.propDecidable (P cur)
    if P cur then cur else findLeastUpTo P (cur + 1) rem

theorem findLeastUpTo_spec (P : Nat → Prop) :
    ∀ (rem cur : Nat),
      P (cur + rem) →
      P (findLeastUpTo P cur rem) ∧
      findLeastUpTo P cur rem ≤ cur + rem ∧
      (∀ k : Nat, cur ≤ k → k < findLeastUpTo P cur rem → ¬ P k)
  | 0, cur, hend => ⟨hend, Nat.le_refl _, fun _ h1 h2 => by dsimp [findLeastUpTo] at h2; omega⟩
  | rem + 1, cur, hend => by
    dsimp only [findLeastUpTo]
    split
    · next hp =>
      exact ⟨hp, by omega, fun _ h1 h2 => by omega⟩
    · next hnp =>
      have heq : (cur + 1) + rem = cur + (rem + 1) := by omega
      obtain ⟨hp1, hle1, hmin1⟩ := findLeastUpTo_spec P rem (cur + 1) (heq.symm ▸ hend)
      refine ⟨hp1, by omega, fun k hck hklt => ?_⟩
      by_cases hkc : k = cur
      · subst hkc; exact hnp
      · exact hmin1 k (by omega) hklt

theorem findLeastUpTo_unique {P Q : Nat → Prop} {n₁ n₂ : Nat}
    (hPQ : ∀ k : Nat, P k ↔ Q k)
    (h1 : P n₁) (h2 : Q n₂) :
    findLeastUpTo P 0 n₁ = findLeastUpTo Q 0 n₂ := by
  have ⟨hp1, _, hmin1⟩ := findLeastUpTo_spec P n₁ 0 (by simpa using h1)
  have ⟨hq2, _, hmin2⟩ := findLeastUpTo_spec Q n₂ 0 (by simpa using h2)
  let r1 := findLeastUpTo P 0 n₁
  let r2 := findLeastUpTo Q 0 n₂
  by_cases hlt1 : r1 < r2
  · exact False.elim (hmin2 r1 (Nat.zero_le _) hlt1 ((hPQ r1).mp hp1))
  · by_cases hlt2 : r2 < r1
    · exact False.elim (hmin1 r2 (Nat.zero_le _) hlt2 ((hPQ r2).mpr hq2))
    · omega

/-- Least-numbered representative of a selected cell (`line 1643`). -/
noncomputable def repCell (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (c : Nat) : Nat :=
  findLeastUpTo
    (fun k => SelectedCellName θ params arityY k ∧ CellCongr θ params arityY k c) 0 c

/-- Least-numbered representative of a selected label (`line 1643`). -/
noncomputable def repLabel (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (x : Nat) : Nat :=
  findLeastUpTo
    (fun k => SelectedLabelName θ params arityY k ∧ LabelCongr θ params arityY k x) 0 x

theorem repCell_spec {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {c : Nat}
    (hc : SelectedCellName θ params arityY c) :
    SelectedCellName θ params arityY (repCell θ params arityY c) ∧
    CellCongr θ params arityY (repCell θ params arityY c) c ∧
    repCell θ params arityY c ≤ c := by
  obtain ⟨⟨hs, hcong⟩, hle, _⟩ :=
    findLeastUpTo_spec
      (fun k => SelectedCellName θ params arityY k ∧ CellCongr θ params arityY k c)
      c 0 ⟨by simpa using hc, by simpa using cellCongr_refl hsupply c⟩
  exact ⟨hs, hcong, by dsimp [repCell, repLabel]; omega⟩

theorem repCell_eq_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {c₁ c₂ : Nat}
    (hc₁ : SelectedCellName θ params arityY c₁)
    (hc₂ : SelectedCellName θ params arityY c₂) :
    repCell θ params arityY c₁ = repCell θ params arityY c₂ ↔
      CellCongr θ params arityY c₁ c₂ := by
  constructor
  · intro heq
    have h1 := (repCell_spec hsupply hc₁).2.1
    have h2 := (repCell_spec hsupply hc₂).2.1
    rw [heq] at h1
    exact cellCongr_trans hsupply (cellCongr_symm hsupply h1) h2
  · intro h12
    exact findLeastUpTo_unique
      (fun k => ⟨fun ⟨hs, hk1⟩ => ⟨hs, cellCongr_trans hsupply hk1 h12⟩,
                 fun ⟨hs, hk2⟩ => ⟨hs, cellCongr_trans hsupply hk2 (cellCongr_symm hsupply h12)⟩⟩)
      ⟨hc₁, cellCongr_refl hsupply c₁⟩
      ⟨hc₂, cellCongr_refl hsupply c₂⟩

theorem repLabel_spec {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x : Nat}
    (hx : SelectedLabelName θ params arityY x) :
    SelectedLabelName θ params arityY (repLabel θ params arityY x) ∧
    LabelCongr θ params arityY (repLabel θ params arityY x) x ∧
    repLabel θ params arityY x ≤ x := by
  obtain ⟨⟨hs, hcong⟩, hle, _⟩ :=
    findLeastUpTo_spec
      (fun k => SelectedLabelName θ params arityY k ∧ LabelCongr θ params arityY k x)
      x 0 ⟨by simpa using hx, by simpa using labelCongr_refl hsupply (x := x)⟩
  exact ⟨hs, hcong, by dsimp [repCell, repLabel]; omega⟩

theorem repLabel_eq_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x₁ x₂ : Nat}
    (hx₁ : SelectedLabelName θ params arityY x₁)
    (hx₂ : SelectedLabelName θ params arityY x₂) :
    repLabel θ params arityY x₁ = repLabel θ params arityY x₂ ↔
      LabelCongr θ params arityY x₁ x₂ := by
  constructor
  · intro heq
    have h1 := (repLabel_spec hsupply hx₁).2.1
    have h2 := (repLabel_spec hsupply hx₂).2.1
    rw [heq] at h1
    exact labelCongr_trans hsupply (labelCongr_symm hsupply h1) h2
  · intro h12
    exact findLeastUpTo_unique
      (fun k => ⟨fun ⟨hs, hk1⟩ => ⟨hs, labelCongr_trans hsupply hk1 h12⟩,
                 fun ⟨hs, hk2⟩ => ⟨hs, labelCongr_trans hsupply hk2 (labelCongr_symm hsupply h12)⟩⟩)
      ⟨hx₁, labelCongr_refl hsupply⟩
      ⟨hx₂, labelCongr_refl hsupply⟩

/-- Quotient model `\mathcal{H}` (`ModelH`, `lines 1643–1654`), carrying canonical
    least-numbered cell and label carrier domains `HCell` and `HLabel`. -/
structure HCell (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) where
  code : Nat
  is_sel : SelectedCellName θ params arityY code
  is_rep : repCell θ params arityY code = code

structure HLabel (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) where
  code : Nat
  is_sel : SelectedLabelName θ params arityY code
  is_rep : repLabel θ params arityY code = code

noncomputable def toHCell {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) (c : Nat)
    (hc : SelectedCellName θ params arityY c) : HCell θ params arityY where
  code := repCell θ params arityY c
  is_sel := (repCell_spec hsupply hc).1
  is_rep := (repCell_eq_iff hsupply (repCell_spec hsupply hc).1 hc).mpr
    (repCell_spec hsupply hc).2.1

noncomputable def toHLabel {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) (x : Nat)
    (hx : SelectedLabelName θ params arityY x) : HLabel θ params arityY where
  code := repLabel θ params arityY x
  is_sel := (repLabel_spec hsupply hx).1
  is_rep := (repLabel_eq_iff hsupply (repLabel_spec hsupply hx).1 hx).mpr
    (repLabel_spec hsupply hx).2.1

theorem toHCell_eq_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {c₁ c₂ : Nat}
    (hc₁ : SelectedCellName θ params arityY c₁)
    (hc₂ : SelectedCellName θ params arityY c₂) :
    toHCell hsupply c₁ hc₁ = toHCell hsupply c₂ hc₂ ↔
      CellCongr θ params arityY c₁ c₂ := by
  constructor
  · intro h
    have hcode : repCell θ params arityY c₁ = repCell θ params arityY c₂ :=
      congrArg HCell.code h
    exact (repCell_eq_iff hsupply hc₁ hc₂).mp hcode
  · intro hcong
    have hcode : repCell θ params arityY c₁ = repCell θ params arityY c₂ :=
      (repCell_eq_iff hsupply hc₁ hc₂).mpr hcong
    cases h1 : toHCell hsupply c₁ hc₁ with
    | mk cd1 s1 r1 =>
      cases h2 : toHCell hsupply c₂ hc₂ with
      | mk cd2 s2 r2 =>
        have e1 : cd1 = repCell θ params arityY c₁ := congrArg HCell.code h1.symm
        have e2 : cd2 = repCell θ params arityY c₂ := congrArg HCell.code h2.symm
        have e12 : cd1 = cd2 := e1.trans (hcode.trans e2.symm)
        subst e12
        rfl

theorem toHLabel_eq_iff {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) {x₁ x₂ : Nat}
    (hx₁ : SelectedLabelName θ params arityY x₁)
    (hx₂ : SelectedLabelName θ params arityY x₂) :
    toHLabel hsupply x₁ hx₁ = toHLabel hsupply x₂ hx₂ ↔
      LabelCongr θ params arityY x₁ x₂ := by
  constructor
  · intro h
    have hcode : repLabel θ params arityY x₁ = repLabel θ params arityY x₂ :=
      congrArg HLabel.code h
    exact (repLabel_eq_iff hsupply hx₁ hx₂).mp hcode
  · intro hcong
    have hcode : repLabel θ params arityY x₁ = repLabel θ params arityY x₂ :=
      (repLabel_eq_iff hsupply hx₁ hx₂).mpr hcong
    cases h1 : toHLabel hsupply x₁ hx₁ with
    | mk cd1 s1 r1 =>
      cases h2 : toHLabel hsupply x₂ hx₂ with
      | mk cd2 s2 r2 =>
        have e1 : cd1 = repLabel θ params arityY x₁ := congrArg HLabel.code h1.symm
        have e2 : cd2 = repLabel θ params arityY x₂ := congrArg HLabel.code h2.symm
        have e12 : cd1 = cd2 := e1.trans (hcode.trans e2.symm)
        subst e12
        rfl

def SatModelH (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (φ : AuxFormula)
    (γ : Nat → HCell θ params arityY) (lEnv : Nat → HLabel θ params arityY) : Prop :=
  SatH θ params arityY φ (fun v => (γ v).code) (fun v => (lEnv v).code)

/-!
## 8.3 `Lemma 8.1` (`model:h`): Elementary Self-Embedding `h : \mathcal{H} \to \mathcal{H}`,
Critical Shift `\mathbf{c} \mapsto \mathbf{d} > \mathbf{c}`, Pointwise Fixation `< \mathbf{c}`,
Record Scheme `(6.1)` (`one:target`), and Raw Separation `(8.3)` (`sep:raw`)
(`selection.tex`, lines 1655–1702)
-/

/-- Helper collecting all free variable pairs `(σc₁ u, σc₂ u)` and `(σl₁ u, σl₂ u)` for `u ≤ N`. -/
def varRange : Nat → List Nat
  | 0 => [0]
  | k + 1 => (k + 1) :: varRange k

theorem mem_varRange_iff (N : Nat) : ∀ u : Nat, u ∈ varRange N ↔ u ≤ N := by
  induction N with
  | zero =>
    intro u; dsimp [varRange]
    simp only [List.mem_singleton]
    omega
  | succ k ih =>
    intro u; dsimp [varRange]
    rw [List.mem_cons, ih u]
    omega

/-- **Core Pairing Elementarity Theorem (`lines 1662–1668`)**:
    Whenever `(σc u, σc' u)` are selected cell pairings and `(σl u, σl' u)` are selected label
    pairings for all `u ≤ φ.maxVar`, `SatH φ σc σl ↔ SatH φ σc' σl'`! -/
theorem pairing_preserves_satH
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ : AuxFormula) {σc σl σc' σl' : Nat → Nat}
    (hsel : IsSelectedAssignment θ params arityY σc σl)
    (hsel' : IsSelectedAssignment θ params arityY σc' σl')
    (hcp : ∀ u : Nat, u ≤ φ.maxVar → SelectedCellPairing θ params arityY (σc u) (σc' u))
    (hlp : ∀ u : Nat, u ≤ φ.maxVar → SelectedLabelPairing θ params arityY (σl u) (σl' u)) :
    SatH θ params arityY φ σc σl ↔ SatH θ params arityY φ σc' σl' := by
  let N := φ.maxVar
  let rng := varRange N
  let φ₁ := φ.substFree σc σl
  let φ₂ := φ.substFree σc' σl'
  have hr1 : FormulaReadSelected θ params arityY [] φ₁ :=
    formulaReadSelected_substFree_of_all φ [] σc σl (fun u => Or.inr (hsel.2 u))
  have hr2 : FormulaReadSelected θ params arityY [] φ₂ :=
    formulaReadSelected_substFree_of_all φ [] σc' σl' (fun u => Or.inr (hsel'.2 u))
  have hno_opp : ∀ (sign : Bool),
      SelectedTest θ params arityY (formulaSignTest sign φ₁) →
      SelectedTest θ params arityY (formulaSignTest (!sign) φ₂) →
      False := by
    intro sign hs1 hs2
    let q : Condition :=
      { cellNames := rng.map σc ++ rng.map σc'
        labelNames := rng.map σl ++ rng.map σl'
        bottomNames := []
        tests := [formulaSignTest sign φ₁, formulaSignTest (!sign) φ₂]
        cellPairings := rng.map (fun u => (σc u, σc' u))
        labelPairings := rng.map (fun u => (σl u, σl' u))
        records := []
        pinsInit := true }
    have hopen := selected_common_realization hsupply q
      (fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1; exact hsel.1 u
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2; exact hsel'.1 u)
      (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1; exact hsel.2 u
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2; exact hsel'.2 u)
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | h1
        · exact hs1
        · simp only [List.mem_singleton] at h1; subst h1; exact hs2)
      (fun cp h => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        exact hcp u ((mem_varRange_iff N u).mp hu))
      (fun lp h => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        exact hlp u ((mem_varRange_iff N u).mp hu))
      (fun _ h => False.elim (List.not_mem_nil h))
    let e := φ.depth
    let ℓ_need := (2 * e + 1) + 1
    let H_need := max 7 (max (formulaSignTest true φ).rk (formulaSignTest false φ).rk)
    obtain ⟨s, E, tr, asg, hH_ge, hr⟩ := hopen ℓ_need H_need (by dsimp [ℓ_need]; omega)
    have hH7 : 7 ≤ tr.H := Nat.le_trans (Nat.le_max_left _ _) hH_ge
    have hrk_both := Nat.le_trans (Nat.le_max_right _ _) hH_ge
    have hrkP : (formulaSignTest true φ).rk ≤ tr.H :=
      Nat.le_trans (Nat.le_max_left _ _) hrk_both
    have hrkN : (formulaSignTest false φ).rk ≤ tr.H :=
      Nat.le_trans (Nat.le_max_right _ _) hrk_both
    have hrk_s : (formulaSignTest sign φ).rk ≤ tr.H := by cases sign <;> assumption
    have hrk_ns : (formulaSignTest (!sign) φ).rk ≤ tr.H := by cases sign <;> assumption
    obtain ⟨hrk1_q, hev1_0⟩ := hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)
    obtain ⟨hrk2_q, hev2_0⟩ := hr.2.2.2.2.2.1 _
      (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le _)
    have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 (by dsimp [ℓ_need]; omega)
    have hsync0 : E.sys.actCol tr.P (tr.cols 0) = tr.cols 1 := tr.sync 0 (by dsimp [ℓ_need]; omega)
    have hPT0_H_s : E.sys.actPos tr.P (tr.cols 0 tr.H) < s := by
      have hsH := congrFun hsync0 tr.H
      dsimp [RowActionSystem.actCol] at hsH
      rw [hsH]; exact hcol1.entry_lt_s (Nat.le_refl tr.H)
    have hPT0_rk_s : E.sys.actPos tr.P (tr.cols 0 (formulaSignTest sign φ₁).rk) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono tr.P (hcol0.entry_le_of_le hrk1_q (Nat.le_refl tr.H)) hPT0_H_s)
        hPT0_H_s
    -- Act on `hev1_0` by `tr.P` to reach `tr.cols 1`
    have hev1_1 : EvalCondTest E tr.H (formulaSignTest sign φ₁)
        (asg.actBy tr.P (tr.cols 0 0)) (tr.cols 1) := by
      have hc := evalCondTest_covariant E (formulaSignTest sign φ₁) asg (tr.cols 0)
        hr.1 hcol0 hrk1_q tr.P hPT0_rk_s hev1_0
      rwa [hsync0] at hc
    -- Pass `hev2_0` along `tr.cols 0 → tr.cols 1`
    have hev2_1 : EvalCondTest E tr.H (formulaSignTest (!sign) φ₂)
        (asg.extendTo (tr.cols 1 0)) (tr.cols 1) :=
      evalCondTest_edge E (formulaSignTest (!sign) φ₂) asg hr.1 hrk2_q
        (tr.edges 0 (by dsimp [ℓ_need]; omega)) hev2_0
    -- Convert both to `formulaSignTest _ φ` on `(asg.extendTo (tr.cols 1 0)).compVars σc' σl'`!
    let targetAsg := (asg.extendTo (tr.cols 1 0)).compVars σc' σl'
    have hev2_target : EvalCondTest E tr.H (formulaSignTest (!sign) φ) targetAsg (tr.cols 1) := by
      dsimp [φ₂] at hev2_1
      rw [← formulaSignTest_substFree] at hev2_1
      exact (evalCondTest_substFree E (formulaSignTest (!sign) φ) σc' σl' _ (tr.cols 1)).mp hev2_1
    have hagr_P : ((asg.actBy tr.P (tr.cols 0 0)).compVars σc σl).AgreeBelow targetAsg (N + 1) := by
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have hmem : (σc u, σc' u) ∈ q.cellPairings :=
          List.mem_map_of_mem ((mem_varRange_iff N u).mpr (by omega))
        exact hr.2.2.2.2.2.2.1 _ hmem
      · have hmem : (σl u, σl' u) ∈ q.labelPairings :=
          List.mem_map_of_mem ((mem_varRange_iff N u).mpr (by omega))
        have hlp_u := hr.2.2.2.2.2.2.2.1 _ hmem
        have hs00 : E.sys.actPos tr.P (tr.cols 0 0) = tr.cols 1 0 := congrFun hsync0 0
        dsimp [targetAsg, NameAssignment.actBy, NameAssignment.extendTo, NameAssignment.compVars]
        rw [hs00]; exact hlp_u
    have hev1_target : EvalCondTest E tr.H (formulaSignTest sign φ) targetAsg (tr.cols 1) := by
      dsimp [φ₁] at hev1_1
      rw [← formulaSignTest_substFree] at hev1_1
      have htmp := (evalCondTest_substFree E (formulaSignTest sign φ) σc σl _ (tr.cols 1)).mp hev1_1
      have hmax : (formulaSignTest sign φ).maxVar < N + 1 := by
        rw [formulaSignTest_maxVar_eq]; dsimp [N]; omega
      exact (evalCondTest_agree_below E (formulaSignTest sign φ) hmax hagr_P (tr.cols 1)).mp htmp
    have hv_target : targetAsg.ValidAtTime (tr.cols 1 0) := by
      have hv_ext := asg.validAtTime_extendTo hr.1 (tr.col_zero_mono (a := 0) (b := 1) (by decide) (by dsimp [ℓ_need]; omega))
      exact ⟨fun u => hv_ext.1 (σc' u), fun u => hv_ext.2 (σl' u)⟩
    have hqual_target : FormulaReadQual E tr.H targetAsg (tr.cols 1) [] φ := by
      have h01 := tr.edges 0 (by dsimp [ℓ_need]; omega)
      -- For `u ≤ N`, `σl' u ∈ q.labelNames`, and unbound variables in `φ` are all `≤ N`!
      suffices hgen : ∀ (ψ : AuxFormula) (bL : List Nat),
          ψ.maxVar ≤ N →
          FormulaReadQual E tr.H targetAsg (tr.cols 1) bL ψ from
        hgen φ [] (Nat.le_refl N)
      intro ψ
      induction ψ with
      | atom at_ =>
        intro bL hmx
        cases at_ with
        | readAtom z x y =>
          dsimp [AuxFormula.maxVar, AuxAtom.maxVar] at hmx
          have hz_le : z ≤ N := Nat.le_trans (Nat.le_max_left z (max x y)) hmx
          have hxy_le : max x y ≤ N := Nat.le_trans (Nat.le_max_right z (max x y)) hmx
          have hx_le : x ≤ N := Nat.le_trans (Nat.le_max_left x y) hxy_le
          have hy_le : y ≤ N := Nat.le_trans (Nat.le_max_right x y) hxy_le
          have hq_var : ∀ w : Nat, w ≤ N →
              E.labelTime (targetAsg.labelVal w) = tr.cols 1 0 ∧
              E.fullQual tr.H (targetAsg.labelVal w) (tr.cols 1) := by
            intro w hw
            have hmem : σl' w ∈ q.labelNames :=
              List.mem_append_right _ (List.mem_map_of_mem ((mem_varRange_iff N w).mpr hw))
            obtain ⟨ht0, hq0⟩ := hr.2.2.2.1 (σl' w) hmem
            exact ⟨E.slot_time _ _ _, E.fullQual_edge tr.hH6 ht0 h01 hq0⟩
          exact ⟨Or.inr (hq_var z hz_le), Or.inr (hq_var x hx_le), Or.inr (hq_var y hy_le)⟩
        | _ => trivial
      | neg χ ih => intro bL hmx; exact ih bL hmx
      | conj χ₁ χ₂ ih₁ ih₂ =>
        intro bL hmx; dsimp [AuxFormula.maxVar] at hmx
        exact ⟨ih₁ bL (Nat.le_trans (Nat.le_max_left _ _) hmx),
               ih₂ bL (Nat.le_trans (Nat.le_max_right _ _) hmx)⟩
      | exCell _ χ ih =>
        intro bL hmx; dsimp [AuxFormula.maxVar] at hmx
        exact ih bL (Nat.le_trans (Nat.le_max_right _ _) hmx)
      | exLabel w χ ih =>
        intro bL hmx; dsimp [AuxFormula.maxVar] at hmx
        exact ih (w :: bL) (Nat.le_trans (Nat.le_max_right _ _) hmx)
      | exNum w χ ih =>
        intro bL hmx; dsimp [AuxFormula.maxVar] at hmx
        exact ih (w :: bL) (Nat.le_trans (Nat.le_max_right _ _) hmx)
    let tailCols := fun k => tr.cols (k + 1)
    have htail_edges : ∀ k : Nat, k < 2 * e + 1 →
        E.sys.IsEdge tr.H (tailCols k) (tailCols (k + 1)) :=
      fun k hk => tr.edges (k + 1) (by dsimp [ℓ_need]; omega)
    cases sign
    · exact lemma6_2_no_both_signs e E φ targetAsg tailCols (Nat.le_refl e)
        hv_target hqual_target htail_edges hH7 hrkP hrkN hev2_target hev1_target
    · exact lemma6_2_no_both_signs e E φ targetAsg tailCols (Nat.le_refl e)
        hv_target hqual_target htail_edges hH7 hrkP hrkN hev1_target hev2_target
  constructor
  · intro h1
    apply Classical.byContradiction
    intro hn2
    have hneg2 := (selected_unique_formula_sign hsupply φ₂.depth φ₂ (Nat.le_refl _) hr2).mpr hn2
    exact hno_opp true h1 hneg2
  · intro h2
    apply Classical.byContradiction
    intro hn1
    have hneg1 := (selected_unique_formula_sign hsupply φ₁.depth φ₁ (Nat.le_refl _) hr1).mpr hn1
    exact hno_opp false hneg1 h2

/-- Pairing well-definedness & injectivity on cells (`lines 1666–1667`). -/
theorem cell_pairing_congr_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {c₁ c₁' c₂ c₂' : Nat}
    (hc1 : SelectedCellName θ params arityY c₁)
    (hc1' : SelectedCellName θ params arityY c₁')
    (hc2 : SelectedCellName θ params arityY c₂)
    (hc2' : SelectedCellName θ params arityY c₂')
    (hp1 : SelectedCellPairing θ params arityY c₁ c₁')
    (hp2 : SelectedCellPairing θ params arityY c₂ c₂') :
    CellCongr θ params arityY c₁ c₂ ↔ CellCongr θ params arityY c₁' c₂' := by
  let σc := updateVarMap (updateVarMap (fun _ => cBotName) 0 c₁) 1 c₂
  let σc' := updateVarMap (updateVarMap (fun _ => cBotName) 0 c₁') 1 c₂'
  let σl := fun _ : Nat => zeroLblName
  have hs : IsSelectedAssignment θ params arityY σc σl :=
    ⟨fun u => by
      dsimp [σc, updateVarMap]
      by_cases h1 : u = 1
      · simp only [h1, ↓reduceIte]; exact hc2
      · by_cases h0 : u = 0
        · simp only [h0, ↓reduceIte]; exact hc1
        · simp only [h1, h0, ↓reduceIte]; exact cBotName_selected θ params arityY,
     fun _ => zeroLblName_selected θ params arityY⟩
  have hs' : IsSelectedAssignment θ params arityY σc' σl :=
    ⟨fun u => by
      dsimp [σc', updateVarMap]
      by_cases h1 : u = 1
      · simp only [h1, ↓reduceIte]; exact hc2'
      · by_cases h0 : u = 0
        · simp only [h0, ↓reduceIte]; exact hc1'
        · simp only [h1, h0, ↓reduceIte]; exact cBotName_selected θ params arityY,
     fun _ => zeroLblName_selected θ params arityY⟩
  have hiff := pairing_preserves_satH hsupply (.atom (.cellEq 0 1)) hs hs'
    (fun u _ => by
      dsimp [σc, σc', updateVarMap]
      by_cases h1 : u = 1
      · simp only [h1, ↓reduceIte]; exact hp2
      · by_cases h0 : u = 0
        · simp only [h0, ↓reduceIte]; exact hp1
        · simp only [h1, h0, ↓reduceIte]; exact cBot_self_pairing_selected θ params arityY)
    (fun _ _ => zeroLbl_self_pairing_selected θ params arityY)
  simpa [CellCongr, SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, σc, σc', updateVarMap]
    using hiff

/-- Pairing well-definedness & injectivity on labels (`lines 1666–1667`). -/
theorem label_pairing_congr_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {x₁ x₁' x₂ x₂' : Nat}
    (hx1 : SelectedLabelName θ params arityY x₁)
    (hx1' : SelectedLabelName θ params arityY x₁')
    (hx2 : SelectedLabelName θ params arityY x₂)
    (hx2' : SelectedLabelName θ params arityY x₂')
    (hp1 : SelectedLabelPairing θ params arityY x₁ x₁')
    (hp2 : SelectedLabelPairing θ params arityY x₂ x₂') :
    LabelCongr θ params arityY x₁ x₂ ↔ LabelCongr θ params arityY x₁' x₂' := by
  -- Use `congrToFixedFormula 0` with `0 ↦ x₂` (paired with `x₂'`) and `1 ↦ x₁` (paired with `x₁'`)!
  let φ := congrToFixedFormula 0
  let σc := fun _ : Nat => cBotName
  let σl := updateVarMap (updateVarMap (fun _ => zeroLblName) 1 x₁) 0 x₂
  let σl' := updateVarMap (updateVarMap (fun _ => zeroLblName) 1 x₁') 0 x₂'
  have hs : IsSelectedAssignment θ params arityY σc σl :=
    ⟨fun _ => cBotName_selected θ params arityY,
     fun u => by
       dsimp [σl, updateVarMap]
       by_cases h0 : u = 0
       · simp only [h0, ↓reduceIte]; exact hx2
       · by_cases h1 : u = 1
         · simp only [h1, ↓reduceIte]; exact hx1
         · simp only [h0, h1, ↓reduceIte]; exact zeroLblName_selected θ params arityY⟩
  have hs' : IsSelectedAssignment θ params arityY σc σl' :=
    ⟨fun _ => cBotName_selected θ params arityY,
     fun u => by
       dsimp [σl', updateVarMap]
       by_cases h0 : u = 0
       · simp only [h0, ↓reduceIte]; exact hx2'
       · by_cases h1 : u = 1
         · simp only [h1, ↓reduceIte]; exact hx1'
         · simp only [h0, h1, ↓reduceIte]; exact zeroLblName_selected θ params arityY⟩
  have hpair := pairing_preserves_satH hsupply φ hs hs'
    (fun _ _ => cBot_self_pairing_selected θ params arityY)
    (fun u _ => by
      dsimp [σl, σl', updateVarMap]
      by_cases h0 : u = 0
      · simp only [h0, ↓reduceIte]; exact hp2
      · by_cases h1 : u = 1
        · simp only [h1, ↓reduceIte]; exact hp1
        · simp only [h0, h1, ↓reduceIte]; exact zeroLbl_self_pairing_selected θ params arityY)
  -- Now identify `SatH φ σc σl` with `LabelCongr x₁ x₂` and `SatH φ σc σl'` with `LabelCongr x₁' x₂'`!
  have heval_iff : ∀ {a b : Nat} (ha : SelectedLabelName θ params arityY a)
      (hb : SelectedLabelName θ params arityY b),
      SatH θ params arityY φ σc
        (updateVarMap (updateVarMap (fun _ => zeroLblName) 1 a) 0 b) ↔
      LabelCongr θ params arityY a b := by
    intro a b ha hb
    let τl := updateVarMap (updateVarMap (fun _ => zeroLblName) 1 a) 0 b
    have hτ_sel : ∀ z : Nat, SelectedLabelName θ params arityY (τl z) := by
      intro z; dsimp [τl, updateVarMap]
      by_cases h0 : z = 0
      · simp only [h0, ↓reduceIte]; exact hb
      · by_cases h1 : z = 1
        · simp only [h1, ↓reduceIte]; exact ha
        · simp only [h0, h1, ↓reduceIte]; exact zeroLblName_selected θ params arityY
    have hτ1 : τl 1 = a := rfl
    have hτ0 : τl 0 = b := rfl
    have hsel1 : ∀ {u : Nat}, SelectedLabelName θ params arityY u →
        ∀ z : Nat, SelectedLabelName θ params arityY (updateVarMap τl 2 u z) := by
      intro u hu z; dsimp [updateVarMap]
      by_cases hz : z = 2 <;> simp [hz, hu, hτ_sel z]
    have hsel2 : ∀ {u v : Nat},
        SelectedLabelName θ params arityY u → SelectedLabelName θ params arityY v →
        ∀ z : Nat, SelectedLabelName θ params arityY
          (updateVarMap (updateVarMap τl 2 u) 3 v z) := by
      intro u v hu hv z
      by_cases hz : z = 3
      · subst hz; dsimp [updateVarMap]; simp [hv]
      · have heq_z : updateVarMap (updateVarMap τl 2 u) 3 v z = updateVarMap τl 2 u z := by
          dsimp [updateVarMap]; simp [hz]
        rw [heq_z]; exact hsel1 hu z
    change SatH θ params arityY (congrToFixedFormula 0) σc τl ↔ LabelCongr θ params arityY a b
    unfold congrToFixedFormula
    dsimp only
    rw [satH_conj_iff hsupply, satH_conj_iff hsupply, satH_conj_iff hsupply, satH_conj_iff hsupply]
    have e1 : SatH θ params arityY
        (allCellAux 2 (iffAux (.atom (.labelHasCell 1 2)) (.atom (.labelHasCell 0 2)))) σc τl ↔
        (∀ c : Nat, SelectedCellName θ params arityY c →
          (SelectedTest θ params arityY (.atomSign true (.labelHasCell a c)) ↔
           SelectedTest θ params arityY (.atomSign true (.labelHasCell b c)))) := by
      rw [satH_allCellAux_iff hsupply _ _ hτ_sel]
      constructor <;> intro h c hc
      · have h1 := (satH_iffAux_iff hsupply _ _ hτ_sel).mp (h c hc)
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h1
        simpa [hτ1, hτ0] using h1
      · refine (satH_iffAux_iff hsupply _ _ hτ_sel).mpr ?_
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
        simpa [hτ1, hτ0] using h c hc
    have e2 : SatH θ params arityY
        (allCellAux 2
          (impAux (.conj (.atom (.labelHasCell 1 2)) (.atom (.cellIsBottom 2)))
            (.atom (.numEq 1 0)))) σc τl ↔
        (∀ c : Nat, SelectedCellName θ params arityY c →
          SelectedTest θ params arityY (.atomSign true (.labelHasCell a c)) →
          SelectedTest θ params arityY (.atomSign true (.cellIsBottom c)) →
          SelectedTest θ params arityY (.atomSign true (.numEq a b))) := by
      rw [satH_allCellAux_iff hsupply _ _ hτ_sel]
      constructor <;> intro h c hc
      · intro hac hbot
        have h1 := (satH_impAux_iff hsupply _ _ hτ_sel).mp (h c hc)
        have h2 : SatH θ params arityY
            (.conj (.atom (.labelHasCell 1 2)) (.atom (.cellIsBottom 2)))
            (updateVarMap σc 2 c) τl := by
          rw [satH_conj_iff hsupply]
          dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
          simpa [hτ1] using ⟨hac, hbot⟩
        have h3 := h1 h2
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars] at h3
        simpa [hτ1, hτ0] using h3
      · refine (satH_impAux_iff hsupply _ _ hτ_sel).mpr ?_
        rw [satH_conj_iff hsupply]
        intro ⟨h1, h2⟩
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h1 h2 ⊢
        rw [hτ1] at h1
        rw [hτ1, hτ0]
        exact h c hc h1 h2
    have e3 : SatH θ params arityY
        (allLabelAux 2 (allLabelAux 3
          (iffAux (.atom (.readAtom 1 2 3)) (.atom (.readAtom 0 2 3))))) σc τl ↔
        (∀ u v : Nat, SelectedLabelName θ params arityY u → SelectedLabelName θ params arityY v →
          (SelectedTest θ params arityY (.atomSign true (.readAtom a u v)) ↔
           SelectedTest θ params arityY (.atomSign true (.readAtom b u v)))) := by
      rw [satH_allLabelAux_iff hsupply _ _ hτ_sel]
      constructor <;> intro h u
      · intro v hu hv
        have h1 := (satH_allLabelAux_iff hsupply _ _ (hsel1 hu)).mp (h u hu) v hv
        have h2 := (satH_iffAux_iff hsupply _ _ (hsel2 hu hv)).mp h1
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h2
        simpa [hτ1, hτ0] using h2
      · intro hu
        refine (satH_allLabelAux_iff hsupply _ _ (hsel1 hu)).mpr (fun v hv => ?_)
        refine (satH_iffAux_iff hsupply _ _ (hsel2 hu hv)).mpr ?_
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
        simpa [hτ1, hτ0] using h u v hu hv
    have e4 : SatH θ params arityY
        (allLabelAux 2 (allLabelAux 3
          (iffAux (.atom (.readAtom 2 1 3)) (.atom (.readAtom 2 0 3))))) σc τl ↔
        (∀ u v : Nat, SelectedLabelName θ params arityY u → SelectedLabelName θ params arityY v →
          (SelectedTest θ params arityY (.atomSign true (.readAtom u a v)) ↔
           SelectedTest θ params arityY (.atomSign true (.readAtom u b v)))) := by
      rw [satH_allLabelAux_iff hsupply _ _ hτ_sel]
      constructor <;> intro h u
      · intro v hu hv
        have h1 := (satH_allLabelAux_iff hsupply _ _ (hsel1 hu)).mp (h u hu) v hv
        have h2 := (satH_iffAux_iff hsupply _ _ (hsel2 hu hv)).mp h1
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h2
        simpa [hτ1, hτ0] using h2
      · intro hu
        refine (satH_allLabelAux_iff hsupply _ _ (hsel1 hu)).mpr (fun v hv => ?_)
        refine (satH_iffAux_iff hsupply _ _ (hsel2 hu hv)).mpr ?_
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
        simpa [hτ1, hτ0] using h u v hu hv
    have e5 : SatH θ params arityY
        (allLabelAux 2 (allLabelAux 3
          (iffAux (.atom (.readAtom 2 3 1)) (.atom (.readAtom 2 3 0))))) σc τl ↔
        (∀ u v : Nat, SelectedLabelName θ params arityY u → SelectedLabelName θ params arityY v →
          (SelectedTest θ params arityY (.atomSign true (.readAtom u v a)) ↔
           SelectedTest θ params arityY (.atomSign true (.readAtom u v b)))) := by
      rw [satH_allLabelAux_iff hsupply _ _ hτ_sel]
      constructor <;> intro h u
      · intro v hu hv
        have h1 := (satH_allLabelAux_iff hsupply _ _ (hsel1 hu)).mp (h u hu) v hv
        have h2 := (satH_iffAux_iff hsupply _ _ (hsel2 hu hv)).mp h1
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap] at h2
        simpa [hτ1, hτ0] using h2
      · intro hu
        refine (satH_allLabelAux_iff hsupply _ _ (hsel1 hu)).mpr (fun v hv => ?_)
        refine (satH_iffAux_iff hsupply _ _ (hsel2 hu hv)).mpr ?_
        dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, updateVarMap]
        simpa [hτ1, hτ0] using h u v hu hv
    rw [e1, e2, e3, e4, e5]
    exact Iff.rfl
  exact (heval_iff hx1 hx2).symm.trans (hpair.trans (heval_iff hx1' hx2'))

/-- Pointwise fixation of cells `< cCritName` (`line 1670`): `Fix(P, p_{\mathbf{c}})`. -/
theorem cell_pairing_fixed_below_crit
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {c c' : Nat}
    (hc : SelectedCellName θ params arityY c)
    (hc' : SelectedCellName θ params arityY c')
    (hpair : SelectedCellPairing θ params arityY c c')
    (hlt : SelectedTest θ params arityY (.atomSign true (.cellLt c cCritName))) :
    CellCongr θ params arityY c' c := by
  let q : Condition :=
    { cellNames := [c, c'], labelNames := [], bottomNames := [],
      tests := [.atomSign true (.cellLt c cCritName)],
      cellPairings := [(c, c')], labelPairings := [], records := [], pinsInit := true }
  refine selected_consequence_closed hsupply q
    (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h1
      · exact hc
      · simp only [List.mem_singleton] at h1; subst h1; exact hc')
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hm => by dsimp [q] at hm; simp only [List.mem_singleton] at hm; subst hm; exact hlt)
    (fun _ hm => by dsimp [q] at hm; simp only [List.mem_singleton] at hm; subst hm; exact hpair)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (.atomSign true (.cellEq c' c)) 1 7 (Nat.le_refl 1) ?_
  intro s E tr asg _ hr
  have hpc_eq := hr.2.2.2.2.2.2.1 (c, c') (List.mem_singleton.mpr rfl)
  have hlt_ev := (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
  have hcCrit_eq := (hr.2.1 rfl).2.1
  dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo] at hlt_ev ⊢
  rw [← hpc_eq]
  rw [hcCrit_eq] at hlt_ev
  have hwf_c : (asg.cellVal c).WellFormedAt E.sys.baseTop (tr.cols 0 0) := hr.1.1 c
  exact E.sys.actCell_fixes_below tr.P hwf_c tr.fixP hlt_ev

/-- **Pointwise Fixation of Labels `< cCritName` (`lines 1670–1677`)**:
    Combining `Fix(P, p_{\mathbf{c}})`, `Lemma 6.1` (`P X \preceq X|_{T_0}`),
    `formulaSignTest_monotone`, and `congrToFixedFormula`! -/
theorem label_pairing_fixed_below_crit
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {x₀ x' : Nat}
    (hx₀ : SelectedLabelName θ params arityY x₀)
    (hx' : SelectedLabelName θ params arityY x')
    (hpair : SelectedLabelPairing θ params arityY x₀ x')
    (hlt : SelectedTest θ params arityY (.atomSign true (.labelCellLt x₀ cCritName))) :
    LabelCongr θ params arityY x' x₀ := by
  apply Classical.byContradiction
  intro hnot
  let φ := congrToFixedFormula x₀
  let σl_x0 := updateVarMap (updateVarMap (fun _ => zeroLblName) (x₀ + 1) x₀) x₀ x₀
  let σl_x' := updateVarMap (updateVarMap (fun _ => zeroLblName) (x₀ + 1) x') x₀ x₀
  have hpos_x0 : SatH θ params arityY φ id σl_x0 :=
    (satH_congrToFixedFormula_iff hsupply hx₀ hx₀).mpr (labelCongr_refl hsupply)
  have hnot_pos_x' : ¬ SatH θ params arityY φ id σl_x' :=
    fun hp => hnot ((satH_congrToFixedFormula_iff hsupply hx₀ hx').mp hp)
  have hr_x' : FormulaReadSelected θ params arityY [] (φ.substFree id σl_x') :=
    formulaReadSelected_substFree_of_all φ [] id σl_x' (fun z => Or.inr (by
      dsimp [σl_x', updateVarMap]
      by_cases h1 : z = x₀
      · simp only [h1, ↓reduceIte]; exact hx₀
      · by_cases h2 : z = x₀ + 1
        · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h1 hp)), ite_eq_left_iff.mpr (fun hn => False.elim (hn h2))]; exact hx'
        · simp only [h1, h2, ↓reduceIte]; exact zeroLblName_selected θ params arityY))
  have hneg_x' : SelectedTest θ params arityY (formulaSignTest false (φ.substFree id σl_x')) :=
    (selected_unique_formula_sign hsupply _ _ (Nat.le_refl _) hr_x').mpr hnot_pos_x'
  let e := φ.depth
  let ℓ_need := (2 * e + 1) + 1
  let H_need := max 7 (max (formulaSignTest true φ).rk (formulaSignTest false φ).rk)
  let q : Condition :=
    { cellNames := []
      labelNames := [zeroLblName, x₀, x']
      bottomNames := []
      tests := [.atomSign true (.labelCellLt x₀ cCritName),
                formulaSignTest true (φ.substFree id σl_x0),
                formulaSignTest false (φ.substFree id σl_x')]
      cellPairings := []
      labelPairings := [(x₀, x')]
      records := []
      pinsInit := true }
  have hopen := selected_common_realization hsupply q
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h1
      · exact zeroLblName_selected θ params arityY
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hx₀
        · simp only [List.mem_singleton] at h2; subst h2; exact hx')
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun A hA => by
      rcases List.mem_cons.mp hA with rfl | h1
      · exact hlt
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hpos_x0
        · simp only [List.mem_singleton] at h2; subst h2; exact hneg_x')
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hm => by dsimp [q] at hm; simp only [List.mem_singleton] at hm; subst hm; exact hpair)
    (fun _ h => False.elim (List.not_mem_nil h))
  obtain ⟨s, E, tr, asg, hH_ge, hr⟩ := hopen ℓ_need H_need (by dsimp [ℓ_need]; omega)
  have hH7 : 7 ≤ tr.H := Nat.le_trans (Nat.le_max_left _ _) hH_ge
  have hrk_both := Nat.le_trans (Nat.le_max_right _ _) hH_ge
  have hrkP : (formulaSignTest true φ).rk ≤ tr.H := Nat.le_trans (Nat.le_max_left _ _) hrk_both
  have hrkN : (formulaSignTest false φ).rk ≤ tr.H := Nat.le_trans (Nat.le_max_right _ _) hrk_both
  have h01 := tr.edges 0 (by dsimp [ℓ_need]; omega)
  have hcol1 : IsColumn s tr.H (tr.cols 1) := h01.2.1
  have hT1_0_s : tr.cols 1 0 < s := hcol1.entry_lt_s (Nat.zero_le tr.H)
  have h0_le_1 : tr.cols 0 0 ≤ tr.cols 1 0 := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by dsimp [ℓ_need]; omega)
  have hPT0_0 : E.sys.actPos tr.P (tr.cols 0 0) = tr.cols 1 0 :=
    congrFun (tr.sync 0 (by dsimp [ℓ_need]; omega)) 0
  have hlt_0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
  obtain ⟨hrk_p0, hp_0⟩ := hr.2.2.2.2.2.1 _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨hrk_n0, hn_0⟩ := hr.2.2.2.2.2.1 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  -- Pass `hp_0` and `hn_0` along `tr.cols 0 → tr.cols 1`
  let asg1 := asg.extendTo (tr.cols 1 0)
  have hv1 : asg1.ValidAtTime (tr.cols 1 0) := asg.validAtTime_extendTo hr.1 h0_le_1
  have hp_1 := evalCondTest_edge E _ asg hr.1 hrk_p0 h01 hp_0
  have hn_1 := evalCondTest_edge E _ asg hr.1 hrk_n0 h01 hn_0
  rw [← formulaSignTest_substFree] at hp_1 hn_1
  have hp_comp := (evalCondTest_substFree E (formulaSignTest true φ) id σl_x0 asg1 (tr.cols 1)).mp hp_1
  have hn_comp := (evalCondTest_substFree E (formulaSignTest false φ) id σl_x' asg1 (tr.cols 1)).mp hn_1
  -- Show `(asg1.compVars id σl_x').LabelMonoAt (asg1.compVars id σl_x0) (tr.cols 1 0)` via Lemma 6.1!
  let X₀ := asg.labelVal x₀
  have htX₀ : E.labelTime X₀ = tr.cols 0 0 := hr.1.2 x₀
  have hcCrit := (hr.2.1 rfl).2.1
  dsimp [EvalCondTest, EvalAtomSign] at hlt_0
  rw [hcCrit] at hlt_0
  have hPX_le_X1 : E.labelLe (E.slot X₀ (tr.cols 1 0) tr.P) (E.extLabel X₀ (tr.cols 1 0)) := by
    have hback := E.lemma6_1_back_order X₀ tr.P tr.pc tr.Ac hlt_0 tr.fixP
      (by rw [htX₀, hPT0_0]; exact hT1_0_s)
    dsimp [TrialLevelEnv.extLabel]
    rwa [htX₀, hPT0_0] at hback
  have hpair_ev : E.slot X₀ (tr.cols 1 0) tr.P = asg1.labelVal x' :=
    hr.2.2.2.2.2.2.2.1 (x₀, x') (List.mem_singleton.mpr rfl)
  have hPX_cell : E.labelCell (asg1.labelVal x') = E.labelCell (asg1.labelVal x₀) := by
    rw [← hpair_ev]
    dsimp [asg1, NameAssignment.extendTo, TrialLevelEnv.extLabel]
    rw [E.slot_cell X₀ (tr.cols 1 0) tr.P (by rw [htX₀, hPT0_0]; exact Nat.le_refl _) hT1_0_s,
        E.slot_cell X₀ (tr.cols 1 0) E.sys.idRow (by rw [E.sys.act_id, htX₀]; exact h0_le_1) hT1_0_s,
        E.sys.actCell_id,
        E.sys.actCell_fixes_below tr.P (E.labelCell_wf X₀) tr.fixP hlt_0]
  have hmono : (asg1.compVars id σl_x').LabelMonoAt (asg1.compVars id σl_x0) (tr.cols 1 0) := by
    refine ⟨rfl,
            ⟨hv1.1, fun w => hv1.2 (σl_x' w)⟩,
            ⟨hv1.1, fun w => hv1.2 (σl_x0 w)⟩,
            fun w => ?_⟩
    dsimp [NameAssignment.compVars, σl_x', σl_x0, updateVarMap]
    by_cases hw0 : w = x₀
    · subst hw0; simp [E.labelLe_refl]
    · by_cases hw1 : w = x₀ + 1
      · subst hw1
        simp only [hw0, ↓reduceIte]
        rw [← hpair_ev] at hPX_cell ⊢
        exact ⟨hPX_cell, hPX_le_X1⟩
      · simp [hw0, hw1, E.labelLe_refl]
  -- Lift `hn_comp` from `σl_x'` to `σl_x0` by `formulaSignTest_monotone`!
  have hn_lifted : EvalCondTest E tr.H (formulaSignTest false φ)
      (asg1.compVars id σl_x0) (tr.cols 1) :=
    formulaSignTest_monotone E φ false hcol1 hrkN hmono hn_comp
  have hqx0_1 : E.labelTime ((asg1.compVars id σl_x0).labelVal x₀) = tr.cols 1 0 ∧
      E.fullQual tr.H ((asg1.compVars id σl_x0).labelVal x₀) (tr.cols 1) := by
    have ⟨ht, hq⟩ := hr.2.2.2.1 x₀ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hσ0 : σl_x0 x₀ = x₀ := by dsimp [σl_x0, updateVarMap]; simp
    dsimp [NameAssignment.compVars, asg1, NameAssignment.extendTo]
    rw [hσ0]
    exact ⟨E.slot_time _ _ _, E.fullQual_edge tr.hH6 ht h01 hq⟩
  have hqu_1 : E.labelTime ((asg1.compVars id σl_x0).labelVal (x₀ + 1)) = tr.cols 1 0 ∧
      E.fullQual tr.H ((asg1.compVars id σl_x0).labelVal (x₀ + 1)) (tr.cols 1) := by
    have ⟨ht, hq⟩ := hr.2.2.2.1 x₀ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne : x₀ + 1 ≠ x₀ := by omega
    have hσu : σl_x0 (x₀ + 1) = x₀ := by dsimp [σl_x0, updateVarMap]; simp only [hne, ↓reduceIte]
    dsimp [NameAssignment.compVars, asg1, NameAssignment.extendTo]
    rw [hσu]
    exact ⟨E.slot_time _ _ _, E.fullQual_edge tr.hH6 ht h01 hq⟩
  have hqual1 : FormulaReadQual E tr.H (asg1.compVars id σl_x0) (tr.cols 1) [] φ :=
    congrToFixedFormula_readQual E (asg1.compVars id σl_x0) (tr.cols 1) x₀ hqx0_1 hqu_1
  exact lemma6_2_no_both_signs e E φ (asg1.compVars id σl_x0) (fun k => tr.cols (k + 1))
    (Nat.le_refl e) ⟨hv1.1, fun w => hv1.2 (σl_x0 w)⟩ hqual1
    (fun k hk => tr.edges (k + 1) (by dsimp [ℓ_need]; omega))
    hH7 hrkP hrkN hp_comp hn_lifted

/-- Induced elementary self-map `hCell : HCell → HCell` and `hLabel : HLabel → HLabel` (`Lemma 8.1`). -/
noncomputable def hCell {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (c : HCell θ params arityY) : HCell θ params arityY :=
  let h := Classical.indefiniteDescription
    (fun c' => SelectedCellName θ params arityY c' ∧ SelectedCellPairing θ params arityY c.code c')
    (selected_cell_has_pairing c.is_sel)
  toHCell hsupply h.1 h.2.1

noncomputable def hLabel {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (x : HLabel θ params arityY) : HLabel θ params arityY :=
  let h := Classical.indefiniteDescription
    (fun x' => SelectedLabelName θ params arityY x' ∧ SelectedLabelPairing θ params arityY x.code x')
    (selected_label_has_pairing x.is_sel)
  toHLabel hsupply h.1 h.2.1

theorem hCell_agrees_with_any_pairing
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (c : HCell θ params arityY) {c' : Nat}
    (hc' : SelectedCellName θ params arityY c')
    (hp : SelectedCellPairing θ params arityY c.code c') :
    CellCongr θ params arityY (hCell hsupply c).code c' := by
  let ch := Classical.indefiniteDescription
    (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY c.code w)
    (selected_cell_has_pairing c.is_sel)
  have h1 : CellCongr θ params arityY (repCell θ params arityY ch.1) ch.1 :=
    (repCell_spec hsupply ch.2.1).2.1
  have h2 : CellCongr θ params arityY ch.1 c' :=
    (cell_pairing_congr_iff hsupply c.is_sel ch.2.1 c.is_sel hc' ch.2.2 hp).mp
      (cellCongr_refl hsupply c.code)
  exact cellCongr_trans hsupply h1 h2

theorem hLabel_agrees_with_any_pairing
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (x : HLabel θ params arityY) {x' : Nat}
    (hx' : SelectedLabelName θ params arityY x')
    (hp : SelectedLabelPairing θ params arityY x.code x') :
    LabelCongr θ params arityY (hLabel hsupply x).code x' := by
  let ch := Classical.indefiniteDescription
    (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY x.code w)
    (selected_label_has_pairing x.is_sel)
  have h1 : LabelCongr θ params arityY (repLabel θ params arityY ch.1) ch.1 :=
    (repLabel_spec hsupply ch.2.1).2.1
  have h2 : LabelCongr θ params arityY ch.1 x' :=
    (label_pairing_congr_iff hsupply x.is_sel ch.2.1 x.is_sel hx' ch.2.2 hp).mp
      (labelCongr_refl hsupply)
  exact labelCongr_trans hsupply h1 h2

/-- Selected cell `≤` predicate on a label `x` and cell `d`:
    `\Vdash (\mathrm{Cell}(x) = d)` or `\Vdash (\mathrm{Cell}(x) < d)`. -/
def SelectedLabelCellLe (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (x d : Nat) : Prop :=
  SelectedTest θ params arityY (.atomSign true (.labelHasCell x d)) ∨
  SelectedTest θ params arityY (.atomSign true (.labelCellLt x d))

/-- **Record Reading Scheme `(6.1)` (`one:target`, lines 1020 & 1679–1688)**:
    For any selected record `r` whose unbound `readAtom` variables lie in `[r.uVar, r.yVar]` or
    are selected labels, with `r.pLabels` disjoint from `{r.uVar, r.yVar}`, and for any selected
    labels `x, y` with pairing `(x, x')`,
    `\Vdash R(r.zName, x, y)` iff `Cell(x) ≤ d`, `Cell(y) < c`, and `SatH r.phi id σl_img`! -/
theorem selected_record_reading_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (r : RecordReq)
    (hrec : SelectedRecord θ params arityY r)
    (hz : SelectedLabelName θ params arityY r.zName)
    (hc : SelectedCellName θ params arityY r.cCell)
    (hd : SelectedCellName θ params arityY r.dCell)
    (hpC : ∀ w ∈ r.pCells, SelectedCellName θ params arityY w)
    (hpL : ∀ w ∈ r.pLabels, SelectedLabelName θ params arityY w)
    (hpL_disj : ∀ w ∈ r.pLabels, w ≠ r.uVar ∧ w ≠ r.yVar)
    (hread_phi : FormulaReadSelected θ params arityY [r.uVar, r.yVar] r.phi)
    {x x' y : Nat}
    (hx : SelectedLabelName θ params arityY x)
    (hx' : SelectedLabelName θ params arityY x')
    (hy : SelectedLabelName θ params arityY y)
    (hpair_x : SelectedLabelPairing θ params arityY x x') :
    let σl_img := updateVarMap (updateVarMap id r.uVar x') r.yVar y
    SelectedTest θ params arityY (.atomSign true (.readAtom r.zName x y)) ↔
      (SelectedLabelCellLe θ params arityY x r.dCell ∧
       SelectedTest θ params arityY (.atomSign true (.labelCellLt y r.cCell)) ∧
       SatH θ params arityY r.phi id σl_img) := by
  intro σl_img
  let φ_img := r.phi.substFree id σl_img
  have hr_img : FormulaReadSelected θ params arityY [] φ_img :=
    formulaReadSelected_substFree r.phi [r.uVar, r.yVar] [] id σl_img hread_phi (fun w hw => by
      dsimp [σl_img, updateVarMap]
      by_cases hwy : w = r.yVar
      · simp only [hwy, ↓reduceIte]; exact Or.inr hy
      · by_cases hwu : w = r.uVar
        · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hwy hp)), ite_eq_left_iff.mpr (fun hn => False.elim (hn hwu))]; exact Or.inr hx'
        · simp only [hwy, hwu, ↓reduceIte]
          rcases hw with hm | hs
          · rcases List.mem_cons.mp hm with he1 | htl
            · exact False.elim (hwu he1)
            · simp only [List.mem_singleton] at htl
              exact False.elim (hwy htl)
          · exact Or.inr hs)
  have hr_rd : FormulaReadSelected θ params arityY [] (.atom (.readAtom r.zName x y)) :=
    ⟨Or.inr hz, Or.inr hx, Or.inr hy⟩
  have hclash_in_range : ∀ (sign : Bool),
      SelectedLabelCellLe θ params arityY x r.dCell →
      SelectedTest θ params arityY (.atomSign true (.labelCellLt y r.cCell)) →
      SelectedTest θ params arityY (.atomSign sign (.readAtom r.zName x y)) →
      SelectedTest θ params arityY (formulaSignTest (!sign) φ_img) →
      False := by
    intro sign hxLe hyLt hR_sign hPhi_opp
    have ⟨xRangeTest, hxRange_sel, hxRange_imp⟩ :
        ∃ A : CondTest, SelectedTest θ params arityY A ∧
          ∀ {s H : Nat} (E : TrialLevelEnv s) (asg : NameAssignment E) (T : Nat → Nat),
            EvalCondTest E H A asg T →
              CellLe (E.labelCell (asg.labelVal x)) (asg.cellVal r.dCell) := by
      rcases hxLe with heq_sel | hlt_sel
      · exact ⟨.atomSign true (.labelHasCell x r.dCell), heq_sel, fun _ _ _ h => Or.inl h⟩
      · exact ⟨.atomSign true (.labelCellLt x r.dCell), hlt_sel, fun _ _ _ h => Or.inr h⟩
    let q : Condition :=
      { cellNames := r.cCell :: r.dCell :: r.pCells
        labelNames := r.zName :: x :: x' :: y :: r.pLabels
        bottomNames := []
        tests := [.atomSign sign (.readAtom r.zName x y),
                  xRangeTest,
                  .atomSign true (.labelCellLt y r.cCell),
                  formulaSignTest (!sign) φ_img]
        cellPairings := []
        labelPairings := [(x, x')]
        records := [r]
        pinsInit := true }
    have hopen := selected_common_realization hsupply q
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h1
        · exact hc
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hd
          · exact hpC w h2)
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h1
        · exact hz
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hx
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hx'
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hy
              · exact hpL w h4)
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | h1
        · exact hR_sign
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hxRange_sel
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hyLt
            · simp only [List.mem_singleton] at h3; subst h3; exact hPhi_opp)
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun lp hlp => by dsimp [q] at hlp; simp only [List.mem_singleton] at hlp; subst hlp; exact hpair_x)
      (fun rc hrc => by dsimp [q] at hrc; simp only [List.mem_singleton] at hrc; subst hrc; exact hrec)
    let ℓ_clash := max 2 (recordClashEdges r.phi)
    have hℓ_ge2 : 2 ≤ ℓ_clash := Nat.le_max_left 2 (recordClashEdges r.phi)
    have hℓ_clash : recordClashEdges r.phi ≤ ℓ_clash := Nat.le_max_right 2 (recordClashEdges r.phi)
    let H_need := max 8 (max (recordSourceRank r.phi) (formulaSignTest (!sign) r.phi).rk)
    obtain ⟨s, E, tr, asg, hH_ge, hr⟩ := hopen ℓ_clash H_need (by omega)
    obtain ⟨hrk_src, hne_uy, O, origLbls, havO, hOPO, hPOU, hdE, hcE, hdlc, hPdlc,
            _, hpL_orig, hzEq, hzQ⟩ := hr.2.2.2.2.2.2.2.2 r (List.mem_singleton.mpr rfl)
    have hrd0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
    have hxr0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
    have hyr0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
    obtain ⟨hrk_ophi, hophi0⟩ := hr.2.2.2.2.2.1 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
    have hxLe_ev : CellLe (E.labelCell (asg.labelVal x)) (asg.cellVal r.dCell) :=
      hxRange_imp E asg (tr.cols 0) hxr0
    have h01 := tr.edges 0 (by omega)
    have hcol1 : IsColumn s tr.H (tr.cols 1) := h01.2.1
    have hT1_s : tr.cols 1 0 < s := hcol1.entry_lt_s (Nat.zero_le tr.H)
    have h0_le_1 : tr.cols 0 0 ≤ tr.cols 1 0 := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by omega)
    have hophi1 := evalCondTest_edge E _ asg hr.1 hrk_ophi h01 hophi0
    dsimp [φ_img] at hophi1
    rw [← formulaSignTest_substFree] at hophi1
    let asgPU := (asg.extendTo (tr.cols 1 0)).compVars id σl_img
    have hophi_PU : EvalCondTest E tr.H (formulaSignTest (!sign) r.phi) asgPU (tr.cols 1) :=
      (evalCondTest_substFree E (formulaSignTest (!sign) r.phi) id σl_img _ (tr.cols 1)).mp hophi1
    have hv_ext := asg.validAtTime_extendTo hr.1 h0_le_1
    have hv_PU : asgPU.ValidAtTime (tr.cols 1 0) :=
      ⟨hv_ext.1, fun w => hv_ext.2 (σl_img w)⟩
    have hpL_qual : ∀ pr : Nat × E.Label,
        pr ∈ r.pLabels.map (fun w => (w, origLbls w)) →
        E.labelTime pr.2 = O 0 ∧ E.fullQual tr.H pr.2 O := by
      intro pr hpr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpr
      exact ⟨(hpL_orig w hw).1, (hpL_orig w hw).2.1⟩
    have hpC_PU : ∀ pr : Nat × CellVal,
        pr ∈ r.pCells.map (fun w => (w, asg.cellVal w)) →
        asgPU.cellVal pr.1 = pr.2 := by
      intro pr hpr
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hpr
      rfl
    have hO_le_0 : O 0 ≤ tr.cols 0 0 := by
      have := hOPO.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
      have := hOPO.2.2.1
      have := hPOU.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
      have := hPOU.2.2.1
      omega
    have hpL_PU : ∀ pr : Nat × E.Label,
        pr ∈ r.pLabels.map (fun w => (w, origLbls w)) →
        asgPU.labelVal pr.1 = E.extLabel pr.2 (tr.cols 1 0) := by
      intro pr hpr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨hne_wu, hne_wy⟩ := hpL_disj w hw
      obtain ⟨ht_ow, _, hext_ow⟩ := hpL_orig w hw
      have hσ_w : σl_img w = w := by
        dsimp [σl_img, updateVarMap]; simp [hne_wu, hne_wy]
      dsimp [asgPU, NameAssignment.compVars, NameAssignment.extendTo, TrialLevelEnv.extLabel] at hext_ow ⊢
      rw [hσ_w, ← hext_ow,
          E.slot_comp (origLbls w) (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow E.sys.idRow
            (by rw [E.sys.act_id, ht_ow]; exact hO_le_0)
            (by rw [E.sys.act_id]; exact h0_le_1) hT1_s,
          E.sys.comp_id_left]
    have hu_PU : asgPU.labelVal r.uVar = E.slot (asg.labelVal x) (tr.cols 1 0) tr.P := by
      have hσ_u : σl_img r.uVar = x' := by
        dsimp [σl_img, updateVarMap]; simp [hne_uy]
      have hpair_ev := hr.2.2.2.2.2.2.2.1 (x, x') (List.mem_singleton.mpr rfl)
      dsimp [asgPU, NameAssignment.compVars, NameAssignment.extendTo]
      rw [hσ_u, hpair_ev]
    have hy_PU : asgPU.labelVal r.yVar = E.extLabel (asg.labelVal y) (tr.cols 1 0) := by
      have hσ_y : σl_img r.yVar = y := by dsimp [σl_img, updateVarMap]; simp
      dsimp [asgPU, NameAssignment.compVars, NameAssignment.extendTo]
      rw [hσ_y]
    obtain ⟨htx0, hqx0⟩ := hr.2.2.2.1 x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨hty0, hqy0⟩ := hr.2.2.2.1 y
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    dsimp [EvalCondTest, EvalAtomSign] at hrd0 hyr0
    rw [hzEq] at hrd0 hzQ
    exact tr.prop74.prop7_4_reading_clash r.phi r.uVar r.yVar O tr.cols tr.P
      (r.pCells.map (fun w => (w, asg.cellVal w)))
      (r.pLabels.map (fun w => (w, origLbls w)))
      (asg.cellVal r.dCell) (asg.cellVal r.cCell)
      (asg.labelVal x) (asg.labelVal y) asgPU sign
      hrk_src hne_uy havO hOPO hPOU
      (fun i hi => tr.edges i (by omega))
      (fun i hi => tr.sync i (by omega))
      hdE hcE hdlc hPdlc hpL_qual hzQ
      htx0 hqx0 hty0 hqy0 hxLe_ev hyr0
      hv_PU hpC_PU hpL_PU hu_PU hy_PU hrd0 hophi_PU
  constructor
  · intro hRpos
    have hcellLe_or : SelectedLabelCellLe θ params arityY x r.dCell := by
      apply Classical.byContradiction
      intro hnot_le
      have hneg_eq := (selected_unique_formula_sign hsupply 0 (.atom (.labelHasCell x r.dCell))
        (Nat.zero_le 0) trivial).mpr (fun he => hnot_le (Or.inl he))
      have hneg_lt := (selected_unique_formula_sign hsupply 0 (.atom (.labelCellLt x r.dCell))
        (Nat.zero_le 0) trivial).mpr (fun hl => hnot_le (Or.inr hl))
      let q : Condition :=
        { cellNames := r.cCell :: r.dCell :: r.pCells
          labelNames := r.zName :: x :: y :: r.pLabels
          bottomNames := []
          tests := [.atomSign true (.readAtom r.zName x y),
                    .atomSign false (.labelHasCell x r.dCell),
                    .atomSign false (.labelCellLt x r.dCell)]
          cellPairings := [], labelPairings := [], records := [r], pinsInit := true }
      have hopen := selected_common_realization hsupply q
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | h1
          · exact hc
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hd
            · exact hpC w h2)
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | h1
          · exact hz
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hx
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hy
              · exact hpL w h3)
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | h1
          · exact hRpos
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hneg_eq
            · simp only [List.mem_singleton] at h2; subst h2; exact hneg_lt)
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun rc hrc => by dsimp [q] at hrc; simp only [List.mem_singleton] at hrc; subst hrc; exact hrec)
      obtain ⟨s, E, tr, asg, _, hr⟩ := hopen 2 8 (by decide)
      have hrd := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      have hne_ev := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
      have hnl_ev := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
      obtain ⟨_, _, O, origLbls, _, _, _, _, _, _, _, _, _, hzEq, _⟩ :=
        hr.2.2.2.2.2.2.2.2 r (List.mem_singleton.mpr rfl)
      dsimp [EvalCondTest, EvalAtomSign] at hrd hne_ev hnl_ev
      rw [hzEq] at hrd
      have hout := (E.mkRecordLabel_outside_range r.phi r.uVar r.yVar O (E.sys.actCol tr.P O) tr.P
        (r.pCells.map (fun w => (w, asg.cellVal w)))
        (r.pLabels.map (fun w => (w, origLbls w)))
        (asg.cellVal r.dCell) (asg.cellVal r.cCell)
        (asg.labelVal x) (asg.labelVal y) (tr.cols 0)
        (Or.inl (fun hle => by
          rcases hle with he | hl
          · exact hne_ev he
          · exact hnl_ev hl))).1
      rw [hout] at hrd
      exact hrd
    have hcellLt_y : SelectedTest θ params arityY (.atomSign true (.labelCellLt y r.cCell)) := by
      apply Classical.byContradiction
      intro hnot_lt
      have hneg_lt := (selected_unique_formula_sign hsupply 0 (.atom (.labelCellLt y r.cCell))
        (Nat.zero_le 0) trivial).mpr hnot_lt
      let q : Condition :=
        { cellNames := r.cCell :: r.dCell :: r.pCells
          labelNames := r.zName :: x :: y :: r.pLabels
          bottomNames := []
          tests := [.atomSign true (.readAtom r.zName x y),
                    .atomSign false (.labelCellLt y r.cCell)]
          cellPairings := [], labelPairings := [], records := [r], pinsInit := true }
      have hopen := selected_common_realization hsupply q
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | h1
          · exact hc
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hd
            · exact hpC w h2)
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | h1
          · exact hz
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hx
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hy
              · exact hpL w h3)
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | h1
          · exact hRpos
          · simp only [List.mem_singleton] at h1; subst h1; exact hneg_lt)
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun rc hrc => by dsimp [q] at hrc; simp only [List.mem_singleton] at hrc; subst hrc; exact hrec)
      obtain ⟨s, E, tr, asg, _, hr⟩ := hopen 2 8 (by decide)
      have hrd := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      have hnl_ev := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
      obtain ⟨_, _, O, origLbls, _, _, _, _, _, _, _, _, _, hzEq, _⟩ :=
        hr.2.2.2.2.2.2.2.2 r (List.mem_singleton.mpr rfl)
      dsimp [EvalCondTest, EvalAtomSign] at hrd hnl_ev
      rw [hzEq] at hrd
      have hout := (E.mkRecordLabel_outside_range r.phi r.uVar r.yVar O (E.sys.actCol tr.P O) tr.P
        (r.pCells.map (fun w => (w, asg.cellVal w)))
        (r.pLabels.map (fun w => (w, origLbls w)))
        (asg.cellVal r.dCell) (asg.cellVal r.cCell)
        (asg.labelVal x) (asg.labelVal y) (tr.cols 0)
        (Or.inr hnl_ev)).1
      rw [hout] at hrd
      exact hrd
    refine ⟨hcellLe_or, hcellLt_y, ?_⟩
    apply Classical.byContradiction
    intro hnot_phi
    have hneg_phi := (selected_unique_formula_sign hsupply _ _ (Nat.le_refl _) hr_img).mpr hnot_phi
    exact hclash_in_range true hcellLe_or hcellLt_y hRpos hneg_phi
  · intro ⟨hxLe, hyLt, hPhiPos⟩
    apply Classical.byContradiction
    intro hnot_R
    have hRneg : SelectedTest θ params arityY (.atomSign false (.readAtom r.zName x y)) :=
      (selected_unique_formula_sign hsupply 0 (.atom (.readAtom r.zName x y))
        (Nat.zero_le 0) hr_rd).mpr hnot_R
    exact hclash_in_range false hxLe hyLt hRneg hPhiPos

/-- **Universal Instance of Record Scheme `(6.1)` (`one:target`, lines 1658–1659 & 1679–1688)**:
    Given ANY formula `φ`, ANY selected assignment `(σc, σl)`, ANY `uVar ≠ yVar`, and ANY selected
    cells `cCell, dCell, hdCell` with `(dCell, hdCell)` paired and `dCell < cCell`, `hdCell < cCell`,
    there exists a selected record label `Z` at `cCell` satisfying `(6.1)` for all `x, y`! -/
theorem lemma8_1_one_target_exists
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ : AuxFormula) {uVar yVar : Nat} (hne : uVar ≠ yVar)
    {σc σl : Nat → Nat} (hsel : IsSelectedAssignment θ params arityY σc σl)
    {cCell dCell hdCell : Nat}
    (hc : SelectedCellName θ params arityY cCell)
    (hd : SelectedCellName θ params arityY dCell)
    (hhd : SelectedCellName θ params arityY hdCell)
    (hpair_d : SelectedCellPairing θ params arityY dCell hdCell)
    (hlt_dc : SelectedTest θ params arityY (.atomSign true (.cellLt dCell cCell)))
    (hlt_hdc : SelectedTest θ params arityY (.atomSign true (.cellLt hdCell cCell))) :
    ∃ zName : Nat,
      SelectedLabelName θ params arityY zName ∧
      SelectedTest θ params arityY (.atomSign true (.labelHasCell zName cCell)) ∧
      ∀ {x x' y : Nat},
        SelectedLabelName θ params arityY x →
        SelectedLabelName θ params arityY x' →
        SelectedLabelName θ params arityY y →
        SelectedLabelPairing θ params arityY x x' →
        (SelectedTest θ params arityY (.atomSign true (.readAtom zName x y)) ↔
          (SelectedLabelCellLe θ params arityY x dCell ∧
           SelectedTest θ params arityY (.atomSign true (.labelCellLt y cCell)) ∧
           SatH θ params arityY φ σc (updateVarMap (updateVarMap σl uVar x') yVar y))) := by
  let rng := varRange φ.maxVar
  let pCells := rng.map σc
  let pLabels := rng.map σl
  let M := maxImgBelow σl φ.maxVar
  let uFresh := M + 1
  let yFresh := M + 2
  have hne_fresh : uFresh ≠ yFresh := by dsimp [uFresh, yFresh]; omega
  let τl_safe := updateVarMap (updateVarMap σl uVar uFresh) yVar yFresh
  let φ_rec := φ.substFree σc τl_safe
  have hpC_sel : ∀ w ∈ pCells, SelectedCellName θ params arityY w := by
    intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact hsel.1 v
  have hpL_sel : ∀ w ∈ pLabels, SelectedLabelName θ params arityY w := by
    intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact hsel.2 v
  have hpL_disj : ∀ w ∈ pLabels, w ≠ uFresh ∧ w ≠ yFresh := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hv_le : v ≤ φ.maxVar := (mem_varRange_iff φ.maxVar v).mp hv
    have himg : σl v ≤ M := le_maxImgBelow σl hv_le
    dsimp [uFresh, yFresh]; omega
  have hread_rec : FormulaReadSelected θ params arityY [uFresh, yFresh] φ_rec :=
    formulaReadSelected_substFree_of_all φ [uFresh, yFresh] σc τl_safe (fun v => by
      dsimp [τl_safe, updateVarMap]
      by_cases hvy : v = yVar
      · subst hvy; simp only [↓reduceIte]; exact Or.inl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      · by_cases hvu : v = uVar
        · subst hvu; simp only [hvy, ↓reduceIte]; exact Or.inl (List.mem_cons_self ..)
        · simp [hvy, hvu, hsel.2 v])
  obtain ⟨zName, hz_sel, hz_cell, hz_rec⟩ :=
    selected_record_exists φ_rec pCells pLabels hne_fresh hc hd hhd hpair_d hlt_dc hlt_hdc hpC_sel hpL_sel
  refine ⟨zName, hz_sel, hz_cell, fun {x x' y} hx hx' hy hpx => ?_⟩
  have hiff := selected_record_reading_iff hsupply
    { zName := zName, cCell := cCell, dCell := dCell, phi := φ_rec,
      uVar := uFresh, yVar := yFresh, pCells := pCells, pLabels := pLabels }
    hz_rec hz_sel hc hd hpC_sel hpL_sel hpL_disj hread_rec hx hx' hy hpx
  dsimp at hiff
  rw [hiff]
  have hsat_eq :
      SatH θ params arityY φ_rec id (updateVarMap (updateVarMap id uFresh x') yFresh y) ↔
        SatH θ params arityY φ σc (updateVarMap (updateVarMap σl uVar x') yVar y) := by
    dsimp [φ_rec]
    rw [satH_substFree_iff hsupply]
    dsimp [SatH]
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree]
    refine selectedTest_substFree_agree hsupply (formulaSignTest true φ)
      (fun _ _ => rfl)
      (fun v hv => by
        rw [formulaSignTest_maxVar_eq] at hv
        dsimp [τl_safe, updateVarMap]
        by_cases hvy : v = yVar
        · subst hvy; simp
        · by_cases hvu : v = uVar
          · subst hvu; simp [hvy, hne_fresh]
          · have himg : σl v ≤ M := le_maxImgBelow σl hv
            have h1 : σl v ≠ yFresh := by dsimp [yFresh]; omega
            have h2 : σl v ≠ uFresh := by dsimp [uFresh]; omega
            simp [hvy, hvu, h1, h2])
  rw [hsat_eq]

/-- **Raw Separation `(8.3)` (`sep:raw`, lines 1690–1697)**:
    For any positive selected cell `c` (`cBotName < c`) and any auxiliary formula `ψ` with
    selected parameters `(σc, σl)` and free variable `yVar`, there exists a selected record `Z`
    at `c` such that for every selected label `y`:
    `P_0(Z, y) := R(Z, 0, y) ↔ y < c ∧ SatH ψ σc (updateVarMap σl yVar y)`! -/
theorem lemma8_1_raw_separation_8_3
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (ψ : AuxFormula) (yVar : Nat)
    {σc σl : Nat → Nat} (hsel : IsSelectedAssignment θ params arityY σc σl)
    {c : Nat} (hc : SelectedCellName θ params arityY c)
    (hc_pos : SelectedTest θ params arityY (.atomSign true (.cellLt cBotName c))) :
    ∃ zName : Nat,
      SelectedLabelName θ params arityY zName ∧
      SelectedTest θ params arityY (.atomSign true (.labelHasCell zName c)) ∧
      ∀ {y : Nat},
        SelectedLabelName θ params arityY y →
        (SelectedTest θ params arityY (.atomSign true (.readAtom zName zeroLblName y)) ↔
          (SelectedTest θ params arityY (.atomSign true (.labelCellLt y c)) ∧
           SatH θ params arityY ψ σc (updateVarMap σl yVar y))) := by
  let uUnused := max yVar ψ.maxVar + 1
  have hne : uUnused ≠ yVar := by dsimp [uUnused]; omega
  obtain ⟨zName, hz_sel, hz_cell, hz_iff⟩ :=
    lemma8_1_one_target_exists hsupply ψ hne hsel hc
      (cBotName_selected θ params arityY)
      (cBotName_selected θ params arityY)
      (cBot_self_pairing_selected θ params arityY)
      hc_pos hc_pos
  have hzero_bot : SelectedLabelCellLe θ params arityY zeroLblName cBotName := by
    refine Or.inl ?_
    refine selected_of_common_eval hsupply [] [] [] []
      (.atomSign true (.labelHasCell zeroLblName cBotName))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun s E tr asg _ hr => by
        have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 (by decide)
        have hT1_s : tr.cols 1 0 < s := hcol1.entry_lt_s (Nat.zero_le tr.H)
        have h0_le_1 : tr.cols 0 0 ≤ tr.cols 1 0 := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide)
        have eBot := (hr.2.1 rfl).1
        have eZero := (hr.2.1 rfl).2.2.2.1
        dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo, TrialLevelEnv.extLabel]
        rw [eBot, eZero,
            E.slot_beta 0 (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
              (by rw [E.sys.act_id]; exact h0_le_1) hT1_s,
            E.beta_cell])
  refine ⟨zName, hz_sel, hz_cell, fun {y} hy => ?_⟩
  rw [hz_iff (zeroLblName_selected θ params arityY) (zeroLblName_selected θ params arityY)
        hy (zeroLbl_self_pairing_selected θ params arityY)]
  have hsat_unused :
      SatH θ params arityY ψ σc (updateVarMap (updateVarMap σl uUnused zeroLblName) yVar y) ↔
        SatH θ params arityY ψ σc (updateVarMap σl yVar y) := by
    dsimp [SatH]
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree]
    refine selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
      (fun _ _ => rfl)
      (fun w hw => by
        rw [formulaSignTest_maxVar_eq] at hw
        have hne_wu : w ≠ uUnused := by
          dsimp [uUnused]; have := Nat.le_max_right yVar ψ.maxVar; omega
        dsimp [updateVarMap]
        by_cases hwy : w = yVar <;> simp [hwy, hne_wu])
  rw [hsat_unused]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hzero_bot, h1, h2⟩⟩

/-- **Restricted Graph Coding (`lines 1697–1701`)**:
    Given `d`, its paired cell `hd`, and `c` strictly above both `d` and `hd`, adding `u < hd`
    to the image formula restricts the record reading on `x, y` via elementarity (`x < d ↔ x' < hd`)
    to `x < d ∧ y < c ∧ φ(x', y)`! -/
theorem lemma8_1_restricted_graph
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ : AuxFormula) {uVar yVar : Nat} (hne : uVar ≠ yVar)
    {σc σl : Nat → Nat} (hsel : IsSelectedAssignment θ params arityY σc σl)
    {cCell dCell hdCell : Nat}
    (hc : SelectedCellName θ params arityY cCell)
    (hd : SelectedCellName θ params arityY dCell)
    (hhd : SelectedCellName θ params arityY hdCell)
    (hpair_d : SelectedCellPairing θ params arityY dCell hdCell)
    (hlt_dc : SelectedTest θ params arityY (.atomSign true (.cellLt dCell cCell)))
    (hlt_hdc : SelectedTest θ params arityY (.atomSign true (.cellLt hdCell cCell))) :
    ∃ zName : Nat,
      SelectedLabelName θ params arityY zName ∧
      SelectedTest θ params arityY (.atomSign true (.labelHasCell zName cCell)) ∧
      ∀ {x x' y : Nat},
        SelectedLabelName θ params arityY x →
        SelectedLabelName θ params arityY x' →
        SelectedLabelName θ params arityY y →
        SelectedLabelPairing θ params arityY x x' →
        (SelectedTest θ params arityY (.atomSign true (.readAtom zName x y)) ↔
          (SelectedTest θ params arityY (.atomSign true (.labelCellLt x dCell)) ∧
           SelectedTest θ params arityY (.atomSign true (.labelCellLt y cCell)) ∧
           SatH θ params arityY φ σc (updateVarMap (updateVarMap σl uVar x') yVar y))) := by
  let hdVar := φ.maxVar + 1
  let σc_ext := updateVarMap σc hdVar hdCell
  have hsel_ext : IsSelectedAssignment θ params arityY σc_ext σl :=
    ⟨fun v => by
      dsimp [σc_ext, updateVarMap]
      by_cases hv : v = hdVar <;> simp [hv, hhd, hsel.1 v],
     hsel.2⟩
  let φ_restr := AuxFormula.conj (.atom (.labelCellLt uVar hdVar)) φ
  obtain ⟨zName, hz_sel, hz_cell, hz_iff⟩ :=
    lemma8_1_one_target_exists hsupply φ_restr hne hsel_ext hc hd hhd hpair_d hlt_dc hlt_hdc
  refine ⟨zName, hz_sel, hz_cell, fun {x x' y} hx hx' hy hpx => ?_⟩
  rw [hz_iff hx hx' hy hpx]
  rw [satH_conj_iff hsupply]
  have hlt_img :
      SatH θ params arityY (.atom (.labelCellLt uVar hdVar)) σc_ext
        (updateVarMap (updateVarMap σl uVar x') yVar y) ↔
      SelectedTest θ params arityY (.atomSign true (.labelCellLt x dCell)) := by
    have h1 : SatH θ params arityY (.atom (.labelCellLt uVar hdVar)) σc_ext
        (updateVarMap (updateVarMap σl uVar x') yVar y) ↔
        SelectedTest θ params arityY (.atomSign true (.labelCellLt x' hdCell)) := by
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, σc_ext, updateVarMap]
      simp [hne]
    have h2 : SelectedTest θ params arityY (.atomSign true (.labelCellLt x dCell)) ↔
        SelectedTest θ params arityY (.atomSign true (.labelCellLt x' hdCell)) := by
      let τc := fun _ : Nat => dCell
      let τc' := fun _ : Nat => hdCell
      let τl := fun _ : Nat => x
      let τl' := fun _ : Nat => x'
      exact pairing_preserves_satH hsupply (.atom (.labelCellLt 0 0))
        ⟨fun _ => hd, fun _ => hx⟩ ⟨fun _ => hhd, fun _ => hx'⟩
        (fun _ _ => hpair_d) (fun _ _ => hpx)
    exact h1.trans h2.symm
  have hphi_unch :
      SatH θ params arityY φ σc_ext (updateVarMap (updateVarMap σl uVar x') yVar y) ↔
        SatH θ params arityY φ σc (updateVarMap (updateVarMap σl uVar x') yVar y) := by
    dsimp [SatH]
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree]
    exact selectedTest_substFree_agree hsupply (formulaSignTest true φ)
      (fun v hv => by
        rw [formulaSignTest_maxVar_eq] at hv
        have hne_vhd : v ≠ hdVar := by dsimp [hdVar]; omega
        dsimp [σc_ext, updateVarMap]; simp [hne_vhd])
      (fun _ _ => rfl)
  rw [hlt_img, hphi_unch]
  exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h3, h2, h4⟩,
         fun ⟨h1, h2, h3⟩ => ⟨Or.inr h1, h2, h1, h3⟩⟩

/-- **`Lemma 8.1` (`lemma8_1_model_h`, lines 1655–1702)**:
    Complete Quotient-Model Elementary Self-Embedding Theorem on `\mathcal{H}`:
    1. `h = (hCell, hLabel)` is injective and elementary for `SatModelH` across all formulas `φ`;
    2. `hCell` maps `\mathbf{c}` (`cCritH`) to `\mathbf{d}` (`dCritH`) with `\mathbf{c} < \mathbf{d}`;
    3. `hCell` fixes every cell `< \mathbf{c}` pointwise, and `hLabel` fixes every label `< \mathbf{c}` pointwise;
    4. Every instance of `(6.1)` (`one:target`) and `(8.3)` (`sep:raw`) holds in `\mathcal{H}`. -/
theorem lemma8_1_model_h
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    let cCritH := toHCell hsupply cCritName (cCritName_selected θ params arityY)
    let dCritH := toHCell hsupply dCritName (dCritName_selected θ params arityY)
    -- (1) Injectivity on `HCell` and `HLabel`
    (∀ c₁ c₂ : HCell θ params arityY, hCell hsupply c₁ = hCell hsupply c₂ → c₁ = c₂) ∧
    (∀ x₁ x₂ : HLabel θ params arityY, hLabel hsupply x₁ = hLabel hsupply x₂ → x₁ = x₂) ∧
    -- (2) Elementarity for every formula `φ` and assignments `(γ, lEnv)` in `\mathcal{H}`
    (∀ (φ : AuxFormula)
       (γ : Nat → HCell θ params arityY) (lEnv : Nat → HLabel θ params arityY),
      SatModelH θ params arityY φ γ lEnv ↔
        SatModelH θ params arityY φ (fun v => hCell hsupply (γ v)) (fun v => hLabel hsupply (lEnv v))) ∧
    -- (3) Critical shift `h(\mathbf{c}) = \mathbf{d}` and `\mathbf{c} < \mathbf{d}`
    (hCell hsupply cCritH = dCritH ∧
     SelectedTest θ params arityY (.atomSign true (.cellLt cCritH.code dCritH.code))) ∧
    -- (4) Pointwise fixation of cells `< \mathbf{c}`
    (∀ c : HCell θ params arityY,
      SelectedTest θ params arityY (.atomSign true (.cellLt c.code cCritH.code)) →
      hCell hsupply c = c) ∧
    -- (5) Pointwise fixation of labels `< \mathbf{c}`
    (∀ x : HLabel θ params arityY,
      SelectedTest θ params arityY (.atomSign true (.labelCellLt x.code cCritH.code)) →
      hLabel hsupply x = x) := by
  intro cCritH dCritH
  have hHCell_ext : ∀ {a b : HCell θ params arityY}, a.code = b.code → a = b := by
    intro ⟨ca, _, _⟩ ⟨cb, _, _⟩ h; dsimp at h; subst h; rfl
  have hHLabel_ext : ∀ {a b : HLabel θ params arityY}, a.code = b.code → a = b := by
    intro ⟨ca, _, _⟩ ⟨cb, _, _⟩ h; dsimp at h; subst h; rfl
  have htoHCell_self : ∀ c : HCell θ params arityY, toHCell hsupply c.code c.is_sel = c :=
    fun c => hHCell_ext c.is_rep
  have htoHLabel_self : ∀ x : HLabel θ params arityY, toHLabel hsupply x.code x.is_sel = x :=
    fun x => hHLabel_ext x.is_rep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of `hCell`
    intro c₁ c₂ heq
    let ch1 := Classical.indefiniteDescription
      (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY c₁.code w)
      (selected_cell_has_pairing c₁.is_sel)
    let ch2 := Classical.indefiniteDescription
      (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY c₂.code w)
      (selected_cell_has_pairing c₂.is_sel)
    have hcong' : CellCongr θ params arityY ch1.1 ch2.1 :=
      (toHCell_eq_iff hsupply ch1.2.1 ch2.2.1).mp heq
    have hcong : CellCongr θ params arityY c₁.code c₂.code :=
      (cell_pairing_congr_iff hsupply c₁.is_sel ch1.2.1 c₂.is_sel ch2.2.1 ch1.2.2 ch2.2.2).mpr hcong'
    rw [← htoHCell_self c₁, ← htoHCell_self c₂]
    exact (toHCell_eq_iff hsupply c₁.is_sel c₂.is_sel).mpr hcong
  · -- Injectivity of `hLabel`
    intro x₁ x₂ heq
    let ch1 := Classical.indefiniteDescription
      (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY x₁.code w)
      (selected_label_has_pairing x₁.is_sel)
    let ch2 := Classical.indefiniteDescription
      (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY x₂.code w)
      (selected_label_has_pairing x₂.is_sel)
    have hcong' : LabelCongr θ params arityY ch1.1 ch2.1 :=
      (toHLabel_eq_iff hsupply ch1.2.1 ch2.2.1).mp heq
    have hcong : LabelCongr θ params arityY x₁.code x₂.code :=
      (label_pairing_congr_iff hsupply x₁.is_sel ch1.2.1 x₂.is_sel ch2.2.1 ch1.2.2 ch2.2.2).mpr hcong'
    rw [← htoHLabel_self x₁, ← htoHLabel_self x₂]
    exact (toHLabel_eq_iff hsupply x₁.is_sel x₂.is_sel).mpr hcong
  · -- Elementarity of `h`
    intro φ γ lEnv
    let rawC := fun v =>
      (Classical.indefiniteDescription
        (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY (γ v).code w)
        (selected_cell_has_pairing (γ v).is_sel)).1
    let rawL := fun v =>
      (Classical.indefiniteDescription
        (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY (lEnv v).code w)
        (selected_label_has_pairing (lEnv v).is_sel)).1
    have hrawC_sel : ∀ v, SelectedCellName θ params arityY (rawC v) := fun v =>
      (Classical.indefiniteDescription
        (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY (γ v).code w)
        (selected_cell_has_pairing (γ v).is_sel)).2.1
    have hrawL_sel : ∀ v, SelectedLabelName θ params arityY (rawL v) := fun v =>
      (Classical.indefiniteDescription
        (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY (lEnv v).code w)
        (selected_label_has_pairing (lEnv v).is_sel)).2.1
    have hraw_iff := pairing_preserves_satH hsupply φ
      ⟨fun v => (γ v).is_sel, fun v => (lEnv v).is_sel⟩
      ⟨hrawC_sel, hrawL_sel⟩
      (fun v _ =>
        (Classical.indefiniteDescription
          (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY (γ v).code w)
          (selected_cell_has_pairing (γ v).is_sel)).2.2)
      (fun v _ =>
        (Classical.indefiniteDescription
          (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY (lEnv v).code w)
          (selected_label_has_pairing (lEnv v).is_sel)).2.2)
    have hrep_iff := sat_congr_invariant hsupply φ
      ⟨hrawC_sel, hrawL_sel⟩
      ⟨fun v => (hCell hsupply (γ v)).is_sel, fun v => (hLabel hsupply (lEnv v)).is_sel⟩
      (fun v => cellCongr_symm hsupply (repCell_spec hsupply (hrawC_sel v)).2.1)
      (fun v => labelCongr_symm hsupply (repLabel_spec hsupply (hrawL_sel v)).2.1)
    exact hraw_iff.trans hrep_iff
  · -- Critical shift `h(cCritH) = dCritH` and `cCritH < dCritH`
    have hc_cong : CellCongr θ params arityY cCritH.code cCritName :=
      (repCell_spec hsupply (cCritName_selected θ params arityY)).2.1
    have hd_cong : CellCongr θ params arityY dCritH.code dCritName :=
      (repCell_spec hsupply (dCritName_selected θ params arityY)).2.1
    refine ⟨?_, ?_⟩
    · let chC := Classical.indefiniteDescription
        (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY cCritH.code w)
        (selected_cell_has_pairing cCritH.is_sel)
      have h1 : CellCongr θ params arityY chC.1 dCritName :=
        (cell_pairing_congr_iff hsupply cCritH.is_sel chC.2.1
          (cCritName_selected θ params arityY) (dCritName_selected θ params arityY)
          chC.2.2 (cCrit_dCrit_pairing_selected θ params arityY)).mp hc_cong
      exact (toHCell_eq_iff hsupply chC.2.1 (dCritName_selected θ params arityY)).mpr h1
    · have hiff := atom_congr_invariant hsupply (.cellLt 0 1)
        (σc₁ := fun i => if i = 0 then cCritName else dCritName)
        (σl₁ := fun _ => zeroLblName)
        (σc₂ := fun i => if i = 0 then cCritH.code else dCritH.code)
        (σl₂ := fun _ => zeroLblName)
        ⟨fun i => by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]; exact cCritName_selected θ params arityY
          · simp only [hi, ↓reduceIte]; exact dCritName_selected θ params arityY,
         fun _ => zeroLblName_selected θ params arityY⟩
        ⟨fun i => by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]; exact cCritH.is_sel
          · simp only [hi, ↓reduceIte]; exact dCritH.is_sel,
         fun _ => zeroLblName_selected θ params arityY⟩
        (fun i => by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]; exact cellCongr_symm hsupply hc_cong
          · simp only [hi, ↓reduceIte]; exact cellCongr_symm hsupply hd_cong)
        (fun _ => labelCongr_refl hsupply)
      simpa [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars] using
        hiff.mp (cCrit_lt_dCrit_selected θ params arityY)
  · -- Pointwise fixation of cells `< cCritH`
    intro c hlt
    have hc_cong : CellCongr θ params arityY cCritH.code cCritName :=
      (repCell_spec hsupply (cCritName_selected θ params arityY)).2.1
    have hlt_raw : SelectedTest θ params arityY (.atomSign true (.cellLt c.code cCritName)) := by
      have hiff := atom_congr_invariant hsupply (.cellLt 0 1)
        (σc₁ := fun i => if i = 0 then c.code else cCritH.code)
        (σl₁ := fun _ => zeroLblName)
        (σc₂ := fun i => if i = 0 then c.code else cCritName)
        (σl₂ := fun _ => zeroLblName)
        ⟨fun i => by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]; exact c.is_sel
          · simp only [hi, ↓reduceIte]; exact cCritH.is_sel,
         fun _ => zeroLblName_selected θ params arityY⟩
        ⟨fun i => by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]; exact c.is_sel
          · simp only [hi, ↓reduceIte]; exact cCritName_selected θ params arityY,
         fun _ => zeroLblName_selected θ params arityY⟩
        (fun i => by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]; exact cellCongr_refl hsupply c.code
          · simp only [hi, ↓reduceIte]; exact hc_cong)
        (fun _ => labelCongr_refl hsupply)
      have hsat : SatH θ params arityY (.atom (.cellLt 0 1))
          (fun i => if i = 0 then c.code else cCritH.code) (fun _ => zeroLblName) := by
        simpa [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars] using hlt
      simpa [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars] using hiff.mp hsat
    let ch := Classical.indefiniteDescription
      (fun w => SelectedCellName θ params arityY w ∧ SelectedCellPairing θ params arityY c.code w)
      (selected_cell_has_pairing c.is_sel)
    have hfix := cell_pairing_fixed_below_crit hsupply c.is_sel ch.2.1 ch.2.2 hlt_raw
    conv => rhs; rw [← htoHCell_self c]
    exact (toHCell_eq_iff hsupply ch.2.1 c.is_sel).mpr hfix
  · -- Pointwise fixation of labels `< cCritH`
    intro x hlt
    have hc_cong : CellCongr θ params arityY cCritH.code cCritName :=
      (repCell_spec hsupply (cCritName_selected θ params arityY)).2.1
    have hlt_raw : SelectedTest θ params arityY (.atomSign true (.labelCellLt x.code cCritName)) := by
      have hiff := atom_congr_invariant hsupply (.labelCellLt 0 0)
        ⟨fun _ => cCritH.is_sel, fun _ => x.is_sel⟩
        ⟨fun _ => cCritName_selected θ params arityY, fun _ => x.is_sel⟩
        (fun _ => hc_cong)
        (fun _ => labelCongr_refl hsupply)
      exact hiff.mp hlt
    let ch := Classical.indefiniteDescription
      (fun w => SelectedLabelName θ params arityY w ∧ SelectedLabelPairing θ params arityY x.code w)
      (selected_label_has_pairing x.is_sel)
    have hfix := label_pairing_fixed_below_crit hsupply x.is_sel ch.2.1 ch.2.2 hlt_raw
    conv => rhs; rw [← htoHLabel_self x]
    exact (toHLabel_eq_iff hsupply ch.2.1 x.is_sel).mpr hfix

end LaverTrialModel.Section8
