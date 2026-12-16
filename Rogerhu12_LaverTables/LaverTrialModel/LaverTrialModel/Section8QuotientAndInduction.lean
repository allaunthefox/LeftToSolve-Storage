/-
Copyright (c) 2026 Formal Audit Package. All rights reserved.
Standalone zero-Mathlib (`Init`-only) Lean 4 formalization of Section 8.3
("Induction in the bottom cell", `Lemma 8.2` `arith`, `selection.tex`, lines 1703–1762)
and `Theorem 5.1` (`finite:witness`, `trial.tex` lines 717–730 & `quotient.tex` lines 1993–2027)
of `lt-n-huge-en.tex`, re-exporting `Section8QuotientModelH` (`Congruence ≃`, `\mathcal{H}`,
and `Lemma 8.1` `model:h`).
-/
import LaverTrialModel.Section8QuotientModelH

namespace LaverTrialModel.Section8

/-!
## 8.4 `Lemma 8.2` (`arith`): Short-Edge Rank-Enlarged Descent Induction in the Bottom Cell,
Totality of Arithmetic (`+`, `·`, `exp`), `B_δ` Agreement & Common Numerical Realization `< s`
(`selection.tex`, lines 1703–1762)
-/

theorem rejectTest_substFree (A : CondTest) (σc σl : Nat → Nat) :
    (rejectTest A).substFree σc σl = rejectTest (A.substFree σc σl) := rfl

/-- Helper: `(asg.extendTo u).extendTo v = asg.extendTo v` along `t₀ ≤ u ≤ v < s`. -/
theorem extendTo_trans {s : Nat} (E : TrialLevelEnv s)
    (asg : NameAssignment E) {t₀ u v : Nat}
    (hv0 : asg.ValidAtTime t₀) (h0u : t₀ ≤ u) (huv : u ≤ v) (hvs : v < s) :
    (asg.extendTo u).extendTo v = asg.extendTo v := by
  refine NameAssignment.ext_eq rfl (funext fun w => ?_)
  dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
  rw [E.slot_comp (asg.labelVal w) u v E.sys.idRow E.sys.idRow
        (by rw [E.sys.act_id, hv0.2 w]; exact h0u)
        (by rw [E.sys.act_id]; exact huv) hvs,
      E.sys.comp_id_left]

/-- Helper: `((asg.extendTo u).bindLabel iVar (E.beta m u)).extendTo v =
    (asg.extendTo v).bindLabel iVar (E.beta m v)` along `t₀ ≤ u ≤ v < s`. -/
theorem extendTo_bind_beta {s : Nat} (E : TrialLevelEnv s)
    (asg : NameAssignment E) (iVar m : Nat) {t₀ u v : Nat}
    (hv0 : asg.ValidAtTime t₀) (h0u : t₀ ≤ u) (huv : u ≤ v) (hvs : v < s) :
    ((asg.extendTo u).bindLabel iVar (E.beta m u)).extendTo v =
      (asg.extendTo v).bindLabel iVar (E.beta m v) := by
  have hext := extendTo_trans E asg hv0 h0u huv hvs
  refine NameAssignment.ext_eq rfl (funext fun w => ?_)
  by_cases hw : w = iVar
  · subst hw
    dsimp [NameAssignment.extendTo, NameAssignment.bindLabel, TrialLevelEnv.extLabel]
    simp only [↓reduceIte]
    exact E.slot_beta m u v E.sys.idRow (by rw [E.sys.act_id]; exact huv) hvs
  · have h1 := congrFun (congrArg NameAssignment.labelVal hext) w
    dsimp [NameAssignment.extendTo, NameAssignment.bindLabel] at h1 ⊢
    simp only [hw, ↓reduceIte]
    exact h1

/-- Helper: `((asg_k).bindLabel iVar (E.beta m u)).actBy J u =
    (asg_k.actBy J u).bindLabel iVar (E.beta m (J u))` when `J u < s`. -/
theorem actBy_bind_beta {s : Nat} (E : TrialLevelEnv s)
    (asg_k : NameAssignment E) (iVar m u : Nat) (J : E.sys.Row)
    (hJu_s : E.sys.actPos J u < s) :
    (asg_k.bindLabel iVar (E.beta m u)).actBy J u =
      (asg_k.actBy J u).bindLabel iVar (E.beta m (E.sys.actPos J u)) := by
  refine NameAssignment.ext_eq rfl (funext fun w => ?_)
  dsimp [NameAssignment.actBy, NameAssignment.bindLabel]
  by_cases hw : w = iVar
  · subst hw
    simp only [↓reduceIte]
    exact E.slot_beta m u (E.sys.actPos J u) J (Nat.le_refl _) hJu_s
  · simp only [hw, ↓reduceIte]

/-- **`Lemma 8.2` Part 1 (`lemma8_2_bottom_cell_induction`, lines 1705–1740)**:
    Full induction with parameters in the bottom cell for every auxiliary formula `φ`!
    Proved by the short-edge rank-enlarged descent along the `n` short edges `Z 0 → ... → Z n`
    of `Lemma 5.2` (`E.short_edge_chain`) using `evalCommand_enlarged_edge_pass`. -/
theorem lemma8_2_bottom_cell_induction
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (φ : AuxFormula) (iVar : Nat)
    {σc σl : Nat → Nat} (hsel : IsSelectedAssignment θ params arityY σc σl)
    (hbase : SatH θ params arityY φ σc (updateVarMap σl iVar zeroLblName))
    (hstep : ∀ {b₁ b₂ : Nat},
      SelectedBottomName θ params arityY b₁ →
      SelectedBottomName θ params arityY b₂ →
      SelectedTest θ params arityY (.atomSign true (.succAtom b₁ b₂)) →
      SatH θ params arityY φ σc (updateVarMap σl iVar b₁) →
      SatH θ params arityY φ σc (updateVarMap σl iVar b₂)) :
    ∀ {b : Nat}, SelectedBottomName θ params arityY b →
      SatH θ params arityY φ σc (updateVarMap σl iVar b) := by
  let _ := hsel
  -- Pre-substitute all parameters except `iVar`, renaming `iVar` to a fresh slot `uSlot`
  let M₀ := max iVar (maxImgBelow σl φ.maxVar)
  let uSlot := M₀ + 1
  let iBnd := M₀ + 2
  let jBnd := M₀ + 3
  let τl := updateVarMap σl iVar uSlot
  let ψ := φ.substFree σc τl
  have hsat_iff : ∀ w : Nat,
      SatH θ params arityY ψ id (updateVarMap id uSlot w) ↔
        SatH θ params arityY φ σc (updateVarMap σl iVar w) := by
    intro w
    dsimp [ψ]
    rw [satH_substFree_iff hsupply]
    dsimp [SatH]
    rw [← formulaSignTest_substFree, ← formulaSignTest_substFree]
    exact selectedTest_substFree_agree hsupply (formulaSignTest true φ)
      (fun _ _ => rfl)
      (fun v hv => by
        rw [formulaSignTest_maxVar_eq] at hv
        dsimp [τl, updateVarMap]
        by_cases hvi : v = iVar
        · subst hvi; simp
        · have himg : σl v ≤ maxImgBelow σl φ.maxVar := le_maxImgBelow σl hv
          have hne_vu : σl v ≠ uSlot := by
            dsimp [uSlot, M₀]; have := Nat.le_max_right iVar (maxImgBelow σl φ.maxVar); omega
          simp only [hvi, hne_vu, ↓reduceIte])
  let aTest : Nat → CondTest := fun w =>
    formulaSignTest true (ψ.substFree id (updateVarMap id uSlot w))
  have ha_iff : ∀ w : Nat,
      SelectedTest θ params arityY (aTest w) ↔
        SatH θ params arityY φ σc (updateVarMap σl iVar w) :=
    fun w => hsat_iff w
  have ha0 : SelectedTest θ params arityY (aTest zeroLblName) := (ha_iff zeroLblName).mpr hbase
  let Nψ := max jBnd ψ.maxVar
  let pBnd := Nψ + 1
  let qBnd := Nψ + 2
  have hne_pq : pBnd ≠ qBnd := by dsimp [pBnd, qBnd]; omega
  have hp_gt : ψ.maxVar < pBnd := by
    dsimp [pBnd, Nψ]; have := Nat.le_max_right jBnd ψ.maxVar; omega
  have hq_gt : ψ.maxVar < qBnd := by
    dsimp [qBnd, Nψ]; have := Nat.le_max_right jBnd ψ.maxVar; omega
  have hu_le_Nψ : uSlot ≤ Nψ := by
    have : uSlot ≤ jBnd := by dsimp [uSlot, jBnd]; omega
    exact Nat.le_trans this (Nat.le_max_left jBnd ψ.maxVar)
  have hu_ne_p : uSlot ≠ pBnd := by dsimp [pBnd]; omega
  have hu_ne_q : uSlot ≠ qBnd := by dsimp [qBnd]; omega
  -- Build the induction-step command `(8.4)` (`step`, lines 1718–1721):
  -- `[pBnd, qBnd (.bottomSort); Succ(pBnd, qBnd), a_{pBnd}, K a_{qBnd}]`
  let stepCmd : CondTest :=
    .command [(pBnd, .bottomSort), (qBnd, .bottomSort)]
      [.atomSign true (.succAtom pBnd qBnd), aTest pBnd, rejectTest (aTest qBnd)]
  have hstepCmd_sel : SelectedTest θ params arityY stepCmd := by
    dsimp [stepCmd]
    rw [selected_command_iff_no_selected_witness hsupply]
    intro ⟨ws, htuple, hall⟩
    cases ws with
    | nil => exact False.elim htuple
    | cons w₁ rest1 =>
      cases rest1 with
      | nil => exact False.elim htuple.2
      | cons w₂ rest2 =>
        cases rest2 with
        | cons _ _ => exact False.elim htuple.2.2
        | nil =>
          have hbw1 : SelectedBottomName θ params arityY w₁ := htuple.1
          have hbw2 : SelectedBottomName θ params arityY w₂ := htuple.2.1
          have h1 := hall (.atomSign true (.succAtom pBnd qBnd)) (List.mem_cons_self ..)
          have h2 := hall (aTest pBnd) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have h3 := hall (rejectTest (aTest qBnd))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
          dsimp [substOpt, substTupleMaps] at h1 h2 h3
          have hsucc12 : SelectedTest θ params arityY (.atomSign true (.succAtom w₁ w₂)) := by
            dsimp [CondTest.substFree, AuxAtom.substVars, updateVarMap] at h1
            simpa [hne_pq] using h1
          let σ12 := updateVarMap (updateVarMap id pBnd w₁) qBnd w₂
          have haw1 : SelectedTest θ params arityY (aTest w₁) := by
            dsimp [aTest] at h2 ⊢
            rw [← formulaSignTest_substFree, selectedTest_substFree_comp hsupply] at h2
            rw [← formulaSignTest_substFree]
            refine (selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
              (fun _ _ => rfl)
              (fun v hv => by
                rw [formulaSignTest_maxVar_eq] at hv
                dsimp [σ12, updateVarMap]
                by_cases hvu : v = uSlot
                · subst hvu; simp [hne_pq]
                · have hvp : v ≠ pBnd := by omega
                  have hvq : v ≠ qBnd := by omega
                  simp only [hvu, hvp, hvq, ↓reduceIte])).mp h2
          have hrej_aw2 : SelectedTest θ params arityY (rejectTest (aTest w₂)) := by
            rw [rejectTest_substFree] at h3
            have heq_w2 : SelectedTest θ params arityY
                (rejectTest ((aTest qBnd).substFree id σ12)) ↔
              SelectedTest θ params arityY (rejectTest (aTest w₂)) := by
              rw [selected_xor_reject hsupply, selected_xor_reject hsupply]
              have hinner : SelectedTest θ params arityY ((aTest qBnd).substFree id σ12) ↔
                  SelectedTest θ params arityY (aTest w₂) := by
                dsimp [aTest]
                rw [← formulaSignTest_substFree true ψ id (updateVarMap id uSlot qBnd),
                    selectedTest_substFree_comp hsupply,
                    ← formulaSignTest_substFree true ψ id (updateVarMap id uSlot w₂)]
                apply selectedTest_substFree_agree hsupply (formulaSignTest true ψ)
                · intro _ _; rfl
                · intro v hv
                  have hmx : (formulaSignTest true ψ).maxVar = ψ.maxVar :=
                    formulaSignTest_maxVar_eq true ψ
                  dsimp [σ12, updateVarMap]
                  by_cases hvu : v = uSlot
                  · subst hvu; simp
                  · have hvp : v ≠ pBnd := by omega
                    have hvq : v ≠ qBnd := by omega
                    simp only [hvu, hvp, hvq, ↓reduceIte]
              exact ⟨fun hn hp => hn (hinner.mpr hp), fun hn hp => hn (hinner.mp hp)⟩
            exact heq_w2.mp h3
          have haw2 : SelectedTest θ params arityY (aTest w₂) :=
            (ha_iff w₂).mpr (hstep hbw1 hbw2 hsucc12 ((ha_iff w₁).mp haw1))
          exact ((selected_xor_reject hsupply (aTest w₂)).mp hrej_aw2) haw2
  -- Now prove `∀ b, SelectedBottomName b → SatH φ σc (updateVarMap σl iVar b)` by contradiction!
  intro b_n hb_n
  apply Classical.byContradiction
  intro hnot_bn
  have hnot_abn : ¬ SelectedTest θ params arityY (aTest b_n) :=
    fun hp => hnot_bn ((ha_iff b_n).mp hp)
  have hrej_abn : SelectedTest θ params arityY (rejectTest (aTest b_n)) :=
    (selected_xor_reject hsupply (aTest b_n)).mpr hnot_abn
  -- Common realization of `[zeroLblName, b_n]` and `[a_0, K a_{b_n}, stepCmd]` (`line 1722`)!
  let Dpos := formulaSignTest true ψ
  let KDpos := rejectTest Dpos
  let r₀ := Dpos.rk
  let r := KDpos.rk
  have hr_eq : r = r₀ + 1 := by
    dsimp [r, KDpos, r₀, rejectTest, CondTest.rk, maxTestRankList.CondTest.rankAux,
           maxTestRankList, bindingQualRank]
    have := Nat.max_zero Dpos.rk; omega
  let w_idx := max (r + 1) stepCmd.rk
  let H_need := max 8 (w_idx + 2)
  let q : Condition :=
    { cellNames := []
      labelNames := [zeroLblName, b_n]
      bottomNames := [zeroLblName, b_n]
      tests := [aTest zeroLblName, rejectTest (aTest b_n), stepCmd]
      cellPairings := []
      labelPairings := []
      records := []
      pinsInit := true }
  have hopen := selected_common_realization hsupply q
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h1
      · exact zeroLblName_selected θ params arityY
      · simp only [List.mem_singleton] at h1; subst h1
        exact selectedBottom_is_selectedLabel hb_n)
    (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h1
      · exact zeroLblName_selected_bottom θ params arityY
      · simp only [List.mem_singleton] at h1; subst h1; exact hb_n)
    (fun A hA => by
      rcases List.mem_cons.mp hA with rfl | h1
      · exact ha0
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hrej_abn
        · simp only [List.mem_singleton] at h2; subst h2; exact hstepCmd_sel)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
  obtain ⟨s, E, tr, asg, hH_ge, hr⟩ := hopen 1 H_need (Nat.le_refl 1)
  have hw_le_H' : w_idx ≤ tr.H - 1 := by
    have : w_idx + 2 ≤ tr.H := Nat.le_trans (Nat.le_max_right 8 (w_idx + 2)) hH_ge
    omega
  have hr1_le_w : r + 1 ≤ w_idx := Nat.le_max_left (r + 1) stepCmd.rk
  have hstep_le_w : stepCmd.rk ≤ w_idx := Nat.le_max_right (r + 1) stepCmd.rk
  have hr0_le_H' : r₀ ≤ tr.H - 1 := by omega
  have hr_le_H' : r ≤ tr.H - 1 := by omega
  have hstep_le_H' : stepCmd.rk ≤ tr.H - 1 := Nat.le_trans hstep_le_w hw_le_H'
  let T := tr.cols 0
  have hcolT : IsColumn s tr.H T := tr.col_isColumn 0 (Nat.zero_le 1)
  have hT0_s : T 0 < s := hcolT.entry_lt_s (Nat.zero_le tr.H)
  have hzero_val : asg.labelVal zeroLblName = E.beta 0 (T 0) := (hr.2.1 rfl).2.2.2.1
  obtain ⟨ht_bn, hc_bn⟩ := hr.2.2.2.2.1 b_n
    (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  obtain ⟨n, hen, hbn_eq⟩ := E.bottom_is_beta (asg.labelVal b_n) hc_bn (by rw [ht_bn]; exact hT0_s)
  rw [ht_bn] at hen hbn_eq
  obtain ⟨_, ha0_T⟩ := hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)
  obtain ⟨_, hkan_T⟩ := hr.2.2.2.2.2.1 _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨_, hsc_T⟩ := hr.2.2.2.2.2.1 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  -- Convert `aTest w` and `rejectTest (aTest w)` on `asg` to `Dpos` / `KDpos` on `asg.bindLabel uSlot (asg.labelVal w)`
  have hcomp_eq_bind : ∀ (a : NameAssignment E) (w : Nat),
      a.compVars id (updateVarMap id uSlot w) = a.bindLabel uSlot (a.labelVal w) := by
    intro a w
    refine NameAssignment.ext_eq rfl (funext fun z => ?_)
    dsimp [NameAssignment.compVars, NameAssignment.bindLabel, updateVarMap]
    by_cases hz : z = uSlot <;> simp [hz]
  have hDpos_0_T : EvalCondTest E tr.H Dpos (asg.bindLabel uSlot (E.beta 0 (T 0))) T := by
    dsimp [aTest] at ha0_T
    rw [← formulaSignTest_substFree] at ha0_T
    have h1 := (evalCondTest_substFree E Dpos id (updateVarMap id uSlot zeroLblName) asg T).mp ha0_T
    rwa [hcomp_eq_bind, hzero_val] at h1
  have hKDpos_n_T : EvalCondTest E tr.H KDpos (asg.bindLabel uSlot (E.beta n (T 0))) T := by
    dsimp [aTest] at hkan_T
    rw [← formulaSignTest_substFree, ← rejectTest_substFree] at hkan_T
    have h1 := (evalCondTest_substFree E KDpos id (updateVarMap id uSlot b_n) asg T).mp hkan_T
    rwa [hcomp_eq_bind, hbn_eq] at h1
  -- Case split on `n = 0` vs `n > 0` (`lines 1724–1726`)
  cases hn_cases : n with
  | zero =>
    rw [hn_cases] at hKDpos_n_T
    have hid_T : E.sys.actPos E.sys.idRow (T KDpos.rk) < s := by
      rw [E.sys.act_id]; exact hcolT.entry_lt_s (by omega)
    have hv_b0 : (asg.bindLabel uSlot (E.beta 0 (T 0))).ValidAtTime (T 0) :=
      ⟨hr.1.1, fun z => by
        dsimp [NameAssignment.bindLabel, T]
        by_cases hz : z = uSlot <;> simp [hz, E.beta_time, hr.1.2 z]⟩
    apply hKDpos_n_T E.sys.idRow hid_T
    rw [(asg.bindLabel uSlot (E.beta 0 (T 0))).actBy_id hv_b0, E.sys.actCol_id]
    exact ⟨hDpos_0_T, trivial⟩
  | succ n' =>
    rw [← hn_cases] at *
    -- Construct the `n` short edges `Z 0 → Z 1 → ... → Z n` of height `H' := tr.H - 1` (`Lemma 5.2`)!
    let H' := tr.H - 1
    have h2H : 2 ≤ tr.H := by have := tr.hH6; omega
    obtain ⟨⟨Z, hZ0, hZedges, hcolZn, _⟩, _⟩ := E.short_edge_chain h2H tr.avail0 hen
    have hcolZ : ∀ k : Nat, k ≤ n → IsColumn s H' (Z k) := by
      intro k hk
      by_cases hkn : k < n
      · exact (hZedges k hkn).1
      · have hkeq : k = n := by omega
        subst hkeq; exact hcolZn
    have hZ0_mono : ∀ {a b : Nat}, a ≤ b → b ≤ n → Z a 0 ≤ Z b 0 := by
      intro a b hab hbn
      by_cases hlt : a < b
      · have he := chain_edge_between E hZedges hlt hbn
        have h1 : Z a 0 ≤ Z a (tr.H - 1) :=
          he.1.entry_le_of_le (Nat.zero_le (tr.H - 1)) (Nat.le_refl (tr.H - 1))
        have h2 : Z a (tr.H - 1) < Z b 0 := he.2.2.1
        omega
      · have heq : a = b := by omega
        subst heq; exact Nat.le_refl _
    let asgK : Nat → NameAssignment E := fun k => asg.extendTo (Z k 0)
    let asgNum : Nat → Nat → NameAssignment E := fun k m =>
      (asgK k).bindLabel uSlot (E.beta m (Z k 0))
    have hvK : ∀ k : Nat, k ≤ n → (asgK k).ValidAtTime (Z k 0) := by
      intro k hk
      have hT_le_Zk : T 0 ≤ Z k 0 := by
        dsimp [T]; rw [← hZ0]; exact hZ0_mono (Nat.zero_le k) hk
      exact asg.validAtTime_extendTo hr.1 hT_le_Zk
    have hvNum : ∀ k m : Nat, k ≤ n → (asgNum k m).ValidAtTime (Z k 0) := by
      intro k m hk
      refine ⟨(hvK k hk).1, fun z => ?_⟩
      dsimp [asgNum, NameAssignment.bindLabel]
      by_cases hz : z = uSlot <;> simp [hz, E.beta_time, (hvK k hk).2 z]
    have hasgK0 : asgK 0 = asg := by
      dsimp [asgK]
      rw [hZ0]
      refine NameAssignment.ext_eq rfl (funext fun z => ?_)
      dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
      have htz := hr.1.2 z
      have hslot : E.slot (asg.labelVal z) (tr.cols 0 0) E.sys.idRow =
          E.slot (asg.labelVal z) (E.labelTime (asg.labelVal z)) E.sys.idRow := by
        rw [htz]
      rw [hslot]
      exact E.slot_self (asg.labelVal z)
    -- Invariant A: `Dpos` at `m = 0` holds at every `Z k` (`k ≤ n`)
    have hInvA : ∀ k : Nat, k ≤ n → EvalCondTest E H' Dpos (asgNum k 0) (Z k) := by
      intro k
      induction k with
      | zero =>
        intro _
        dsimp [asgNum]
        rw [hasgK0, hZ0]
        exact (evalCondTest_prefix_height E Dpos _
          (Nat.le_trans hr0_le_H' (by omega)) hr0_le_H' (fun _ _ => rfl)).mp hDpos_0_T
      | succ k ih =>
        intro hk1
        have hprev := ih (by omega)
        have hedge := hZedges k (by omega)
        have hpass := evalCondTest_edge E Dpos (asgNum k 0) (hvNum k 0 (by omega))
          hr0_le_H' hedge hprev
        have heq_asg : (asgNum k 0).extendTo (Z (k + 1) 0) = asgNum (k + 1) 0 :=
          extendTo_bind_beta E asg uSlot 0 hr.1
            (by rw [← hZ0]; exact hZ0_mono (Nat.zero_le k) (by omega))
            (hZ0_mono (by omega) hk1)
            ((hcolZ (k + 1) hk1).entry_lt_s (Nat.zero_le H'))
        rwa [heq_asg] at hpass
    -- Invariant B: `stepCmd` holds on `asgK k` at every `Z k` (`k ≤ n`)
    have hInvB : ∀ k : Nat, k ≤ n → EvalCondTest E H' stepCmd (asgK k) (Z k) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hasgK0, hZ0]
        exact (evalCondTest_prefix_height E stepCmd _
          (Nat.le_trans hstep_le_H' (by omega)) hstep_le_H' (fun _ _ => rfl)).mp hsc_T
      | succ k ih =>
        intro hk1
        have hprev := ih (by omega)
        have hedge := hZedges k (by omega)
        have hpass := evalCondTest_edge E stepCmd (asgK k) (hvK k (by omega))
          hstep_le_H' hedge hprev
        have heq_asg : (asgK k).extendTo (Z (k + 1) 0) = asgK (k + 1) :=
          extendTo_trans E asg hr.1
            (by rw [← hZ0]; exact hZ0_mono (Nat.zero_le k) (by omega))
            (hZ0_mono (by omega) hk1)
            ((hcolZ (k + 1) hk1).entry_lt_s (Nat.zero_le H'))
        rwa [heq_asg] at hpass
    -- Invariant C: Short-Edge Rank-Enlarged Descent (`lines 1729–1739`):
    -- For every `k ≤ n`, `KDpos` (`K a_{n - k}`) holds on `asgNum k (n - k)` at `Z k`!
    have hInvC : ∀ k : Nat, k ≤ n → EvalCondTest E H' KDpos (asgNum k (n - k)) (Z k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hn0 : n - 0 = n := Nat.sub_zero n
        rw [hn0]
        dsimp [asgNum]
        rw [hasgK0, hZ0]
        exact (evalCondTest_prefix_height E KDpos _
          (Nat.le_trans hr_le_H' (by omega)) hr_le_H' (fun _ _ => rfl)).mp hKDpos_n_T
      | succ k ih =>
        intro hk1
        let m := n - (k + 1)
        have hnk_eq : n - k = m + 1 := by dsimp [m]; omega
        have hm1_le_n : m + 1 ≤ n := by dsimp [m]; omega
        have hprev : EvalCondTest E H' KDpos (asgNum k (m + 1)) (Z k) := by
          have h := ih (by omega)
          rwa [hnk_eq] at h
        -- Step 1: Prove the enlarged-coordinate command `EvalCommandAtBound` at `Z k w_idx`!
        have henl : EvalCommandAtBound E H' [] [Dpos] (asgNum k m) (Z k) (Z k w_idx) := by
          intro J hJw ⟨hDm_J, _⟩
          have hcolZk := hcolZ k (by omega)
          have hJ_step_s : E.sys.actPos J (Z k stepCmd.rk) < s :=
            Nat.lt_of_le_of_lt
              (E.sys.act_lt_s_mono J (hcolZk.entry_le_of_le hstep_le_w hw_le_H') hJw) hJw
          have hJ_r_s : E.sys.actPos J (Z k KDpos.rk) < s :=
            Nat.lt_of_le_of_lt
              (E.sys.act_lt_s_mono J (hcolZk.entry_le_of_le (by dsimp [r] at hr1_le_w; omega) hw_le_H') hJw) hJw
          have hJ_0_s : E.sys.actPos J (Z k 0) < s :=
            Nat.lt_of_le_of_lt
              (E.sys.act_lt_s_mono J (hcolZk.entry_le_of_le (Nat.zero_le w_idx) hw_le_H') hJw) hJw
          -- Transport `stepCmd` and `KDpos` (`K a_{m+1}`) under `J`!
          let C' := E.sys.actCol J (Z k)
          let baseJ := (asgK k).actBy J (Z k 0)
          have hsc_J : EvalCondTest E H' stepCmd baseJ C' :=
            evalCondTest_covariant E stepCmd (asgK k) (Z k) (hvK k (by omega))
              hcolZk hstep_le_H' J hJ_step_s (hInvB k (by omega))
          have hKDm1_J : EvalCondTest E H' KDpos
              (baseJ.bindLabel uSlot (E.beta (m + 1) (C' 0))) C' := by
            have hc := evalCondTest_covariant E KDpos (asgNum k (m + 1)) (Z k)
              (hvNum k (m + 1) (by omega)) hcolZk hr_le_H' J hJ_r_s hprev
            rwa [actBy_bind_beta E (asgK k) uSlot (m + 1) (Z k 0) J hJ_0_s] at hc
          have hDm_J' : EvalCondTest E H' Dpos
              (baseJ.bindLabel uSlot (E.beta m (C' 0))) C' := by
            rwa [actBy_bind_beta E (asgK k) uSlot m (Z k 0) J hJ_0_s] at hDm_J
          -- Both `m` and `m + 1` are `≤ n`, hence `eNum m ≤ eNum (m + 1) ≤ eNum n < T 0 ≤ Z k 0 ≤ C' 0`!
          have hT_le_C'0 : T 0 ≤ C' 0 := by
            have h1 : T 0 ≤ Z k 0 := by dsimp [T]; rw [← hZ0]; exact hZ0_mono (Nat.zero_le k) (by omega)
            have h2 : Z k 0 ≤ C' 0 := E.sys.act_nondecreasing J (Z k 0)
            omega
          have hem1_C' : E.eNum (m + 1) < C' 0 :=
            Nat.lt_of_le_of_lt (E.eNum_mono hm1_le_n) (Nat.lt_of_lt_of_le hen hT_le_C'0)
          have hem_C' : E.eNum m < C' 0 :=
            Nat.lt_of_le_of_lt (E.eNum_mono (Nat.le_succ m)) hem1_C'
          -- Violate `hsc_J` at `idRow` on `C'` with bottom witnesses `m` and `m + 1`!
          have hid_C' : E.sys.actPos E.sys.idRow (C' stepCmd.rk) < s := by
            rw [E.sys.act_id]; exact hJ_step_s
          have hv_baseJ : baseJ.ValidAtTime (C' 0) :=
            (asgK k).validAtTime_actBy (hvK k (by omega)) J hJ_0_s
          apply hsc_J E.sys.idRow hid_C'
          rw [baseJ.actBy_id hv_baseJ, E.sys.actCol_id]
          let bndAsg := (baseJ.bindLabel pBnd (E.beta m (C' 0))).bindLabel qBnd (E.beta (m + 1) (C' 0))
          refine ⟨m, hem_C', m + 1, hem1_C', ?_, ?_, ?_, trivial⟩
          · -- `Succ(pBnd, qBnd)` on `bndAsg`
            dsimp [EvalCondTest, EvalAtomSign, bndAsg, NameAssignment.bindLabel]
            simp only [hne_pq, ↓reduceIte]
            rw [E.bottomNumOf?_beta m (C' 0) hJ_0_s hem_C',
                E.bottomNumOf?_beta (m + 1) (C' 0) hJ_0_s hem1_C']
          · -- `aTest pBnd` on `bndAsg` reduces to `hDm_J'`
            dsimp [aTest]
            rw [← formulaSignTest_substFree]
            apply (evalCondTest_substFree E Dpos id (updateVarMap id uSlot pBnd) bndAsg C').mpr
            have hagr_m : (bndAsg.compVars id (updateVarMap id uSlot pBnd)).AgreeBelow
                (baseJ.bindLabel uSlot (E.beta m (C' 0))) (ψ.maxVar + 1) := by
              refine ⟨fun _ _ => rfl, fun v hv => ?_⟩
              dsimp [bndAsg, NameAssignment.compVars, NameAssignment.bindLabel, updateVarMap]
              by_cases hvu : v = uSlot
              · subst hvu; simp [hne_pq]
              · have hvp : v ≠ pBnd := by omega
                have hvq : v ≠ qBnd := by omega
                simp only [hvu, hvp, hvq, ↓reduceIte]
            have hmx : Dpos.maxVar < ψ.maxVar + 1 := by
              dsimp [Dpos]; rw [formulaSignTest_maxVar_eq]; omega
            exact (evalCondTest_agree_below E Dpos hmx hagr_m C').mpr hDm_J'
          · -- `rejectTest (aTest qBnd)` on `bndAsg` reduces to `hKDm1_J`
            dsimp [aTest]
            rw [← formulaSignTest_substFree, ← rejectTest_substFree]
            apply (evalCondTest_substFree E KDpos id (updateVarMap id uSlot qBnd) bndAsg C').mpr
            have hagr_m1 : (bndAsg.compVars id (updateVarMap id uSlot qBnd)).AgreeBelow
                (baseJ.bindLabel uSlot (E.beta (m + 1) (C' 0))) (ψ.maxVar + 1) := by
              refine ⟨fun _ _ => rfl, fun v hv => ?_⟩
              dsimp [bndAsg, NameAssignment.compVars, NameAssignment.bindLabel, updateVarMap]
              by_cases hvu : v = uSlot
              · subst hvu; simp
              · have hvp : v ≠ pBnd := by omega
                have hvq : v ≠ qBnd := by omega
                simp only [hvu, hvp, hvq, ↓reduceIte]
            have hmx : KDpos.maxVar < ψ.maxVar + 1 := by
              dsimp [KDpos, Dpos]
              rw [rejectTest_maxVar, formulaSignTest_maxVar_eq]; omega
            exact (evalCondTest_agree_below E KDpos hmx hagr_m1 C').mpr hKDm1_J
        -- Step 2: Pass `henl` across the short edge `Z k → Z (k + 1)` at ordinary rank `r`!
        have hedge := hZedges k (by omega)
        have hZk0_le_w : Z k 0 ≤ Z k w_idx :=
          (hcolZ k (by omega)).entry_le_of_le (Nat.zero_le w_idx) hw_le_H'
        have hZkw_lt_next : Z k w_idx < Z (k + 1) 0 := by
          have h1 : Z k w_idx ≤ Z k (tr.H - 1) :=
            (hcolZ k (by omega)).entry_le_of_le hw_le_H' (Nat.le_refl (tr.H - 1))
          have h2 : Z k (tr.H - 1) < Z (k + 1) 0 := hedge.2.2.1
          omega
        have hpassed := evalCommand_enlarged_edge_pass E [] [Dpos] (asgNum k m)
          (hvNum k m (by omega)) hr_le_H' hedge hZk0_le_w hZkw_lt_next henl
        have heq_asg : (asgNum k m).extendTo (Z (k + 1) 0) = asgNum (k + 1) m :=
          extendTo_bind_beta E asg uSlot m hr.1
            (by rw [← hZ0]; exact hZ0_mono (Nat.zero_le k) (by omega))
            (hZ0_mono (by omega) hk1)
            ((hcolZ (k + 1) hk1).entry_lt_s (Nat.zero_le H'))
        rwa [heq_asg] at hpassed
    -- Final clash at `Z n`: `n - n = 0`, so both `Dpos` (`hInvA n`) and `KDpos` (`hInvC n`) hold!
    have hA_end := hInvA n (Nat.le_refl n)
    have hC_end := hInvC n (Nat.le_refl n)
    rw [Nat.sub_self n] at hC_end
    have hid_end : E.sys.actPos E.sys.idRow (Z n KDpos.rk) < s := by
      rw [E.sys.act_id]; exact hcolZn.entry_lt_s hr_le_H'
    apply hC_end E.sys.idRow hid_end
    rw [(asgNum n 0).actBy_id (hvNum n 0 (Nat.le_refl n)), E.sys.actCol_id]
    exact ⟨hA_end, trivial⟩

/-!
### Totality of Bottom-Cell Arithmetic, `B_δ` Agreement & Common Numerical Realization `< s`
(`lines 1741–1761`)
-/

/-- Every nonzero selected bottom number has a selected bottom predecessor (`lines 1744–1745`). -/
theorem bottom_zero_or_pred
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {b : Nat} (hb : SelectedBottomName θ params arityY b) :
    SelectedTest θ params arityY (.atomSign true (.isZero b)) ∨
    ∃ b' : Nat, SelectedBottomName θ params arityY b' ∧
      SelectedTest θ params arityY (.atomSign true (.succAtom b' b)) := by
  by_cases hz : SelectedTest θ params arityY (.atomSign true (.isZero b))
  · exact Or.inl hz
  · refine Or.inr ?_
    have hnz : SelectedTest θ params arityY (.atomSign false (.isZero b)) :=
      (selected_unique_formula_sign hsupply 0 (.atom (.isZero b)) (Nat.zero_le 0) trivial).mpr hz
    let v := b + 1
    have hneb : v ≠ b := by dsimp [v]; omega
    let cmd := CondTest.command [(v, .bottomSort)] [.atomSign true (.succAtom v b)]
    have hnot_cmd : ¬ SelectedTest θ params arityY cmd := by
      intro hcmd
      let q : Condition :=
        { cellNames := [], labelNames := [b], bottomNames := [b],
          tests := [.atomSign false (.isZero b), cmd],
          cellPairings := [], labelPairings := [], records := [], pinsInit := true }
      have hopen := selected_common_realization hsupply q
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun w hw => by simp only [q, List.mem_singleton] at hw; subst hw; exact selectedBottom_is_selectedLabel hb)
        (fun w hw => by simp only [q, List.mem_singleton] at hw; subst hw; exact hb)
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | h1
          · exact hnz
          · simp only [List.mem_singleton] at h1; subst h1; exact hcmd)
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
      obtain ⟨s, E, tr, asg, _, hr⟩ := hopen 1 7 (Nat.le_refl 1)
      have hcol0 := tr.col_isColumn 0 (Nat.zero_le 1)
      have hT0_s := hcol0.entry_lt_s (Nat.zero_le tr.H)
      obtain ⟨htb, hcb⟩ := hr.2.2.2.2.1 b (List.mem_singleton.mpr rfl)
      obtain ⟨n, hen, hbeq⟩ := E.bottom_is_beta (asg.labelVal b) hcb (by rw [htb]; exact hT0_s)
      rw [htb] at hen hbeq
      have hnz_ev := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      obtain ⟨hrk_c, hcmd_ev⟩ := hr.2.2.2.2.2.1 _
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      have hn_pos : 0 < n := by
        dsimp [EvalCondTest, EvalAtomSign] at hnz_ev
        rw [hbeq, E.bottomNumOf?_beta n (tr.cols 0 0) hT0_s hen] at hnz_ev
        cases n with
        | zero => exact False.elim (hnz_ev rfl)
        | succ k => omega
      have hen_pred : E.eNum (n - 1) < tr.cols 0 0 :=
        Nat.lt_of_le_of_lt (E.eNum_mono (by omega : n - 1 ≤ n)) hen
      have hid : E.sys.actPos E.sys.idRow (tr.cols 0 cmd.rk) < s := by
        rw [E.sys.act_id]; exact hcol0.entry_lt_s hrk_c
      apply hcmd_ev E.sys.idRow hid
      rw [asg.actBy_id hr.1, E.sys.actCol_id]
      refine ⟨n - 1, hen_pred, ?_, trivial⟩
      dsimp [EvalCondTest, EvalAtomSign, NameAssignment.bindLabel]
      simp only [hneb.symm, ↓reduceIte]
      rw [hbeq,
          E.bottomNumOf?_beta (n - 1) (tr.cols 0 0) hT0_s hen_pred,
          E.bottomNumOf?_beta n (tr.cols 0 0) hT0_s hen]
      omega
    have hex := Classical.byContradiction
      (fun hno => hnot_cmd ((selected_command_iff_no_selected_witness hsupply
        [(v, .bottomSort)] [.atomSign true (.succAtom v b)]).mpr hno))
    obtain ⟨ws, htuple, hall⟩ := hex
    cases ws with
    | nil => exact False.elim htuple
    | cons b' rest =>
      cases rest with
      | cons _ _ => exact False.elim htuple.2
      | nil =>
        have h1 := hall (.atomSign true (.succAtom v b)) (List.mem_singleton.mpr rfl)
        dsimp [substOpt, substTupleMaps, CondTest.substFree, AuxAtom.substVars, updateVarMap] at h1
        simp only [hneb.symm, ↓reduceIte] at h1
        exact ⟨b', htuple.1, h1⟩

/-- Totality of bottom-cell addition via `Lemma 8.2` (`lines 1746–1749`). -/
theorem bottom_add_total
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {b₁ b₂ : Nat}
    (hb₁ : SelectedBottomName θ params arityY b₁)
    (hb₂ : SelectedBottomName θ params arityY b₂) :
    ∃ b₃ : Nat, SelectedBottomName θ params arityY b₃ ∧
      SelectedTest θ params arityY (.atomSign true (.addAtom b₁ b₂ b₃)) := by
  let φ : AuxFormula := .exNum 2 (.atom (.addAtom 0 1 2))
  let σc : Nat → Nat := fun _ => cBotName
  let σl : Nat → Nat := fun v => if v = 0 then b₁ else zeroLblName
  have hsel : IsSelectedAssignment θ params arityY σc σl :=
    ⟨fun _ => cBotName_selected θ params arityY,
     fun v => by
       dsimp [σl]
       by_cases hv : v = 0
       · simp only [hv, ↓reduceIte]; exact selectedBottom_is_selectedLabel hb₁
       · simp only [hv, ↓reduceIte]; exact zeroLblName_selected θ params arityY⟩
  have hphi_iff : ∀ w : Nat,
      SatH θ params arityY φ σc (updateVarMap σl 1 w) ↔
        ∃ z : Nat, SelectedBottomName θ params arityY z ∧
          SelectedTest θ params arityY (.atomSign true (.addAtom b₁ w z)) := by
    intro w
    dsimp [φ]
    rw [satH_exNum_iff hsupply]
    constructor <;> intro ⟨z, hz, h⟩
    · refine ⟨z, hz, ?_⟩
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, σl, updateVarMap] at h
      exact h
    · refine ⟨z, hz, ?_⟩
      dsimp [SatH, formulaSignTest, AuxFormula.substFree, AuxAtom.substVars, σl, updateVarMap]
      exact h
  refine (hphi_iff b₂).mp
    (lemma8_2_bottom_cell_induction hsupply φ 1 hsel ?_ ?_ hb₂)
  · -- Base `b₁ + 0 = b₁`
    refine (hphi_iff zeroLblName).mpr ⟨b₁, hb₁, ?_⟩
    refine selected_of_common_eval hsupply [] [b₁] [b₁] []
      (.atomSign true (.addAtom b₁ zeroLblName b₁))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact selectedBottom_is_selectedLabel hb₁)
      (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hb₁)
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ E tr asg _ hr => by
        have hcol0 := tr.col_isColumn 0 (Nat.zero_le 2)
        have hcol1 := tr.col_isColumn 1 (by decide)
        have hT0_s := hcol0.entry_lt_s (Nat.zero_le tr.H)
        have hT1_s := hcol1.entry_lt_s (Nat.zero_le tr.H)
        have h01_le := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide)
        obtain ⟨ht1, hc1⟩ := hr.2.2.2.2.1 b₁ (List.mem_singleton.mpr rfl)
        obtain ⟨n₁, hen₁, heq₁⟩ := E.bottom_is_beta (asg.labelVal b₁) hc1 (by rw [ht1]; exact hT0_s)
        rw [ht1] at hen₁ heq₁
        have hz0 := (hr.2.1 rfl).2.2.2.1
        have hen0_1 : E.eNum 0 < tr.cols 1 0 :=
          Nat.lt_of_le_of_lt E.eNum_zero_le_base
            (Nat.lt_of_lt_of_le (E.avail_gt_baseTop tr.avail0) h01_le)
        have hen1_1 : E.eNum n₁ < tr.cols 1 0 := Nat.lt_of_lt_of_le hen₁ h01_le
        dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo, TrialLevelEnv.extLabel]
        rw [heq₁, hz0,
            E.slot_beta n₁ (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
              (by rw [E.sys.act_id]; exact h01_le) hT1_s,
            E.slot_beta 0 (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
              (by rw [E.sys.act_id]; exact h01_le) hT1_s,
            E.bottomNumOf?_beta n₁ (tr.cols 1 0) hT1_s hen1_1,
            E.bottomNumOf?_beta 0 (tr.cols 1 0) hT1_s hen0_1]
        exact Nat.add_zero n₁)
  · -- Step `b₁ + (i + 1) = (b₁ + i) + 1`
    intro i j hi hj hsucc hih
    obtain ⟨si, hsi_b, hadd_i⟩ := (hphi_iff i).mp hih
    obtain ⟨sj, hsj_b, hsucc_s⟩ := selected_bottom_has_succ hsupply hsi_b
    refine (hphi_iff j).mpr ⟨sj, hsj_b, ?_⟩
    refine selected_of_common_eval hsupply [] [] [b₁, i, j, si, sj]
      [.atomSign true (.succAtom i j),
       .atomSign true (.addAtom b₁ i si),
       .atomSign true (.succAtom si sj)]
      (.atomSign true (.addAtom b₁ j sj))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h1
        · exact hb₁
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hi
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hj
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hsi_b
              · simp only [List.mem_singleton] at h4; subst h4; exact hsj_b)
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | h1
        · exact hsucc
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hadd_i
          · simp only [List.mem_singleton] at h2; subst h2; exact hsucc_s)
      (fun _ E tr asg _ hr => by
        have h01 := tr.edges 0 (by decide)
        have e1 := evalCondTest_edge E (.atomSign true (.succAtom i j)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
        have e2 := evalCondTest_edge E (.atomSign true (.addAtom b₁ i si)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        have e3 := evalCondTest_edge E (.atomSign true (.succAtom si sj)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
        dsimp [EvalCondTest, EvalAtomSign] at e1 e2 e3 ⊢
        let a1 := asg.extendTo (tr.cols 1 0)
        cases hb1_v : E.bottomNumOf? (a1.labelVal b₁) <;>
          cases hi_v : E.bottomNumOf? (a1.labelVal i) <;>
          cases hj_v : E.bottomNumOf? (a1.labelVal j) <;>
          cases hsi_v : E.bottomNumOf? (a1.labelVal si) <;>
          cases hsj_v : E.bottomNumOf? (a1.labelVal sj) <;>
          rw [hi_v, hj_v] at e1 <;>
          rw [hb1_v, hi_v, hsi_v] at e2 <;>
          rw [hsi_v, hsj_v] at e3 <;>
          simp at e1 e2 e3 ⊢ <;> omega)

/-- Totality of bottom-cell multiplication via `Lemma 8.2` (`line 1749`). -/
theorem bottom_mul_total
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {b₁ b₂ : Nat}
    (hb₁ : SelectedBottomName θ params arityY b₁)
    (hb₂ : SelectedBottomName θ params arityY b₂) :
    ∃ b₃ : Nat, SelectedBottomName θ params arityY b₃ ∧
      SelectedTest θ params arityY (.atomSign true (.mulAtom b₁ b₂ b₃)) := by
  let φ : AuxFormula := .exNum 2 (.atom (.mulAtom 0 1 2))
  let σc : Nat → Nat := fun _ => cBotName
  let σl : Nat → Nat := fun v => if v = 0 then b₁ else zeroLblName
  have hsel : IsSelectedAssignment θ params arityY σc σl :=
    ⟨fun _ => cBotName_selected θ params arityY,
     fun v => by
       dsimp [σl]
       by_cases hv : v = 0
       · simp only [hv, ↓reduceIte]; exact selectedBottom_is_selectedLabel hb₁
       · simp only [hv, ↓reduceIte]; exact zeroLblName_selected θ params arityY⟩
  have hphi_iff : ∀ w : Nat,
      SatH θ params arityY φ σc (updateVarMap σl 1 w) ↔
        ∃ z : Nat, SelectedBottomName θ params arityY z ∧
          SelectedTest θ params arityY (.atomSign true (.mulAtom b₁ w z)) := by
    intro w
    dsimp [φ]; rw [satH_exNum_iff hsupply]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩⟩
  refine (hphi_iff b₂).mp
    (lemma8_2_bottom_cell_induction hsupply φ 1 hsel ?_ ?_ hb₂)
  · -- Base `b₁ * 0 = 0`
    refine (hphi_iff zeroLblName).mpr ⟨zeroLblName, zeroLblName_selected_bottom θ params arityY, ?_⟩
    refine selected_of_common_eval hsupply [] [] [b₁] []
      (.atomSign true (.mulAtom b₁ zeroLblName zeroLblName))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hb₁)
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ E tr asg _ hr => by
        have hcol0 := tr.col_isColumn 0 (Nat.zero_le 2)
        have hcol1 := tr.col_isColumn 1 (by decide)
        have hT0_s := hcol0.entry_lt_s (Nat.zero_le tr.H)
        have hT1_s := hcol1.entry_lt_s (Nat.zero_le tr.H)
        have h01_le := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide)
        obtain ⟨ht1, hc1⟩ := hr.2.2.2.2.1 b₁ (List.mem_singleton.mpr rfl)
        obtain ⟨n₁, hen₁, heq₁⟩ := E.bottom_is_beta (asg.labelVal b₁) hc1 (by rw [ht1]; exact hT0_s)
        rw [ht1] at hen₁ heq₁
        have hz0 := (hr.2.1 rfl).2.2.2.1
        have hen0_1 : E.eNum 0 < tr.cols 1 0 :=
          Nat.lt_of_le_of_lt E.eNum_zero_le_base
            (Nat.lt_of_lt_of_le (E.avail_gt_baseTop tr.avail0) h01_le)
        have hen1_1 : E.eNum n₁ < tr.cols 1 0 := Nat.lt_of_lt_of_le hen₁ h01_le
        dsimp [EvalCondTest, EvalAtomSign, NameAssignment.extendTo, TrialLevelEnv.extLabel]
        rw [heq₁, hz0,
            E.slot_beta n₁ (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
              (by rw [E.sys.act_id]; exact h01_le) hT1_s,
            E.slot_beta 0 (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
              (by rw [E.sys.act_id]; exact h01_le) hT1_s,
            E.bottomNumOf?_beta n₁ (tr.cols 1 0) hT1_s hen1_1,
            E.bottomNumOf?_beta 0 (tr.cols 1 0) hT1_s hen0_1]
        exact Nat.mul_zero n₁)
  · -- Step `b₁ * (i + 1) = b₁ * i + b₁`
    intro i j hi hj hsucc hih
    obtain ⟨pi, hpi_b, hmul_i⟩ := (hphi_iff i).mp hih
    obtain ⟨pj, hpj_b, hadd_p⟩ := bottom_add_total hsupply hpi_b hb₁
    refine (hphi_iff j).mpr ⟨pj, hpj_b, ?_⟩
    refine selected_of_common_eval hsupply [] [] [b₁, i, j, pi, pj]
      [.atomSign true (.succAtom i j),
       .atomSign true (.mulAtom b₁ i pi),
       .atomSign true (.addAtom pi b₁ pj)]
      (.atomSign true (.mulAtom b₁ j pj))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h1
        · exact hb₁
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hi
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hj
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hpi_b
              · simp only [List.mem_singleton] at h4; subst h4; exact hpj_b)
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | h1
        · exact hsucc
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hmul_i
          · simp only [List.mem_singleton] at h2; subst h2; exact hadd_p)
      (fun _ E tr asg _ hr => by
        have h01 := tr.edges 0 (by decide)
        have e1 := evalCondTest_edge E (.atomSign true (.succAtom i j)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
        have e2 := evalCondTest_edge E (.atomSign true (.mulAtom b₁ i pi)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        have e3 := evalCondTest_edge E (.atomSign true (.addAtom pi b₁ pj)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
        dsimp [EvalCondTest, EvalAtomSign] at e1 e2 e3 ⊢
        let a1 := asg.extendTo (tr.cols 1 0)
        cases hb1_v : E.bottomNumOf? (a1.labelVal b₁) <;>
          cases hi_v : E.bottomNumOf? (a1.labelVal i) <;>
          cases hj_v : E.bottomNumOf? (a1.labelVal j) <;>
          cases hpi_v : E.bottomNumOf? (a1.labelVal pi) <;>
          cases hpj_v : E.bottomNumOf? (a1.labelVal pj) <;>
          rw [hi_v, hj_v] at e1 <;>
          rw [hb1_v, hi_v, hpi_v] at e2 <;>
          rw [hpi_v, hb1_v, hpj_v] at e3 <;>
          simp at e1 e2 e3 ⊢
        rw [e1, Nat.mul_add, Nat.mul_one, e2, e3])

/-- Totality of bottom-cell exponentiation via `Lemma 8.2` (`line 1750`). -/
theorem bottom_exp_total
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {b₁ b₂ : Nat}
    (hb₁ : SelectedBottomName θ params arityY b₁)
    (hb₂ : SelectedBottomName θ params arityY b₂) :
    ∃ b₃ : Nat, SelectedBottomName θ params arityY b₃ ∧
      SelectedTest θ params arityY (.atomSign true (.expAtom b₁ b₂ b₃)) := by
  let φ : AuxFormula := .exNum 2 (.atom (.expAtom 0 1 2))
  let σc : Nat → Nat := fun _ => cBotName
  let σl : Nat → Nat := fun v => if v = 0 then b₁ else zeroLblName
  have hsel : IsSelectedAssignment θ params arityY σc σl :=
    ⟨fun _ => cBotName_selected θ params arityY,
     fun v => by
       dsimp [σl]
       by_cases hv : v = 0
       · simp only [hv, ↓reduceIte]; exact selectedBottom_is_selectedLabel hb₁
       · simp only [hv, ↓reduceIte]; exact zeroLblName_selected θ params arityY⟩
  have hphi_iff : ∀ w : Nat,
      SatH θ params arityY φ σc (updateVarMap σl 1 w) ↔
        ∃ z : Nat, SelectedBottomName θ params arityY z ∧
          SelectedTest θ params arityY (.atomSign true (.expAtom b₁ w z)) := by
    intro w
    dsimp [φ]; rw [satH_exNum_iff hsupply]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩⟩
  refine (hphi_iff b₂).mp
    (lemma8_2_bottom_cell_induction hsupply φ 1 hsel ?_ ?_ hb₂)
  · -- Base `b₁ ^ 0 = 1`
    obtain ⟨oneName, hone_b, hsucc01⟩ :=
      selected_bottom_has_succ hsupply (zeroLblName_selected_bottom θ params arityY)
    refine (hphi_iff zeroLblName).mpr ⟨oneName, hone_b, ?_⟩
    refine selected_of_common_eval hsupply [] [] [b₁, oneName]
      [.atomSign true (.succAtom zeroLblName oneName)]
      (.atomSign true (.expAtom b₁ zeroLblName oneName))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h1
        · exact hb₁
        · simp only [List.mem_singleton] at h1; subst h1; exact hone_b)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hsucc01)
      (fun _ E tr asg _ hr => by
        have hcol0 := tr.col_isColumn 0 (Nat.zero_le 2)
        have hcol1 := tr.col_isColumn 1 (by decide)
        have hT0_s := hcol0.entry_lt_s (Nat.zero_le tr.H)
        have hT1_s := hcol1.entry_lt_s (Nat.zero_le tr.H)
        have h01_le := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide)
        have e01 := evalCondTest_edge E (.atomSign true (.succAtom zeroLblName oneName))
          asg hr.1 (Nat.zero_le _) (tr.edges 0 (by decide))
          (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
        obtain ⟨ht1, hc1⟩ := hr.2.2.2.2.1 b₁ (List.mem_cons_self ..)
        obtain ⟨n₁, hen₁, heq₁⟩ := E.bottom_is_beta (asg.labelVal b₁) hc1 (by rw [ht1]; exact hT0_s)
        rw [ht1] at hen₁ heq₁
        have hz0 := (hr.2.1 rfl).2.2.2.1
        have hen0_1 : E.eNum 0 < tr.cols 1 0 :=
          Nat.lt_of_le_of_lt E.eNum_zero_le_base
            (Nat.lt_of_lt_of_le (E.avail_gt_baseTop tr.avail0) h01_le)
        have hen1_1 : E.eNum n₁ < tr.cols 1 0 := Nat.lt_of_lt_of_le hen₁ h01_le
        have hzero_ext : (asg.extendTo (tr.cols 1 0)).labelVal zeroLblName = E.beta 0 (tr.cols 1 0) := by
          dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
          rw [hz0]
          exact E.slot_beta 0 (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
            (by rw [E.sys.act_id]; exact h01_le) hT1_s
        have hb1_ext : (asg.extendTo (tr.cols 1 0)).labelVal b₁ = E.beta n₁ (tr.cols 1 0) := by
          dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
          rw [heq₁]
          exact E.slot_beta n₁ (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
            (by rw [E.sys.act_id]; exact h01_le) hT1_s
        dsimp [EvalCondTest, EvalAtomSign] at e01 ⊢
        rw [hzero_ext, E.bottomNumOf?_beta 0 (tr.cols 1 0) hT1_s hen0_1] at e01 ⊢
        rw [hb1_ext, E.bottomNumOf?_beta n₁ (tr.cols 1 0) hT1_s hen1_1]
        cases hone_v : E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal oneName) with
        | none => rw [hone_v] at e01; exact False.elim e01
        | some v1 =>
          rw [hone_v] at e01
          dsimp at e01 ⊢
          omega)
  · -- Step `b₁ ^ (i + 1) = (b₁ ^ i) * b₁`
    intro i j hi hj hsucc hih
    obtain ⟨ei, hei_b, hexp_i⟩ := (hphi_iff i).mp hih
    obtain ⟨ej, hej_b, hmul_e⟩ := bottom_mul_total hsupply hei_b hb₁
    refine (hphi_iff j).mpr ⟨ej, hej_b, ?_⟩
    refine selected_of_common_eval hsupply [] [] [b₁, i, j, ei, ej]
      [.atomSign true (.succAtom i j),
       .atomSign true (.expAtom b₁ i ei),
       .atomSign true (.mulAtom ei b₁ ej)]
      (.atomSign true (.expAtom b₁ j ej))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h1
        · exact hb₁
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hi
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hj
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hei_b
              · simp only [List.mem_singleton] at h4; subst h4; exact hej_b)
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | h1
        · exact hsucc
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hexp_i
          · simp only [List.mem_singleton] at h2; subst h2; exact hmul_e)
      (fun _ E tr asg _ hr => by
        have h01 := tr.edges 0 (by decide)
        have e1 := evalCondTest_edge E (.atomSign true (.succAtom i j)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
        have e2 := evalCondTest_edge E (.atomSign true (.expAtom b₁ i ei)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        have e3 := evalCondTest_edge E (.atomSign true (.mulAtom ei b₁ ej)) asg hr.1 (Nat.zero_le _)
          h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).2
        dsimp [EvalCondTest, EvalAtomSign] at e1 e2 e3 ⊢
        let a1 := asg.extendTo (tr.cols 1 0)
        cases hb1_v : E.bottomNumOf? (a1.labelVal b₁) <;>
          cases hi_v : E.bottomNumOf? (a1.labelVal i) <;>
          cases hj_v : E.bottomNumOf? (a1.labelVal j) <;>
          cases hei_v : E.bottomNumOf? (a1.labelVal ei) <;>
          cases hej_v : E.bottomNumOf? (a1.labelVal ej) <;>
          rw [hi_v, hj_v] at e1 <;>
          rw [hb1_v, hi_v, hei_v] at e2 <;>
          rw [hei_v, hb1_v, hej_v] at e3 <;>
          simp at e1 e2 e3 ⊢
        rw [e1, Nat.pow_succ, e2, e3])

/-- **Common Numerical Realization `< s` (`lemma8_2_common_numerical_realization`, lines 1709–1712 & 1741)**:
    Every finite list of selected bottom names `bs` and selected tests `ts` (including numerical
    atoms and `B_δ` predicates) has a common realization in a failing trial at some level `s`
    where every `b ∈ bs` has an actual numerical value `valOf b < s`! -/
theorem lemma8_2_common_numerical_realization
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (bs : List Nat) (ts : List CondTest)
    (hbs : ∀ b ∈ bs, SelectedBottomName θ params arityY b)
    (hts : ∀ A ∈ ts, SelectedTest θ params arityY A) :
    ∃ (s : Nat) (E : TrialLevelEnv s)
      (tr : FailingTrial E θ params arityY 1)
      (asg : NameAssignment E)
      (valOf : Nat → Nat),
      RealizesCond E tr
        { cellNames := [], labelNames := bs, bottomNames := bs, tests := ts,
          cellPairings := [], labelPairings := [], records := [], pinsInit := true } asg ∧
      (∀ b ∈ bs,
        valOf b < s ∧
        E.eNum (valOf b) < tr.cols 0 0 ∧
        asg.labelVal b = E.beta (valOf b) (tr.cols 0 0) ∧
        E.bottomNumOf? (asg.labelVal b) = some (valOf b)) := by
  let q : Condition :=
    { cellNames := [], labelNames := bs, bottomNames := bs, tests := ts,
      cellPairings := [], labelPairings := [], records := [], pinsInit := true }
  have hopen := selected_common_realization hsupply q
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun b hb => selectedBottom_is_selectedLabel (hbs b hb))
    hbs hts
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
  obtain ⟨s, E, tr, asg, _, hr⟩ := hopen 1 7 (Nat.le_refl 1)
  have hcol0 := tr.col_isColumn 0 (Nat.zero_le 1)
  have hT0_s : tr.cols 0 0 < s := hcol0.entry_lt_s (Nat.zero_le tr.H)
  let valOf : Nat → Nat := fun b => (E.bottomNumOf? (asg.labelVal b)).getD 0
  refine ⟨s, E, tr, asg, valOf, hr, fun b hb => ?_⟩
  obtain ⟨htb, hcb⟩ := hr.2.2.2.2.1 b hb
  obtain ⟨n, hen, hbeq⟩ := E.bottom_is_beta (asg.labelVal b) hcb (by rw [htb]; exact hT0_s)
  rw [htb] at hen hbeq
  have hnum_eq : E.bottomNumOf? (asg.labelVal b) = some n := by
    rw [hbeq]; exact E.bottomNumOf?_beta n (tr.cols 0 0) hT0_s hen
  have hv_eq : valOf b = n := by dsimp [valOf]; rw [hnum_eq]; rfl
  have hen_s : E.eNum n < s := Nat.lt_trans hen hT0_s
  have hn_s : n < s := Nat.lt_of_le_of_lt (E.eNum_self_le n hen_s) hen_s
  rw [hv_eq]
  exact ⟨hn_s, hen, hbeq, hnum_eq⟩

def maxBoundedTermVar : BoundedTerm → Nat
  | .var v => v
  | .zero => 0
  | .succ t => maxBoundedTermVar t
  | .add t₁ t₂ => max (maxBoundedTermVar t₁) (maxBoundedTermVar t₂)
  | .mul t₁ t₂ => max (maxBoundedTermVar t₁) (maxBoundedTermVar t₂)
  | .exp t₁ t₂ => max (maxBoundedTermVar t₁) (maxBoundedTermVar t₂)

def maxBoundedCodeVar : BoundedArithCode → Nat
  | .eq t₁ t₂ => max (maxBoundedTermVar t₁) (maxBoundedTermVar t₂)
  | .lt t₁ t₂ => max (maxBoundedTermVar t₁) (maxBoundedTermVar t₂)
  | .neg δ => maxBoundedCodeVar δ
  | .conj δ₁ δ₂ => max (maxBoundedCodeVar δ₁) (maxBoundedCodeVar δ₂)
  | .bEx v bnd ψ => max v (max (maxBoundedTermVar bnd) (maxBoundedCodeVar ψ))

/-- Selected term evaluation certificate: `TermCertifies θ params arityY args t w` records a finite
    list of selected bottom names `bs` and selected atomic tests `ts` certifying that `w` evaluates
    `t` on `args` in every realization of `(bs, ts)`. -/
def TermCertifies (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (args : Nat → Nat) (t : BoundedTerm) (w : Nat) : Prop :=
  SelectedBottomName θ params arityY w ∧
  ∃ (bs : List Nat) (ts : List CondTest),
    w ∈ bs ∧
    (∀ b ∈ bs, SelectedBottomName θ params arityY b) ∧
    (∀ A ∈ ts, SelectedTest θ params arityY A) ∧
    ∀ {s : Nat} (E : TrialLevelEnv s) (H : Nat) (asg : NameAssignment E) (T : Nat → Nat),
      (∀ v : Nat, v ≤ maxBoundedTermVar t → (E.bottomNumOf? (asg.labelVal (args v))).isSome = true) →
      (∀ A ∈ ts, EvalCondTest E H A asg T) →
      E.bottomNumOf? (asg.labelVal w) =
        some (evalBoundedTerm (fun v => (E.bottomNumOf? (asg.labelVal (args v))).getD 0) t)

/-- Every `BoundedTerm` has a total selected bottom evaluation witness (`lines 1752–1753`). -/
theorem bottom_term_eval_exists
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {args : Nat → Nat}
    (hargs : ∀ v : Nat, SelectedBottomName θ params arityY (args v)) :
    ∀ t : BoundedTerm, ∃ w : Nat, TermCertifies θ params arityY args t w
  | .var v =>
    ⟨args v, hargs v, [args v], [], List.mem_cons_self ..,
     fun _ h => by simp only [List.mem_singleton] at h; subst h; exact hargs v,
     fun _ h => False.elim (List.not_mem_nil h),
     fun E _ asg _ hsome _ => by
       dsimp [evalBoundedTerm]
       cases hb : E.bottomNumOf? (asg.labelVal (args v)) with
       | none =>
         have hs := hsome v (Nat.le_refl v)
         rw [hb] at hs
         cases hs
       | some n => rfl⟩
  | .zero =>
    ⟨zeroLblName, zeroLblName_selected_bottom θ params arityY,
     [zeroLblName], [.atomSign true (.isZero zeroLblName)], List.mem_cons_self ..,
     fun _ h => by simp only [List.mem_singleton] at h; subst h; exact zeroLblName_selected_bottom θ params arityY,
     fun _ h => by simp only [List.mem_singleton] at h; subst h; exact zeroLbl_isZero_selected θ params arityY,
     fun _ _ _ _ _ hts => hts (.atomSign true (.isZero zeroLblName)) (List.mem_singleton.mpr rfl)⟩
  | .succ t₁ => by
    obtain ⟨w₁, hw₁, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩ := bottom_term_eval_exists hsupply hargs t₁
    obtain ⟨w, hw, hsucc⟩ := selected_bottom_has_succ hsupply hw₁
    refine ⟨w, hw, w :: bs₁, (.atomSign true (.succAtom w₁ w)) :: ts₁,
      List.mem_cons_self ..,
      fun b hb => by
        rcases List.mem_cons.mp hb with rfl | htl
        · exact hw
        · exact hbs₁ b htl,
      fun A hA => by
        rcases List.mem_cons.mp hA with rfl | htl
        · exact hsucc
        · exact hts₁ A htl,
      fun E H asg T hsome hall => ?_⟩
    have h1 := hev₁ E H asg T hsome (fun A hA => hall A (List.mem_cons_of_mem _ hA))
    have h2 := hall (.atomSign true (.succAtom w₁ w)) (List.mem_cons_self ..)
    dsimp [EvalCondTest, EvalAtomSign, evalBoundedTerm] at h2 ⊢
    rw [h1] at h2
    cases hbw : E.bottomNumOf? (asg.labelVal w) with
    | none => rw [hbw] at h2; exact False.elim h2
    | some nw => rw [hbw] at h2; dsimp at h2; rw [h2]
  | .add t₁ t₂ => by
    obtain ⟨w₁, hw₁, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩ := bottom_term_eval_exists hsupply hargs t₁
    obtain ⟨w₂, hw₂, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩ := bottom_term_eval_exists hsupply hargs t₂
    obtain ⟨w, hw, hadd⟩ := bottom_add_total hsupply hw₁ hw₂
    refine ⟨w, hw, w :: (bs₁ ++ bs₂), (.atomSign true (.addAtom w₁ w₂ w)) :: (ts₁ ++ ts₂),
      List.mem_cons_self ..,
      fun b hb => by
        rcases List.mem_cons.mp hb with rfl | htl
        · exact hw
        · rcases List.mem_append.mp htl with h1 | h2
          · exact hbs₁ b h1
          · exact hbs₂ b h2,
      fun A hA => by
        rcases List.mem_cons.mp hA with rfl | htl
        · exact hadd
        · rcases List.mem_append.mp htl with h1 | h2
          · exact hts₁ A h1
          · exact hts₂ A h2,
      fun E H asg T hsome hall => ?_⟩
    have h1 := hev₁ E H asg T
      (fun v hv => hsome v (Nat.le_trans hv (Nat.le_max_left _ _)))
      (fun A hA => hall A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
    have h2 := hev₂ E H asg T
      (fun v hv => hsome v (Nat.le_trans hv (Nat.le_max_right _ _)))
      (fun A hA => hall A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
    have h3 := hall (.atomSign true (.addAtom w₁ w₂ w)) (List.mem_cons_self ..)
    dsimp [EvalCondTest, EvalAtomSign, evalBoundedTerm] at h3 ⊢
    rw [h1, h2] at h3
    cases hbw : E.bottomNumOf? (asg.labelVal w) with
    | none => rw [hbw] at h3; exact False.elim h3
    | some nw => rw [hbw] at h3; dsimp at h3; rw [← h3]
  | .mul t₁ t₂ => by
    obtain ⟨w₁, hw₁, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩ := bottom_term_eval_exists hsupply hargs t₁
    obtain ⟨w₂, hw₂, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩ := bottom_term_eval_exists hsupply hargs t₂
    obtain ⟨w, hw, hmul⟩ := bottom_mul_total hsupply hw₁ hw₂
    refine ⟨w, hw, w :: (bs₁ ++ bs₂), (.atomSign true (.mulAtom w₁ w₂ w)) :: (ts₁ ++ ts₂),
      List.mem_cons_self ..,
      fun b hb => by
        rcases List.mem_cons.mp hb with rfl | htl
        · exact hw
        · rcases List.mem_append.mp htl with h1 | h2
          · exact hbs₁ b h1
          · exact hbs₂ b h2,
      fun A hA => by
        rcases List.mem_cons.mp hA with rfl | htl
        · exact hmul
        · rcases List.mem_append.mp htl with h1 | h2
          · exact hts₁ A h1
          · exact hts₂ A h2,
      fun E H asg T hsome hall => ?_⟩
    have h1 := hev₁ E H asg T
      (fun v hv => hsome v (Nat.le_trans hv (Nat.le_max_left _ _)))
      (fun A hA => hall A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
    have h2 := hev₂ E H asg T
      (fun v hv => hsome v (Nat.le_trans hv (Nat.le_max_right _ _)))
      (fun A hA => hall A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
    have h3 := hall (.atomSign true (.mulAtom w₁ w₂ w)) (List.mem_cons_self ..)
    dsimp [EvalCondTest, EvalAtomSign, evalBoundedTerm] at h3 ⊢
    rw [h1, h2] at h3
    cases hbw : E.bottomNumOf? (asg.labelVal w) with
    | none => rw [hbw] at h3; exact False.elim h3
    | some nw => rw [hbw] at h3; dsimp at h3; rw [← h3]
  | .exp t₁ t₂ => by
    obtain ⟨w₁, hw₁, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩ := bottom_term_eval_exists hsupply hargs t₁
    obtain ⟨w₂, hw₂, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩ := bottom_term_eval_exists hsupply hargs t₂
    obtain ⟨w, hw, hexp⟩ := bottom_exp_total hsupply hw₁ hw₂
    refine ⟨w, hw, w :: (bs₁ ++ bs₂), (.atomSign true (.expAtom w₁ w₂ w)) :: (ts₁ ++ ts₂),
      List.mem_cons_self ..,
      fun b hb => by
        rcases List.mem_cons.mp hb with rfl | htl
        · exact hw
        · rcases List.mem_append.mp htl with h1 | h2
          · exact hbs₁ b h1
          · exact hbs₂ b h2,
      fun A hA => by
        rcases List.mem_cons.mp hA with rfl | htl
        · exact hexp
        · rcases List.mem_append.mp htl with h1 | h2
          · exact hts₁ A h1
          · exact hts₂ A h2,
      fun E H asg T hsome hall => ?_⟩
    have h1 := hev₁ E H asg T
      (fun v hv => hsome v (Nat.le_trans hv (Nat.le_max_left _ _)))
      (fun A hA => hall A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
    have h2 := hev₂ E H asg T
      (fun v hv => hsome v (Nat.le_trans hv (Nat.le_max_right _ _)))
      (fun A hA => hall A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
    have h3 := hall (.atomSign true (.expAtom w₁ w₂ w)) (List.mem_cons_self ..)
    dsimp [EvalCondTest, EvalAtomSign, evalBoundedTerm] at h3 ⊢
    rw [h1, h2] at h3
    cases hbw : E.bottomNumOf? (asg.labelVal w) with
    | none => rw [hbw] at h3; exact False.elim h3
    | some nw => rw [hbw] at h3; dsimp at h3; rw [← h3]

/-- Internal Tarski evaluation of `δ : BoundedArithCode` in the bottom-cell arithmetic of `\mathcal{H}`
    (`lines 1707–1708 & 1752–1761`). -/
def SatBottomCode (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    BoundedArithCode → (Nat → Nat) → Prop
  | .eq t₁ t₂, bEnv =>
    ∃ w₁ w₂ : Nat,
      TermCertifies θ params arityY bEnv t₁ w₁ ∧
      TermCertifies θ params arityY bEnv t₂ w₂ ∧
      SelectedTest θ params arityY (.atomSign true (.numEq w₁ w₂))
  | .lt t₁ t₂, bEnv =>
    ∃ w₁ w₂ : Nat,
      TermCertifies θ params arityY bEnv t₁ w₁ ∧
      TermCertifies θ params arityY bEnv t₂ w₂ ∧
      SelectedTest θ params arityY (.atomSign true (.numLt w₁ w₂))
  | .neg δ, bEnv => ¬ SatBottomCode θ params arityY δ bEnv
  | .conj δ₁ δ₂, bEnv =>
    SatBottomCode θ params arityY δ₁ bEnv ∧ SatBottomCode θ params arityY δ₂ bEnv
  | .bEx v bnd ψ, bEnv =>
    ∃ wBnd bWit : Nat,
      TermCertifies θ params arityY bEnv bnd wBnd ∧
      SelectedBottomName θ params arityY bWit ∧
      SelectedTest θ params arityY (.atomSign true (.numLt bWit wBnd)) ∧
      SatBottomCode θ params arityY ψ (updateVarMap bEnv v bWit)

theorem evalBoundedTerm_agree :
    ∀ (t : BoundedTerm) {e₁ e₂ : Nat → Nat} {N : Nat},
      maxBoundedTermVar t < N →
      (∀ v : Nat, v < N → e₁ v = e₂ v) →
      evalBoundedTerm e₁ t = evalBoundedTerm e₂ t
  | .var v, _, _, _, hmx, hagr => hagr v hmx
  | .zero, _, _, _, _, _ => rfl
  | .succ t, _, _, _, hmx, hagr => congrArg (· + 1) (evalBoundedTerm_agree t hmx hagr)
  | .add t₁ t₂, _, _, _, hmx, hagr => by
    dsimp [maxBoundedTermVar] at hmx
    dsimp [evalBoundedTerm]
    rw [evalBoundedTerm_agree t₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx) hagr,
        evalBoundedTerm_agree t₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx) hagr]
  | .mul t₁ t₂, _, _, _, hmx, hagr => by
    dsimp [maxBoundedTermVar] at hmx
    dsimp [evalBoundedTerm]
    rw [evalBoundedTerm_agree t₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx) hagr,
        evalBoundedTerm_agree t₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx) hagr]
  | .exp t₁ t₂, _, _, _, hmx, hagr => by
    dsimp [maxBoundedTermVar] at hmx
    dsimp [evalBoundedTerm]
    rw [evalBoundedTerm_agree t₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx) hagr,
        evalBoundedTerm_agree t₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx) hagr]

theorem evalBoundedCode_agree :
    ∀ (δ : BoundedArithCode) {e₁ e₂ : Nat → Nat} {N : Nat},
      maxBoundedCodeVar δ < N →
      (∀ v : Nat, v < N → e₁ v = e₂ v) →
      evalBoundedCode δ e₁ = evalBoundedCode δ e₂
  | .eq t₁ t₂, _, _, _, hmx, hagr => by
    dsimp [maxBoundedCodeVar] at hmx
    simp only [evalBoundedCode]
    rw [evalBoundedTerm_agree t₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx) hagr,
        evalBoundedTerm_agree t₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx) hagr]
  | .lt t₁ t₂, _, _, _, hmx, hagr => by
    dsimp [maxBoundedCodeVar] at hmx
    simp only [evalBoundedCode]
    rw [evalBoundedTerm_agree t₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx) hagr,
        evalBoundedTerm_agree t₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx) hagr]
  | .neg δ, _, _, _, hmx, hagr => by
    simp only [evalBoundedCode]
    rw [evalBoundedCode_agree δ hmx hagr]
  | .conj δ₁ δ₂, _, _, _, hmx, hagr => by
    dsimp [maxBoundedCodeVar] at hmx
    simp only [evalBoundedCode]
    rw [evalBoundedCode_agree δ₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx) hagr,
        evalBoundedCode_agree δ₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx) hagr]
  | .bEx v bnd ψ, e₁, e₂, N, hmx, hagr => by
    dsimp [maxBoundedCodeVar] at hmx
    have hv_lt : v < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx
    have hrest := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx
    have hbnd_lt : maxBoundedTermVar bnd < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hrest
    have hψ_lt : maxBoundedCodeVar ψ < N := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hrest
    apply Bool.eq_iff_iff.mpr
    rw [evalBoundedCode_bEx_iff, evalBoundedCode_bEx_iff,
        evalBoundedTerm_agree bnd hbnd_lt hagr]
    have hupd : ∀ k : Nat, evalBoundedCode ψ (updateNatEnv e₁ v k) =
        evalBoundedCode ψ (updateNatEnv e₂ v k) := fun k =>
      evalBoundedCode_agree ψ hψ_lt (fun u hu => by
        dsimp [updateNatEnv]
        by_cases huv : u = v <;> simp [huv, hagr u hu])
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, hi, (hupd i) ▸ hp⟩,
           fun ⟨i, hi, hp⟩ => ⟨i, hi, (hupd i).symm ▸ hp⟩⟩

def mkArgList (bEnv : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => mkArgList bEnv k ++ [bEnv k]

theorem mkArgList_length (bEnv : Nat → Nat) : ∀ N : Nat, (mkArgList bEnv N).length = N
  | 0 => rfl
  | k + 1 => by dsimp [mkArgList]; rw [List.length_append, mkArgList_length bEnv k]; rfl

theorem mkArgList_mem_sel {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {bEnv : Nat → Nat} (hb : ∀ v : Nat, SelectedBottomName θ params arityY (bEnv v)) :
    ∀ (N w : Nat), w ∈ mkArgList bEnv N → SelectedBottomName θ params arityY w
  | 0, _, h => False.elim (List.not_mem_nil h)
  | k + 1, w, h => by
    rcases List.mem_append.mp h with h1 | h2
    · exact mkArgList_mem_sel hb k w h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hb k

theorem mkArgList_mem_of_lt (bEnv : Nat → Nat) :
    ∀ (N idx : Nat), idx < N → bEnv idx ∈ mkArgList bEnv N
  | 0, _, h => by omega
  | k + 1, idx, h => by
    dsimp [mkArgList]
    by_cases hlt : idx < k
    · exact List.mem_append_left _ (mkArgList_mem_of_lt bEnv k idx hlt)
    · have heq : idx = k := by omega
      rw [heq]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem mkArgList_get! (bEnv : Nat → Nat) :
    ∀ (N idx : Nat), idx < N → (mkArgList bEnv N)[idx]! = bEnv idx
  | 0, _, h => by omega
  | k + 1, idx, h => by
    dsimp [mkArgList]
    have hlen : (mkArgList bEnv k).length = k := mkArgList_length bEnv k
    by_cases hlt : idx < k
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getElem!_eq_getElem?_getD]
      exact mkArgList_get! bEnv k idx hlt
    · have heq : idx = k := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      have hsub : idx - (mkArgList bEnv k).length = 0 := by omega
      rw [hsub, heq]; rfl

theorem mkArgList_map_subst (bEnv : Nat → Nat) (v uFresh bWit : Nat)
    (hfresh : ∀ i : Nat, bEnv i ≠ uFresh) :
    ∀ N : Nat,
      (mkArgList (updateVarMap bEnv v uFresh) N).map (updateVarMap id uFresh bWit) =
        mkArgList (updateVarMap bEnv v bWit) N
  | 0 => rfl
  | k + 1 => by
    dsimp [mkArgList]
    rw [List.map_append, mkArgList_map_subst bEnv v uFresh bWit hfresh k]
    dsimp [List.map, updateVarMap]
    by_cases hkv : k = v
    · subst hkv; simp
    · simp [hkv, hfresh k]

/-- Helper: every realized bottom name in `q.bottomNames` has `.isSome = true` both at `tr.cols 0`
    and after extending along `0 → 1` to `tr.cols 1`. -/
theorem realized_bottom_isSome_at_1
    {s : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY 2)
    (q : Condition) (asg : NameAssignment E)
    (hr : RealizesCond E tr q asg) :
    ∀ b ∈ q.bottomNames,
      (E.bottomNumOf? ((asg.extendTo (tr.cols 1 0)).labelVal b)).isSome = true := by
  intro b hb
  have hcol0 := tr.col_isColumn 0 (Nat.zero_le 2)
  have hcol1 := tr.col_isColumn 1 (by decide)
  have hT0_s := hcol0.entry_lt_s (Nat.zero_le tr.H)
  have hT1_s := hcol1.entry_lt_s (Nat.zero_le tr.H)
  have h01_le := tr.col_zero_mono (a := 0) (b := 1) (by decide) (by decide)
  obtain ⟨htb, hcb⟩ := hr.2.2.2.2.1 b hb
  obtain ⟨n, hen, hbeq⟩ := E.bottom_is_beta (asg.labelVal b) hcb (by rw [htb]; exact hT0_s)
  rw [htb] at hen hbeq
  have hen1 : E.eNum n < tr.cols 1 0 := Nat.lt_of_lt_of_le hen h01_le
  dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
  rw [hbeq,
      E.slot_beta n (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
        (by rw [E.sys.act_id]; exact h01_le) hT1_s,
      E.bottomNumOf?_beta n (tr.cols 1 0) hT1_s hen1]
  rfl

/-- **`Lemma 8.2` Part 2 (`lemma8_2_boundedPred_agreement`, `lt-n-huge-en.tex` lines 1707–1708 & 1752–1760)**:
    For every bounded arithmetic code `δ` with free variables `< N` and every assignment `bEnv`
    of selected bottom names, evaluation `SatBottomCode` of `δ` in the bottom-cell arithmetic of
    `\mathcal{H}` agrees with the selected positive bounded-predicate test `B_δ` (`boundedPred δ`). -/
theorem lemma8_2_boundedPred_agreement
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    ∀ (δ : BoundedArithCode) {bEnv : Nat → Nat} {N : Nat},
      maxBoundedCodeVar δ < N →
      (∀ v : Nat, SelectedBottomName θ params arityY (bEnv v)) →
      (SatBottomCode θ params arityY δ bEnv ↔
        SelectedTest θ params arityY (.atomSign true (.boundedPred δ (mkArgList bEnv N))))
  | .eq t₁ t₂, bEnv, N, hmx, hbEnv => by
    dsimp [maxBoundedCodeVar] at hmx
    have ht1_lt : maxBoundedTermVar t₁ < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx
    have ht2_lt : maxBoundedTermVar t₂ < N := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx
    let args := mkArgList bEnv N
    have hargs_sel : ∀ b ∈ args, SelectedBottomName θ params arityY b :=
      mkArgList_mem_sel hbEnv N
    constructor
    · intro ⟨w₁, w₂, ⟨_, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩, ⟨_, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩, heq12⟩
      refine selected_of_common_eval hsupply [] [] (args ++ bs₁ ++ bs₂)
        ((.atomSign true (.numEq w₁ w₂)) :: (ts₁ ++ ts₂))
        (.atomSign true (.boundedPred (.eq t₁ t₂) args))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun b hb => by
          rcases List.mem_append.mp hb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hargs_sel b h1
            · exact hbs₁ b h2
          · exact hbs₂ b h3)
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | htl
          · exact heq12
          · rcases List.mem_append.mp htl with h1 | h2
            · exact hts₁ A h1
            · exact hts₂ A h2)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have hisSome : ∀ b ∈ args ++ bs₁ ++ bs₂, (E.bottomNumOf? (asg1.labelVal b)).isSome = true :=
            realized_bottom_isSome_at_1 E tr _ asg hr
          have hts_at1 : ∀ A ∈ (.atomSign true (.numEq w₁ w₂)) :: (ts₁ ++ ts₂),
              EvalCondTest E tr.H A asg1 (tr.cols 1) := fun A hA => by
            obtain ⟨hrkA, hevA⟩ := hr.2.2.2.2.2.1 A hA
            exact evalCondTest_edge E A asg hr.1 hrkA h01 hevA
          have hev_w1 := hev₁ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht1_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
          have hev_w2 := hev₂ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht2_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
          have hnum := hts_at1 (.atomSign true (.numEq w₁ w₂)) (List.mem_cons_self ..)
          dsimp [EvalCondTest, EvalAtomSign] at hnum ⊢
          rw [hev_w1, hev_w2] at hnum
          dsimp at hnum
          refine ⟨fun v hv => hisSome v (List.mem_append_left _ (List.mem_append_left _ hv)), ?_⟩
          have hcode_eq := evalBoundedCode_agree (.eq t₁ t₂) hmx
            (e₁ := fun idx => if idx < args.length then (E.bottomNumOf? (asg1.labelVal args[idx]!)).getD 0 else 0)
            (e₂ := fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0)
            (fun v hv => by
              have hlen : args.length = N := mkArgList_length bEnv N
              simp only [hlen, hv, ↓reduceIte, args, mkArgList_get! bEnv N v hv])
          rw [hcode_eq]
          simp [evalBoundedCode, hnum])
    · intro hsel_pred
      obtain ⟨w₁, hc₁⟩ := bottom_term_eval_exists hsupply hbEnv t₁
      obtain ⟨w₂, hc₂⟩ := bottom_term_eval_exists hsupply hbEnv t₂
      refine ⟨w₁, w₂, hc₁, hc₂, ?_⟩
      rcases hc₁ with ⟨_, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩
      rcases hc₂ with ⟨_, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩
      refine selected_of_common_eval hsupply [] [] (args ++ bs₁ ++ bs₂)
        ((.atomSign true (.boundedPred (.eq t₁ t₂) args)) :: (ts₁ ++ ts₂))
        (.atomSign true (.numEq w₁ w₂))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun b hb => by
          rcases List.mem_append.mp hb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hargs_sel b h1
            · exact hbs₁ b h2
          · exact hbs₂ b h3)
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | htl
          · exact hsel_pred
          · rcases List.mem_append.mp htl with h1 | h2
            · exact hts₁ A h1
            · exact hts₂ A h2)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have hisSome : ∀ b ∈ args ++ bs₁ ++ bs₂, (E.bottomNumOf? (asg1.labelVal b)).isSome = true :=
            realized_bottom_isSome_at_1 E tr _ asg hr
          have hts_at1 : ∀ A ∈ (.atomSign true (.boundedPred (.eq t₁ t₂) args)) :: (ts₁ ++ ts₂),
              EvalCondTest E tr.H A asg1 (tr.cols 1) := fun A hA => by
            obtain ⟨hrkA, hevA⟩ := hr.2.2.2.2.2.1 A hA
            exact evalCondTest_edge E A asg hr.1 hrkA h01 hevA
          have hev_w1 := hev₁ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht1_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
          have hev_w2 := hev₂ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht2_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
          have hpred := hts_at1 (.atomSign true (.boundedPred (.eq t₁ t₂) args)) (List.mem_cons_self ..)
          dsimp [EvalCondTest, EvalAtomSign] at hpred ⊢
          have hcode_eq := evalBoundedCode_agree (.eq t₁ t₂) hmx
            (e₁ := fun idx => if idx < args.length then (E.bottomNumOf? (asg1.labelVal args[idx]!)).getD 0 else 0)
            (e₂ := fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0)
            (fun v hv => by
              have hlen : args.length = N := mkArgList_length bEnv N
              simp only [hlen, hv, ↓reduceIte, args, mkArgList_get! bEnv N v hv])
          have hval_eq : evalBoundedTerm (fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0) t₁ =
              evalBoundedTerm (fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0) t₂ := by
            have h2 := hpred.2
            rw [hcode_eq] at h2
            simpa [evalBoundedCode] using h2
          rw [hev_w1, hev_w2]
          exact hval_eq)
  | .lt t₁ t₂, bEnv, N, hmx, hbEnv => by
    dsimp [maxBoundedCodeVar] at hmx
    have ht1_lt : maxBoundedTermVar t₁ < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx
    have ht2_lt : maxBoundedTermVar t₂ < N := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx
    let args := mkArgList bEnv N
    have hargs_sel : ∀ b ∈ args, SelectedBottomName θ params arityY b :=
      mkArgList_mem_sel hbEnv N
    constructor
    · intro ⟨w₁, w₂, ⟨_, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩, ⟨_, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩, hlt12⟩
      refine selected_of_common_eval hsupply [] [] (args ++ bs₁ ++ bs₂)
        ((.atomSign true (.numLt w₁ w₂)) :: (ts₁ ++ ts₂))
        (.atomSign true (.boundedPred (.lt t₁ t₂) args))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun b hb => by
          rcases List.mem_append.mp hb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hargs_sel b h1
            · exact hbs₁ b h2
          · exact hbs₂ b h3)
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | htl
          · exact hlt12
          · rcases List.mem_append.mp htl with h1 | h2
            · exact hts₁ A h1
            · exact hts₂ A h2)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have hisSome : ∀ b ∈ args ++ bs₁ ++ bs₂, (E.bottomNumOf? (asg1.labelVal b)).isSome = true :=
            realized_bottom_isSome_at_1 E tr _ asg hr
          have hts_at1 : ∀ A ∈ (.atomSign true (.numLt w₁ w₂)) :: (ts₁ ++ ts₂),
              EvalCondTest E tr.H A asg1 (tr.cols 1) := fun A hA => by
            obtain ⟨hrkA, hevA⟩ := hr.2.2.2.2.2.1 A hA
            exact evalCondTest_edge E A asg hr.1 hrkA h01 hevA
          have hev_w1 := hev₁ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht1_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
          have hev_w2 := hev₂ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht2_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
          have hnum := hts_at1 (.atomSign true (.numLt w₁ w₂)) (List.mem_cons_self ..)
          dsimp [EvalCondTest, EvalAtomSign] at hnum ⊢
          rw [hev_w1, hev_w2] at hnum
          dsimp at hnum
          refine ⟨fun v hv => hisSome v (List.mem_append_left _ (List.mem_append_left _ hv)), ?_⟩
          have hcode_eq := evalBoundedCode_agree (.lt t₁ t₂) hmx
            (e₁ := fun idx => if idx < args.length then (E.bottomNumOf? (asg1.labelVal args[idx]!)).getD 0 else 0)
            (e₂ := fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0)
            (fun v hv => by
              have hlen : args.length = N := mkArgList_length bEnv N
              simp only [hlen, hv, ↓reduceIte, args, mkArgList_get! bEnv N v hv])
          rw [hcode_eq]
          simp [evalBoundedCode, hnum])
    · intro hsel_pred
      obtain ⟨w₁, hc₁⟩ := bottom_term_eval_exists hsupply hbEnv t₁
      obtain ⟨w₂, hc₂⟩ := bottom_term_eval_exists hsupply hbEnv t₂
      refine ⟨w₁, w₂, hc₁, hc₂, ?_⟩
      rcases hc₁ with ⟨_, bs₁, ts₁, _, hbs₁, hts₁, hev₁⟩
      rcases hc₂ with ⟨_, bs₂, ts₂, _, hbs₂, hts₂, hev₂⟩
      refine selected_of_common_eval hsupply [] [] (args ++ bs₁ ++ bs₂)
        ((.atomSign true (.boundedPred (.lt t₁ t₂) args)) :: (ts₁ ++ ts₂))
        (.atomSign true (.numLt w₁ w₂))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun b hb => by
          rcases List.mem_append.mp hb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hargs_sel b h1
            · exact hbs₁ b h2
          · exact hbs₂ b h3)
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | htl
          · exact hsel_pred
          · rcases List.mem_append.mp htl with h1 | h2
            · exact hts₁ A h1
            · exact hts₂ A h2)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have hisSome : ∀ b ∈ args ++ bs₁ ++ bs₂, (E.bottomNumOf? (asg1.labelVal b)).isSome = true :=
            realized_bottom_isSome_at_1 E tr _ asg hr
          have hts_at1 : ∀ A ∈ (.atomSign true (.boundedPred (.lt t₁ t₂) args)) :: (ts₁ ++ ts₂),
              EvalCondTest E tr.H A asg1 (tr.cols 1) := fun A hA => by
            obtain ⟨hrkA, hevA⟩ := hr.2.2.2.2.2.1 A hA
            exact evalCondTest_edge E A asg hr.1 hrkA h01 hevA
          have hev_w1 := hev₁ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht1_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_left _ hA)))
          have hev_w2 := hev₂ E tr.H asg1 (tr.cols 1)
            (fun v hv => hisSome (bEnv v) (List.mem_append_left _ (List.mem_append_left _
              (mkArgList_mem_of_lt bEnv N v (Nat.lt_of_le_of_lt hv ht2_lt)))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_append_right _ hA)))
          have hpred := hts_at1 (.atomSign true (.boundedPred (.lt t₁ t₂) args)) (List.mem_cons_self ..)
          dsimp [EvalCondTest, EvalAtomSign] at hpred ⊢
          have hcode_eq := evalBoundedCode_agree (.lt t₁ t₂) hmx
            (e₁ := fun idx => if idx < args.length then (E.bottomNumOf? (asg1.labelVal args[idx]!)).getD 0 else 0)
            (e₂ := fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0)
            (fun v hv => by
              have hlen : args.length = N := mkArgList_length bEnv N
              simp only [hlen, hv, ↓reduceIte, args, mkArgList_get! bEnv N v hv])
          have hval_lt : evalBoundedTerm (fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0) t₁ <
              evalBoundedTerm (fun v => (E.bottomNumOf? (asg1.labelVal (bEnv v))).getD 0) t₂ := by
            have h2 := hpred.2
            rw [hcode_eq] at h2
            simpa [evalBoundedCode] using h2
          rw [hev_w1, hev_w2]
          exact hval_lt)
  | .neg δ₁, bEnv, N, hmx, hbEnv => by
    dsimp [maxBoundedCodeVar] at hmx
    let args := mkArgList bEnv N
    have hargs_sel : ∀ b ∈ args, SelectedBottomName θ params arityY b :=
      mkArgList_mem_sel hbEnv N
    have ih := lemma8_2_boundedPred_agreement hsupply δ₁ hmx hbEnv
    dsimp [SatBottomCode]
    rw [ih]
    constructor
    · intro hnot
      have hfalse : SelectedTest θ params arityY (.atomSign false (.boundedPred δ₁ args)) :=
        (selected_unique_formula_sign hsupply 0 (.atom (.boundedPred δ₁ args)) (Nat.zero_le 0) trivial).mpr hnot
      refine selected_of_common_eval hsupply [] [] args [.atomSign false (.boundedPred δ₁ args)]
        (.atomSign true (.boundedPred (.neg δ₁) args))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        hargs_sel
        (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfalse)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have hisSome : ∀ b ∈ args, (E.bottomNumOf? (asg1.labelVal b)).isSome = true :=
            realized_bottom_isSome_at_1 E tr _ asg hr
          obtain ⟨hrkA, hevA⟩ := hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)
          have hneg1 := evalCondTest_edge E (.atomSign false (.boundedPred δ₁ args)) asg hr.1 hrkA h01 hevA
          dsimp [EvalCondTest, EvalAtomSign] at hneg1 ⊢
          refine ⟨hisSome, ?_⟩
          cases hc : evalBoundedCode δ₁ (fun idx =>
              if idx < args.length then (E.bottomNumOf? (asg1.labelVal args[idx]!)).getD 0 else 0) with
          | false =>
            dsimp [asg1] at hc
            simp only [evalBoundedCode, hc]
            rfl
          | true => exact False.elim (hneg1 ⟨hisSome, hc⟩))
    · intro hposneg hpos
      obtain ⟨s, E, tr, asg, _, hr, _⟩ :=
        lemma8_2_common_numerical_realization hsupply args
          [.atomSign true (.boundedPred (.neg δ₁) args), .atomSign true (.boundedPred δ₁ args)]
          hargs_sel
          (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | h1
            · exact hposneg
            · simp only [List.mem_singleton] at h1; subst h1; exact hpos)
      have e1 := (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
      have e2 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
      dsimp [EvalCondTest, EvalAtomSign] at e1 e2
      have h1 := e1.2
      have h2 := e2.2
      simp only [evalBoundedCode, h2] at h1
      cases h1
  | .conj δ₁ δ₂, bEnv, N, hmx, hbEnv => by
    dsimp [maxBoundedCodeVar] at hmx
    have h1_lt : maxBoundedCodeVar δ₁ < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx
    have h2_lt : maxBoundedCodeVar δ₂ < N := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx
    let args := mkArgList bEnv N
    have hargs_sel : ∀ b ∈ args, SelectedBottomName θ params arityY b :=
      mkArgList_mem_sel hbEnv N
    have ih₁ := lemma8_2_boundedPred_agreement hsupply δ₁ h1_lt hbEnv
    have ih₂ := lemma8_2_boundedPred_agreement hsupply δ₂ h2_lt hbEnv
    dsimp [SatBottomCode]
    rw [ih₁, ih₂]
    constructor
    · intro ⟨hs₁, hs₂⟩
      refine selected_of_common_eval hsupply [] [] args
        [.atomSign true (.boundedPred δ₁ args), .atomSign true (.boundedPred δ₂ args)]
        (.atomSign true (.boundedPred (.conj δ₁ δ₂) args))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        hargs_sel
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | h1
          · exact hs₁
          · simp only [List.mem_singleton] at h1; subst h1; exact hs₂)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have e1 := evalCondTest_edge E (.atomSign true (.boundedPred δ₁ args)) asg hr.1 (Nat.zero_le _)
            h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
          have e2 := evalCondTest_edge E (.atomSign true (.boundedPred δ₂ args)) asg hr.1 (Nat.zero_le _)
            h01 (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
          dsimp [EvalCondTest, EvalAtomSign] at e1 e2 ⊢
          refine ⟨e1.1, ?_⟩
          simp only [evalBoundedCode, e1.2, e2.2]
          rfl)
    · intro hs12
      constructor
      · refine selected_of_common_eval hsupply [] [] args
          [.atomSign true (.boundedPred (.conj δ₁ δ₂) args)]
          (.atomSign true (.boundedPred δ₁ args))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          hargs_sel
          (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hs12)
          (fun _ E tr asg _ hr => by
            have e12 := evalCondTest_edge E (.atomSign true (.boundedPred (.conj δ₁ δ₂) args)) asg hr.1
              (Nat.zero_le _) (tr.edges 0 (by decide)) (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e12 ⊢
            have hc := e12.2
            simp only [evalBoundedCode, Bool.and_eq_true] at hc
            exact ⟨e12.1, hc.1⟩)
      · refine selected_of_common_eval hsupply [] [] args
          [.atomSign true (.boundedPred (.conj δ₁ δ₂) args)]
          (.atomSign true (.boundedPred δ₂ args))
          (fun _ h => False.elim (List.not_mem_nil h))
          (fun _ h => False.elim (List.not_mem_nil h))
          hargs_sel
          (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hs12)
          (fun _ E tr asg _ hr => by
            have e12 := evalCondTest_edge E (.atomSign true (.boundedPred (.conj δ₁ δ₂) args)) asg hr.1
              (Nat.zero_le _) (tr.edges 0 (by decide)) (hr.2.2.2.2.2.1 _ (List.mem_singleton.mpr rfl)).2
            dsimp [EvalCondTest, EvalAtomSign] at e12 ⊢
            have hc := e12.2
            simp only [evalBoundedCode, Bool.and_eq_true] at hc
            exact ⟨e12.1, hc.2⟩)
  | .bEx v bnd ψ, bEnv, N, hmx, hbEnv => by
    dsimp [maxBoundedCodeVar] at hmx
    have hv_lt : v < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmx
    have hrest := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmx
    have hbnd_lt : maxBoundedTermVar bnd < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hrest
    have hψ_lt : maxBoundedCodeVar ψ < N := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hrest
    let args := mkArgList bEnv N
    have hargs_sel : ∀ b ∈ args, SelectedBottomName θ params arityY b :=
      mkArgList_mem_sel hbEnv N
    constructor
    · intro ⟨wBnd, bWit, ⟨_, bsBnd, tsBnd, _, hbsBnd, htsBnd, hevBnd⟩, hbWit, hltWit, hsatΨ⟩
      let bEnv' := updateVarMap bEnv v bWit
      have hbEnv' : ∀ u : Nat, SelectedBottomName θ params arityY (bEnv' u) := fun u => by
        dsimp [bEnv', updateVarMap]
        by_cases huv : u = v
        · simp only [huv, ↓reduceIte]; exact hbWit
        · simp only [huv, ↓reduceIte]; exact hbEnv u
      have hselΨ : SelectedTest θ params arityY (.atomSign true (.boundedPred ψ (mkArgList bEnv' N))) :=
        (lemma8_2_boundedPred_agreement hsupply ψ hψ_lt hbEnv').mp hsatΨ
      let args' := mkArgList bEnv' N
      have hargs'_sel : ∀ b ∈ args', SelectedBottomName θ params arityY b :=
        mkArgList_mem_sel hbEnv' N
      refine selected_of_common_eval hsupply [] [] ((bWit :: args) ++ args' ++ bsBnd)
        ((.atomSign true (.numLt bWit wBnd)) :: (.atomSign true (.boundedPred ψ args')) :: tsBnd)
        (.atomSign true (.boundedPred (.bEx v bnd ψ) args))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun b hb => by
          rcases List.mem_append.mp hb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | htl
              · exact hbWit
              · exact hargs_sel b htl
            · exact hargs'_sel b h2
          · exact hbsBnd b h3)
        (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | htl1
          · exact hltWit
          · rcases List.mem_cons.mp htl1 with rfl | htl2
            · exact hselΨ
            · exact htsBnd A htl2)
        (fun _ E tr asg _ hr => by
          let asg1 := asg.extendTo (tr.cols 1 0)
          have h01 := tr.edges 0 (by decide)
          have hisSome : ∀ b ∈ (bWit :: args) ++ args' ++ bsBnd,
              (E.bottomNumOf? (asg1.labelVal b)).isSome = true :=
            realized_bottom_isSome_at_1 E tr _ asg hr
          have hts_at1 : ∀ A ∈ (.atomSign true (.numLt bWit wBnd)) :: (.atomSign true (.boundedPred ψ args')) :: tsBnd,
              EvalCondTest E tr.H A asg1 (tr.cols 1) := fun A hA => by
            obtain ⟨hrkA, hevA⟩ := hr.2.2.2.2.2.1 A hA
            exact evalCondTest_edge E A asg hr.1 hrkA h01 hevA
          have hev_bnd := hevBnd E tr.H asg1 (tr.cols 1)
            (fun u hu => hisSome (bEnv u) (List.mem_append_left _ (List.mem_append_left _
              (List.mem_cons_of_mem _ (mkArgList_mem_of_lt bEnv N u (Nat.lt_of_le_of_lt hu hbnd_lt))))))
            (fun A hA => hts_at1 A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)))
          have hlt1 := hts_at1 (.atomSign true (.numLt bWit wBnd)) (List.mem_cons_self ..)
          have hψ1 := hts_at1 (.atomSign true (.boundedPred ψ args'))
            (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          dsimp [EvalCondTest, EvalAtomSign] at hlt1 hψ1 ⊢
          have hsome_wit : (E.bottomNumOf? (asg1.labelVal bWit)).isSome = true :=
            hisSome bWit (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
          cases hbw : E.bottomNumOf? (asg1.labelVal bWit) with
          | none => rw [hbw] at hsome_wit; cases hsome_wit
          | some k =>
            rw [hbw, hev_bnd] at hlt1
            dsimp at hlt1
            refine ⟨fun u hu => hisSome u (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hu))), ?_⟩
            have hcode_eq := evalBoundedCode_agree (.bEx v bnd ψ) hmx
              (e₁ := fun idx => if idx < args.length then (E.bottomNumOf? (asg1.labelVal args[idx]!)).getD 0 else 0)
              (e₂ := fun u => (E.bottomNumOf? (asg1.labelVal (bEnv u))).getD 0)
              (fun u hu => by
                have hlen : args.length = N := mkArgList_length bEnv N
                simp only [hlen, hu, ↓reduceIte, args, mkArgList_get! bEnv N u hu])
            rw [hcode_eq, evalBoundedCode_bEx_iff]
            refine ⟨k, hlt1, ?_⟩
            have hψ_eq := evalBoundedCode_agree ψ hψ_lt
              (e₁ := updateNatEnv (fun u => (E.bottomNumOf? (asg1.labelVal (bEnv u))).getD 0) v k)
              (e₂ := fun idx => if idx < args'.length then (E.bottomNumOf? (asg1.labelVal args'[idx]!)).getD 0 else 0)
              (fun u hu => by
                have hlen' : args'.length = N := mkArgList_length bEnv' N
                simp only [hlen', hu, ↓reduceIte, args', mkArgList_get! bEnv' N u hu]
                dsimp [updateNatEnv, bEnv', updateVarMap]
                by_cases huv : u = v
                · subst huv; simp [hbw]
                · simp [huv])
            rw [hψ_eq]
            exact hψ1.2)
    · -- Direction `(←)` (`lines 1754–1759`): name term value `wBnd` and apply `(8.2)`!
      intro hselBEx
      obtain ⟨wBnd, hcBnd⟩ := bottom_term_eval_exists hsupply hbEnv bnd
      rcases hcBnd with ⟨hwBnd, bsBnd, tsBnd, hmBnd, hbsBnd, htsBnd, hevBnd⟩
      -- Pick a fresh bound variable `uFresh` greater than `wBnd` and every name in `mkArgList bEnv N`
      let M_u := max wBnd (args.foldl max 0)
      let uFresh := M_u + 1
      have hne_uw : uFresh ≠ wBnd := by
        dsimp [uFresh, M_u]; have := Nat.le_max_left wBnd (args.foldl max 0); omega
      have hargs_lt_u : ∀ x ∈ args, x ≠ uFresh := by
        intro x hx
        have hfold : args.foldl max 0 ≤ M_u := Nat.le_max_right wBnd _
        have hx_le : x ≤ M_u := ((foldl_max_le_iff args 0 M_u).mp hfold).2 x hx
        dsimp [uFresh]; omega
      let bEnvPat : Nat → Nat := fun idx =>
        if idx < N then updateVarMap bEnv v uFresh idx else zeroLblName
      have hpat_no_u : ∀ idx : Nat, idx < N → idx ≠ v → bEnv idx ≠ uFresh :=
        fun idx hlt _ => hargs_lt_u (bEnv idx) (mkArgList_mem_of_lt bEnv N idx hlt)
      let argsPat := mkArgList (updateVarMap bEnv v uFresh) N
      have hargsPat_map : ∀ bWit : Nat,
          argsPat.map (updateVarMap id uFresh bWit) = mkArgList (updateVarMap bEnv v bWit) N := by
        intro bWit
        have haux : ∀ K : Nat, K ≤ N →
            (mkArgList (updateVarMap bEnv v uFresh) K).map (updateVarMap id uFresh bWit) =
              mkArgList (updateVarMap bEnv v bWit) K := by
          intro K
          induction K with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk1
            dsimp [mkArgList]
            rw [List.map_append, ih (by omega)]
            dsimp [List.map, updateVarMap]
            by_cases hkv : k = v
            · subst hkv; simp
            · have hne_k : bEnv k ≠ uFresh := hpat_no_u k (by omega) hkv
              simp [hkv, hne_k]
        exact haux N (Nat.le_refl N)
      let cmd := CondTest.command [(uFresh, .bottomSort)]
        [.atomSign true (.numLt uFresh wBnd), .atomSign true (.boundedPred ψ argsPat)]
      have hnot_cmd : ¬ SelectedTest θ params arityY cmd := by
        intro hcmd
        obtain ⟨s, E, tr, asg, valOf, hr, hvals⟩ :=
          lemma8_2_common_numerical_realization hsupply (args ++ bsBnd)
            (cmd :: (.atomSign true (.boundedPred (.bEx v bnd ψ) args)) :: tsBnd)
            (fun b hb => by
              rcases List.mem_append.mp hb with h1 | h2
              · exact hargs_sel b h1
              · exact hbsBnd b h2)
            (fun A hA => by
              rcases List.mem_cons.mp hA with rfl | htl1
              · exact hcmd
              · rcases List.mem_cons.mp htl1 with rfl | htl2
                · exact hselBEx
                · exact htsBnd A htl2)
        have hcol0 := tr.col_isColumn 0 (Nat.zero_le 1)
        have hT0_s := hcol0.entry_lt_s (Nat.zero_le tr.H)
        obtain ⟨hrk_c, hcmd_ev⟩ := hr.2.2.2.2.2.1 cmd (List.mem_cons_self ..)
        have hbex_ev := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        have hts_ev : ∀ A ∈ tsBnd, EvalCondTest E tr.H A asg (tr.cols 0) :=
          fun A hA => (hr.2.2.2.2.2.1 A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA))).2
        have hsome0 : ∀ b ∈ args ++ bsBnd, (E.bottomNumOf? (asg.labelVal b)).isSome = true := by
          intro b hb
          rw [(hvals b hb).2.2.2]; rfl
        have hev_wBnd := hevBnd E tr.H asg (tr.cols 0)
          (fun u hu => hsome0 (bEnv u) (List.mem_append_left _
            (mkArgList_mem_of_lt bEnv N u (Nat.lt_of_le_of_lt hu hbnd_lt))))
          hts_ev
        obtain ⟨_, hen_wBnd, _, hnum_wBnd⟩ := hvals wBnd (List.mem_append_right _ hmBnd)
        have hB_eq : valOf wBnd =
            evalBoundedTerm (fun u => (E.bottomNumOf? (asg.labelVal (bEnv u))).getD 0) bnd := by
          rw [hnum_wBnd] at hev_wBnd
          exact Option.some.inj hev_wBnd
        dsimp [EvalCondTest, EvalAtomSign] at hbex_ev
        have hcode_eq := evalBoundedCode_agree (.bEx v bnd ψ) hmx
          (e₁ := fun idx => if idx < args.length then (E.bottomNumOf? (asg.labelVal args[idx]!)).getD 0 else 0)
          (e₂ := fun u => (E.bottomNumOf? (asg.labelVal (bEnv u))).getD 0)
          (fun u hu => by
            have hlen : args.length = N := mkArgList_length bEnv N
            simp only [hlen, hu, ↓reduceIte, args, mkArgList_get! bEnv N u hu])
        have hbex2 := hbex_ev.2
        rw [hcode_eq, evalBoundedCode_bEx_iff] at hbex2
        obtain ⟨k, hk_lt, hk_ψ⟩ := hbex2
        rw [← hB_eq] at hk_lt
        have hen_k : E.eNum k < tr.cols 0 0 :=
          Nat.lt_of_le_of_lt (E.eNum_mono (Nat.le_of_lt hk_lt)) hen_wBnd
        have hid : E.sys.actPos E.sys.idRow (tr.cols 0 cmd.rk) < s := by
          rw [E.sys.act_id]; exact hcol0.entry_lt_s hrk_c
        apply hcmd_ev E.sys.idRow hid
        rw [asg.actBy_id hr.1, E.sys.actCol_id]
        let asgWit := asg.bindLabel uFresh (E.beta k (tr.cols 0 0))
        refine ⟨k, hen_k, ?_, ?_, trivial⟩
        · dsimp [EvalCondTest, EvalAtomSign, asgWit, NameAssignment.bindLabel]
          simp only [hne_uw.symm, ↓reduceIte]
          rw [E.bottomNumOf?_beta k (tr.cols 0 0) hT0_s hen_k, hnum_wBnd]
          exact hk_lt
        · dsimp [EvalCondTest, EvalAtomSign]
          have hmem_pat : ∀ w ∈ argsPat, (E.bottomNumOf? (asgWit.labelVal w)).isSome = true := by
            have haux : ∀ K : Nat, K ≤ N →
                ∀ w ∈ mkArgList (updateVarMap bEnv v uFresh) K,
                  (E.bottomNumOf? (asgWit.labelVal w)).isSome = true := by
              intro K
              induction K with
              | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
              | succ m ih =>
                intro hm1 w hw
                rcases List.mem_append.mp hw with h1 | h2
                · exact ih (by omega) w h1
                · simp only [List.mem_singleton] at h2; subst h2
                  dsimp [asgWit, NameAssignment.bindLabel, updateVarMap]
                  by_cases hmv : m = v
                  · subst hmv
                    simp only [↓reduceIte, E.bottomNumOf?_beta k (tr.cols 0 0) hT0_s hen_k]
                    rfl
                  · have hne_m : bEnv m ≠ uFresh := hpat_no_u m (by omega) hmv
                    simp only [hmv, hne_m, ↓reduceIte]
                    exact hsome0 (bEnv m) (List.mem_append_left _ (mkArgList_mem_of_lt bEnv N m (by omega)))
            exact haux N (Nat.le_refl N)
          refine ⟨hmem_pat, ?_⟩
          have hψ_eq := evalBoundedCode_agree ψ hψ_lt
            (e₁ := fun idx => if idx < argsPat.length then (E.bottomNumOf? (asgWit.labelVal argsPat[idx]!)).getD 0 else 0)
            (e₂ := updateNatEnv (fun u => (E.bottomNumOf? (asg.labelVal (bEnv u))).getD 0) v k)
            (fun u hu => by
              have hlenP : argsPat.length = N := mkArgList_length _ N
              simp only [hlenP, hu, ↓reduceIte, argsPat, mkArgList_get! (updateVarMap bEnv v uFresh) N u hu]
              dsimp [asgWit, NameAssignment.bindLabel, updateVarMap, updateNatEnv]
              by_cases huv : u = v
              · subst huv
                simp only [↓reduceIte, E.bottomNumOf?_beta k (tr.cols 0 0) hT0_s hen_k]
                rfl
              · have hne_u : bEnv u ≠ uFresh := hpat_no_u u hu huv
                simp only [huv, hne_u, ↓reduceIte])
          rw [hψ_eq]
          exact hk_ψ
      have hex := Classical.byContradiction
        (fun hno => hnot_cmd ((selected_command_iff_no_selected_witness hsupply
          [(uFresh, .bottomSort)]
          [.atomSign true (.numLt uFresh wBnd), .atomSign true (.boundedPred ψ argsPat)]).mpr hno))
      obtain ⟨ws, htuple, hall⟩ := hex
      cases ws with
      | nil => exact False.elim htuple
      | cons bWit rest =>
        cases rest with
        | cons _ _ => exact False.elim htuple.2
        | nil =>
          have hbWit : SelectedBottomName θ params arityY bWit := htuple.1
          have h1 := hall (.atomSign true (.numLt uFresh wBnd)) (List.mem_cons_self ..)
          have h2 := hall (.atomSign true (.boundedPred ψ argsPat))
            (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
          dsimp [substOpt, substTupleMaps, CondTest.substFree, AuxAtom.substVars, updateVarMap] at h1 h2
          simp only [hne_uw.symm, ↓reduceIte] at h1
          change SelectedTest θ params arityY
            (.atomSign true (.boundedPred ψ (argsPat.map (updateVarMap id uFresh bWit)))) at h2
          rw [hargsPat_map bWit] at h2
          have hbEnv' : ∀ u : Nat, SelectedBottomName θ params arityY (updateVarMap bEnv v bWit u) := fun u => by
            dsimp [updateVarMap]
            by_cases huv : u = v
            · simp only [huv, ↓reduceIte]; exact hbWit
            · simp only [huv, ↓reduceIte]; exact hbEnv u
          have hsatΨ : SatBottomCode θ params arityY ψ (updateVarMap bEnv v bWit) :=
            (lemma8_2_boundedPred_agreement hsupply ψ hψ_lt hbEnv').mpr h2
          exact ⟨wBnd, bWit, ⟨hwBnd, bsBnd, tsBnd, hmBnd, hbsBnd, htsBnd, hevBnd⟩, hbWit, h1, hsatΨ⟩

/-!
## 8.5 External Numeral Pinning & `Theorem 5.1` (`finite:witness`, `lines 717–730 & 1993–2027`)
-/

/-- External numeral certificate (`lines 2016–2018`): finite selected bottom names `bs` and
    selected tests `ts` certifying that `b` decodes to the exact external natural number `n`. -/
def NumeralCertifies (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (n : Nat) (b : Nat) : Prop :=
  SelectedBottomName θ params arityY b ∧
  ∃ (bs : List Nat) (ts : List CondTest),
    b ∈ bs ∧
    (∀ w ∈ bs, SelectedBottomName θ params arityY w) ∧
    (∀ A ∈ ts, SelectedTest θ params arityY A) ∧
    ∀ {s : Nat} (E : TrialLevelEnv s) (H : Nat) (asg : NameAssignment E) (T : Nat → Nat),
      (∀ A ∈ ts, EvalCondTest E H A asg T) →
      E.bottomNumOf? (asg.labelVal b) = some n

/-- By external induction on `n : Nat`, every standard natural number has a selected bottom
    representative certified by zero and `n` successive successor steps (`lines 2016–2018`). -/
theorem selected_numeral_exists
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    ∀ n : Nat, ∃ b : Nat, NumeralCertifies θ params arityY n b
  | 0 =>
    ⟨zeroLblName, zeroLblName_selected_bottom θ params arityY,
     [zeroLblName], [.atomSign true (.isZero zeroLblName)], List.mem_cons_self ..,
     fun _ h => by simp only [List.mem_singleton] at h; subst h; exact zeroLblName_selected_bottom θ params arityY,
     fun _ h => by simp only [List.mem_singleton] at h; subst h; exact zeroLbl_isZero_selected θ params arityY,
     fun _ _ _ _ hts => hts (.atomSign true (.isZero zeroLblName)) (List.mem_singleton.mpr rfl)⟩
  | n + 1 => by
    obtain ⟨bn, hbn, bsn, tsn, _, hbsn, htsn, hevn⟩ := selected_numeral_exists hsupply n
    obtain ⟨b, hb, hsucc⟩ := selected_bottom_has_succ hsupply hbn
    refine ⟨b, hb, b :: bsn, (.atomSign true (.succAtom bn b)) :: tsn,
      List.mem_cons_self ..,
      fun w hw => by
        rcases List.mem_cons.mp hw with rfl | htl
        · exact hb
        · exact hbsn w htl,
      fun A hA => by
        rcases List.mem_cons.mp hA with rfl | htl
        · exact hsucc
        · exact htsn A htl,
      fun E H asg T hall => ?_⟩
    have h1 := hevn E H asg T (fun A hA => hall A (List.mem_cons_of_mem _ hA))
    have h2 := hall (.atomSign true (.succAtom bn b)) (List.mem_cons_self ..)
    dsimp [EvalCondTest, EvalAtomSign] at h2
    rw [h1] at h2
    cases hbb : E.bottomNumOf? (asg.labelVal b) with
    | none => rw [hbb] at h2; exact False.elim h2
    | some m => rw [hbb] at h2; dsimp at h2; rw [← h2]

/-- Certified list of selected bottom names representing an external parameter list `params` (`lines 2016–2018`). -/
def ParamListCertifies (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs =>
    NumeralCertifies θ params arityY a b ∧ ParamListCertifies θ params arityY as bs
  | _, _ => False

theorem selected_param_list_exists
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    ∀ ps : List Nat, ∃ pNames : List Nat, ParamListCertifies θ params arityY ps pNames
  | [] => ⟨[], trivial⟩
  | a :: as => by
    obtain ⟨b, hb⟩ := selected_numeral_exists hsupply a
    obtain ⟨bs, hbs⟩ := selected_param_list_exists hsupply as
    exact ⟨b :: bs, hb, hbs⟩

theorem paramListCertifies_bundle
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} :
    ∀ {ps pNames : List Nat},
      ParamListCertifies θ params arityY ps pNames →
      pNames.length = ps.length ∧
      ∃ (bsAll : List Nat) (tsAll : List CondTest),
        (∀ w ∈ pNames, w ∈ bsAll) ∧
        (∀ w ∈ bsAll, SelectedBottomName θ params arityY w) ∧
        (∀ A ∈ tsAll, SelectedTest θ params arityY A) ∧
        ∀ {s : Nat} (E : TrialLevelEnv s) (H : Nat) (asg : NameAssignment E) (T : Nat → Nat),
          (∀ A ∈ tsAll, EvalCondTest E H A asg T) →
          ∀ idx : Nat, idx < ps.length →
            E.bottomNumOf? (asg.labelVal pNames[idx]!) = some ps[idx]!
  | [], [], _ =>
    ⟨rfl, [], [], fun _ h => False.elim (List.not_mem_nil h),
     fun _ h => False.elim (List.not_mem_nil h),
     fun _ h => False.elim (List.not_mem_nil h),
     fun _ _ _ _ _ _ h => by simp at h⟩
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | a :: as, b :: pRest, ⟨⟨_, bs1, ts1, hmb, hbs1, hts1, hev1⟩, hrest⟩ => by
    obtain ⟨hlen, bs2, ts2, hsub2, hbs2, hts2, hev2⟩ := paramListCertifies_bundle hrest
    refine ⟨congrArg (· + 1) hlen, bs1 ++ bs2, ts1 ++ ts2,
      fun w hw => by
        rcases List.mem_cons.mp hw with rfl | htl
        · exact List.mem_append_left _ hmb
        · exact List.mem_append_right _ (hsub2 w htl),
      fun w hw => by
        rcases List.mem_append.mp hw with h1 | h2
        · exact hbs1 w h1
        · exact hbs2 w h2,
      fun A hA => by
        rcases List.mem_append.mp hA with h1 | h2
        · exact hts1 A h1
        · exact hts2 A h2,
      fun E H asg T hall idx hidx => ?_⟩
    cases idx with
    | zero =>
      exact hev1 E H asg T (fun A hA => hall A (List.mem_append_left _ hA))
    | succ j =>
      exact hev2 E H asg T (fun A hA => hall A (List.mem_append_right _ hA)) j (by simp at hidx; omega)

/-- Name-level environment matching `mkThetaEnv params x ys` (`lines 2018–2020`):
    slots `< pNames.length` map to `pNames`, slot `pNames.length` maps to `uName` (`badInputLblName`),
    and slots `pNames.length + 1 + j` (`j < yNames.length`) map to `yNames[j]!` (defaulting to `zeroLblName`). -/
def mkThetaNameEnv (pNames : List Nat) (uName : Nat) (yNames : List Nat) (idx : Nat) : Nat :=
  if idx < pNames.length then
    pNames[idx]!
  else if idx = pNames.length then
    uName
  else
    let wIdx := idx - (pNames.length + 1)
    if wIdx < yNames.length then yNames[wIdx]! else zeroLblName

/-- **`Theorem 5.1` Contrapositive (`theorem5_1_finite_witness_contrapositive`, `lines 2014–2026`)**:
    Whenever `FailingTrialSupply θ params arityY` holds and the Section 9 quotient model over `\mathcal{H}`
    supplies `yNames` (`yNames.length = arityY`) of selected bottom witness names satisfying
    `SatBottomCode` for `θ` on `(pNames, badInputLblName, yNames)`, `Lemma 8.2` (`B_θ` agreement +
    common numerical realization `< s`) produces a single failing trial `tr` at level `s` in which
    every witness decodes to a natural number `< s` satisfying `TrBoundedMatrix θ params arityY tr.badInput ys`,
    contradicting `tr.bad_prop` (`(8.1)`). -/
theorem theorem5_1_finite_witness_contrapositive
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (hQuotientWitness :
      ∀ pNames : List Nat,
        ParamListCertifies θ params arityY params pNames →
        ∃ yNames : List Nat,
          yNames.length = arityY ∧
          (∀ y ∈ yNames, SelectedBottomName θ params arityY y) ∧
          SatBottomCode θ params arityY θ (mkThetaNameEnv pNames badInputLblName yNames)) :
    False := by
  obtain ⟨pNames, hpCert⟩ := selected_param_list_exists hsupply params
  obtain ⟨yNames, hyLen, hySel, hsatTheta⟩ := hQuotientWitness pNames hpCert
  obtain ⟨hpLen, bsP, tsP, hpSub, hbsP, htsP, hevP⟩ := paramListCertifies_bundle hpCert
  let bEnv := mkThetaNameEnv pNames badInputLblName yNames
  have hbEnv_sel : ∀ v : Nat, SelectedBottomName θ params arityY (bEnv v) := by
    intro v
    dsimp [bEnv, mkThetaNameEnv]
    by_cases h1 : v < pNames.length
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1))]
      have hmem : pNames[v]! ∈ pNames := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        exact List.getElem_mem h1
      exact hbsP _ (hpSub _ hmem)
    · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h1 hp))]
      by_cases h2 : v = pNames.length
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h2))]
        exact badInputLblName_selected_bottom θ params arityY
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h2 hp))]
        by_cases h3 : v - (pNames.length + 1) < yNames.length
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h3))]
          have hmemY : yNames[v - (pNames.length + 1)]! ∈ yNames := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h3]
            exact List.getElem_mem h3
          exact hySel _ hmemY
        · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h3 hp))]
          exact zeroLblName_selected_bottom θ params arityY
  let N := max (maxBoundedCodeVar θ + 1) (params.length + 1 + arityY + 1)
  have hmxN : maxBoundedCodeVar θ < N := by
    dsimp [N]; have := Nat.le_max_left (maxBoundedCodeVar θ + 1) (params.length + 1 + arityY + 1); omega
  have hBtheta : SelectedTest θ params arityY (.atomSign true (.boundedPred θ (mkArgList bEnv N))) :=
    (lemma8_2_boundedPred_agreement hsupply θ hmxN hbEnv_sel).mp hsatTheta
  let allBs := (zeroLblName :: badInputLblName :: yNames) ++ mkArgList bEnv N ++ bsP
  let allTs := (.atomSign true (.isZero zeroLblName)) ::
               (.atomSign true (.boundedPred θ (mkArgList bEnv N))) :: tsP
  obtain ⟨s, E, tr, asg, valOf, hr, hvals⟩ :=
    lemma8_2_common_numerical_realization hsupply allBs allTs
      (fun b hb => by
        rcases List.mem_append.mp hb with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1a
            · exact zeroLblName_selected_bottom θ params arityY
            · rcases List.mem_cons.mp h1a with rfl | h1b
              · exact badInputLblName_selected_bottom θ params arityY
              · exact hySel b h1b
          · exact mkArgList_mem_sel hbEnv_sel N b h2
        · exact hbsP b h3)
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | htl1
        · exact zeroLbl_isZero_selected θ params arityY
        · rcases List.mem_cons.mp htl1 with rfl | htl2
          · exact hBtheta
          · exact htsP A htl2)
  have hcol0 := tr.col_isColumn 0 (Nat.zero_le 1)
  have hT0_s : tr.cols 0 0 < s := hcol0.entry_lt_s (Nat.zero_le tr.H)
  -- Decode `zeroLblName -> 0`, `badInputLblName -> tr.badInput`, `pNames -> params`, `yNames -> ys < s`!
  have hzero_num : E.bottomNumOf? (asg.labelVal zeroLblName) = some 0 := by
    rw [(hr.2.1 rfl).2.2.2.1]
    have hen0 : E.eNum 0 < tr.cols 0 0 :=
      Nat.lt_of_le_of_lt E.eNum_zero_le_base (E.avail_gt_baseTop tr.avail0)
    exact E.bottomNumOf?_beta 0 (tr.cols 0 0) hT0_s hen0
  have hbad_num : E.bottomNumOf? (asg.labelVal badInputLblName) = some tr.badInput := by
    rw [(hr.2.1 rfl).2.2.2.2]
    exact E.bottomNumOf?_beta tr.badInput (tr.cols 0 0) hT0_s tr.admits_bad
  have hparam_num : ∀ idx : Nat, idx < params.length →
      E.bottomNumOf? (asg.labelVal pNames[idx]!) = some params[idx]! :=
    hevP E tr.H asg (tr.cols 0)
      (fun A hA => (hr.2.2.2.2.2.1 A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA))).2)
  let ys : List Nat := yNames.map valOf
  have hys_len : ys.length = arityY := by dsimp [ys]; rw [List.length_map, hyLen]
  have hys_lt_s : ∀ y ∈ ys, y < s := by
    intro y hy
    obtain ⟨yn, hyn, rfl⟩ := List.mem_map.mp hy
    exact (hvals yn (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hyn))))).1
  have hpred0 := (hr.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
  dsimp [EvalCondTest, EvalAtomSign] at hpred0
  have htheta_true : evalBoundedCode θ (mkThetaEnv params tr.badInput ys) = true := by
    have heq := evalBoundedCode_agree θ hmxN
      (e₁ := mkThetaEnv params tr.badInput ys)
      (e₂ := fun idx =>
        if idx < (mkArgList bEnv N).length then
          (E.bottomNumOf? (asg.labelVal (mkArgList bEnv N)[idx]!)).getD 0
        else 0)
      (fun idx hidx => by
        have hlenA : (mkArgList bEnv N).length = N := mkArgList_length bEnv N
        simp only [hlenA, hidx, ↓reduceIte, mkArgList_get! bEnv N idx hidx]
        dsimp [mkThetaEnv, bEnv, mkThetaNameEnv]
        rw [hpLen]
        by_cases h1 : idx < params.length
        · simp only [h1, ↓reduceIte, hparam_num idx h1]; rfl
        · simp only [h1, ↓reduceIte]
          by_cases h2 : idx = params.length
          · simp only [h2, ↓reduceIte, hbad_num]; rfl
          · simp only [h2, ↓reduceIte]
            dsimp [ys]
            rw [List.length_map]
            by_cases h3 : idx - (params.length + 1) < yNames.length
            · simp only [h3, ↓reduceIte]
              let j := idx - (params.length + 1)
              have hj : j < yNames.length := h3
              have hmap_get : (yNames.map valOf)[j]! = valOf yNames[j]! := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hj),
                    List.getElem_map, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
                rfl
              have hmemY : yNames[j]! ∈ yNames := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
                exact List.getElem_mem hj
              have hnumY := (hvals yNames[j]! (List.mem_append_left _ (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemY))))).2.2.2
              change (yNames.map valOf)[j]! = (E.bottomNumOf? (asg.labelVal yNames[j]!)).getD 0
              rw [hmap_get, hnumY]
              rfl
            · simp only [h3, ↓reduceIte, hzero_num]; rfl)
    rw [heq]
    exact hpred0.2
  exact tr.bad_prop ⟨ys, hys_lt_s, hys_len, htheta_true⟩

/-- **`Theorem 5.1` (`theorem5_1_finite_witness`, `finite:witness`, `lines 717–730 & 1993–2027`)**:
    Combining the failing-trial extraction bridge (when `∃ x, ¬ ∃ ys, TrBoundedMatrix θ params arityY x ys`,
    Sections 10–13 supply `FailingTrialSupply θ params arityY`) with the Section 9 quotient witness
    bridge over `\mathcal{H}` (`Lemma 8.1` + `Lemma 8.2`), every input `x : Nat` admits a finite
    witness tuple `ys : List Nat` satisfying `TrBoundedMatrix θ params arityY x ys`. -/
theorem theorem5_1_finite_witness
    (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (hTrialExtraction :
      (∃ x : Nat, ¬ ∃ ys : List Nat, TrBoundedMatrix θ params arityY x ys) →
      FailingTrialSupply θ params arityY)
    (hQuotientWitness :
      FailingTrialSupply θ params arityY →
      ∀ pNames : List Nat,
        ParamListCertifies θ params arityY params pNames →
        ∃ yNames : List Nat,
          yNames.length = arityY ∧
          (∀ y ∈ yNames, SelectedBottomName θ params arityY y) ∧
          SatBottomCode θ params arityY θ (mkThetaNameEnv pNames badInputLblName yNames)) :
    ∀ x : Nat, ∃ ys : List Nat, TrBoundedMatrix θ params arityY x ys := by
  intro x
  apply Classical.byContradiction
  intro hno
  have hsupply : FailingTrialSupply θ params arityY := hTrialExtraction ⟨x, hno⟩
  exact theorem5_1_finite_witness_contrapositive hsupply (hQuotientWitness hsupply)

end LaverTrialModel.Section8
