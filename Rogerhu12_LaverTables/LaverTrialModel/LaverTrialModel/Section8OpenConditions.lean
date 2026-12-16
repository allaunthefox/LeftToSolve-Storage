/-
Copyright (c) 2026 Formal Audit Package. All rights reserved.
Standalone zero-Mathlib (`Init`-only) Lean 4 formalization of Section 8.1
("A structure from arbitrarily long failing trials — Decisions with finite support",
`selection.tex`, lines 1505–1626) of `lt-n-huge-en.tex`: failing-trial realizations,
open conditions, realization invariances, the three open-extension lemmas,
stage-by-stage greedy request completion, common realizations, and Decision
Equivalence `(8.2)`.
-/
import LaverTrialModel.Section8TestCalculus

namespace LaverTrialModel.Section8

/-!
## 6. Failing Trials, Open Conditions, Initial Condition & Realization Invariances
(`selection.tex`, lines 1507–1556)
-/

/-- Failing trial of length `ℓ ≥ 1` (`ℓ` synchronized edges `T^0 → T^1 → ... → T^ℓ`)
    at level `s` satisfying `(8.1)` (`bad`, `lines 825–835 & 1508–1525`). -/
structure FailingTrial {s : Nat} (E : TrialLevelEnv s)
    (θ : BoundedArithCode) (params : List Nat) (arityY ℓ : Nat) where
  pos_len : 1 ≤ ℓ
  H : Nat
  hH6 : 6 ≤ H
  prop74 : Prop74Valid E
  cols : Nat → (Nat → Nat)
  avail0 : E.sys.IsEdge H (E.baseCol H) (cols 0)
  edges : ∀ i : Nat, i < ℓ → E.sys.IsEdge H (cols i) (cols (i + 1))
  P : E.sys.Row
  sync : ∀ i : Nat, i < ℓ → E.sys.actCol P (cols i) = cols (i + 1)
  pc : Nat
  Ac : Fin 6 → Nat
  dDist : CellVal
  c_elig : E.CellEligible H (.pos pc Ac) (cols 0)
  d_elig : E.CellEligible H dDist (cols 0)
  fixP : E.sys.Fix P pc
  p_c_eq_d : E.sys.actCell P (.pos pc Ac) = dDist
  c_lt_d : CellLt (.pos pc Ac) dDist
  badInput : Nat
  bad_prop : IsBadInputAtLevel θ params arityY s badInput
  admits_bad : E.eNum badInput < cols 0 0

namespace FailingTrial

theorem col_isColumn {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) :
    ∀ i : Nat, i ≤ ℓ → IsColumn s tr.H (tr.cols i)
  | 0, _ => tr.avail0.2.1
  | k + 1, hk => (tr.edges k (by omega)).2.1

theorem edge_between {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) {a b : Nat} (hab : a < b) (hb : b ≤ ℓ) :
    E.sys.IsEdge tr.H (tr.cols a) (tr.cols b) :=
  E.sys.edge_chain_comp E.fix_rack_law tr.cols hab
    (fun i _ hib => tr.edges i (Nat.lt_of_lt_of_le hib hb))

theorem avail_at {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) (k : Nat) (hk : k ≤ ℓ) :
    E.sys.IsEdge tr.H (E.baseCol tr.H) (tr.cols k) := by
  by_cases hk0 : k = 0
  · subst hk0; exact tr.avail0
  · exact E.sys.edge_comp E.fix_rack_law tr.avail0 (tr.edge_between (by omega) hk)

theorem col_zero_mono {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) {a b : Nat} (hab : a ≤ b) (hb : b ≤ ℓ) :
    tr.cols a 0 ≤ tr.cols b 0 := by
  by_cases heq : a = b
  · subst heq; exact Nat.le_refl _
  · have hedge := tr.edge_between (by omega : a < b) hb
    have h1 := hedge.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
    have h2 := hedge.2.2.1
    omega

theorem col_top_mono {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) {a b : Nat} (hab : a ≤ b) (hb : b ≤ ℓ) :
    tr.cols a tr.H ≤ tr.cols b tr.H := by
  by_cases heq : a = b
  · subst heq; exact Nat.le_refl _
  · have hedge := tr.edge_between (by omega : a < b) hb
    have h1 := hedge.2.2.1
    have h2 := hedge.2.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
    omega

/-- Tail truncation of a failing trial (`line 1548`). -/
def truncate {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) {ℓ' : Nat} (h1 : 1 ≤ ℓ') (hle : ℓ' ≤ ℓ) :
    FailingTrial E θ params arityY ℓ' where
  pos_len := h1
  H := tr.H
  hH6 := tr.hH6
  prop74 := tr.prop74
  cols := tr.cols
  avail0 := tr.avail0
  edges := fun i hi => tr.edges i (Nat.lt_of_lt_of_le hi hle)
  P := tr.P
  sync := fun i hi => tr.sync i (Nat.lt_of_lt_of_le hi hle)
  pc := tr.pc
  Ac := tr.Ac
  dDist := tr.dDist
  c_elig := tr.c_elig
  d_elig := tr.d_elig
  fixP := tr.fixP
  p_c_eq_d := tr.p_c_eq_d
  c_lt_d := tr.c_lt_d
  badInput := tr.badInput
  bad_prop := tr.bad_prop
  admits_bad := tr.admits_bad

/-- Advancing the starting column forward by `k` edges (`lines 1549–1552`). -/
def advance {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) (k : Nat) {ℓ' : Nat}
    (h1 : 1 ≤ ℓ') (hk : k + ℓ' ≤ ℓ) :
    FailingTrial E θ params arityY ℓ' where
  pos_len := h1
  H := tr.H
  hH6 := tr.hH6
  prop74 := tr.prop74
  cols := fun i => tr.cols (k + i)
  avail0 := tr.avail_at k (by omega)
  edges := fun i hi => by
    have hidx : k + (i + 1) = (k + i) + 1 := by omega
    rw [hidx]
    exact tr.edges (k + i) (by omega)
  P := tr.P
  sync := fun i hi => by
    have hidx : k + (i + 1) = (k + i) + 1 := by omega
    rw [hidx]
    exact tr.sync (k + i) (by omega)
  pc := tr.pc
  Ac := tr.Ac
  dDist := tr.dDist
  c_elig := by
    by_cases hk0 : k = 0
    · subst hk0; simpa using tr.c_elig
    · exact E.cellEligible_edge (tr.edge_between (by omega : 0 < k) (by omega)) tr.c_elig
  d_elig := by
    by_cases hk0 : k = 0
    · subst hk0; simpa using tr.d_elig
    · exact E.cellEligible_edge (tr.edge_between (by omega : 0 < k) (by omega)) tr.d_elig
  fixP := tr.fixP
  p_c_eq_d := tr.p_c_eq_d
  c_lt_d := tr.c_lt_d
  badInput := tr.badInput
  bad_prop := tr.bad_prop
  admits_bad := Nat.lt_of_lt_of_le tr.admits_bad (tr.col_zero_mono (Nat.zero_le k) (by omega))

/-- Simultaneous action `J` on a failing trial (`lines 1553–1556`), replacing `P` by `J ▸ P`. -/
def actBy {s : Nat} {E : TrialLevelEnv s}
    {θ : BoundedArithCode} {params : List Nat} {arityY ℓ : Nat}
    (tr : FailingTrial E θ params arityY ℓ) (J : E.sys.Row)
    (hunsat : E.sys.actPos J (tr.cols ℓ tr.H) < s) :
    FailingTrial E θ params arityY ℓ :=
  have hcol_top : ∀ i : Nat, i ≤ ℓ → E.sys.actPos J (tr.cols i tr.H) < s := fun i hi =>
    Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J (tr.col_top_mono hi (Nat.le_refl ℓ)) hunsat) hunsat
  have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le ℓ)
  have hJT0_6_s : E.sys.actPos J (tr.cols 0 6) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (hcol0.entry_le_of_le tr.hH6 (Nat.le_refl tr.H))
        (hcol_top 0 (Nat.zero_le ℓ)))
      (hcol_top 0 (Nat.zero_le ℓ))
  have hJT0_0_s : E.sys.actPos J (tr.cols 0 0) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (hcol0.entry_le_of_le (Nat.zero_le 6) tr.hH6) hJT0_6_s)
      hJT0_6_s
  { pos_len := tr.pos_len
    H := tr.H
    hH6 := tr.hH6
    prop74 := tr.prop74
    cols := fun i => E.sys.actCol J (tr.cols i)
    avail0 := E.avail_act J tr.avail0 (hcol_top 0 (Nat.zero_le ℓ))
    edges := fun i hi => E.sys.edge_act E.fix_rack_law J (tr.edges i hi) (hcol_top (i + 1) (by omega))
    P := E.sys.rack J tr.P
    sync := fun i hi => by
      funext m
      dsimp [RowActionSystem.actCol]
      rw [E.sys.act_rack_eq J tr.P (tr.cols i m)]
      exact congrArg (E.sys.actPos J) (congrFun (tr.sync i hi) m)
    pc := E.sys.actPos J tr.pc
    Ac := fun idx => E.sys.actPos J (tr.Ac idx)
    dDist := E.sys.actCell J tr.dDist
    c_elig := E.cellEligible_covariant J hcol0 hJT0_6_s tr.c_elig
    d_elig := E.cellEligible_covariant J hcol0 hJT0_6_s tr.d_elig
    fixP := E.fix_rack_law J tr.P tr.pc tr.fixP
    p_c_eq_d := by
      change E.sys.actCell (E.sys.rack J tr.P) (E.sys.actCell J (.pos tr.pc tr.Ac)) =
        E.sys.actCell J tr.dDist
      rw [E.sys.actCell_rack_eq, tr.p_c_eq_d]
    c_lt_d :=
      (E.sys.actCell_lt_iff J hJT0_0_s
        (E.cellEligible_wf tr.c_elig) (E.cellEligible_wf tr.d_elig)).mpr tr.c_lt_d
    badInput := tr.badInput
    bad_prop := tr.bad_prop
    admits_bad := Nat.lt_of_lt_of_le tr.admits_bad (E.sys.act_nondecreasing J (tr.cols 0 0)) }

end FailingTrial

/-- Record requirement (`lines 1530–1536`). -/
structure RecordReq where
  zName : Nat
  cCell : Nat
  dCell : Nat
  phi : AuxFormula
  uVar : Nat
  yVar : Nat
  pCells : List Nat
  pLabels : List Nat
  deriving DecidableEq, Repr

def RecordReq.maxVar (r : RecordReq) : Nat :=
  max r.zName (max r.cCell (max r.dCell
    (max r.phi.maxVar (max r.uVar (max r.yVar
      (max (r.pCells.foldl max 0) (r.pLabels.foldl max 0)))))))

def RealizesRecord {s ℓ : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ)
    (req : RecordReq) (asg : NameAssignment E) : Prop :=
  recordSourceRank req.phi ≤ tr.H ∧
  req.uVar ≠ req.yVar ∧
  ∃ (O : Nat → Nat) (origLbls : Nat → E.Label),
    E.sys.IsEdge tr.H (E.baseCol tr.H) O ∧
    E.sys.IsEdge tr.H O (E.sys.actCol tr.P O) ∧
    E.sys.IsEdge tr.H (E.sys.actCol tr.P O) (tr.cols 0) ∧
    E.CellEligible tr.H (asg.cellVal req.dCell) O ∧
    E.CellEligible tr.H (asg.cellVal req.cCell) O ∧
    CellLt (asg.cellVal req.dCell) (asg.cellVal req.cCell) ∧
    CellLt (E.sys.actCell tr.P (asg.cellVal req.dCell)) (asg.cellVal req.cCell) ∧
    (∀ w : Nat, w ∈ req.pCells → (asg.cellVal w).WellFormedAt E.sys.baseTop (O 0)) ∧
    (∀ w : Nat, w ∈ req.pLabels →
      E.labelTime (origLbls w) = O 0 ∧
      E.fullQual tr.H (origLbls w) O ∧
      E.extLabel (origLbls w) (tr.cols 0 0) = asg.labelVal w) ∧
    let lam := E.mkTargetSource req.phi req.uVar req.yVar O (E.sys.actCol tr.P O) tr.P
      (req.pCells.map (fun w => (w, asg.cellVal w)))
      (req.pLabels.map (fun w => (w, origLbls w)))
      (asg.cellVal req.dCell) (asg.cellVal req.cCell)
    asg.labelVal req.zName = E.mkRecordLabel lam (tr.cols 0 0) ∧
    E.fullQual tr.H (asg.labelVal req.zName) (tr.cols 0)

theorem realizesRecord_agree_below {s ℓ N : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ)
    (req : RecordReq) {asg₁ asg₂ : NameAssignment E}
    (hmax : req.maxVar < N) (hagr : asg₁.AgreeBelow asg₂ N) :
    RealizesRecord E tr req asg₁ → RealizesRecord E tr req asg₂ := by
  intro ⟨hrk, hne, O, origLbls, havO, hOPO, hPOU, hdE, hcE, hdlc, hPdlc, hpC, hpL, hzEq, hzQ⟩
  dsimp [RecordReq.maxVar] at hmax
  have hz_lt : req.zName < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax
  have hr1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
  have hc_lt : req.cCell < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hr1
  have hr2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr1
  have hd_lt : req.dCell < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hr2
  have hr3 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr2
  have hr4 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr3
  have hr5 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr4
  have hr6 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr5
  have hpC_le : req.pCells.foldl max 0 ≤ N - 1 := by
    have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hr6; omega
  have hpL_le : req.pLabels.foldl max 0 ≤ N - 1 := by
    have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr6; omega
  have hpC_lt : ∀ w : Nat, w ∈ req.pCells → w < N := by
    intro w hw
    have := ((foldl_max_le_iff req.pCells 0 (N - 1)).mp hpC_le).2 w hw
    omega
  have hpL_lt : ∀ w : Nat, w ∈ req.pLabels → w < N := by
    intro w hw
    have := ((foldl_max_le_iff req.pLabels 0 (N - 1)).mp hpL_le).2 w hw
    omega
  have hmapC : req.pCells.map (fun w => (w, asg₁.cellVal w)) =
      req.pCells.map (fun w => (w, asg₂.cellVal w)) := by
    refine List.map_congr_left ?_
    intro w hw; rw [hagr.1 w (hpC_lt w hw)]
  refine ⟨hrk, hne, O, origLbls, havO, hOPO, hPOU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hagr.1 req.dCell hd_lt]
  · rwa [← hagr.1 req.cCell hc_lt]
  · rwa [← hagr.1 req.dCell hd_lt, ← hagr.1 req.cCell hc_lt]
  · rwa [← hagr.1 req.dCell hd_lt, ← hagr.1 req.cCell hc_lt]
  · intro w hw; rw [← hagr.1 w (hpC_lt w hw)]; exact hpC w hw
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := hpL w hw
    exact ⟨h1, h2, by rw [← hagr.2 w (hpL_lt w hw)]; exact h3⟩
  · rw [← hagr.2 req.zName hz_lt, ← hmapC,
        ← hagr.1 req.dCell hd_lt, ← hagr.1 req.cCell hc_lt]
    exact hzEq
  · rwa [← hagr.2 req.zName hz_lt]

/-- Reserved initial names (`lines 1542–1546`). -/
abbrev cBotName : Nat := 0
abbrev cCritName : Nat := 1
abbrev dCritName : Nat := 2
abbrev zeroLblName : Nat := 0
abbrev badInputLblName : Nat := 1

/-- Finite-support condition (`lines 1520–1536`). -/
structure Condition where
  cellNames : List Nat
  labelNames : List Nat
  bottomNames : List Nat
  tests : List CondTest
  cellPairings : List (Nat × Nat)
  labelPairings : List (Nat × Nat)
  records : List RecordReq
  pinsInit : Bool := true

def Condition.maxVar (p : Condition) : Nat :=
  let mCells := p.cellNames.foldl max 2
  let mLbls := p.labelNames.foldl max 2
  let mBots := p.bottomNames.foldl max 2
  let mTests := maxTestVarList p.tests
  let mCP := p.cellPairings.foldl (fun acc pr => max acc (max pr.1 pr.2)) 0
  let mLP := p.labelPairings.foldl (fun acc pr => max acc (max pr.1 pr.2)) 0
  let mRec := p.records.foldl (fun acc r => max acc r.maxVar) 0
  max mCells (max mLbls (max mBots (max mTests (max mCP (max mLP mRec)))))

theorem foldl_pair_max_le (prs : List (Nat × Nat)) (init bound : Nat) :
    prs.foldl (fun acc pr => max acc (max pr.1 pr.2)) init ≤ bound ↔
      init ≤ bound ∧ ∀ pr : Nat × Nat, pr ∈ prs → pr.1 ≤ bound ∧ pr.2 ≤ bound := by
  induction prs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
    constructor
    · intro ⟨⟨hinit, h1, h2⟩, htl⟩
      refine ⟨hinit, fun pr hpr => ?_⟩
      rcases hpr with rfl | hmem
      · exact ⟨h1, h2⟩
      · exact htl pr hmem
    · intro ⟨hinit, hall⟩
      obtain ⟨h1, h2⟩ := hall hd (Or.inl rfl)
      exact ⟨⟨hinit, h1, h2⟩, fun pr hpr => hall pr (Or.inr hpr)⟩

theorem foldl_rec_max_le (rs : List RecordReq) (init bound : Nat) :
    rs.foldl (fun acc r => max acc r.maxVar) init ≤ bound ↔
      init ≤ bound ∧ ∀ r : RecordReq, r ∈ rs → r.maxVar ≤ bound := by
  induction rs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
    constructor
    · intro ⟨⟨hinit, hhd⟩, htl⟩
      refine ⟨hinit, fun r hr => ?_⟩
      rcases hr with rfl | hmem
      · exact hhd
      · exact htl r hmem
    · intro ⟨hinit, hall⟩
      exact ⟨⟨hinit, hall hd (Or.inl rfl)⟩, fun r hr => hall r (Or.inr hr)⟩

theorem maxTestVarList_mem_le :
    ∀ (L : List CondTest) (A : CondTest), A ∈ L → A.maxVar ≤ maxTestVarList L
  | [], _, h => by cases h
  | hd :: tl, A, h => by
    dsimp [maxTestVarList]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxTestVarList_mem_le tl A hmem) (Nat.le_max_right _ _)

def Condition.Subset (p q : Condition) : Prop :=
  (p.pinsInit = true → q.pinsInit = true) ∧
  (∀ c : Nat, c ∈ p.cellNames → c ∈ q.cellNames) ∧
  (∀ x : Nat, x ∈ p.labelNames → x ∈ q.labelNames) ∧
  (∀ b : Nat, b ∈ p.bottomNames → b ∈ q.bottomNames) ∧
  (∀ A : CondTest, A ∈ p.tests → A ∈ q.tests) ∧
  (∀ cp : Nat × Nat, cp ∈ p.cellPairings → cp ∈ q.cellPairings) ∧
  (∀ lp : Nat × Nat, lp ∈ p.labelPairings → lp ∈ q.labelPairings) ∧
  (∀ r : RecordReq, r ∈ p.records → r ∈ q.records)

theorem Condition.Subset.refl (p : Condition) : p.Subset p :=
  ⟨id, fun _ => id, fun _ => id, fun _ => id, fun _ => id,
   fun _ => id, fun _ => id, fun _ => id⟩

theorem Condition.Subset.trans {p q r : Condition}
    (hpq : p.Subset q) (hqr : q.Subset r) : p.Subset r :=
  ⟨fun h => hqr.1 (hpq.1 h),
   fun c h => hqr.2.1 c (hpq.2.1 c h),
   fun x h => hqr.2.2.1 x (hpq.2.2.1 x h),
   fun b h => hqr.2.2.2.1 b (hpq.2.2.2.1 b h),
   fun A h => hqr.2.2.2.2.1 A (hpq.2.2.2.2.1 A h),
   fun cp h => hqr.2.2.2.2.2.1 cp (hpq.2.2.2.2.2.1 cp h),
   fun lp h => hqr.2.2.2.2.2.2.1 lp (hpq.2.2.2.2.2.2.1 lp h),
   fun rc h => hqr.2.2.2.2.2.2.2 rc (hpq.2.2.2.2.2.2.2 rc h)⟩

/-- Initial condition (`lines 1542–1546`): names `\mathbf{0}, \mathbf{c} < \mathbf{d}` with
    their pairings, plus `0 = \beta(0)` and `u = \beta(x)` paired with themselves. -/
def initCondition : Condition where
  cellNames := [cBotName, cCritName, dCritName]
  labelNames := [zeroLblName, badInputLblName]
  bottomNames := [zeroLblName, badInputLblName]
  tests := [
    .atomSign true (.cellIsBottom cBotName),
    .atomSign true (.cellLt cCritName dCritName),
    .atomSign true (.isZero zeroLblName)
  ]
  cellPairings := [(cBotName, cBotName), (cCritName, dCritName)]
  labelPairings := [(zeroLblName, zeroLblName), (badInputLblName, badInputLblName)]
  records := []
  pinsInit := true

/-- Realization of condition `p` on failing trial `tr` under assignment `asg` (`lines 1521–1536`). -/
def RealizesCond {s ℓ : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ)
    (p : Condition) (asg : NameAssignment E) : Prop :=
  asg.ValidAtTime (tr.cols 0 0) ∧
  (p.pinsInit = true →
    asg.cellVal cBotName = .bottom ∧
    asg.cellVal cCritName = .pos tr.pc tr.Ac ∧
    asg.cellVal dCritName = tr.dDist ∧
    asg.labelVal zeroLblName = E.beta 0 (tr.cols 0 0) ∧
    asg.labelVal badInputLblName = E.beta tr.badInput (tr.cols 0 0)) ∧
  (∀ c : Nat, c ∈ p.cellNames → E.CellEligible tr.H (asg.cellVal c) (tr.cols 0)) ∧
  (∀ x : Nat, x ∈ p.labelNames →
    E.labelTime (asg.labelVal x) = tr.cols 0 0 ∧ E.fullQual tr.H (asg.labelVal x) (tr.cols 0)) ∧
  (∀ b : Nat, b ∈ p.bottomNames →
    E.labelTime (asg.labelVal b) = tr.cols 0 0 ∧ E.labelCell (asg.labelVal b) = .bottom) ∧
  (∀ A : CondTest, A ∈ p.tests → A.rk ≤ tr.H ∧ EvalCondTest E tr.H A asg (tr.cols 0)) ∧
  (∀ cp : Nat × Nat, cp ∈ p.cellPairings →
    E.sys.actCell tr.P (asg.cellVal cp.1) = asg.cellVal cp.2) ∧
  (∀ lp : Nat × Nat, lp ∈ p.labelPairings →
    E.slot (asg.labelVal lp.1) (tr.cols 1 0) tr.P = E.extLabel (asg.labelVal lp.2) (tr.cols 1 0)) ∧
  (∀ r : RecordReq, r ∈ p.records → RealizesRecord E tr r asg)

theorem realizesCond_of_subset {s ℓ : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ)
    {p q : Condition} (hsub : p.Subset q) {asg : NameAssignment E}
    (hq : RealizesCond E tr q asg) : RealizesCond E tr p asg :=
  ⟨hq.1,
   fun hp => hq.2.1 (hsub.1 hp),
   fun c hc => hq.2.2.1 c (hsub.2.1 c hc),
   fun x hx => hq.2.2.2.1 x (hsub.2.2.1 x hx),
   fun b hb => hq.2.2.2.2.1 b (hsub.2.2.2.1 b hb),
   fun A hA => hq.2.2.2.2.2.1 A (hsub.2.2.2.2.1 A hA),
   fun cp hcp => hq.2.2.2.2.2.2.1 cp (hsub.2.2.2.2.2.1 cp hcp),
   fun lp hlp => hq.2.2.2.2.2.2.2.1 lp (hsub.2.2.2.2.2.2.1 lp hlp),
   fun r hr => hq.2.2.2.2.2.2.2.2 r (hsub.2.2.2.2.2.2.2 r hr)⟩

theorem realizesCond_agree_below {s ℓ N : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ)
    (p : Condition) {asg₁ asg₂ : NameAssignment E}
    (hmax : p.maxVar < N) (hv₂ : asg₂.ValidAtTime (tr.cols 0 0))
    (hagr : asg₁.AgreeBelow asg₂ N)
    (hp₁ : RealizesCond E tr p asg₁) : RealizesCond E tr p asg₂ := by
  have h2_lt : 2 < N := by
    dsimp [Condition.maxVar] at hmax
    have h1 : p.cellNames.foldl max 2 < N := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax
    have h2 := ((foldl_max_le_iff p.cellNames 2 (N - 1)).mp (by omega)).1
    omega
  have hc_lt : ∀ c : Nat, c ∈ p.cellNames → c < N := by
    intro c hc
    dsimp [Condition.maxVar] at hmax
    have h1 : p.cellNames.foldl max 2 ≤ N - 1 := by
      have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax; omega
    have := ((foldl_max_le_iff p.cellNames 2 (N - 1)).mp h1).2 c hc; omega
  have hx_lt : ∀ x : Nat, x ∈ p.labelNames → x < N := by
    intro x hx
    dsimp [Condition.maxVar] at hmax
    have r1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    have h1 : p.labelNames.foldl max 2 ≤ N - 1 := by
      have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) r1; omega
    have := ((foldl_max_le_iff p.labelNames 2 (N - 1)).mp h1).2 x hx; omega
  have hb_lt : ∀ b : Nat, b ∈ p.bottomNames → b < N := by
    intro b hb
    dsimp [Condition.maxVar] at hmax
    have r1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    have r2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r1
    have h1 : p.bottomNames.foldl max 2 ≤ N - 1 := by
      have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) r2; omega
    have := ((foldl_max_le_iff p.bottomNames 2 (N - 1)).mp h1).2 b hb; omega
  have hA_lt : ∀ A : CondTest, A ∈ p.tests → A.maxVar < N := by
    intro A hA
    dsimp [Condition.maxVar] at hmax
    have r1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    have r2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r1
    have r3 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r2
    have h1 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) r3
    exact Nat.lt_of_le_of_lt (maxTestVarList_mem_le p.tests A hA) h1
  have hcp_lt : ∀ cp : Nat × Nat, cp ∈ p.cellPairings → cp.1 < N ∧ cp.2 < N := by
    intro cp hcp
    dsimp [Condition.maxVar] at hmax
    have r1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    have r2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r1
    have r3 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r2
    have r4 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r3
    have h1 : p.cellPairings.foldl (fun acc pr => max acc (max pr.1 pr.2)) 0 ≤ N - 1 := by
      have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) r4; omega
    have ⟨u1, u2⟩ := ((foldl_pair_max_le p.cellPairings 0 (N - 1)).mp h1).2 cp hcp
    exact ⟨by omega, by omega⟩
  have hlp_lt : ∀ lp : Nat × Nat, lp ∈ p.labelPairings → lp.1 < N ∧ lp.2 < N := by
    intro lp hlp
    dsimp [Condition.maxVar] at hmax
    have r1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    have r2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r1
    have r3 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r2
    have r4 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r3
    have r5 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r4
    have h1 : p.labelPairings.foldl (fun acc pr => max acc (max pr.1 pr.2)) 0 ≤ N - 1 := by
      have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) r5; omega
    have ⟨u1, u2⟩ := ((foldl_pair_max_le p.labelPairings 0 (N - 1)).mp h1).2 lp hlp
    exact ⟨by omega, by omega⟩
  have hrec_lt : ∀ r : RecordReq, r ∈ p.records → r.maxVar < N := by
    intro r hr
    dsimp [Condition.maxVar] at hmax
    have r1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    have r2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r1
    have r3 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r2
    have r4 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r3
    have r5 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r4
    have h1 : p.records.foldl (fun acc rc => max acc rc.maxVar) 0 ≤ N - 1 := by
      have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) r5; omega
    have := ((foldl_rec_max_le p.records 0 (N - 1)).mp h1).2 r hr; omega
  obtain ⟨_, hpin, hcN, hlN, hbN, hT, hCP, hLP, hRec⟩ := hp₁
  refine ⟨hv₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    obtain ⟨e1, e2, e3, e4, e5⟩ := hpin hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hagr.1 0 (by omega)]; exact e1
    · rw [← hagr.1 1 (by omega)]; exact e2
    · rw [← hagr.1 2 (by omega)]; exact e3
    · rw [← hagr.2 0 (by omega)]; exact e4
    · rw [← hagr.2 1 (by omega)]; exact e5
  · intro c hc; rw [← hagr.1 c (hc_lt c hc)]; exact hcN c hc
  · intro x hx; rw [← hagr.2 x (hx_lt x hx)]; exact hlN x hx
  · intro b hb; rw [← hagr.2 b (hb_lt b hb)]; exact hbN b hb
  · intro A hA
    obtain ⟨hrk, hev⟩ := hT A hA
    exact ⟨hrk, (evalCondTest_agree_below E A (hA_lt A hA) hagr (tr.cols 0)).mp hev⟩
  · intro cp hcp
    obtain ⟨h1, h2⟩ := hcp_lt cp hcp
    rw [← hagr.1 cp.1 h1, ← hagr.1 cp.2 h2]; exact hCP cp hcp
  · intro lp hlp
    obtain ⟨h1, h2⟩ := hlp_lt lp hlp
    rw [← hagr.2 lp.1 h1, ← hagr.2 lp.2 h2]; exact hLP lp hlp
  · intro r hr
    exact realizesRecord_agree_below E tr r (hrec_lt r hr) hagr (hRec r hr)

/-- **Invariance 1 (`line 1548`)**: Truncating the end of a realization preserves all requirements. -/
theorem open_realization_truncate {s ℓ ℓ' : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ) (h1 : 1 ≤ ℓ') (hle : ℓ' ≤ ℓ)
    {p : Condition} {asg : NameAssignment E}
    (hreal : RealizesCond E tr p asg) :
    RealizesCond E (tr.truncate h1 hle) p asg :=
  hreal

/-- **Invariance 2 (`lines 1549–1552`)**: Advancing the starting point forward by `k` edges
    preserves all requirements (using slot composition `(5.4)` for pairings and edge composition
    for records). -/
theorem open_realization_advance {s ℓ ℓ' : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ) (k : Nat) (h1 : 1 ≤ ℓ') (hk : k + ℓ' ≤ ℓ)
    {p : Condition} {asg : NameAssignment E}
    (hreal : RealizesCond E tr p asg) :
    RealizesCond E (tr.advance k h1 hk) p (asg.extendTo (tr.cols k 0)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hext_self : asg.extendTo (tr.cols 0 0) = asg := by
      cases asg with
      | mk cv lv =>
        dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
        congr
        funext w
        rw [← hreal.1.2 w]
        exact E.slot_self (lv w)
    rw [hext_self]
    exact hreal
  · have hk_pos : 0 < k := by omega
    have h0k : E.sys.IsEdge tr.H (tr.cols 0) (tr.cols k) := tr.edge_between hk_pos (by omega)
    have hU0_le_Uk : tr.cols 0 0 ≤ tr.cols k 0 := tr.col_zero_mono (Nat.zero_le k) (by omega)
    have hcolk : IsColumn s tr.H (tr.cols k) := tr.col_isColumn k (by omega)
    have hUk0_s : tr.cols k 0 < s := hcolk.entry_lt_s (Nat.zero_le tr.H)
    obtain ⟨hv0, hpin, hcN, hlN, hbN, hT, hCP, hLP, hRec⟩ := hreal
    refine ⟨asg.validAtTime_extendTo hv0 hU0_le_Uk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      obtain ⟨e1, e2, e3, e4, e5⟩ := hpin hp
      refine ⟨e1, e2, e3, ?_, ?_⟩
      · dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel, FailingTrial.advance]
        rw [e4]
        exact E.slot_beta 0 (tr.cols 0 0) (tr.cols k 0) E.sys.idRow
          (by rw [E.sys.act_id]; exact hU0_le_Uk) hUk0_s
      · dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel, FailingTrial.advance]
        rw [e5]
        exact E.slot_beta tr.badInput (tr.cols 0 0) (tr.cols k 0) E.sys.idRow
          (by rw [E.sys.act_id]; exact hU0_le_Uk) hUk0_s
    · intro c hc
      dsimp [FailingTrial.advance, NameAssignment.extendTo]
      exact E.cellEligible_edge h0k (hcN c hc)
    · intro x hx
      obtain ⟨htx, hqx⟩ := hlN x hx
      dsimp [FailingTrial.advance, NameAssignment.extendTo, TrialLevelEnv.extLabel]
      exact ⟨E.slot_time _ _ _, E.fullQual_edge tr.hH6 htx h0k hqx⟩
    · intro b hb
      obtain ⟨htb, hcb⟩ := hbN b hb
      dsimp [FailingTrial.advance, NameAssignment.extendTo, TrialLevelEnv.extLabel]
      refine ⟨E.slot_time _ _ _, ?_⟩
      rw [E.slot_cell _ _ _ (by rw [E.sys.act_id, htb]; exact hU0_le_Uk) hUk0_s,
          hcb, RowActionSystem.actCell]
    · intro A hA
      obtain ⟨hrk, hev⟩ := hT A hA
      dsimp [FailingTrial.advance]
      exact ⟨hrk, evalCondTest_edge E A asg hv0 hrk h0k hev⟩
    · intro cp hcp
      exact hCP cp hcp
    · intro lp hlp
      have hpair_step : ∀ m : Nat, m + 1 ≤ ℓ →
          E.slot (E.extLabel (asg.labelVal lp.1) (tr.cols m 0)) (tr.cols (m + 1) 0) tr.P =
            E.extLabel (E.extLabel (asg.labelVal lp.2) (tr.cols m 0)) (tr.cols (m + 1) 0) := by
        intro m hm
        induction m with
        | zero =>
          have ht1 := hv0.2 lp.1
          have ht2 := hv0.2 lp.2
          have hex1 : E.extLabel (asg.labelVal lp.1) (tr.cols 0 0) = asg.labelVal lp.1 := by
            dsimp [TrialLevelEnv.extLabel]; rw [← ht1]; exact E.slot_self _
          have hex2 : E.extLabel (asg.labelVal lp.2) (tr.cols 0 0) = asg.labelVal lp.2 := by
            dsimp [TrialLevelEnv.extLabel]; rw [← ht2]; exact E.slot_self _
          rw [hex1, hex2]
          exact hLP lp hlp
        | succ m' ihm =>
          have ih_prev := ihm (by omega)
          have hUm_le_Um1 : tr.cols m' 0 ≤ tr.cols (m' + 1) 0 :=
            tr.col_zero_mono (by omega) (by omega)
          have hUm1_le_Um2 : tr.cols (m' + 1) 0 ≤ tr.cols (m' + 2) 0 :=
            tr.col_zero_mono (by omega) (by omega)
          have hUm2_s : tr.cols (m' + 2) 0 < s :=
            (tr.col_isColumn (m' + 2) hm).entry_lt_s (Nat.zero_le tr.H)
          have hPUm1 : E.sys.actPos tr.P (tr.cols (m' + 1) 0) = tr.cols (m' + 2) 0 :=
            congrFun (tr.sync (m' + 1) (by omega)) 0
          have hPUm0 : E.sys.actPos tr.P (tr.cols m' 0) = tr.cols (m' + 1) 0 :=
            congrFun (tr.sync m' (by omega)) 0
          have h0_le_m : tr.cols 0 0 ≤ tr.cols m' 0 :=
            tr.col_zero_mono (Nat.zero_le m') (by omega)
          let X1 := E.extLabel (asg.labelVal lp.1) (tr.cols m' 0)
          let X2 := E.extLabel (asg.labelVal lp.2) (tr.cols m' 0)
          have htX1 : E.labelTime X1 = tr.cols m' 0 := E.slot_time _ _ _
          have hX1_ext : E.extLabel (asg.labelVal lp.1) (tr.cols (m' + 1) 0) =
              E.extLabel X1 (tr.cols (m' + 1) 0) := by
            dsimp [X1, TrialLevelEnv.extLabel]
            rw [E.slot_comp (asg.labelVal lp.1) (tr.cols m' 0) (tr.cols (m' + 1) 0)
                  E.sys.idRow E.sys.idRow
                  (by rw [E.sys.act_id, hv0.2 lp.1]; exact h0_le_m)
                  (by rw [E.sys.act_id]; exact hUm_le_Um1)
                  ((tr.col_isColumn (m' + 1) (by omega)).entry_lt_s (Nat.zero_le tr.H)),
                E.sys.comp_id_left]
          have hX2_ext : E.extLabel (asg.labelVal lp.2) (tr.cols (m' + 1) 0) =
              E.extLabel X2 (tr.cols (m' + 1) 0) := by
            dsimp [X2, TrialLevelEnv.extLabel]
            rw [E.slot_comp (asg.labelVal lp.2) (tr.cols m' 0) (tr.cols (m' + 1) 0)
                  E.sys.idRow E.sys.idRow
                  (by rw [E.sys.act_id, hv0.2 lp.2]; exact h0_le_m)
                  (by rw [E.sys.act_id]; exact hUm_le_Um1)
                  ((tr.col_isColumn (m' + 1) (by omega)).entry_lt_s (Nat.zero_le tr.H)),
                E.sys.comp_id_left]
          rw [hX1_ext, hX2_ext]
          dsimp [TrialLevelEnv.extLabel] at ih_prev ⊢
          calc
            E.slot (E.slot X1 (tr.cols (m' + 1) 0) E.sys.idRow) (tr.cols (m' + 2) 0) tr.P
              = E.slot X1 (tr.cols (m' + 2) 0) (E.sys.comp tr.P E.sys.idRow) :=
                E.slot_comp X1 (tr.cols (m' + 1) 0) (tr.cols (m' + 2) 0) E.sys.idRow tr.P
                  (by rw [E.sys.act_id, htX1]; exact hUm_le_Um1)
                  (by rw [hPUm1]; exact Nat.le_refl _) hUm2_s
            _ = E.slot X1 (tr.cols (m' + 2) 0) (E.sys.comp E.sys.idRow tr.P) := by
                rw [E.sys.comp_id_right, E.sys.comp_id_left]
            _ = E.slot (E.slot X1 (tr.cols (m' + 1) 0) tr.P) (tr.cols (m' + 2) 0) E.sys.idRow :=
                (E.slot_comp X1 (tr.cols (m' + 1) 0) (tr.cols (m' + 2) 0) tr.P E.sys.idRow
                  (by rw [htX1, hPUm0]; exact Nat.le_refl _)
                  (by rw [E.sys.act_id]; exact hUm1_le_Um2) hUm2_s).symm
            _ = E.slot (E.slot X2 (tr.cols (m' + 1) 0) E.sys.idRow) (tr.cols (m' + 2) 0) E.sys.idRow := by
                change E.slot X1 (tr.cols (m' + 1) 0) tr.P =
                  E.slot X2 (tr.cols (m' + 1) 0) E.sys.idRow at ih_prev
                rw [ih_prev]
      dsimp [FailingTrial.advance, NameAssignment.extendTo]
      exact hpair_step k (by omega)
    · intro r hr
      obtain ⟨hrk, hne, O, origLbls, havO, hOPO, hPOU, hdE, hcE, hdlc, hPdlc,
              hpC, hpL, hzEq, hzQ⟩ := hRec r hr
      refine ⟨hrk, hne, O, origLbls, havO, hOPO,
              E.sys.edge_comp E.fix_rack_law hPOU h0k,
              hdE, hcE, hdlc, hPdlc, hpC, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨ht_orig, hq_orig, hext_orig⟩ := hpL w hw
        refine ⟨ht_orig, hq_orig, ?_⟩
        dsimp [FailingTrial.advance, NameAssignment.extendTo, TrialLevelEnv.extLabel] at hext_orig ⊢
        rw [← hext_orig]
        have hO_le_U0 : O 0 ≤ tr.cols 0 0 := by
          have h1 := hOPO.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
          have h2 := hOPO.2.2.1
          have h3 := hPOU.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
          have h4 := hPOU.2.2.1
          omega
        rw [E.slot_comp (origLbls w) (tr.cols 0 0) (tr.cols k 0) E.sys.idRow E.sys.idRow
              (by rw [E.sys.act_id, ht_orig]; exact hO_le_U0)
              (by rw [E.sys.act_id]; exact hU0_le_Uk) hUk0_s,
            E.sys.comp_id_left]
      · dsimp [FailingTrial.advance, NameAssignment.extendTo, TrialLevelEnv.extLabel]
        rw [hzEq]
        let lam := E.mkTargetSource r.phi r.uVar r.yVar O (E.sys.actCol tr.P O) tr.P
          (r.pCells.map (fun w => (w, asg.cellVal w)))
          (r.pLabels.map (fun w => (w, origLbls w)))
          (asg.cellVal r.dCell) (asg.cellVal r.cCell)
        have hcut_lt : E.recordCutoff lam < tr.cols 0 0 := by
          dsimp [lam]
          rw [E.recordCutoff_target]
          have h1 : 8 ≤ recordSourceRank r.phi := recordSourceRank_ge_eight r.phi
          have hle : (E.sys.actCol tr.P O) (recordSourceRank r.phi - 1) ≤
              (E.sys.actCol tr.P O) tr.H :=
            hPOU.1.entry_le_of_le (by omega) (Nat.le_refl tr.H)
          have hgap := hPOU.2.2.1
          omega
        rw [E.mkRecordLabel_slot lam (tr.cols 0 0) (tr.cols k 0) E.sys.idRow
              hcut_lt (by rw [E.sys.act_id]; exact hU0_le_Uk) hUk0_s,
            E.actRecordSource_id]
      · dsimp [FailingTrial.advance, NameAssignment.extendTo, TrialLevelEnv.extLabel]
        exact E.fullQual_edge tr.hH6 (hv0.2 r.zName) h0k hzQ

/-- **Invariance 3 (`lines 1553–1556`)**: Simultaneous row action `J` preserves all requirements. -/
theorem open_realization_act {s ℓ : Nat} (E : TrialLevelEnv s)
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (tr : FailingTrial E θ params arityY ℓ) (J : E.sys.Row)
    (hunsat : E.sys.actPos J (tr.cols ℓ tr.H) < s)
    {p : Condition} {asg : NameAssignment E}
    (hreal : RealizesCond E tr p asg) :
    RealizesCond E (tr.actBy J hunsat) p (asg.actBy J (tr.cols 0 0)) := by
  have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le ℓ)
  have hJT0_H_s : E.sys.actPos J (tr.cols 0 tr.H) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (tr.col_top_mono (Nat.zero_le ℓ) (Nat.le_refl ℓ)) hunsat) hunsat
  have hJT0_6_s : E.sys.actPos J (tr.cols 0 6) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (hcol0.entry_le_of_le tr.hH6 (Nat.le_refl tr.H)) hJT0_H_s) hJT0_H_s
  have hJT0_0_s : E.sys.actPos J (tr.cols 0 0) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (hcol0.entry_le_of_le (Nat.zero_le 6) tr.hH6) hJT0_6_s) hJT0_6_s
  have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 tr.pos_len
  have hJT1_H_s : E.sys.actPos J (tr.cols 1 tr.H) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (tr.col_top_mono tr.pos_len (Nat.le_refl ℓ)) hunsat) hunsat
  have hJT1_0_s : E.sys.actPos J (tr.cols 1 0) < s :=
    Nat.lt_of_le_of_lt
      (E.sys.act_lt_s_mono J (hcol1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)) hJT1_H_s)
      hJT1_H_s
  obtain ⟨hv0, hpin, hcN, hlN, hbN, hT, hCP, hLP, hRec⟩ := hreal
  refine ⟨asg.validAtTime_actBy hv0 J hJT0_0_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    obtain ⟨e1, e2, e3, e4, e5⟩ := hpin hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [NameAssignment.actBy]; rw [e1]; rfl
    · dsimp [NameAssignment.actBy, FailingTrial.actBy, RowActionSystem.actCell]; rw [e2]
    · dsimp [NameAssignment.actBy, FailingTrial.actBy]; rw [e3]
    · dsimp [NameAssignment.actBy, FailingTrial.actBy, RowActionSystem.actCol]
      rw [e4]
      exact E.slot_beta 0 (tr.cols 0 0) (E.sys.actPos J (tr.cols 0 0)) J (Nat.le_refl _) hJT0_0_s
    · dsimp [NameAssignment.actBy, FailingTrial.actBy, RowActionSystem.actCol]
      rw [e5]
      exact E.slot_beta tr.badInput (tr.cols 0 0) (E.sys.actPos J (tr.cols 0 0)) J
        (Nat.le_refl _) hJT0_0_s
  · intro c hc
    dsimp [FailingTrial.actBy, NameAssignment.actBy]
    exact E.cellEligible_covariant J hcol0 hJT0_6_s (hcN c hc)
  · intro x hx
    obtain ⟨htx, hqx⟩ := hlN x hx
    dsimp [FailingTrial.actBy, NameAssignment.actBy, RowActionSystem.actCol]
    exact ⟨E.slot_time _ _ _, E.fullQual_covariant J tr.hH6 htx hJT0_6_s hqx⟩
  · intro b hb
    obtain ⟨htb, hcb⟩ := hbN b hb
    dsimp [FailingTrial.actBy, NameAssignment.actBy, RowActionSystem.actCol]
    refine ⟨E.slot_time _ _ _, ?_⟩
    rw [E.slot_cell _ _ _ (by rw [htb]; exact Nat.le_refl _) hJT0_0_s,
        hcb, RowActionSystem.actCell]
  · intro A hA
    obtain ⟨hrk, hev⟩ := hT A hA
    have hJTrk_s : E.sys.actPos J (tr.cols 0 A.rk) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono J (hcol0.entry_le_of_le hrk (Nat.le_refl tr.H)) hJT0_H_s) hJT0_H_s
    exact ⟨hrk, evalCondTest_covariant E A asg (tr.cols 0) hv0 hcol0 hrk J hJTrk_s hev⟩
  · intro cp hcp
    dsimp [FailingTrial.actBy, NameAssignment.actBy]
    rw [E.sys.actCell_rack_eq J tr.P (asg.cellVal cp.1), hCP cp hcp]
  · intro lp hlp
    dsimp [FailingTrial.actBy, NameAssignment.actBy, TrialLevelEnv.extLabel, RowActionSystem.actCol]
    have hpair := hLP lp hlp
    dsimp [TrialLevelEnv.extLabel] at hpair
    have ht1 : E.labelTime (asg.labelVal lp.1) = tr.cols 0 0 := hv0.2 lp.1
    have ht2 : E.labelTime (asg.labelVal lp.2) = tr.cols 0 0 := hv0.2 lp.2
    have hPT0 : E.sys.actPos tr.P (tr.cols 0 0) = tr.cols 1 0 :=
      congrFun (tr.sync 0 tr.pos_len) 0
    have hT0_le_T1 : tr.cols 0 0 ≤ tr.cols 1 0 := tr.col_zero_mono (Nat.zero_le 1) tr.pos_len
    have hJPT0 : E.sys.actPos (E.sys.rack J tr.P) (E.sys.actPos J (tr.cols 0 0)) =
        E.sys.actPos J (tr.cols 1 0) := by
      rw [E.sys.act_rack_eq, hPT0]
    have hJT0_le_JT1 : E.sys.actPos J (tr.cols 0 0) ≤ E.sys.actPos J (tr.cols 1 0) :=
      E.sys.act_lt_s_mono J hT0_le_T1 hJT1_0_s
    calc
      E.slot (E.slot (asg.labelVal lp.1) (E.sys.actPos J (tr.cols 0 0)) J)
          (E.sys.actPos J (tr.cols 1 0)) (E.sys.rack J tr.P)
        = E.slot (asg.labelVal lp.1) (E.sys.actPos J (tr.cols 1 0))
            (E.sys.comp (E.sys.rack J tr.P) J) :=
          E.slot_comp (asg.labelVal lp.1) (E.sys.actPos J (tr.cols 0 0))
            (E.sys.actPos J (tr.cols 1 0)) J (E.sys.rack J tr.P)
            (by rw [ht1]; exact Nat.le_refl _) (by rw [hJPT0]; exact Nat.le_refl _) hJT1_0_s
      _ = E.slot (asg.labelVal lp.1) (E.sys.actPos J (tr.cols 1 0)) (E.sys.comp J tr.P) := by
          rw [E.sys.comp_rack_self J tr.P]
      _ = E.slot (E.slot (asg.labelVal lp.1) (tr.cols 1 0) tr.P)
            (E.sys.actPos J (tr.cols 1 0)) J :=
          (E.slot_comp (asg.labelVal lp.1) (tr.cols 1 0) (E.sys.actPos J (tr.cols 1 0)) tr.P J
            (by rw [ht1, hPT0]; exact Nat.le_refl _) (Nat.le_refl _) hJT1_0_s).symm
      _ = E.slot (E.slot (asg.labelVal lp.2) (tr.cols 1 0) E.sys.idRow)
            (E.sys.actPos J (tr.cols 1 0)) J := by
          rw [hpair]
      _ = E.slot (asg.labelVal lp.2) (E.sys.actPos J (tr.cols 1 0))
            (E.sys.comp J E.sys.idRow) :=
          E.slot_comp (asg.labelVal lp.2) (tr.cols 1 0) (E.sys.actPos J (tr.cols 1 0))
            E.sys.idRow J (by rw [E.sys.act_id, ht2]; exact hT0_le_T1) (Nat.le_refl _) hJT1_0_s
      _ = E.slot (asg.labelVal lp.2) (E.sys.actPos J (tr.cols 1 0))
            (E.sys.comp E.sys.idRow J) := by
          rw [E.sys.comp_id_right, E.sys.comp_id_left]
      _ = E.slot (E.slot (asg.labelVal lp.2) (E.sys.actPos J (tr.cols 0 0)) J)
            (E.sys.actPos J (tr.cols 1 0)) E.sys.idRow :=
          (E.slot_comp (asg.labelVal lp.2) (E.sys.actPos J (tr.cols 0 0))
            (E.sys.actPos J (tr.cols 1 0)) J E.sys.idRow
            (by rw [ht2]; exact Nat.le_refl _)
            (by rw [E.sys.act_id]; exact hJT0_le_JT1) hJT1_0_s).symm
  · intro r hr
    obtain ⟨hrk, hne, O, origLbls, havO, hOPO, hPOU, hdE, hcE, hdlc, hPdlc,
            hpC, hpL, hzEq, hzQ⟩ := hRec r hr
    have hPO_H_lt_U0 : (E.sys.actCol tr.P O) tr.H < tr.cols 0 0 := hPOU.2.2.1
    have hJPO_H_s : E.sys.actPos J ((E.sys.actCol tr.P O) tr.H) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono J (Nat.le_of_lt hPO_H_lt_U0) hJT0_0_s) hJT0_0_s
    have hO_H_lt_PO0 : O tr.H < (E.sys.actCol tr.P O) 0 := hOPO.2.2.1
    have hPO0_le_POH : (E.sys.actCol tr.P O) 0 ≤ (E.sys.actCol tr.P O) tr.H :=
      hOPO.2.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
    have hJO_H_s : E.sys.actPos J (O tr.H) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono J (Nat.le_trans (Nat.le_of_lt hO_H_lt_PO0) hPO0_le_POH) hJPO_H_s)
        hJPO_H_s
    have hJO_6_s : E.sys.actPos J (O 6) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono J (hOPO.1.entry_le_of_le tr.hH6 (Nat.le_refl tr.H)) hJO_H_s) hJO_H_s
    have hJO_0_s : E.sys.actPos J (O 0) < s :=
      Nat.lt_of_le_of_lt
        (E.sys.act_lt_s_mono J (hOPO.1.entry_le_of_le (Nat.zero_le 6) tr.hH6) hJO_6_s) hJO_6_s
    have hPO_rack : E.sys.actCol (E.sys.rack J tr.P) (E.sys.actCol J O) =
        E.sys.actCol J (E.sys.actCol tr.P O) := by
      funext i; dsimp [RowActionSystem.actCol]; exact E.sys.act_rack_eq J tr.P (O i)
    let O' := E.sys.actCol J O
    let origLbls' : Nat → E.Label := fun w => E.slot (origLbls w) (E.sys.actPos J (O 0)) J
    refine ⟨hrk, hne, O', origLbls',
            E.avail_act J havO hJO_H_s, ?_, ?_,
            E.cellEligible_covariant J hOPO.1 hJO_6_s hdE,
            E.cellEligible_covariant J hOPO.1 hJO_6_s hcE,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [FailingTrial.actBy, O']
      rw [hPO_rack]
      exact E.sys.edge_act E.fix_rack_law J hOPO hJPO_H_s
    · dsimp [FailingTrial.actBy, O']
      rw [hPO_rack]
      exact E.sys.edge_act E.fix_rack_law J hPOU hJT0_H_s
    · dsimp [NameAssignment.actBy]
      exact (E.sys.actCell_lt_iff J hJO_0_s
        (E.cellEligible_wf hdE) (E.cellEligible_wf hcE)).mpr hdlc
    · dsimp [FailingTrial.actBy, NameAssignment.actBy]
      rw [E.sys.actCell_rack_eq J tr.P (asg.cellVal r.dCell)]
      have hPd_wf : (E.sys.actCell tr.P (asg.cellVal r.dCell)).WellFormedAt
          E.sys.baseTop (tr.cols 0 0) := by
        cases hcd : asg.cellVal r.cCell with
        | bottom =>
          have hfalse : CellLt (asg.cellVal r.dCell) .bottom := hcd ▸ hdlc
          cases hd0 : asg.cellVal r.dCell <;> (rw [hd0] at hfalse; exact False.elim hfalse)
        | pos pc' Ac' =>
          have hcE' : E.CellEligible tr.H (.pos pc' Ac') O := hcd ▸ hcE
          have hwf_c := E.cellEligible_wf hcE'
          cases hPd : E.sys.actCell tr.P (asg.cellVal r.dCell) with
          | bottom => trivial
          | pos pd' Ad' =>
            have hPO0_lt : E.sys.actPos tr.P (O 0) < s :=
              hOPO.2.1.entry_lt_s (Nat.zero_le tr.H)
            have hwf_PO := E.sys.actCell_wf tr.P hPO0_lt (E.cellEligible_wf hdE)
            rw [hPd] at hwf_PO
            have hPdlc' : Ad' fin5_6 < pc' := by
              have htmp : CellLt (.pos pd' Ad') (.pos pc' Ac') := hPd ▸ hcd ▸ hPdlc
              exact htmp
            have hpc_lt : pc' < tr.cols 0 0 := by
              have h1 := (CellVal.pos_coord_lt_last hwf_c fin5_6).1
              have h2 := hwf_c.2.2.2
              have h3 : O 0 < tr.cols 0 0 := by
                have := hOPO.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
                have := hPOU.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
                have := hOPO.2.2.1
                have := hPOU.2.2.1
                omega
              omega
            exact ⟨hwf_PO.1, hwf_PO.2.1, hwf_PO.2.2.1, Nat.lt_trans hPdlc' hpc_lt⟩
      exact (E.sys.actCell_lt_iff J hJT0_0_s hPd_wf (hv0.1 r.cCell)).mpr hPdlc
    · intro w hw
      dsimp [NameAssignment.actBy, O', RowActionSystem.actCol]
      exact E.sys.actCell_wf J hJO_0_s (hpC w hw)
    · intro w hw
      obtain ⟨ht_orig, hq_orig, hext_orig⟩ := hpL w hw
      refine ⟨E.slot_time _ _ _, E.fullQual_covariant J tr.hH6 ht_orig hJO_6_s hq_orig, ?_⟩
      dsimp [FailingTrial.actBy, NameAssignment.actBy, TrialLevelEnv.extLabel,
             RowActionSystem.actCol, origLbls'] at hext_orig ⊢
      have hO0_le_U0 : O 0 ≤ tr.cols 0 0 := by
        have := hOPO.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
        have := hPOU.1.entry_le_of_le (Nat.zero_le tr.H) (Nat.le_refl tr.H)
        have := hOPO.2.2.1
        have := hPOU.2.2.1
        omega
      have hJO0_le_JU0 : E.sys.actPos J (O 0) ≤ E.sys.actPos J (tr.cols 0 0) :=
        E.sys.act_lt_s_mono J hO0_le_U0 hJT0_0_s
      rw [← hext_orig]
      calc
        E.slot (E.slot (origLbls w) (E.sys.actPos J (O 0)) J)
            (E.sys.actPos J (tr.cols 0 0)) E.sys.idRow
          = E.slot (origLbls w) (E.sys.actPos J (tr.cols 0 0))
              (E.sys.comp E.sys.idRow J) :=
            E.slot_comp (origLbls w) (E.sys.actPos J (O 0))
              (E.sys.actPos J (tr.cols 0 0)) J E.sys.idRow
              (by rw [ht_orig]; exact Nat.le_refl _)
              (by rw [E.sys.act_id]; exact hJO0_le_JU0) hJT0_0_s
        _ = E.slot (origLbls w) (E.sys.actPos J (tr.cols 0 0))
              (E.sys.comp J E.sys.idRow) := by
            rw [E.sys.comp_id_left, E.sys.comp_id_right]
        _ = E.slot (E.slot (origLbls w) (tr.cols 0 0) E.sys.idRow)
              (E.sys.actPos J (tr.cols 0 0)) J :=
            (E.slot_comp (origLbls w) (tr.cols 0 0) (E.sys.actPos J (tr.cols 0 0))
              E.sys.idRow J (by rw [E.sys.act_id, ht_orig]; exact hO0_le_U0)
              (Nat.le_refl _) hJT0_0_s).symm
    · dsimp [FailingTrial.actBy, NameAssignment.actBy, RowActionSystem.actCol, O', origLbls']
      rw [hzEq, hPO_rack]
      let lam := E.mkTargetSource r.phi r.uVar r.yVar O (E.sys.actCol tr.P O) tr.P
        (r.pCells.map (fun w => (w, asg.cellVal w)))
        (r.pLabels.map (fun w => (w, origLbls w)))
        (asg.cellVal r.dCell) (asg.cellVal r.cCell)
      have hcut_lt : E.recordCutoff lam < tr.cols 0 0 := by
        dsimp [lam]
        rw [E.recordCutoff_target]
        have h1 : 8 ≤ recordSourceRank r.phi := recordSourceRank_ge_eight r.phi
        have hle : (E.sys.actCol tr.P O) (recordSourceRank r.phi - 1) ≤
            (E.sys.actCol tr.P O) tr.H :=
          hPOU.1.entry_le_of_le (by omega) (Nat.le_refl tr.H)
        have hgap := hPOU.2.2.1
        omega
      rw [E.mkRecordLabel_slot lam (tr.cols 0 0) (E.sys.actPos J (tr.cols 0 0)) J
            hcut_lt (Nat.le_refl _) hJT0_0_s]
      dsimp [lam]
      rw [E.actRecordSource_target, List.map_map, List.map_map]
      rfl
    · dsimp [FailingTrial.actBy, NameAssignment.actBy, RowActionSystem.actCol]
      exact E.fullQual_covariant J tr.hH6 (hv0.2 r.zName) hJT0_6_s hzQ

/-- Open condition (`line 1538`): has a failing-trial realization at every positive length `ℓ ≥ 1`
    and arbitrarily large height `H ≥ H_min`. -/
def IsOpenCond (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (p : Condition) : Prop :=
  ∀ (ℓ H_min : Nat), 1 ≤ ℓ →
    ∃ (s : Nat) (E : TrialLevelEnv s) (tr : FailingTrial E θ params arityY ℓ)
      (asg : NameAssignment E),
      H_min ≤ tr.H ∧ RealizesCond E tr p asg

theorem isOpenCond_of_subset {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {p q : Condition} (hsub : p.Subset q) (hq : IsOpenCond θ params arityY q) :
    IsOpenCond θ params arityY p := by
  intro ℓ H_min h1
  obtain ⟨s, E, tr, asg, hH, hreal⟩ := hq ℓ H_min h1
  exact ⟨s, E, tr, asg, hH, realizesCond_of_subset E tr hsub hreal⟩

/-- Supply of arbitrarily long failing trials when the conclusion of `Theorem 5.1` fails
    (`lines 827 & 1507–1513`). -/
def FailingTrialSupply (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) : Prop :=
  ∀ L : Nat, 1 ≤ L →
    ∃ (s : Nat) (E : TrialLevelEnv s) (tr : FailingTrial E θ params arityY L),
      L ≤ tr.H

/-- `initCondition` is open whenever arbitrarily long failing trials exist (`lines 1542–1546`). -/
theorem initCondition_isOpen {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    IsOpenCond θ params arityY initCondition := by
  intro ℓ H_min h1
  let L := max ℓ (max 6 H_min)
  have h1L : 1 ≤ L := Nat.le_trans h1 (Nat.le_max_left _ _)
  obtain ⟨s, E, trL, hLH⟩ := hsupply L h1L
  let tr := trL.truncate h1 (Nat.le_max_left _ _)
  have hH_min : H_min ≤ tr.H := by
    dsimp [tr, FailingTrial.truncate, L] at hLH ⊢
    have h1' : max 6 H_min ≤ max ℓ (max 6 H_min) := Nat.le_max_right _ _
    have h2' : H_min ≤ max 6 H_min := Nat.le_max_right _ _
    omega
  let t0 := tr.cols 0 0
  have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le ℓ)
  have ht0_s : t0 < s := hcol0.entry_lt_s (Nat.zero_le tr.H)
  have hen0 : E.eNum 0 < t0 :=
    Nat.lt_of_le_of_lt E.eNum_zero_le_base (E.avail_gt_baseTop tr.avail0)
  let asg : NameAssignment E :=
    { cellVal := fun w =>
        if w = cCritName then .pos tr.pc tr.Ac
        else if w = dCritName then tr.dDist
        else .bottom
      labelVal := fun w =>
        if w = badInputLblName then E.beta tr.badInput t0
        else E.beta 0 t0 }
  have hv : asg.ValidAtTime t0 := by
    refine ⟨fun w => ?_, fun w => ?_⟩
    · dsimp [asg]
      by_cases h1w : w = cCritName
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1w))]
        exact E.cellEligible_wf tr.c_elig
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h1w hp))]
        by_cases h2w : w = dCritName
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h2w))]
          exact E.cellEligible_wf tr.d_elig
        · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h2w hp))]
          trivial
    · dsimp [asg]
      by_cases hw : w = badInputLblName
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hw))]; exact E.beta_time _ _
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hw hp))]; exact E.beta_time _ _
  refine ⟨s, E, tr, asg, hH_min, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro c hc
    simp only [initCondition, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · trivial
    · exact tr.c_elig
    · exact tr.d_elig
  · intro x hx
    simp only [initCondition, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨E.beta_time _ _, E.fullQual_beta tr.H 0 (tr.cols 0) tr.hH6 hcol0 hen0⟩
    · exact ⟨E.beta_time _ _, E.fullQual_beta tr.H tr.badInput (tr.cols 0) tr.hH6 hcol0 tr.admits_bad⟩
  · intro b hb
    simp only [initCondition, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨E.beta_time _ _, E.beta_cell _ _⟩
    · exact ⟨E.beta_time _ _, E.beta_cell _ _⟩
  · intro A hA
    simp only [initCondition, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨Nat.zero_le tr.H, rfl⟩
    · exact ⟨Nat.zero_le tr.H, tr.c_lt_d⟩
    · refine ⟨Nat.zero_le tr.H, ?_⟩
      dsimp [EvalCondTest, EvalAtomSign, asg]
      exact E.bottomNumOf?_beta 0 t0 ht0_s hen0
  · intro cp hcp
    simp only [initCondition, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl
    · rfl
    · exact tr.p_c_eq_d
  · intro lp hlp
    have ht1_s : tr.cols 1 0 < s := (tr.col_isColumn 1 tr.pos_len).entry_lt_s (Nat.zero_le tr.H)
    have hPT0 : E.sys.actPos tr.P t0 = tr.cols 1 0 := congrFun (tr.sync 0 tr.pos_len) 0
    have hT0_le_T1 : t0 ≤ tr.cols 1 0 := tr.col_zero_mono (Nat.zero_le 1) tr.pos_len
    simp only [initCondition, List.mem_cons, List.not_mem_nil, or_false] at hlp
    rcases hlp with rfl | rfl
    · dsimp [asg, TrialLevelEnv.extLabel]
      rw [E.slot_beta 0 t0 (tr.cols 1 0) tr.P (by rw [hPT0]; exact Nat.le_refl _) ht1_s,
          E.slot_beta 0 t0 (tr.cols 1 0) E.sys.idRow (by rw [E.sys.act_id]; exact hT0_le_T1) ht1_s]
    · dsimp [asg, TrialLevelEnv.extLabel]
      rw [E.slot_beta tr.badInput t0 (tr.cols 1 0) tr.P (by rw [hPT0]; exact Nat.le_refl _) ht1_s,
          E.slot_beta tr.badInput t0 (tr.cols 1 0) E.sys.idRow
            (by rw [E.sys.act_id]; exact hT0_le_T1) ht1_s]
  · intro _ hr; cases hr

/-!
## 7. The Three Open-Extension Lemmas, Greedy Stage-by-Stage Request Completion,
   Decision Equivalence `(8.2)`, Unique Formula Sign & Domain Closures
(`selection.tex`, lines 1558–1626)
-/

def Condition.addTest (p : Condition) (A : CondTest) : Condition :=
  { p with tests := p.tests ++ [A] }

theorem Condition.subset_addTest (p : Condition) (A : CondTest) :
    p.Subset (p.addTest A) :=
  ⟨id, fun _ => id, fun _ => id, fun _ => id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id, fun _ => id, fun _ => id⟩

def substTupleMaps (σc σl : Nat → Nat) :
    List (Nat × ParamSort) → List Nat → (Nat → Nat) × (Nat → Nat)
  | [], _ => (σc, σl)
  | _, [] => (σc, σl)
  | (v, .cellSort) :: bs, w :: ws => substTupleMaps (updateVarMap σc v w) σl bs ws
  | (v, .labelSort) :: bs, w :: ws => substTupleMaps σc (updateVarMap σl v w) bs ws
  | (v, .bottomSort) :: bs, w :: ws => substTupleMaps σc (updateVarMap σl v w) bs ws

/-- Substitutes bound variables when `bindings` is nonempty, and acts as syntactic identity
    when `bindings = []` so unbound commands `[; Δ]` (including `rejectTest A`) avoid
    superfluous alpha-renaming. -/
def substOpt (bindings : List (Nat × ParamSort)) (ws : List Nat) (B : CondTest) : CondTest :=
  match bindings with
  | [] => B
  | _ :: _ =>
    let (σc, σl) := substTupleMaps id id bindings ws
    B.substFree σc σl

theorem substOpt_rk (bindings : List (Nat × ParamSort)) (ws : List Nat) (B : CondTest) :
    (substOpt bindings ws B).rk = B.rk := by
  cases bindings with
  | nil => rfl
  | cons _ _ => exact B.substFree_rk _ _

theorem evalCondTest_substOpt {s H : Nat} (E : TrialLevelEnv s)
    (bindings : List (Nat × ParamSort)) (ws : List Nat) (B : CondTest)
    (asg : NameAssignment E) (T : Nat → Nat) :
    let (σc, σl) := substTupleMaps id id bindings ws
    EvalCondTest E H (substOpt bindings ws B) asg T ↔
      EvalCondTest E H B (asg.compVars σc σl) T := by
  cases bindings with
  | nil =>
    dsimp [substOpt, substTupleMaps]
    rw [asg.compVars_id]
  | cons _ _ =>
    exact evalCondTest_substFree E B _ _ asg T

def allocFreshNames (nextVar : Nat) :
    List (Nat × ParamSort) → List Nat × List Nat × List Nat × List Nat
  | [] => ([], [], [], [])
  | (_, .cellSort) :: bs =>
    let (ws, cs, ls, bots) := allocFreshNames (nextVar + 1) bs
    (nextVar :: ws, nextVar :: cs, ls, bots)
  | (_, .labelSort) :: bs =>
    let (ws, cs, ls, bots) := allocFreshNames (nextVar + 1) bs
    (nextVar :: ws, cs, nextVar :: ls, bots)
  | (_, .bottomSort) :: bs =>
    let (ws, cs, ls, bots) := allocFreshNames (nextVar + 1) bs
    (nextVar :: ws, cs, nextVar :: ls, nextVar :: bots)

def Condition.addCommandWitness (p : Condition)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest) : Condition :=
  let N := 1 + max p.maxVar (CondTest.command bindings Δ).maxVar
  let (ws, cs, ls, bots) := allocFreshNames N bindings
  { p with
    cellNames := p.cellNames ++ cs
    labelNames := p.labelNames ++ ls
    bottomNames := p.bottomNames ++ bots
    tests := p.tests ++ Δ.map (substOpt bindings ws) }

theorem Condition.subset_addCommandWitness (p : Condition)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest) :
    p.Subset (p.addCommandWitness bindings Δ) :=
  ⟨id,
   fun _ h => List.mem_append_left _ h,
   fun _ h => List.mem_append_left _ h,
   fun _ h => List.mem_append_left _ h,
   fun _ h => List.mem_append_left _ h,
   fun _ => id, fun _ => id, fun _ => id⟩

/-- Helper stepping through `ValidBindingStep` to populate fresh witness names `nextVar, nextVar+1, ...`
    on `curAsg` without disturbing indices `< nextVar`. -/
theorem populate_fresh_witnesses {s H : Nat} (E : TrialLevelEnv s)
    {C : Nat → Nat} (hH6 : 6 ≤ H) (hcolC : IsColumn s H C) :
    ∀ (bs : List (Nat × ParamSort)) (N nextVar : Nat)
      (σc σl : Nat → Nat)
      (curAsg boundAsg : NameAssignment E)
      (kont : NameAssignment E → Prop),
      N ≤ nextVar →
      (∀ u : Nat, u < N → σc u < nextVar ∧ σl u < nextVar) →
      curAsg.ValidAtTime (C 0) →
      (curAsg.compVars σc σl).AgreeBelow boundAsg N →
      ValidBindingStep E H C boundAsg bs kont →
      let (ws, cs, ls, bots) := allocFreshNames nextVar bs
      let (σc', σl') := substTupleMaps σc σl bs ws
      ∃ (witAsg : NameAssignment E) (finalBound : NameAssignment E),
        witAsg.ValidAtTime (C 0) ∧
        curAsg.AgreeBelow witAsg nextVar ∧
        (∀ c ∈ cs, E.CellEligible H (witAsg.cellVal c) C) ∧
        (∀ x ∈ ls, E.labelTime (witAsg.labelVal x) = C 0 ∧ E.fullQual H (witAsg.labelVal x) C) ∧
        (∀ b ∈ bots, E.labelTime (witAsg.labelVal b) = C 0 ∧ E.labelCell (witAsg.labelVal b) = .bottom) ∧
        (witAsg.compVars σc' σl').AgreeBelow finalBound N ∧
        kont finalBound := by
  intro bs
  induction bs with
  | nil =>
    intro N nextVar σc σl curAsg boundAsg kont _ _ hv hagr hvb
    exact ⟨curAsg, boundAsg, hv, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      (fun _ h => False.elim (List.not_mem_nil h)), (fun _ h => False.elim (List.not_mem_nil h)), (fun _ h => False.elim (List.not_mem_nil h)),
      hagr, hvb⟩
  | cons hd rest ih =>
    rcases hd with ⟨v, srt⟩
    cases srt with
    | cellSort =>
      intro N nextVar σc σl curAsg boundAsg kont hNle hσ_lt hv hagr hvb
      obtain ⟨c, hcelig, hrest⟩ := hvb
      let cur1 := curAsg.bindCell nextVar c
      let bnd1 := boundAsg.bindCell v c
      let σc1 := updateVarMap σc v nextVar
      have hv1 : cur1.ValidAtTime (C 0) :=
        ⟨fun w => by
          dsimp [cur1, NameAssignment.bindCell]
          by_cases hw : w = nextVar <;> simp [hw, E.cellEligible_wf hcelig, hv.1 w],
         hv.2⟩
      have hσ1_lt : ∀ u : Nat, u < N → σc1 u < nextVar + 1 ∧ σl u < nextVar + 1 := by
        intro u hu
        obtain ⟨h1, h2⟩ := hσ_lt u hu
        refine ⟨?_, by omega⟩
        dsimp [σc1, updateVarMap]
        by_cases huv : u = v <;> simp [huv] <;> omega
      have hagr1 : (cur1.compVars σc1 σl).AgreeBelow bnd1 N := by
        refine ⟨fun u hu => ?_, fun u hu => hagr.2 u hu⟩
        dsimp [cur1, bnd1, σc1, NameAssignment.bindCell, NameAssignment.compVars, updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : σc u ≠ nextVar := by have := (hσ_lt u hu).1; omega
          simp [huv, hne]
          exact hagr.1 u hu
      obtain ⟨witAsg, finalBound, hvwit, hagr_next, hcs, hls, hbots, hagr_fin, hkont⟩ :=
        ih N (nextVar + 1) σc1 σl cur1 bnd1 _ (by omega) hσ1_lt hv1 hagr1 hrest
      dsimp [allocFreshNames, substTupleMaps]
      refine ⟨witAsg, finalBound, hvwit, ?_, ?_, hls, hbots, hagr_fin, hkont⟩
      · refine ⟨fun w hw => ?_, fun w hw => hagr_next.2 w (by omega)⟩
        have hne : w ≠ nextVar := by omega
        have h1 := hagr_next.1 w (by omega)
        dsimp [cur1, NameAssignment.bindCell] at h1
        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))] at h1
        exact h1
      · intro cVar hcVar
        rcases List.mem_cons.mp hcVar with heq | hmem
        · rw [heq]
          have h1 := hagr_next.1 nextVar (by omega)
          dsimp [cur1, NameAssignment.bindCell] at h1
          simp only [↓reduceIte] at h1
          rwa [← h1]
        · exact hcs cVar hmem
    | labelSort =>
      intro N nextVar σc σl curAsg boundAsg kont hNle hσ_lt hv hagr hvb
      obtain ⟨X, htX, hqX, hrest⟩ := hvb
      let cur1 := curAsg.bindLabel nextVar X
      let bnd1 := boundAsg.bindLabel v X
      let σl1 := updateVarMap σl v nextVar
      have hv1 : cur1.ValidAtTime (C 0) :=
        ⟨hv.1, fun w => by
          dsimp [cur1, NameAssignment.bindLabel]
          by_cases hw : w = nextVar <;> simp [hw, htX, hv.2 w]⟩
      have hσ1_lt : ∀ u : Nat, u < N → σc u < nextVar + 1 ∧ σl1 u < nextVar + 1 := by
        intro u hu
        obtain ⟨h1, h2⟩ := hσ_lt u hu
        refine ⟨by omega, ?_⟩
        dsimp [σl1, updateVarMap]
        by_cases huv : u = v <;> simp [huv] <;> omega
      have hagr1 : (cur1.compVars σc σl1).AgreeBelow bnd1 N := by
        refine ⟨fun u hu => hagr.1 u hu, fun u hu => ?_⟩
        dsimp [cur1, bnd1, σl1, NameAssignment.bindLabel, NameAssignment.compVars, updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : σl u ≠ nextVar := by have := (hσ_lt u hu).2; omega
          simp [huv, hne]
          exact hagr.2 u hu
      obtain ⟨witAsg, finalBound, hvwit, hagr_next, hcs, hls, hbots, hagr_fin, hkont⟩ :=
        ih N (nextVar + 1) σc σl1 cur1 bnd1 _ (by omega) hσ1_lt hv1 hagr1 hrest
      dsimp [allocFreshNames, substTupleMaps]
      refine ⟨witAsg, finalBound, hvwit, ?_, hcs, ?_, hbots, hagr_fin, hkont⟩
      · refine ⟨fun w hw => hagr_next.1 w (by omega), fun w hw => ?_⟩
        have hne : w ≠ nextVar := by omega
        have h1 := hagr_next.2 w (by omega)
        dsimp [cur1, NameAssignment.bindLabel] at h1
        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))] at h1
        exact h1
      · intro xVar hxVar
        rcases List.mem_cons.mp hxVar with heq | hmem
        · rw [heq]
          have h1 := hagr_next.2 nextVar (by omega)
          dsimp [cur1, NameAssignment.bindLabel] at h1
          simp only [↓reduceIte] at h1
          rw [← h1]
          exact ⟨htX, hqX⟩
        · exact hls xVar hmem
    | bottomSort =>
      intro N nextVar σc σl curAsg boundAsg kont hNle hσ_lt hv hagr hvb
      obtain ⟨n, hen, hrest⟩ := hvb
      let X := E.beta n (C 0)
      have htX : E.labelTime X = C 0 := E.beta_time n (C 0)
      have hqX : E.fullQual H X C := E.fullQual_beta H n C hH6 hcolC hen
      have hcX : E.labelCell X = .bottom := E.beta_cell n (C 0)
      let cur1 := curAsg.bindLabel nextVar X
      let bnd1 := boundAsg.bindLabel v X
      let σl1 := updateVarMap σl v nextVar
      have hv1 : cur1.ValidAtTime (C 0) :=
        ⟨hv.1, fun w => by
          dsimp [cur1, NameAssignment.bindLabel]
          by_cases hw : w = nextVar <;> simp [hw, htX, hv.2 w]⟩
      have hσ1_lt : ∀ u : Nat, u < N → σc u < nextVar + 1 ∧ σl1 u < nextVar + 1 := by
        intro u hu
        obtain ⟨h1, h2⟩ := hσ_lt u hu
        refine ⟨by omega, ?_⟩
        dsimp [σl1, updateVarMap]
        by_cases huv : u = v <;> simp [huv] <;> omega
      have hagr1 : (cur1.compVars σc σl1).AgreeBelow bnd1 N := by
        refine ⟨fun u hu => hagr.1 u hu, fun u hu => ?_⟩
        dsimp [cur1, bnd1, σl1, NameAssignment.bindLabel, NameAssignment.compVars, updateVarMap]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : σl u ≠ nextVar := by have := (hσ_lt u hu).2; omega
          simp [huv, hne]
          exact hagr.2 u hu
      obtain ⟨witAsg, finalBound, hvwit, hagr_next, hcs, hls, hbots, hagr_fin, hkont⟩ :=
        ih N (nextVar + 1) σc σl1 cur1 bnd1 _ (by omega) hσ1_lt hv1 hagr1 hrest
      dsimp [allocFreshNames, substTupleMaps]
      refine ⟨witAsg, finalBound, hvwit, ?_, hcs, ?_, ?_, hagr_fin, hkont⟩
      · refine ⟨fun w hw => hagr_next.1 w (by omega), fun w hw => ?_⟩
        have hne : w ≠ nextVar := by omega
        have h1 := hagr_next.2 w (by omega)
        dsimp [cur1, NameAssignment.bindLabel] at h1
        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))] at h1
        exact h1
      · intro xVar hxVar
        rcases List.mem_cons.mp hxVar with heq | hmem
        · rw [heq]
          have h1 := hagr_next.2 nextVar (by omega)
          dsimp [cur1, NameAssignment.bindLabel] at h1
          simp only [↓reduceIte] at h1
          rw [← h1]
          exact ⟨htX, hqX⟩
        · exact hls xVar hmem
      · intro bVar hbVar
        rcases List.mem_cons.mp hbVar with heq | hmem
        · rw [heq]
          have h1 := hagr_next.2 nextVar (by omega)
          dsimp [cur1, NameAssignment.bindLabel] at h1
          simp only [↓reduceIte] at h1
          rw [← h1]
          exact ⟨htX, hcX⟩
        · exact hbots bVar hmem

theorem evalAll_to_mem {s H : Nat} (E : TrialLevelEnv s)
    (L : List CondTest) (a' : NameAssignment E) (C : Nat → Nat) :
    EvalCondTest.evalAll E H L a' C ↔ ∀ B : CondTest, B ∈ L → EvalCondTest E H B a' C := by
  induction L with
  | nil =>
    dsimp [EvalCondTest.evalAll]
    exact ⟨(fun _ _ h => False.elim (List.not_mem_nil h)), fun _ => trivial⟩
  | cons hd tl ih =>
    dsimp [EvalCondTest.evalAll]
    rw [ih]
    constructor
    · intro ⟨h1, h2⟩ B hB
      rcases List.mem_cons.mp hB with rfl | hm
      · exact h1
      · exact h2 B hm
    · intro hall
      exact ⟨hall hd (List.mem_cons_self ..), fun B hB => hall B (List.mem_cons_of_mem hd hB)⟩

/-- **Open Extension Lemma 1 (`open_extend_command_dichotomy`, lines 1561–1573)**:
    For any open condition `p` and command `[bindings; Δ]`, either the fresh witness extension
    `p.addCommandWitness bindings Δ` is open, or `p.addTest (.command bindings Δ)` is open! -/
theorem open_extend_command_dichotomy
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {p : Condition} (hp : IsOpenCond θ params arityY p)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest) :
    IsOpenCond θ params arityY (p.addCommandWitness bindings Δ) ∨
      IsOpenCond θ params arityY (p.addTest (.command bindings Δ)) := by
  by_cases hwit : IsOpenCond θ params arityY (p.addCommandWitness bindings Δ)
  · exact Or.inl hwit
  · refine Or.inr ?_
    have hex_fail : ∃ (m H_bad : Nat), 1 ≤ m ∧
        ∀ (s : Nat) (E : TrialLevelEnv s) (tr : FailingTrial E θ params arityY m)
          (asg : NameAssignment E),
          H_bad ≤ tr.H → ¬ RealizesCond E tr (p.addCommandWitness bindings Δ) asg := by
      apply Classical.byContradiction
      intro hno
      apply hwit
      intro m H_bad hm1
      apply Classical.byContradiction
      intro hno_real
      exact hno ⟨m, H_bad, hm1, fun s E tr asg hH hr => hno_real ⟨s, E, tr, asg, hH, hr⟩⟩
    obtain ⟨m, H_bad, hm1, hfail_m⟩ := hex_fail
    intro ℓ H_min hℓ1
    let cmd := CondTest.command bindings Δ
    let r := cmd.rk
    have hr_def : r = (CondTest.command bindings Δ).rk := rfl
    have hcmd_max : cmd.maxVar = (CondTest.command bindings Δ).maxVar := rfl
    have hr1 : 1 ≤ r := by dsimp [r, cmd, CondTest.rk, maxTestRankList.CondTest.rankAux]; omega
    let H_req := max (max H_min H_bad) (max 6 r)
    obtain ⟨s, E, tr, asg, hH_ge, hreal⟩ := hp ((m + 1) + ℓ) H_req (by omega)
    have hH_min : H_min ≤ tr.H := by
      have h1 : max H_min H_bad ≤ H_req := Nat.le_max_left _ _
      have h2 : H_min ≤ max H_min H_bad := Nat.le_max_left _ _
      omega
    have hH_bad : H_bad ≤ tr.H := by
      have h1 : max H_min H_bad ≤ H_req := Nat.le_max_left _ _
      have h2 : H_bad ≤ max H_min H_bad := Nat.le_max_right _ _
      omega
    have hr_le_H : r ≤ tr.H := by
      have h1 : max 6 r ≤ H_req := Nat.le_max_right _ _
      have h2 : r ≤ max 6 r := Nat.le_max_right _ _
      omega
    have hcmd_at_m1 : EvalCondTest E tr.H cmd
        (asg.extendTo (tr.cols (m + 1) 0)) (tr.cols (m + 1)) := by
      dsimp [cmd, EvalCondTest]
      intro J hJr hvb
      have h0_m1 : E.sys.IsEdge tr.H (tr.cols 0) (tr.cols (m + 1)) :=
        tr.edge_between (by omega : 0 < m + 1) (by omega)
      obtain ⟨_, hcol_m1, _, hwit_0_m1⟩ := h0_m1
      obtain ⟨Q, hfixQ, hmapQ, hlastQ⟩ := hwit_0_m1 r hr1 hr_le_H
      have hTmH_lt_Tm1_0 : tr.cols m tr.H < tr.cols (m + 1) 0 :=
        (tr.edges m (by omega)).2.2.1
      have hTm1_0_le_r1 : tr.cols (m + 1) 0 ≤ tr.cols (m + 1) (r - 1) :=
        hcol_m1.entry_le_of_le (Nat.zero_le _) (by omega)
      have hTmH_lt_r1 : tr.cols m tr.H < tr.cols (m + 1) (r - 1) :=
        Nat.lt_of_lt_of_le hTmH_lt_Tm1_0 hTm1_0_le_r1
      have hTm1_r_s : tr.cols (m + 1) r < s := hcol_m1.entry_lt_s hr_le_H
      have hQTm1_r1_s : E.sys.actPos Q (tr.cols (m + 1) (r - 1)) < s :=
        Nat.lt_of_le_of_lt hlastQ hTm1_r_s
      have hQTmH_le_Tm1_r : E.sys.actPos Q (tr.cols m tr.H) ≤ tr.cols (m + 1) r :=
        Nat.le_trans (Nat.le_of_lt (E.sys.act_strict_mono Q hTmH_lt_r1 hQTm1_r1_s)) hlastQ
      let L := E.sys.comp J Q
      have hL_unsat : E.sys.actPos L (tr.cols m tr.H) < s := by
        dsimp [L]
        rw [E.sys.act_comp J Q]
        exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J hQTmH_le_Tm1_r hJr) hJr
      let tr_m := tr.truncate hm1 (by omega : m ≤ (m + 1) + ℓ)
      let tr' := tr_m.actBy L hL_unsat
      let baseAsg := asg.actBy L (tr.cols 0 0)
      have hreal_p_tr' : RealizesCond E tr' p baseAsg :=
        open_realization_act E tr_m L hL_unsat
          (open_realization_truncate E tr hm1 (by omega) hreal)
      have hprefix_eq : ∀ i : Nat, i ≤ r - 1 →
          tr'.cols 0 i = (E.sys.actCol J (tr.cols (m + 1))) i := by
        intro i hi
        dsimp [tr', tr_m, FailingTrial.actBy, FailingTrial.truncate, L, RowActionSystem.actCol]
        rw [E.sys.act_comp J Q, hmapQ i (by omega)]
      have hQS0 : E.sys.actPos Q (tr.cols 0 0) = tr.cols (m + 1) 0 := hmapQ 0 hr1
      have hTm1_0_s : tr.cols (m + 1) 0 < s := hcol_m1.entry_lt_s (Nat.zero_le tr.H)
      have hLT0_s : E.sys.actPos L (tr.cols 0 0) < s := by
        dsimp [L]; rw [E.sys.act_comp J Q, hQS0]
        exact Nat.lt_of_le_of_lt (E.sys.act_lt_s_mono J
          (hcol_m1.entry_le_of_le (Nat.zero_le r) hr_le_H) hJr) hJr
      have hbase_eq : baseAsg =
          (asg.extendTo (tr.cols (m + 1) 0)).actBy J (tr.cols (m + 1) 0) := by
        dsimp [baseAsg, L]
        rw [← asg.actBy_comp hreal.1 J Q hLT0_s,
            asg.actBy_fix_eq_extendTo hreal.1 Q hfixQ (by rw [hQS0]; exact hTm1_0_s),
            hQS0]
      have hr_qual : bindingQualRank bindings ≤ r - 1 := by
        have := command_qual_rk_lt bindings Δ; omega
      have hevalAll_iff : ∀ a' : NameAssignment E,
          EvalCondTest.evalAll E tr.H Δ a' (tr'.cols 0) ↔
            EvalCondTest.evalAll E tr.H Δ a' (E.sys.actCol J (tr.cols (m + 1))) := by
        intro a'
        rw [evalAll_to_mem, evalAll_to_mem]
        constructor <;> intro hall B hB
        · have hBrk : B.rk ≤ r - 1 := by have := command_mem_rk_lt bindings Δ B hB; omega
          exact (evalCondTest_prefix_height E B a' (H₁ := tr.H) (H₂ := tr.H)
            (by omega) (by omega) (fun i hi => hprefix_eq i (by omega))).mp (hall B hB)
        · have hBrk : B.rk ≤ r - 1 := by have := command_mem_rk_lt bindings Δ B hB; omega
          exact (evalCondTest_prefix_height E B a' (H₁ := tr.H) (H₂ := tr.H)
            (by omega) (by omega) (fun i hi => hprefix_eq i (by omega))).mpr (hall B hB)
      have hvb_base : ValidBindingStep E tr.H (E.sys.actCol J (tr.cols (m + 1))) baseAsg bindings
          (fun a' => EvalCondTest.evalAll E tr.H Δ a' (E.sys.actCol J (tr.cols (m + 1)))) :=
        hbase_eq.symm ▸ hvb
      have htr'_H : tr'.H = tr.H := rfl
      have hvb_tr' : ValidBindingStep E tr'.H (tr'.cols 0) baseAsg bindings
          (fun a' => EvalCondTest.evalAll E tr'.H Δ a' (tr'.cols 0)) := by
        rw [htr'_H]
        exact (validBindingStep_prefix E bindings hr_qual (by omega) (by omega)
          hprefix_eq baseAsg hevalAll_iff).mpr hvb_base
      let N := 1 + max p.maxVar cmd.maxVar
      have hcol_tr'0 : IsColumn s tr'.H (tr'.cols 0) := tr'.col_isColumn 0 (Nat.zero_le m)
      obtain ⟨witAsg, finalBound, hvwit, hagr_base, hcs, hls, hbots, hagr_fin, heval_fin⟩ :=
        populate_fresh_witnesses E tr'.hH6 hcol_tr'0 bindings N N id id baseAsg baseAsg _
          (Nat.le_refl N) (fun u hu => ⟨hu, hu⟩) hreal_p_tr'.1
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hvb_tr'
      have hp_max_lt : p.maxVar < N := by
        dsimp [N]; have := Nat.le_max_left p.maxVar cmd.maxVar; omega
      have hreal_p_wit0 : RealizesCond E tr' p witAsg :=
        realizesCond_agree_below E tr' p hp_max_lt hvwit hagr_base hreal_p_tr'
      let af := allocFreshNames N bindings
      let st := substTupleMaps id id bindings af.1
      have hreal_full : RealizesCond E tr' (p.addCommandWitness bindings Δ) witAsg := by
        obtain ⟨hv_w, hpin_w, hc_w, hl_w, hb_w, hT_w, hCP_w, hLP_w, hRec_w⟩ := hreal_p_wit0
        refine ⟨hv_w, hpin_w, ?_, ?_, ?_, ?_, hCP_w, hLP_w, hRec_w⟩
        · intro c hc
          dsimp [Condition.addCommandWitness] at hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hc_w c h1
          · exact hcs c h2
        · intro x hx
          dsimp [Condition.addCommandWitness] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hl_w x h1
          · exact hls x h2
        · intro b hb
          dsimp [Condition.addCommandWitness] at hb
          rcases List.mem_append.mp hb with h1 | h2
          · exact hb_w b h1
          · exact hbots b h2
        · intro A hA
          dsimp [Condition.addCommandWitness] at hA
          rcases List.mem_append.mp hA with h1 | h2
          · exact hT_w A h1
          · obtain ⟨B, hBmem, rfl⟩ := List.mem_map.mp h2
            have hBrk : (substOpt bindings af.1 B).rk ≤ tr'.H := by
              rw [substOpt_rk]
              have := command_mem_rk_lt bindings Δ B hBmem
              dsimp [tr', tr_m, FailingTrial.actBy, FailingTrial.truncate]
              omega
            have hBmax : B.maxVar < N := by
              have h1 := command_mem_maxVar_le bindings Δ B hBmem
              have h2 := Nat.le_max_right p.maxVar cmd.maxVar
              dsimp [N]; omega
            have hBev_fin : EvalCondTest E tr'.H B finalBound (tr'.cols 0) :=
              (evalAll_to_mem E Δ finalBound (tr'.cols 0)).mp heval_fin B hBmem
            have hBev_comp : EvalCondTest E tr'.H B (witAsg.compVars st.1 st.2) (tr'.cols 0) :=
              (evalCondTest_agree_below E B hBmax hagr_fin (tr'.cols 0)).mpr hBev_fin
            exact ⟨hBrk, (evalCondTest_substOpt E bindings af.1 B witAsg (tr'.cols 0)).mpr hBev_comp⟩
      exact hfail_m s E tr' witAsg hH_bad hreal_full
    let tr_tail := tr.advance (m + 1) hℓ1 (Nat.le_refl _)
    let asg_tail := asg.extendTo (tr.cols (m + 1) 0)
    have hreal_tail : RealizesCond E tr_tail p asg_tail :=
      open_realization_advance E tr (m + 1) hℓ1 (Nat.le_refl _) hreal
    refine ⟨s, E, tr_tail, asg_tail, hH_min, ?_⟩
    obtain ⟨hv_t, hpin_t, hc_t, hl_t, hb_t, hT_t, hCP_t, hLP_t, hRec_t⟩ := hreal_tail
    refine ⟨hv_t, hpin_t, hc_t, hl_t, hb_t, ?_, hCP_t, hLP_t, hRec_t⟩
    intro A hA
    dsimp [Condition.addTest] at hA
    rcases List.mem_append.mp hA with h1 | h2
    · exact hT_t A h1
    · simp only [List.mem_singleton] at h2
      subst h2
      dsimp [tr_tail, FailingTrial.advance]
      exact ⟨hr_le_H, hcmd_at_m1⟩

/-- Cell pairing extension (`lines 1574–1581`). -/
def Condition.addCellPairing (p : Condition) (cName : Nat) : Condition :=
  let cFresh := 1 + max p.maxVar cName
  { p with
    cellNames := p.cellNames ++ [cFresh]
    cellPairings := p.cellPairings ++ [(cName, cFresh)] }

theorem Condition.subset_addCellPairing (p : Condition) (cName : Nat) :
    p.Subset (p.addCellPairing cName) :=
  ⟨id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id, fun _ => id, fun _ => id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id, fun _ => id⟩

/-- Label pairing extension (`lines 1574–1577`). -/
def Condition.addLabelPairing (p : Condition) (xName : Nat) : Condition :=
  let xFresh := 1 + max p.maxVar xName
  { p with
    labelNames := p.labelNames ++ [xFresh]
    labelPairings := p.labelPairings ++ [(xName, xFresh)] }

theorem Condition.subset_addLabelPairing (p : Condition) (xName : Nat) :
    p.Subset (p.addLabelPairing xName) :=
  ⟨id, fun _ => id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id, fun _ => id, fun _ => id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id⟩

/-- **Open Extension Lemma 2a (`open_extend_cell_pairing`, lines 1574–1581)**:
    Any declared cell name `cName ∈ p.cellNames` can be paired with a fresh cell name in an open extension. -/
theorem open_extend_cell_pairing
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {p : Condition} (hp : IsOpenCond θ params arityY p)
    {cName : Nat} (hc_in : cName ∈ p.cellNames) :
    IsOpenCond θ params arityY (p.addCellPairing cName) := by
  intro ℓ H_min hℓ1
  obtain ⟨s, E, tr, asg, hH, hreal⟩ := hp (1 + ℓ) H_min (by omega)
  let cFresh := 1 + max p.maxVar cName
  let cImg := E.sys.actCell tr.P (asg.cellVal cName)
  have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le _)
  have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 (by omega)
  have hPT0_6_s : E.sys.actPos tr.P (tr.cols 0 6) < s := by
    have hsync6 := congrFun (tr.sync 0 (by omega)) 6
    dsimp [RowActionSystem.actCol] at hsync6
    rw [hsync6]
    exact hcol1.entry_lt_s tr.hH6
  have hcImg_elig1 : E.CellEligible tr.H cImg (tr.cols 1) := by
    have h1 := E.cellEligible_covariant tr.P hcol0 hPT0_6_s (hreal.2.2.1 cName hc_in)
    rwa [tr.sync 0 (by omega)] at h1
  let tr1 := tr.advance 1 hℓ1 (Nat.le_refl _)
  let asg1 := asg.extendTo (tr.cols 1 0)
  have hreal1 : RealizesCond E tr1 p asg1 :=
    open_realization_advance E tr 1 hℓ1 (Nat.le_refl _) hreal
  let asg2 := asg1.bindCell cFresh cImg
  have hv2 : asg2.ValidAtTime (tr1.cols 0 0) := by
    refine ⟨fun w => ?_, hreal1.1.2⟩
    dsimp [asg2, NameAssignment.bindCell, tr1, FailingTrial.advance]
    by_cases hw : w = cFresh
    · simp [hw]; exact E.cellEligible_wf hcImg_elig1
    · simp [hw]; exact hreal1.1.1 w
  have hagr : asg1.AgreeBelow asg2 (p.maxVar + 1) := by
    refine ⟨fun w hw => ?_, fun _ _ => rfl⟩
    have hne : w ≠ cFresh := by
      dsimp [cFresh]; have := Nat.le_max_left p.maxVar cName; omega
    dsimp [asg2, NameAssignment.bindCell]
    rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))]
  have hreal2_p : RealizesCond E tr1 p asg2 :=
    realizesCond_agree_below E tr1 p (Nat.lt_succ_self _) hv2 hagr hreal1
  refine ⟨s, E, tr1, asg2, hH, ?_⟩
  obtain ⟨hv_f, hpin_f, hc_f, hl_f, hb_f, hT_f, hCP_f, hLP_f, hRec_f⟩ := hreal2_p
  refine ⟨hv_f, hpin_f, ?_, hl_f, hb_f, hT_f, ?_, hLP_f, hRec_f⟩
  · intro c hc
    dsimp [Condition.addCellPairing] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hc_f c h1
    · simp only [List.mem_singleton] at h2
      subst h2
      dsimp [asg2, NameAssignment.bindCell, tr1, FailingTrial.advance, cFresh]
      simp only [↓reduceIte]
      exact hcImg_elig1
  · intro cp hcp
    dsimp [Condition.addCellPairing] at hcp
    rcases List.mem_append.mp hcp with h1 | h2
    · exact hCP_f cp h1
    · simp only [List.mem_singleton] at h2
      subst h2
      have hne : cName ≠ cFresh := by
        dsimp [cFresh]; have := Nat.le_max_right p.maxVar cName; omega
      dsimp [asg2, NameAssignment.bindCell, asg1, NameAssignment.extendTo, tr1, FailingTrial.advance, cImg, cFresh]
      dsimp [cFresh] at hne
      rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))]
      simp only [↓reduceIte]

/-- **Open Extension Lemma 2b (`open_extend_pairing`, lines 1574–1577)**:
    Any declared label name `xName ∈ p.labelNames` can be paired with a fresh label name
    in an open extension (`P X` at the second column, pairing verified via `(5.4)`). -/
theorem open_extend_pairing
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {p : Condition} (hp : IsOpenCond θ params arityY p)
    {xName : Nat} (hx_in : xName ∈ p.labelNames) :
    IsOpenCond θ params arityY (p.addLabelPairing xName) := by
  intro ℓ H_min hℓ1
  obtain ⟨s, E, tr, asg, hH, hreal⟩ := hp (1 + ℓ) H_min (by omega)
  let xFresh := 1 + max p.maxVar xName
  let X := asg.labelVal xName
  have ⟨htX, hqX⟩ := hreal.2.2.2.1 xName hx_in
  have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 (by omega)
  have hcol2 : IsColumn s tr.H (tr.cols 2) := tr.col_isColumn 2 (by omega)
  have hPT0_0 : E.sys.actPos tr.P (tr.cols 0 0) = tr.cols 1 0 :=
    congrFun (tr.sync 0 (by omega)) 0
  have hPT1_0 : E.sys.actPos tr.P (tr.cols 1 0) = tr.cols 2 0 :=
    congrFun (tr.sync 1 (by omega)) 0
  have hPT0_6_s : E.sys.actPos tr.P (tr.cols 0 6) < s := by
    have hsync6 := congrFun (tr.sync 0 (by omega)) 6
    dsimp [RowActionSystem.actCol] at hsync6
    rw [hsync6]; exact hcol1.entry_lt_s tr.hH6
  let PX := E.slot X (tr.cols 1 0) tr.P
  have hPX_qual1 : E.fullQual tr.H PX (tr.cols 1) := by
    have h1 := E.fullQual_covariant tr.P tr.hH6 htX hPT0_6_s hqX
    rwa [hPT0_0, tr.sync 0 (by omega)] at h1
  let tr1 := tr.advance 1 hℓ1 (Nat.le_refl _)
  let asg1 := asg.extendTo (tr.cols 1 0)
  have hreal1 : RealizesCond E tr1 p asg1 :=
    open_realization_advance E tr 1 hℓ1 (Nat.le_refl _) hreal
  let asg2 := asg1.bindLabel xFresh PX
  have hv2 : asg2.ValidAtTime (tr1.cols 0 0) := by
    refine ⟨hreal1.1.1, fun w => ?_⟩
    dsimp [asg2, NameAssignment.bindLabel, tr1, FailingTrial.advance]
    by_cases hw : w = xFresh
    · simp [hw, PX, E.slot_time]
    · simp [hw]; exact hreal1.1.2 w
  have hagr : asg1.AgreeBelow asg2 (p.maxVar + 1) := by
    refine ⟨fun _ _ => rfl, fun w hw => ?_⟩
    have hne : w ≠ xFresh := by
      dsimp [xFresh]; have := Nat.le_max_left p.maxVar xName; omega
    dsimp [asg2, NameAssignment.bindLabel]
    rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))]
  have hreal2_p : RealizesCond E tr1 p asg2 :=
    realizesCond_agree_below E tr1 p (Nat.lt_succ_self _) hv2 hagr hreal1
  refine ⟨s, E, tr1, asg2, hH, ?_⟩
  obtain ⟨hv_f, hpin_f, hc_f, hl_f, hb_f, hT_f, hCP_f, hLP_f, hRec_f⟩ := hreal2_p
  refine ⟨hv_f, hpin_f, hc_f, ?_, hb_f, hT_f, hCP_f, ?_, hRec_f⟩
  · intro x hx
    dsimp [Condition.addLabelPairing] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hl_f x h1
    · simp only [List.mem_singleton] at h2
      subst h2
      dsimp [asg2, NameAssignment.bindLabel, tr1, FailingTrial.advance, xFresh]
      simp only [↓reduceIte]
      exact ⟨E.slot_time _ _ _, hPX_qual1⟩
  · intro lp hlp
    dsimp [Condition.addLabelPairing] at hlp
    rcases List.mem_append.mp hlp with h1 | h2
    · exact hLP_f lp h1
    · simp only [List.mem_singleton] at h2
      subst h2
      have hne : xName ≠ xFresh := by
        dsimp [xFresh]; have := Nat.le_max_right p.maxVar xName; omega
      have hT0_le_T1 : tr.cols 0 0 ≤ tr.cols 1 0 := tr.col_zero_mono (by omega) (by omega)
      have hT1_le_T2 : tr.cols 1 0 ≤ tr.cols 2 0 := tr.col_zero_mono (by omega) (by omega)
      have hT2_0_s : tr.cols 2 0 < s := hcol2.entry_lt_s (Nat.zero_le tr.H)
      dsimp [asg2, NameAssignment.bindLabel, asg1, NameAssignment.extendTo,
             TrialLevelEnv.extLabel, tr1, FailingTrial.advance, PX, xFresh]
      dsimp [xFresh] at hne
      rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))]
      simp only [↓reduceIte]
      calc
        E.slot (E.slot X (tr.cols 1 0) E.sys.idRow) (tr.cols 2 0) tr.P
          = E.slot X (tr.cols 2 0) (E.sys.comp tr.P E.sys.idRow) :=
            E.slot_comp X (tr.cols 1 0) (tr.cols 2 0) E.sys.idRow tr.P
              (by rw [E.sys.act_id, htX]; exact hT0_le_T1)
              (by rw [hPT1_0]; exact Nat.le_refl _) hT2_0_s
        _ = E.slot X (tr.cols 2 0) (E.sys.comp E.sys.idRow tr.P) := by
            rw [E.sys.comp_id_right, E.sys.comp_id_left]
        _ = E.slot (E.slot X (tr.cols 1 0) tr.P) (tr.cols 2 0) E.sys.idRow :=
            (E.slot_comp X (tr.cols 1 0) (tr.cols 2 0) tr.P E.sys.idRow
              (by rw [htX, hPT0_0]; exact Nat.le_refl _)
              (by rw [E.sys.act_id]; exact hT1_le_T2) hT2_0_s).symm

/-- Record extension (`lines 1578–1584`): adds fresh record label `zFresh`, its cell test
    `Cell(zFresh) = cCell`, and the `RecordReq`. -/
def Condition.RecordReady (p : Condition)
    (cCell dCell hdCell : Nat) (_phi : AuxFormula) (uVar yVar : Nat)
    (pCells pLabels : List Nat) : Prop :=
  uVar ≠ yVar ∧
  cCell ∈ p.cellNames ∧
  dCell ∈ p.cellNames ∧
  hdCell ∈ p.cellNames ∧
  (dCell, hdCell) ∈ p.cellPairings ∧
  CondTest.atomSign true (.cellLt dCell cCell) ∈ p.tests ∧
  CondTest.atomSign true (.cellLt hdCell cCell) ∈ p.tests ∧
  (∀ w : Nat, w ∈ pCells → w ∈ p.cellNames) ∧
  (∀ w : Nat, w ∈ pLabels → w ∈ p.labelNames)

def Condition.addRecord (p : Condition)
    (cCell dCell : Nat) (phi : AuxFormula) (uVar yVar : Nat)
    (pCells pLabels : List Nat) : Condition :=
  let zFresh := 1 + max p.maxVar (max cCell (max dCell (max phi.maxVar
    (max uVar (max yVar (max (pCells.foldl max 0) (pLabels.foldl max 0)))))))
  let req : RecordReq :=
    { zName := zFresh
      cCell := cCell
      dCell := dCell
      phi := phi
      uVar := uVar
      yVar := yVar
      pCells := pCells
      pLabels := pLabels }
  { p with
    labelNames := p.labelNames ++ [zFresh]
    tests := p.tests ++ [.atomSign true (.labelHasCell zFresh cCell)]
    records := p.records ++ [req] }

theorem Condition.subset_addRecord (p : Condition)
    (cCell dCell : Nat) (phi : AuxFormula) (uVar yVar : Nat)
    (pCells pLabels : List Nat) :
    p.Subset (p.addRecord cCell dCell phi uVar yVar pCells pLabels) :=
  ⟨id, fun _ => id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id,
   fun _ h => List.mem_append_left _ h,
   fun _ => id, fun _ => id,
   fun _ h => List.mem_append_left _ h⟩

/-- **Open Extension Lemma 3 (`open_extend_record`, lines 1578–1584)**:
    Whenever `p` is open and `p.RecordReady cCell dCell hdCell phi uVar yVar pCells pLabels` holds,
    `p.addRecord cCell dCell phi uVar yVar pCells pLabels` is open via `Proposition 7.4`! -/
theorem open_extend_record
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {p : Condition} (hp : IsOpenCond θ params arityY p)
    {cCell dCell hdCell : Nat} {phi : AuxFormula} {uVar yVar : Nat}
    {pCells pLabels : List Nat}
    (hready : p.RecordReady cCell dCell hdCell phi uVar yVar pCells pLabels) :
    IsOpenCond θ params arityY (p.addRecord cCell dCell phi uVar yVar pCells pLabels) := by
  obtain ⟨hne, hc_in, hd_in, _, hpair_d, hlt_dc, hlt_hdc, hpC_in, hpL_in⟩ := hready
  intro ℓ H_min hℓ1
  let K := recordQualEdges phi
  have hK2 : 2 ≤ K := recordQualEdges_ge_two phi
  let H_req := max H_min (recordSourceRank phi)
  obtain ⟨s, E, tr, asg, hH_ge, hreal⟩ := hp (K + ℓ) H_req (by omega)
  have hH_min : H_min ≤ tr.H := Nat.le_trans (Nat.le_max_left _ _) hH_ge
  have hrk_phi : recordSourceRank phi ≤ tr.H := Nat.le_trans (Nat.le_max_right _ _) hH_ge
  let zFresh := 1 + max p.maxVar (max cCell (max dCell (max phi.maxVar
    (max uVar (max yVar (max (pCells.foldl max 0) (pLabels.foldl max 0)))))))
  let O := tr.cols 0
  have hPO_eq : E.sys.actCol tr.P O = tr.cols 1 := tr.sync 0 (by omega)
  have hd_elig : E.CellEligible tr.H (asg.cellVal dCell) O := hreal.2.2.1 dCell hd_in
  have hc_elig : E.CellEligible tr.H (asg.cellVal cCell) O := hreal.2.2.1 cCell hc_in
  have hd_lt_c : CellLt (asg.cellVal dCell) (asg.cellVal cCell) :=
    (hreal.2.2.2.2.2.1 _ hlt_dc).2
  have hPd_eq_hd : E.sys.actCell tr.P (asg.cellVal dCell) = asg.cellVal hdCell :=
    hreal.2.2.2.2.2.2.1 _ hpair_d
  have hPd_lt_c : CellLt (E.sys.actCell tr.P (asg.cellVal dCell)) (asg.cellVal cCell) := by
    rw [hPd_eq_hd]; exact (hreal.2.2.2.2.2.1 _ hlt_hdc).2
  let pCList := pCells.map (fun w => (w, asg.cellVal w))
  let pLList := pLabels.map (fun w => (w, asg.labelVal w))
  have hpL_qual : ∀ pr : Nat × E.Label, pr ∈ pLList →
      E.labelTime pr.2 = tr.cols 0 0 ∧ E.fullQual tr.H pr.2 (tr.cols 0) := by
    intro pr hpr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpr
    exact hreal.2.2.2.1 w (hpL_in w hw)
  let lam := E.mkTargetSource phi uVar yVar (tr.cols 0) (tr.cols 1) tr.P pCList pLList
    (asg.cellVal dCell) (asg.cellVal cCell)
  let Z := E.mkRecordLabel lam (tr.cols K 0)
  have hZ_qual : E.fullQual tr.H Z (tr.cols K) :=
    tr.prop74.prop7_4_record_qual phi uVar yVar tr.cols tr.P pCList pLList
      (asg.cellVal dCell) (asg.cellVal cCell) hrk_phi tr.avail0
      (fun i hi => tr.edges i (by omega))
      (fun i hi => tr.sync i (by omega))
      hd_elig hc_elig hd_lt_c hPd_lt_c hpL_qual
  have hcolK : IsColumn s tr.H (tr.cols K) := tr.col_isColumn K (by omega)
  have hUK0_s : tr.cols K 0 < s := hcolK.entry_lt_s (Nat.zero_le tr.H)
  have h1_to_K : E.sys.IsEdge tr.H (tr.cols 1) (tr.cols K) :=
    tr.edge_between (by omega : 1 < K) (by omega)
  have hcut_lt : E.recordCutoff lam < tr.cols K 0 := by
    dsimp [lam]
    rw [E.recordCutoff_target]
    have h8 : 8 ≤ recordSourceRank phi := recordSourceRank_ge_eight phi
    have hle : tr.cols 1 (recordSourceRank phi - 1) ≤ tr.cols 1 tr.H :=
      h1_to_K.1.entry_le_of_le (by omega) (Nat.le_refl tr.H)
    have hgap := h1_to_K.2.2.1
    omega
  have hZ_cell : E.labelCell Z = asg.cellVal cCell :=
    E.mkRecordLabel_cell phi uVar yVar (tr.cols 0) (tr.cols 1) tr.P pCList pLList
      (asg.cellVal dCell) (asg.cellVal cCell) (tr.cols K 0) hcut_lt hUK0_s
  let trK := tr.advance K hℓ1 (Nat.le_refl _)
  let asg1 := asg.extendTo (tr.cols K 0)
  have hreal1 : RealizesCond E trK p asg1 :=
    open_realization_advance E tr K hℓ1 (Nat.le_refl _) hreal
  let asg2 := asg1.bindLabel zFresh Z
  have hv2 : asg2.ValidAtTime (trK.cols 0 0) := by
    refine ⟨hreal1.1.1, fun w => ?_⟩
    dsimp [asg2, NameAssignment.bindLabel, trK, FailingTrial.advance]
    by_cases hw : w = zFresh
    · simp [hw, Z, E.mkRecordLabel_time]
    · simp [hw]; exact hreal1.1.2 w
  have hagr : asg1.AgreeBelow asg2 (p.maxVar + 1) := by
    refine ⟨fun _ _ => rfl, fun w hw => ?_⟩
    have hne : w ≠ zFresh := by
      dsimp [zFresh]; have := Nat.le_max_left p.maxVar
        (max cCell (max dCell (max phi.maxVar (max uVar (max yVar
          (max (pCells.foldl max 0) (pLabels.foldl max 0))))))); omega
    dsimp [asg2, NameAssignment.bindLabel]
    rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne hp))]
  have hreal2_p : RealizesCond E trK p asg2 :=
    realizesCond_agree_below E trK p (Nat.lt_succ_self _) hv2 hagr hreal1
  refine ⟨s, E, trK, asg2, hH_min, ?_⟩
  obtain ⟨hv_f, hpin_f, hc_f, hl_f, hb_f, hT_f, hCP_f, hLP_f, hRec_f⟩ := hreal2_p
  refine ⟨hv_f, hpin_f, hc_f, ?_, hb_f, ?_, hCP_f, hLP_f, ?_⟩
  · intro x hx
    dsimp [Condition.addRecord] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hl_f x h1
    · simp only [List.mem_singleton] at h2
      subst h2
      dsimp [asg2, NameAssignment.bindLabel, trK, FailingTrial.advance, zFresh]
      simp only [↓reduceIte]
      exact ⟨E.mkRecordLabel_time _ _, hZ_qual⟩
  · intro A hA
    dsimp [Condition.addRecord] at hA
    rcases List.mem_append.mp hA with h1 | h2
    · exact hT_f A h1
    · simp only [List.mem_singleton] at h2
      subst h2
      refine ⟨Nat.zero_le _, ?_⟩
      dsimp [EvalCondTest, EvalAtomSign, asg2, NameAssignment.bindLabel, asg1, NameAssignment.extendTo, zFresh]
      simp only [↓reduceIte]
      exact hZ_cell
  · intro r hr
    dsimp [Condition.addRecord] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hRec_f r h1
    · simp only [List.mem_singleton] at h2
      subst h2
      refine ⟨hrk_phi, hne, O, asg.labelVal, tr.avail0,
              by dsimp [trK, FailingTrial.advance]; rw [hPO_eq]; exact tr.edges 0 (by omega),
              by dsimp [trK, FailingTrial.advance]; rw [hPO_eq]; exact h1_to_K,
              hd_elig, hc_elig, hd_lt_c, hPd_lt_c,
              fun w _ => hreal.1.1 w, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨htw, hqw⟩ := hreal.2.2.2.1 w (hpL_in w hw)
        have hne_w : w ≠ zFresh := by
          have h1 : pLabels.foldl max 0 ≤ zFresh - 1 := by
            dsimp [zFresh]
            have a1 := Nat.le_max_right p.maxVar
              (max cCell (max dCell (max phi.maxVar (max uVar (max yVar
                (max (pCells.foldl max 0) (pLabels.foldl max 0)))))))
            have a2 := Nat.le_max_right cCell
              (max dCell (max phi.maxVar (max uVar (max yVar
                (max (pCells.foldl max 0) (pLabels.foldl max 0))))))
            have a3 := Nat.le_max_right dCell
              (max phi.maxVar (max uVar (max yVar
                (max (pCells.foldl max 0) (pLabels.foldl max 0)))))
            have a4 := Nat.le_max_right phi.maxVar
              (max uVar (max yVar (max (pCells.foldl max 0) (pLabels.foldl max 0))))
            have a5 := Nat.le_max_right uVar
              (max yVar (max (pCells.foldl max 0) (pLabels.foldl max 0)))
            have a6 := Nat.le_max_right yVar
              (max (pCells.foldl max 0) (pLabels.foldl max 0))
            have a7 := Nat.le_max_right (pCells.foldl max 0) (pLabels.foldl max 0)
            omega
          have := ((foldl_max_le_iff pLabels 0 (zFresh - 1)).mp h1).2 w hw
          omega
        refine ⟨htw, hqw, ?_⟩
        dsimp [asg2, NameAssignment.bindLabel, asg1, NameAssignment.extendTo, trK, FailingTrial.advance, zFresh]
        dsimp [zFresh] at hne_w
        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hne_w hp))]
      · dsimp [asg2, NameAssignment.bindLabel, asg1, NameAssignment.extendTo, trK, FailingTrial.advance, zFresh, Z, lam, pCList, pLList]
        simp only [↓reduceIte]
        rw [hPO_eq]
      · dsimp [asg2, NameAssignment.bindLabel, trK, FailingTrial.advance, zFresh]
        simp only [↓reduceIte]
        exact hZ_qual

/-!
### 7.2 Constructive Diagonal Enumeration of All Requests & Greedy Stage History
(`lines 1586–1597`)
-/

def nextDiag : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

def unpairDiag : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => nextDiag (unpairDiag n)

theorem unpairDiag_sum_le : ∀ n : Nat, (unpairDiag n).1 + (unpairDiag n).2 ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := unpairDiag_sum_le k
    dsimp [unpairDiag]
    rcases h : unpairDiag k with ⟨a, b⟩
    rw [h] at ih
    cases a with
    | zero => dsimp [nextDiag] at ih ⊢; omega
    | succ a' => dsimp [nextDiag] at ih ⊢; omega

theorem unpairDiag_fst_le (m : Nat) : (unpairDiag m).1 ≤ m := by
  have := unpairDiag_sum_le m; omega

theorem unpairDiag_snd_le (m : Nat) : (unpairDiag m).2 ≤ m := by
  have := unpairDiag_sum_le m; omega

theorem unpairDiag_surj (a b : Nat) : ∃ n : Nat, unpairDiag n = (a, b) := by
  suffices h : ∀ s : Nat, ∀ x y : Nat, x + y = s → ∃ n : Nat, unpairDiag n = (x, y) from
    h (a + b) a b rfl
  intro s
  induction s with
  | zero =>
    intro x y hxy
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    exact ⟨0, rfl⟩
  | succ k ihs =>
    intro x y hxy
    induction y generalizing x with
    | zero =>
      have hx : x = k + 1 := by omega
      subst hx
      obtain ⟨n, hn⟩ := ihs 0 k (by omega)
      exact ⟨n + 1, by dsimp [unpairDiag]; rw [hn]; rfl⟩
    | succ y' ihy =>
      obtain ⟨n, hn⟩ := ihy (x + 1) (by omega)
      exact ⟨n + 1, by dsimp [unpairDiag]; rw [hn]; rfl⟩

theorem unpairDiag_infinitely_often (target n₀ : Nat) :
    ∃ N : Nat, n₀ ≤ N ∧ (unpairDiag N).2 = target := by
  obtain ⟨N, hN⟩ := unpairDiag_surj n₀ target
  have hsum := unpairDiag_sum_le N
  rw [hN] at hsum
  exact ⟨N, by omega, by rw [hN]⟩

def decodeList {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | m + 1 => f (unpairDiag m).1 :: decodeList f (unpairDiag m).2
termination_by n => n
decreasing_by
  have := unpairDiag_snd_le m; omega

theorem decodeList_surj {α : Type} {f : Nat → α} (hf : ∀ x : α, ∃ i : Nat, f i = x) :
    ∀ L : List α, ∃ n : Nat, decodeList f n = L
  | [] => ⟨0, by rw [decodeList]⟩
  | hd :: tl => by
    obtain ⟨i, hi⟩ := hf hd
    obtain ⟨j, hj⟩ := decodeList_surj hf tl
    obtain ⟨m, hm⟩ := unpairDiag_surj i j
    refine ⟨m + 1, ?_⟩
    conv => lhs; unfold decodeList
    rw [hm]
    dsimp
    rw [hi, hj]

def decodeParamSort (n : Nat) : ParamSort :=
  if n % 3 = 0 then .cellSort
  else if n % 3 = 1 then .labelSort
  else .bottomSort

theorem decodeParamSort_surj : ∀ s : ParamSort, ∃ n : Nat, decodeParamSort n = s
  | .cellSort => ⟨0, rfl⟩
  | .labelSort => ⟨1, rfl⟩
  | .bottomSort => ⟨2, rfl⟩

def decodeBinding (n : Nat) : Nat × ParamSort :=
  ((unpairDiag n).1, decodeParamSort (unpairDiag n).2)

theorem decodeBinding_surj (b : Nat × ParamSort) : ∃ n : Nat, decodeBinding n = b := by
  rcases b with ⟨v, s⟩
  obtain ⟨j, hj⟩ := decodeParamSort_surj s
  obtain ⟨n, hn⟩ := unpairDiag_surj v j
  exact ⟨n, by dsimp [decodeBinding]; rw [hn, hj]⟩

def decodeBoundedTerm : Nat → BoundedTerm
  | 0 => .zero
  | m + 1 =>
    if m % 5 = 0 then .var (m / 5)
    else if m % 5 = 1 then .succ (decodeBoundedTerm (m / 5))
    else if m % 5 = 2 then
      .add (decodeBoundedTerm (unpairDiag (m / 5)).1) (decodeBoundedTerm (unpairDiag (m / 5)).2)
    else if m % 5 = 3 then
      .mul (decodeBoundedTerm (unpairDiag (m / 5)).1) (decodeBoundedTerm (unpairDiag (m / 5)).2)
    else
      .exp (decodeBoundedTerm (unpairDiag (m / 5)).1) (decodeBoundedTerm (unpairDiag (m / 5)).2)
termination_by n => n
decreasing_by
  all_goals
    have h1 := unpairDiag_fst_le (m / 5)
    have h2 := unpairDiag_snd_le (m / 5)
    omega

theorem decodeBoundedTerm_surj : ∀ t : BoundedTerm, ∃ n : Nat, decodeBoundedTerm n = t
  | .zero => ⟨0, by rw [decodeBoundedTerm]⟩
  | .var a => ⟨5 * a + 1, by
    conv => lhs; unfold decodeBoundedTerm
    have ht : 5 * a % 5 = 0 := by omega
    have hd : 5 * a / 5 = a := by omega
    rw [ht, hd]; simp⟩
  | .succ t => by
    obtain ⟨a, ha⟩ := decodeBoundedTerm_surj t
    refine ⟨(5 * a + 1) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedTerm
    have ht : (5 * a + 1) % 5 = 1 := by omega
    have hd : (5 * a + 1) / 5 = a := by omega
    rw [ht, hd]; simp [ha]
  | .add t₁ t₂ => by
    obtain ⟨i₁, h₁⟩ := decodeBoundedTerm_surj t₁
    obtain ⟨i₂, h₂⟩ := decodeBoundedTerm_surj t₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i₁ i₂
    refine ⟨(5 * a + 2) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedTerm
    have ht : (5 * a + 2) % 5 = 2 := by omega
    have hd : (5 * a + 2) / 5 = a := by omega
    rw [ht, hd, ha]; simp [h₁, h₂]
  | .mul t₁ t₂ => by
    obtain ⟨i₁, h₁⟩ := decodeBoundedTerm_surj t₁
    obtain ⟨i₂, h₂⟩ := decodeBoundedTerm_surj t₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i₁ i₂
    refine ⟨(5 * a + 3) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedTerm
    have ht : (5 * a + 3) % 5 = 3 := by omega
    have hd : (5 * a + 3) / 5 = a := by omega
    rw [ht, hd, ha]; simp [h₁, h₂]
  | .exp t₁ t₂ => by
    obtain ⟨i₁, h₁⟩ := decodeBoundedTerm_surj t₁
    obtain ⟨i₂, h₂⟩ := decodeBoundedTerm_surj t₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i₁ i₂
    refine ⟨(5 * a + 4) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedTerm
    have ht : (5 * a + 4) % 5 = 4 := by omega
    have hd : (5 * a + 4) / 5 = a := by omega
    rw [ht, hd, ha]; simp [h₁, h₂]

def decodeBoundedCode : Nat → BoundedArithCode
  | 0 => .eq .zero .zero
  | m + 1 =>
    if m % 5 = 0 then
      .eq (decodeBoundedTerm (unpairDiag (m / 5)).1) (decodeBoundedTerm (unpairDiag (m / 5)).2)
    else if m % 5 = 1 then
      .lt (decodeBoundedTerm (unpairDiag (m / 5)).1) (decodeBoundedTerm (unpairDiag (m / 5)).2)
    else if m % 5 = 2 then
      .neg (decodeBoundedCode (m / 5))
    else if m % 5 = 3 then
      .conj (decodeBoundedCode (unpairDiag (m / 5)).1) (decodeBoundedCode (unpairDiag (m / 5)).2)
    else
      .bEx (unpairDiag (unpairDiag (m / 5)).1).1
        (decodeBoundedTerm (unpairDiag (unpairDiag (m / 5)).1).2)
        (decodeBoundedCode (unpairDiag (m / 5)).2)
termination_by n => n
decreasing_by
  all_goals
    have h1 := unpairDiag_fst_le (m / 5)
    have h2 := unpairDiag_snd_le (m / 5)
    omega

theorem decodeBoundedCode_surj : ∀ c : BoundedArithCode, ∃ n : Nat, decodeBoundedCode n = c
  | .eq t₁ t₂ => by
    obtain ⟨i₁, h₁⟩ := decodeBoundedTerm_surj t₁
    obtain ⟨i₂, h₂⟩ := decodeBoundedTerm_surj t₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i₁ i₂
    refine ⟨5 * a + 1, ?_⟩
    conv => lhs; unfold decodeBoundedCode
    have ht : 5 * a % 5 = 0 := by omega
    have hd : 5 * a / 5 = a := by omega
    rw [ht, hd, ha]; simp [h₁, h₂]
  | .lt t₁ t₂ => by
    obtain ⟨i₁, h₁⟩ := decodeBoundedTerm_surj t₁
    obtain ⟨i₂, h₂⟩ := decodeBoundedTerm_surj t₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i₁ i₂
    refine ⟨(5 * a + 1) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedCode
    have ht : (5 * a + 1) % 5 = 1 := by omega
    have hd : (5 * a + 1) / 5 = a := by omega
    rw [ht, hd, ha]; simp [h₁, h₂]
  | .neg δ => by
    obtain ⟨a, ha⟩ := decodeBoundedCode_surj δ
    refine ⟨(5 * a + 2) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedCode
    have ht : (5 * a + 2) % 5 = 2 := by omega
    have hd : (5 * a + 2) / 5 = a := by omega
    rw [ht, hd]; simp [ha]
  | .conj δ₁ δ₂ => by
    obtain ⟨i₁, h₁⟩ := decodeBoundedCode_surj δ₁
    obtain ⟨i₂, h₂⟩ := decodeBoundedCode_surj δ₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i₁ i₂
    refine ⟨(5 * a + 3) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedCode
    have ht : (5 * a + 3) % 5 = 3 := by omega
    have hd : (5 * a + 3) / 5 = a := by omega
    rw [ht, hd, ha]; simp [h₁, h₂]
  | .bEx v bnd ψ => by
    obtain ⟨ib, hb⟩ := decodeBoundedTerm_surj bnd
    obtain ⟨iψ, hψ⟩ := decodeBoundedCode_surj ψ
    obtain ⟨p1, hp1⟩ := unpairDiag_surj v ib
    obtain ⟨a, ha⟩ := unpairDiag_surj p1 iψ
    refine ⟨(5 * a + 4) + 1, ?_⟩
    conv => lhs; unfold decodeBoundedCode
    have ht : (5 * a + 4) % 5 = 4 := by omega
    have hd : (5 * a + 4) / 5 = a := by omega
    rw [ht, hd, ha]; dsimp; rw [hp1]; simp [hb, hψ]

def decodeAuxAtom (n : Nat) : AuxAtom :=
  if n % 14 = 0 then .cellEq (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 1 then .cellLt (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 2 then .cellIsBottom (n / 14)
  else if n % 14 = 3 then .labelHasCell (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 4 then .labelCellLt (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 5 then
    .readAtom (unpairDiag (n / 14)).1 (unpairDiag (unpairDiag (n / 14)).2).1 (unpairDiag (unpairDiag (n / 14)).2).2
  else if n % 14 = 6 then .numEq (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 7 then .numLt (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 8 then .isZero (n / 14)
  else if n % 14 = 9 then .succAtom (unpairDiag (n / 14)).1 (unpairDiag (n / 14)).2
  else if n % 14 = 10 then
    .addAtom (unpairDiag (n / 14)).1 (unpairDiag (unpairDiag (n / 14)).2).1 (unpairDiag (unpairDiag (n / 14)).2).2
  else if n % 14 = 11 then
    .mulAtom (unpairDiag (n / 14)).1 (unpairDiag (unpairDiag (n / 14)).2).1 (unpairDiag (unpairDiag (n / 14)).2).2
  else if n % 14 = 12 then
    .expAtom (unpairDiag (n / 14)).1 (unpairDiag (unpairDiag (n / 14)).2).1 (unpairDiag (unpairDiag (n / 14)).2).2
  else
    .boundedPred (decodeBoundedCode (unpairDiag (n / 14)).1) (decodeList id (unpairDiag (n / 14)).2)

theorem decodeAuxAtom_surj (at_ : AuxAtom) : ∃ n : Nat, decodeAuxAtom n = at_ := by
  cases at_ with
  | cellEq x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 0, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 0) % 14 = 0 := by omega
    have h2 : (14 * a + 0) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | cellLt x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 1, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 1) % 14 = 1 := by omega
    have h2 : (14 * a + 1) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | cellIsBottom a =>
    refine ⟨14 * a + 2, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 2) % 14 = 2 := by omega
    have h2 : (14 * a + 2) / 14 = a := by omega
    rw [h1, h2]; simp
  | labelHasCell x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 3, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 3) % 14 = 3 := by omega
    have h2 : (14 * a + 3) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | labelCellLt x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 4, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 4) % 14 = 4 := by omega
    have h2 : (14 * a + 4) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | readAtom x y z =>
    obtain ⟨p2, hp2⟩ := unpairDiag_surj y z
    obtain ⟨a, ha⟩ := unpairDiag_surj x p2
    refine ⟨14 * a + 5, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 5) % 14 = 5 := by omega
    have h2 : (14 * a + 5) / 14 = a := by omega
    rw [h1, h2, ha]; dsimp; rw [hp2]
  | numEq x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 6, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 6) % 14 = 6 := by omega
    have h2 : (14 * a + 6) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | numLt x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 7, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 7) % 14 = 7 := by omega
    have h2 : (14 * a + 7) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | isZero a =>
    refine ⟨14 * a + 8, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 8) % 14 = 8 := by omega
    have h2 : (14 * a + 8) / 14 = a := by omega
    rw [h1, h2]; simp
  | succAtom x y =>
    obtain ⟨a, ha⟩ := unpairDiag_surj x y
    refine ⟨14 * a + 9, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 9) % 14 = 9 := by omega
    have h2 : (14 * a + 9) / 14 = a := by omega
    rw [h1, h2, ha]; simp
  | addAtom x y z =>
    obtain ⟨p2, hp2⟩ := unpairDiag_surj y z
    obtain ⟨a, ha⟩ := unpairDiag_surj x p2
    refine ⟨14 * a + 10, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 10) % 14 = 10 := by omega
    have h2 : (14 * a + 10) / 14 = a := by omega
    rw [h1, h2, ha]; dsimp; rw [hp2]
  | mulAtom x y z =>
    obtain ⟨p2, hp2⟩ := unpairDiag_surj y z
    obtain ⟨a, ha⟩ := unpairDiag_surj x p2
    refine ⟨14 * a + 11, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 11) % 14 = 11 := by omega
    have h2 : (14 * a + 11) / 14 = a := by omega
    rw [h1, h2, ha]; dsimp; rw [hp2]
  | expAtom x y z =>
    obtain ⟨p2, hp2⟩ := unpairDiag_surj y z
    obtain ⟨a, ha⟩ := unpairDiag_surj x p2
    refine ⟨14 * a + 12, ?_⟩
    unfold decodeAuxAtom
    have h1 : (14 * a + 12) % 14 = 12 := by omega
    have h2 : (14 * a + 12) / 14 = a := by omega
    rw [h1, h2, ha]; dsimp; rw [hp2]
  | boundedPred δ args =>
    obtain ⟨i1, h1⟩ := decodeBoundedCode_surj δ
    obtain ⟨i2, h2⟩ := decodeList_surj (f := id) (fun x => ⟨x, rfl⟩) args
    obtain ⟨a, ha⟩ := unpairDiag_surj i1 i2
    refine ⟨14 * a + 13, ?_⟩
    unfold decodeAuxAtom
    have ht : (14 * a + 13) % 14 = 13 := by omega
    have hd : (14 * a + 13) / 14 = a := by omega
    rw [ht, hd, ha]; simp [h1, h2]

def decodeAuxFormula : Nat → AuxFormula
  | 0 => .atom (.isZero 0)
  | m + 1 =>
    if m % 6 = 0 then .atom (decodeAuxAtom (m / 6))
    else if m % 6 = 1 then .neg (decodeAuxFormula (m / 6))
    else if m % 6 = 2 then
      .conj (decodeAuxFormula (unpairDiag (m / 6)).1) (decodeAuxFormula (unpairDiag (m / 6)).2)
    else if m % 6 = 3 then
      .exCell (unpairDiag (m / 6)).1 (decodeAuxFormula (unpairDiag (m / 6)).2)
    else if m % 6 = 4 then
      .exLabel (unpairDiag (m / 6)).1 (decodeAuxFormula (unpairDiag (m / 6)).2)
    else
      .exNum (unpairDiag (m / 6)).1 (decodeAuxFormula (unpairDiag (m / 6)).2)
termination_by n => n
decreasing_by
  all_goals
    have h1 := unpairDiag_fst_le (m / 6)
    have h2 := unpairDiag_snd_le (m / 6)
    omega

theorem decodeAuxFormula_surj : ∀ φ : AuxFormula, ∃ n : Nat, decodeAuxFormula n = φ
  | .atom at_ => by
    obtain ⟨a, ha⟩ := decodeAuxAtom_surj at_
    refine ⟨6 * a + 1, ?_⟩
    conv => lhs; unfold decodeAuxFormula
    have ht : 6 * a % 6 = 0 := by omega
    have hd : 6 * a / 6 = a := by omega
    rw [ht, hd]; simp [ha]
  | .neg ψ => by
    obtain ⟨a, ha⟩ := decodeAuxFormula_surj ψ
    refine ⟨(6 * a + 1) + 1, ?_⟩
    conv => lhs; unfold decodeAuxFormula
    have ht : (6 * a + 1) % 6 = 1 := by omega
    have hd : (6 * a + 1) / 6 = a := by omega
    rw [ht, hd]; simp [ha]
  | .conj ψ₁ ψ₂ => by
    obtain ⟨i1, h1⟩ := decodeAuxFormula_surj ψ₁
    obtain ⟨i2, h2⟩ := decodeAuxFormula_surj ψ₂
    obtain ⟨a, ha⟩ := unpairDiag_surj i1 i2
    refine ⟨(6 * a + 2) + 1, ?_⟩
    conv => lhs; unfold decodeAuxFormula
    have ht : (6 * a + 2) % 6 = 2 := by omega
    have hd : (6 * a + 2) / 6 = a := by omega
    rw [ht, hd, ha]; simp [h1, h2]
  | .exCell v ψ => by
    obtain ⟨i2, h2⟩ := decodeAuxFormula_surj ψ
    obtain ⟨a, ha⟩ := unpairDiag_surj v i2
    refine ⟨(6 * a + 3) + 1, ?_⟩
    conv => lhs; unfold decodeAuxFormula
    have ht : (6 * a + 3) % 6 = 3 := by omega
    have hd : (6 * a + 3) / 6 = a := by omega
    rw [ht, hd, ha]; simp [h2]
  | .exLabel v ψ => by
    obtain ⟨i2, h2⟩ := decodeAuxFormula_surj ψ
    obtain ⟨a, ha⟩ := unpairDiag_surj v i2
    refine ⟨(6 * a + 4) + 1, ?_⟩
    conv => lhs; unfold decodeAuxFormula
    have ht : (6 * a + 4) % 6 = 4 := by omega
    have hd : (6 * a + 4) / 6 = a := by omega
    rw [ht, hd, ha]; simp [h2]
  | .exNum v ψ => by
    obtain ⟨i2, h2⟩ := decodeAuxFormula_surj ψ
    obtain ⟨a, ha⟩ := unpairDiag_surj v i2
    refine ⟨(6 * a + 5) + 1, ?_⟩
    conv => lhs; unfold decodeAuxFormula
    have ht : (6 * a + 5) % 6 = 5 := by omega
    have hd : (6 * a + 5) / 6 = a := by omega
    rw [ht, hd, ha]; simp [h2]

mutual
def decodeCondTest : Nat → CondTest
  | 0 => .atomSign true (.isZero 0)
  | m + 1 =>
    if m % 3 = 0 then .atomSign true (decodeAuxAtom (m / 3))
    else if m % 3 = 1 then .atomSign false (decodeAuxAtom (m / 3))
    else
      .command (decodeList decodeBinding (unpairDiag (m / 3)).1)
        (decodeCondTestList (unpairDiag (m / 3)).2)
termination_by n => 2 * n + 1
decreasing_by
  have := unpairDiag_snd_le (m / 3); omega

def decodeCondTestList : Nat → List CondTest
  | 0 => []
  | m + 1 => decodeCondTest (unpairDiag m).1 :: decodeCondTestList (unpairDiag m).2
termination_by n => 2 * n
decreasing_by
  all_goals
    have h1 := unpairDiag_fst_le m
    have h2 := unpairDiag_snd_le m
    omega
end

theorem decodeCondTest_zero : decodeCondTest 0 = .atomSign true (.isZero 0) := by
  rw [decodeCondTest]

theorem decodeCondTest_succ (m : Nat) :
    decodeCondTest (m + 1) =
      (if m % 3 = 0 then .atomSign true (decodeAuxAtom (m / 3))
       else if m % 3 = 1 then .atomSign false (decodeAuxAtom (m / 3))
       else .command (decodeList decodeBinding (unpairDiag (m / 3)).1)
         (decodeCondTestList (unpairDiag (m / 3)).2)) := by
  rw [decodeCondTest]

theorem decodeCondTestList_zero : decodeCondTestList 0 = [] := by
  rw [decodeCondTestList]

theorem decodeCondTestList_succ (m : Nat) :
    decodeCondTestList (m + 1) =
      decodeCondTest (unpairDiag m).1 :: decodeCondTestList (unpairDiag m).2 := by
  rw [decodeCondTestList]

theorem decodeCondTest_surj : ∀ A : CondTest, ∃ n : Nat, decodeCondTest n = A := by
  intro A
  refine @WellFounded.induction CondTest _ (measure (sizeOf : CondTest → Nat)).wf
    (fun A => ∃ n : Nat, decodeCondTest n = A) A ?_
  intro A ih
  cases A with
  | atomSign sign at_ =>
    obtain ⟨a, ha⟩ := decodeAuxAtom_surj at_
    cases sign
    · refine ⟨(3 * a + 1) + 1, ?_⟩
      rw [decodeCondTest_succ]
      have ht : (3 * a + 1) % 3 = 1 := by omega
      have hd : (3 * a + 1) / 3 = a := by omega
      rw [ht, hd]; simp [ha]
    · refine ⟨3 * a + 1, ?_⟩
      rw [decodeCondTest_succ]
      have ht : 3 * a % 3 = 0 := by omega
      have hd : 3 * a / 3 = a := by omega
      rw [ht, hd]; simp [ha]
  | command bindings Δ =>
    obtain ⟨ib, hb⟩ := decodeList_surj decodeBinding_surj bindings
    have hΔ_surj : ∀ (L : List CondTest),
        (∀ B : CondTest, B ∈ L → sizeOf B < sizeOf (CondTest.command bindings Δ)) →
        ∃ j : Nat, decodeCondTestList j = L := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, decodeCondTestList_zero⟩
      | cons B rest ihL =>
        intro hm
        obtain ⟨i1, h1⟩ := ih B (hm B (List.mem_cons_self ..))
        obtain ⟨i2, h2⟩ := ihL (fun B' hB' => hm B' (List.mem_cons_of_mem B hB'))
        obtain ⟨m, hm_eq⟩ := unpairDiag_surj i1 i2
        refine ⟨m + 1, ?_⟩
        rw [decodeCondTestList_succ, hm_eq]
        dsimp
        rw [h1, h2]
    obtain ⟨iΔ, hΔ⟩ := hΔ_surj Δ (fun B hB => by
      have := List.sizeOf_lt_of_mem hB
      simp only [CondTest.command.sizeOf_spec]; omega)
    obtain ⟨a, ha⟩ := unpairDiag_surj ib iΔ
    refine ⟨(3 * a + 2) + 1, ?_⟩
    rw [decodeCondTest_succ]
    have ht : (3 * a + 2) % 3 = 2 := by omega
    have hd : (3 * a + 2) / 3 = a := by omega
    rw [ht, hd, ha]; simp [hb, hΔ]

theorem decodeCondTestList_surj (L : List CondTest) : ∃ n : Nat, decodeCondTestList n = L := by
  induction L with
  | nil => exact ⟨0, decodeCondTestList_zero⟩
  | cons B rest ih =>
    obtain ⟨i1, h1⟩ := decodeCondTest_surj B
    obtain ⟨i2, h2⟩ := ih
    obtain ⟨m, hm⟩ := unpairDiag_surj i1 i2
    refine ⟨m + 1, ?_⟩
    rw [decodeCondTestList_succ, hm]
    dsimp
    rw [h1, h2]

/-- Requests processed during the stage-by-stage completion (`lines 1560–1596`). -/
inductive Request where
  | decideCommand : List (Nat × ParamSort) → List CondTest → Request
  | pairCell : Nat → Request
  | pairLabel : Nat → Request
  | makeRecord : Nat → Nat → Nat → AuxFormula → Nat → Nat → List Nat → List Nat → Request

def decodeRequest (n : Nat) : Request :=
  if n % 4 = 0 then
    .decideCommand (decodeList decodeBinding (unpairDiag (n / 4)).1)
      (decodeCondTestList (unpairDiag (n / 4)).2)
  else if n % 4 = 1 then .pairCell (n / 4)
  else if n % 4 = 2 then .pairLabel (n / 4)
  else
    let p1 := unpairDiag (n / 4)
    let p2 := unpairDiag p1.2
    let p3 := unpairDiag p2.2
    let p4 := unpairDiag p3.2
    let p5 := unpairDiag p4.2
    let p6 := unpairDiag p5.2
    let p7 := unpairDiag p6.2
    .makeRecord p1.1 p2.1 p3.1 (decodeAuxFormula p4.1) p5.1 p6.1
      (decodeList id p7.1) (decodeList id p7.2)

theorem decodeRequest_surj (req : Request) : ∃ n : Nat, decodeRequest n = req := by
  cases req with
  | decideCommand bindings Δ =>
    obtain ⟨i1, h1⟩ := decodeList_surj decodeBinding_surj bindings
    obtain ⟨i2, h2⟩ := decodeCondTestList_surj Δ
    obtain ⟨a, ha⟩ := unpairDiag_surj i1 i2
    refine ⟨4 * a + 0, ?_⟩
    unfold decodeRequest
    have ht : (4 * a + 0) % 4 = 0 := by omega
    have hd : (4 * a + 0) / 4 = a := by omega
    rw [ht, hd, ha]; simp [h1, h2]
  | pairCell c =>
    refine ⟨4 * c + 1, ?_⟩
    unfold decodeRequest
    have ht : (4 * c + 1) % 4 = 1 := by omega
    have hd : (4 * c + 1) / 4 = c := by omega
    rw [ht, hd]; simp
  | pairLabel x =>
    refine ⟨4 * x + 2, ?_⟩
    unfold decodeRequest
    have ht : (4 * x + 2) % 4 = 2 := by omega
    have hd : (4 * x + 2) / 4 = x := by omega
    rw [ht, hd]; simp
  | makeRecord cCell dCell hdCell phi uVar yVar pCells pLabels =>
    obtain ⟨iPhi, hPhi⟩ := decodeAuxFormula_surj phi
    obtain ⟨iPC, hPC⟩ := decodeList_surj (f := id) (fun x => ⟨x, rfl⟩) pCells
    obtain ⟨iPL, hPL⟩ := decodeList_surj (f := id) (fun x => ⟨x, rfl⟩) pLabels
    obtain ⟨n7, hn7⟩ := unpairDiag_surj iPC iPL
    obtain ⟨n6, hn6⟩ := unpairDiag_surj yVar n7
    obtain ⟨n5, hn5⟩ := unpairDiag_surj uVar n6
    obtain ⟨n4, hn4⟩ := unpairDiag_surj iPhi n5
    obtain ⟨n3, hn3⟩ := unpairDiag_surj hdCell n4
    obtain ⟨n2, hn2⟩ := unpairDiag_surj dCell n3
    obtain ⟨a, ha⟩ := unpairDiag_surj cCell n2
    refine ⟨4 * a + 3, ?_⟩
    unfold decodeRequest
    have ht : (4 * a + 3) % 4 = 3 := by omega
    have hd : (4 * a + 3) / 4 = a := by omega
    rw [ht, hd]
    dsimp
    rw [ha]; dsimp
    rw [hn2]; dsimp
    rw [hn3]; dsimp
    rw [hn4]; dsimp
    rw [hn5]; dsimp
    rw [hn6]; dsimp
    rw [hn7]; dsimp
    rw [hPhi, hPC, hPL]

/-- Single greedy request step (`lines 1587–1596`): meets each ready request by an open extension! -/
noncomputable def processRequest
    (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (p : Condition) (req : Request) : Condition :=
  match req with
  | .decideCommand bindings Δ =>
    letI := Classical.propDecidable
      (IsOpenCond θ params arityY (p.addCommandWitness bindings Δ))
    if IsOpenCond θ params arityY (p.addCommandWitness bindings Δ) then
      p.addCommandWitness bindings Δ
    else
      p.addTest (.command bindings Δ)
  | .pairCell cName =>
    if cName ∈ p.cellNames then p.addCellPairing cName else p
  | .pairLabel xName =>
    if xName ∈ p.labelNames then p.addLabelPairing xName else p
  | .makeRecord cCell dCell hdCell phi uVar yVar pCells pLabels =>
    letI := Classical.propDecidable
      (p.RecordReady cCell dCell hdCell phi uVar yVar pCells pLabels)
    if p.RecordReady cCell dCell hdCell phi uVar yVar pCells pLabels then
      p.addRecord cCell dCell phi uVar yVar pCells pLabels
    else
      p

theorem processRequest_subset (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (p : Condition) (req : Request) :
    p.Subset (processRequest θ params arityY p req) := by
  cases req with
  | decideCommand bindings Δ =>
    dsimp only [processRequest]; split
    · exact p.subset_addCommandWitness bindings Δ
    · exact p.subset_addTest (.command bindings Δ)
  | pairCell cName =>
    dsimp only [processRequest]; split
    · exact p.subset_addCellPairing cName
    · exact Condition.Subset.refl p
  | pairLabel xName =>
    dsimp only [processRequest]; split
    · exact p.subset_addLabelPairing xName
    · exact Condition.Subset.refl p
  | makeRecord cCell dCell hdCell phi uVar yVar pCells pLabels =>
    dsimp only [processRequest]; split
    · exact p.subset_addRecord cCell dCell phi uVar yVar pCells pLabels
    · exact Condition.Subset.refl p

theorem processRequest_isOpen {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {p : Condition} (hp : IsOpenCond θ params arityY p) (req : Request) :
    IsOpenCond θ params arityY (processRequest θ params arityY p req) := by
  cases req with
  | decideCommand bindings Δ =>
    dsimp only [processRequest]; split
    · next hwit => exact hwit
    · next hnowit =>
      rcases open_extend_command_dichotomy hp bindings Δ with hw | hcmd
      · exact False.elim (hnowit hw)
      · exact hcmd
  | pairCell cName =>
    dsimp only [processRequest]; split
    · next hcin => exact open_extend_cell_pairing hp hcin
    · exact hp
  | pairLabel xName =>
    dsimp only [processRequest]; split
    · next hxin => exact open_extend_pairing hp hxin
    · exact hp
  | makeRecord cCell dCell hdCell phi uVar yVar pCells pLabels =>
    dsimp only [processRequest]; split
    · next hready => exact open_extend_record hp hready
    · exact hp

/-- Stage-by-stage greedy completion history `stageCond` (`lines 1587–1597`), inspecting every
    request infinitely often via `(unpairDiag step).2`. -/
noncomputable def stageCond
    (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) : Nat → Condition
  | 0 => initCondition
  | step + 1 =>
    processRequest θ params arityY (stageCond θ params arityY step)
      (decodeRequest (unpairDiag step).2)

theorem stageCond_mono (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    ∀ {m n : Nat}, m ≤ n → (stageCond θ params arityY m).Subset (stageCond θ params arityY n) := by
  intro m n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact Condition.Subset.refl _
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact Condition.Subset.refl _
    · exact Condition.Subset.trans (ih (by omega))
        (processRequest_subset θ params arityY (stageCond θ params arityY k) _)

theorem stageCond_isOpen {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    ∀ step : Nat, IsOpenCond θ params arityY (stageCond θ params arityY step)
  | 0 => initCondition_isOpen hsupply
  | k + 1 => processRequest_isOpen (stageCond_isOpen hsupply k) _

/-!
### 7.3 Selected Requirements (`\Vdash`), Common Realization & Decision Equivalence `(8.2)`
(`lines 1598–1626`)
-/

def SelectedCellName (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (c : Nat) : Prop :=
  ∃ st : Nat, c ∈ (stageCond θ params arityY st).cellNames

def SelectedLabelName (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (x : Nat) : Prop :=
  ∃ st : Nat, x ∈ (stageCond θ params arityY st).labelNames

def SelectedBottomName (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (b : Nat) : Prop :=
  ∃ st : Nat, b ∈ (stageCond θ params arityY st).bottomNames

def SelectedTest (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (A : CondTest) : Prop :=
  ∃ st : Nat, A ∈ (stageCond θ params arityY st).tests

def SelectedCellPairing (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (c c' : Nat) : Prop :=
  ∃ st : Nat, (c, c') ∈ (stageCond θ params arityY st).cellPairings

def SelectedLabelPairing (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (x x' : Nat) : Prop :=
  ∃ st : Nat, (x, x') ∈ (stageCond θ params arityY st).labelPairings

def SelectedRecord (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (r : RecordReq) : Prop :=
  ∃ st : Nat, r ∈ (stageCond θ params arityY st).records

theorem allocFreshNames_bots_sub_labels :
    ∀ (bs : List (Nat × ParamSort)) (nv w : Nat),
      w ∈ (allocFreshNames nv bs).2.2.2 → w ∈ (allocFreshNames nv bs).2.2.1
  | [], _, _, h => by cases h
  | (_, .cellSort) :: rest, nv, w, h => allocFreshNames_bots_sub_labels rest (nv + 1) w h
  | (_, .labelSort) :: rest, nv, w, h =>
    List.mem_cons_of_mem _ (allocFreshNames_bots_sub_labels rest (nv + 1) w h)
  | (_, .bottomSort) :: rest, nv, w, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (allocFreshNames_bots_sub_labels rest (nv + 1) w hm)

theorem selectedBottom_is_selectedLabel
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} {b : Nat}
    (hb : SelectedBottomName θ params arityY b) :
    SelectedLabelName θ params arityY b := by
  have hinv : ∀ st : Nat, ∀ w : Nat,
      w ∈ (stageCond θ params arityY st).bottomNames →
        w ∈ (stageCond θ params arityY st).labelNames := by
    intro st
    induction st with
    | zero => intro w hw; exact hw
    | succ k ih =>
      intro w hw
      dsimp [stageCond] at hw ⊢
      generalize decodeRequest (unpairDiag k).2 = req at hw ⊢
      cases req with
      | decideCommand bindings Δ =>
        dsimp only [processRequest] at hw ⊢
        split at hw
        · next hcond =>
          split
          · dsimp [Condition.addCommandWitness] at hw ⊢
            rcases List.mem_append.mp hw with h1 | h2
            · exact List.mem_append_left _ (ih w h1)
            · exact List.mem_append_right _ (allocFreshNames_bots_sub_labels bindings _ w h2)
          · next hn => exact False.elim (hn hcond)
        · next hn =>
          split
          · next hcond => exact False.elim (hn hcond)
          · exact ih w hw
      | pairCell cName =>
        dsimp only [processRequest] at hw ⊢
        split at hw
        · next hcond =>
          split
          · exact ih w hw
          · next hn => exact False.elim (hn hcond)
        · next hn =>
          split
          · next hcond => exact False.elim (hn hcond)
          · exact ih w hw
      | pairLabel xName =>
        dsimp only [processRequest] at hw ⊢
        split at hw
        · next hcond =>
          split
          · exact List.mem_append_left _ (ih w hw)
          · next hn => exact False.elim (hn hcond)
        · next hn =>
          split
          · next hcond => exact False.elim (hn hcond)
          · exact ih w hw
      | makeRecord cCell dCell hdCell phi uVar yVar pCells pLabels =>
        dsimp only [processRequest] at hw ⊢
        split at hw
        · next hcond =>
          split
          · exact List.mem_append_left _ (ih w hw)
          · next hn => exact False.elim (hn hcond)
        · next hn =>
          split
          · next hcond => exact False.elim (hn hcond)
          · exact ih w hw
  obtain ⟨st, hst⟩ := hb
  exact ⟨st, hinv st b hst⟩

/-- Any condition `q` whose components have all been selected is contained in some finite stage
    `stageCond st` (`lines 1599–1601`). -/
theorem selected_condition_in_stage
    (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) (q : Condition)
    (hc : ∀ c ∈ q.cellNames, SelectedCellName θ params arityY c)
    (hl : ∀ x ∈ q.labelNames, SelectedLabelName θ params arityY x)
    (hb : ∀ b ∈ q.bottomNames, SelectedBottomName θ params arityY b)
    (hT : ∀ A ∈ q.tests, SelectedTest θ params arityY A)
    (hCP : ∀ cp ∈ q.cellPairings, SelectedCellPairing θ params arityY cp.1 cp.2)
    (hLP : ∀ lp ∈ q.labelPairings, SelectedLabelPairing θ params arityY lp.1 lp.2)
    (hRec : ∀ r ∈ q.records, SelectedRecord θ params arityY r) :
    ∃ st : Nat, q.Subset (stageCond θ params arityY st) := by
  have hlist : ∀ {α : Type} {P : α → Condition → Prop},
      (∀ {p₁ p₂ : Condition}, p₁.Subset p₂ → ∀ x : α, P x p₁ → P x p₂) →
      ∀ (L : List α), (∀ x ∈ L, ∃ st : Nat, P x (stageCond θ params arityY st)) →
        ∃ st : Nat, ∀ x ∈ L, P x (stageCond θ params arityY st) := by
    intro α P hmono L
    induction L with
    | nil => intro _; exact ⟨0, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro hall
      obtain ⟨st1, h1⟩ := hall hd (List.mem_cons_self ..)
      obtain ⟨st2, h2⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem hd hx))
      refine ⟨max st1 st2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hmono (stageCond_mono θ params arityY (Nat.le_max_left st1 st2)) x h1
      · exact hmono (stageCond_mono θ params arityY (Nat.le_max_right st1 st2)) x (h2 x hm)
  obtain ⟨s1, hs1⟩ := hlist (P := fun c p => c ∈ p.cellNames)
    (fun hs c h => hs.2.1 c h) q.cellNames hc
  obtain ⟨s2, hs2⟩ := hlist (P := fun x p => x ∈ p.labelNames)
    (fun hs x h => hs.2.2.1 x h) q.labelNames hl
  obtain ⟨s3, hs3⟩ := hlist (P := fun b p => b ∈ p.bottomNames)
    (fun hs b h => hs.2.2.2.1 b h) q.bottomNames hb
  obtain ⟨s4, hs4⟩ := hlist (P := fun A p => A ∈ p.tests)
    (fun hs A h => hs.2.2.2.2.1 A h) q.tests hT
  obtain ⟨s5, hs5⟩ := hlist (P := fun cp p => cp ∈ p.cellPairings)
    (fun hs cp h => hs.2.2.2.2.2.1 cp h) q.cellPairings
    (fun cp hcp => hCP cp hcp)
  obtain ⟨s6, hs6⟩ := hlist (P := fun lp p => lp ∈ p.labelPairings)
    (fun hs lp h => hs.2.2.2.2.2.2.1 lp h) q.labelPairings
    (fun lp hlp => hLP lp hlp)
  obtain ⟨s7, hs7⟩ := hlist (P := fun r p => r ∈ p.records)
    (fun hs r h => hs.2.2.2.2.2.2.2 r h) q.records hRec
  let st := max s1 (max s2 (max s3 (max s4 (max s5 (max s6 s7)))))
  have hle1 : s1 ≤ st := Nat.le_max_left _ _
  have r1 := Nat.le_max_right s1 (max s2 (max s3 (max s4 (max s5 (max s6 s7)))))
  have hle2 : s2 ≤ st := Nat.le_trans (Nat.le_max_left _ _) r1
  have r2 := Nat.le_trans (Nat.le_max_right _ _) r1
  have hle3 : s3 ≤ st := Nat.le_trans (Nat.le_max_left _ _) r2
  have r3 := Nat.le_trans (Nat.le_max_right _ _) r2
  have hle4 : s4 ≤ st := Nat.le_trans (Nat.le_max_left _ _) r3
  have r4 := Nat.le_trans (Nat.le_max_right _ _) r3
  have hle5 : s5 ≤ st := Nat.le_trans (Nat.le_max_left _ _) r4
  have r5 := Nat.le_trans (Nat.le_max_right _ _) r4
  have hle6 : s6 ≤ st := Nat.le_trans (Nat.le_max_left _ _) r5
  have hle7 : s7 ≤ st := Nat.le_trans (Nat.le_max_right _ _) r5
  have hpin_st : (stageCond θ params arityY st).pinsInit = true :=
    (stageCond_mono θ params arityY (Nat.zero_le st)).1 rfl
  exact ⟨st,
    fun _ => hpin_st,
    fun c h => (stageCond_mono θ params arityY hle1).2.1 c (hs1 c h),
    fun x h => (stageCond_mono θ params arityY hle2).2.2.1 x (hs2 x h),
    fun b h => (stageCond_mono θ params arityY hle3).2.2.2.1 b (hs3 b h),
    fun A h => (stageCond_mono θ params arityY hle4).2.2.2.2.1 A (hs4 A h),
    fun cp h => (stageCond_mono θ params arityY hle5).2.2.2.2.2.1 cp (hs5 cp h),
    fun lp h => (stageCond_mono θ params arityY hle6).2.2.2.2.2.2.1 lp (hs6 lp h),
    fun r h => (stageCond_mono θ params arityY hle7).2.2.2.2.2.2.2 r (hs7 r h)⟩

/-- **Common Realization Theorem (`selected_common_realization`, lines 1599–1601)**:
    Any finite bundle `q` of selected names, tests, pairings, and records has common failing-trial
    realizations of arbitrarily large length `ℓ ≥ 1` and height `H ≥ H_min`! -/
theorem selected_common_realization
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (q : Condition)
    (hc : ∀ c ∈ q.cellNames, SelectedCellName θ params arityY c)
    (hl : ∀ x ∈ q.labelNames, SelectedLabelName θ params arityY x)
    (hb : ∀ b ∈ q.bottomNames, SelectedBottomName θ params arityY b)
    (hT : ∀ A ∈ q.tests, SelectedTest θ params arityY A)
    (hCP : ∀ cp ∈ q.cellPairings, SelectedCellPairing θ params arityY cp.1 cp.2)
    (hLP : ∀ lp ∈ q.labelPairings, SelectedLabelPairing θ params arityY lp.1 lp.2)
    (hRec : ∀ r ∈ q.records, SelectedRecord θ params arityY r) :
    IsOpenCond θ params arityY q := by
  obtain ⟨st, hsub⟩ := selected_condition_in_stage θ params arityY q hc hl hb hT hCP hLP hRec
  exact isOpenCond_of_subset hsub (stageCond_isOpen hsupply st)

/-- Selected witness tuple matching `bindings : List (Nat × ParamSort)` (`line 1604`). -/
def SelectedWitnessTuple (θ : BoundedArithCode) (params : List Nat) (arityY : Nat) :
    List (Nat × ParamSort) → List Nat → Prop
  | [], [] => True
  | (_, .cellSort) :: bs, w :: ws =>
    SelectedCellName θ params arityY w ∧ SelectedWitnessTuple θ params arityY bs ws
  | (_, .labelSort) :: bs, w :: ws =>
    SelectedLabelName θ params arityY w ∧ SelectedWitnessTuple θ params arityY bs ws
  | (_, .bottomSort) :: bs, w :: ws =>
    SelectedBottomName θ params arityY w ∧ SelectedWitnessTuple θ params arityY bs ws
  | _, _ => False

def witnessTupleCells : List (Nat × ParamSort) → List Nat → List Nat
  | (_, .cellSort) :: bs, w :: ws => w :: witnessTupleCells bs ws
  | _ :: bs, _ :: ws => witnessTupleCells bs ws
  | _, _ => []

def witnessTupleLabels : List (Nat × ParamSort) → List Nat → List Nat
  | (_, .labelSort) :: bs, w :: ws => w :: witnessTupleLabels bs ws
  | _ :: bs, _ :: ws => witnessTupleLabels bs ws
  | _, _ => []

def witnessTupleBottoms : List (Nat × ParamSort) → List Nat → List Nat
  | (_, .bottomSort) :: bs, w :: ws => w :: witnessTupleBottoms bs ws
  | _ :: bs, _ :: ws => witnessTupleBottoms bs ws
  | _, _ => []

theorem witnessTuple_selected_mem {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} :
    ∀ (bs : List (Nat × ParamSort)) (ws : List Nat),
      SelectedWitnessTuple θ params arityY bs ws →
      (∀ c ∈ witnessTupleCells bs ws, SelectedCellName θ params arityY c) ∧
      (∀ x ∈ witnessTupleLabels bs ws, SelectedLabelName θ params arityY x) ∧
      (∀ b ∈ witnessTupleBottoms bs ws, SelectedBottomName θ params arityY b) := by
  intro bs
  induction bs with
  | nil =>
    intro ws h
    cases ws with
    | nil =>
      exact ⟨(fun _ hm => False.elim (List.not_mem_nil hm)),
             (fun _ hm => False.elim (List.not_mem_nil hm)),
             (fun _ hm => False.elim (List.not_mem_nil hm))⟩
    | cons _ _ => exact False.elim h
  | cons hd bs ih =>
    rcases hd with ⟨v, srt⟩
    intro ws h
    cases ws with
    | nil =>
      cases srt <;> exact False.elim h
    | cons w ws =>
      cases srt with
      | cellSort =>
        obtain ⟨hw, hrest⟩ := h
        obtain ⟨hc, hl, hb⟩ := ih ws hrest
        refine ⟨fun c hm => ?_, hl, hb⟩
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hw
        · exact hc c htl
      | labelSort =>
        obtain ⟨hw, hrest⟩ := h
        obtain ⟨hc, hl, hb⟩ := ih ws hrest
        refine ⟨hc, fun x hm => ?_, hb⟩
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hw
        · exact hl x htl
      | bottomSort =>
        obtain ⟨hw, hrest⟩ := h
        obtain ⟨hc, hl, hb⟩ := ih ws hrest
        refine ⟨hc, hl, fun b hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hw
        · exact hb b htl

theorem validBindingStep_of_witnessTuple {s H : Nat} (E : TrialLevelEnv s)
    {T : Nat → Nat} (hT0_s : T 0 < s) (orig : NameAssignment E) :
    ∀ (bs : List (Nat × ParamSort)) (ws : List Nat) (σc σl : Nat → Nat)
      (kont : NameAssignment E → Prop),
      bs.length = ws.length →
      (∀ c ∈ witnessTupleCells bs ws, E.CellEligible H (orig.cellVal c) T) →
      (∀ x ∈ witnessTupleLabels bs ws,
        E.labelTime (orig.labelVal x) = T 0 ∧ E.fullQual H (orig.labelVal x) T) →
      (∀ b ∈ witnessTupleBottoms bs ws,
        E.labelTime (orig.labelVal b) = T 0 ∧ E.labelCell (orig.labelVal b) = .bottom) →
      kont (orig.compVars (substTupleMaps σc σl bs ws).1 (substTupleMaps σc σl bs ws).2) →
      ValidBindingStep E H T (orig.compVars σc σl) bs kont := by
  intro bs
  induction bs with
  | nil =>
    intro ws σc σl kont hlen _ _ _ hkont
    cases ws with
    | nil => exact hkont
    | cons _ _ => cases hlen
  | cons hd bs ih =>
    rcases hd with ⟨v, srt⟩
    intro ws σc σl kont hlen hc hl hb hkont
    cases ws with
    | nil => cases hlen
    | cons w ws =>
      cases srt with
      | cellSort =>
        dsimp [ValidBindingStep]
        refine ⟨orig.cellVal w, hc w (List.mem_cons_self ..), ?_⟩
        rw [orig.bindCell_eq_compVars_update σc σl v w]
        exact ih ws (updateVarMap σc v w) σl _ (Nat.succ.inj hlen)
          (fun c h => hc c (List.mem_cons_of_mem w h)) hl hb hkont
      | labelSort =>
        dsimp [ValidBindingStep]
        obtain ⟨htw, hqw⟩ := hl w (List.mem_cons_self ..)
        refine ⟨orig.labelVal w, htw, hqw, ?_⟩
        rw [orig.bindLabel_eq_compVars_update σc σl v w]
        exact ih ws σc (updateVarMap σl v w) _ (Nat.succ.inj hlen)
          hc (fun x h => hl x (List.mem_cons_of_mem w h)) hb hkont
      | bottomSort =>
        dsimp [ValidBindingStep]
        obtain ⟨htw, hbw⟩ := hb w (List.mem_cons_self ..)
        obtain ⟨n, hen, heq⟩ := E.bottom_is_beta (orig.labelVal w) hbw (by rw [htw]; exact hT0_s)
        rw [htw] at hen heq
        refine ⟨n, hen, ?_⟩
        rw [← heq, orig.bindLabel_eq_compVars_update σc σl v w]
        exact ih ws σc (updateVarMap σl v w) _ (Nat.succ.inj hlen)
          hc hl (fun b h => hb b (List.mem_cons_of_mem w h)) hkont

theorem selectedWitnessTuple_length {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} :
    ∀ {bs : List (Nat × ParamSort)} {ws : List Nat},
      SelectedWitnessTuple θ params arityY bs ws → bs.length = ws.length := by
  intro bs
  induction bs with
  | nil =>
    intro ws h
    cases ws with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons hd bs ih =>
    rcases hd with ⟨_, srt⟩
    intro ws h
    cases ws with
    | nil => cases srt <;> exact False.elim h
    | cons _ ws =>
      cases srt <;> exact congrArg Nat.succ (ih h.2)

theorem allocFreshNames_gives_selectedTuple
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} (st : Nat) :
    ∀ (bs : List (Nat × ParamSort)) (nv : Nat),
      (∀ c ∈ (allocFreshNames nv bs).2.1, c ∈ (stageCond θ params arityY st).cellNames) →
      (∀ x ∈ (allocFreshNames nv bs).2.2.1, x ∈ (stageCond θ params arityY st).labelNames) →
      (∀ b ∈ (allocFreshNames nv bs).2.2.2, b ∈ (stageCond θ params arityY st).bottomNames) →
      SelectedWitnessTuple θ params arityY bs (allocFreshNames nv bs).1 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _; trivial
  | cons hd rest ih =>
    rcases hd with ⟨_, srt⟩
    intro nv hc hl hb
    cases srt with
    | cellSort =>
      dsimp [allocFreshNames] at hc hl hb ⊢
      exact ⟨⟨st, hc nv (List.mem_cons_self ..)⟩,
        ih (nv + 1) (fun c h => hc c (List.mem_cons_of_mem nv h)) hl hb⟩
    | labelSort =>
      dsimp [allocFreshNames] at hc hl hb ⊢
      exact ⟨⟨st, hl nv (List.mem_cons_self ..)⟩,
        ih (nv + 1) hc (fun x h => hl x (List.mem_cons_of_mem nv h)) hb⟩
    | bottomSort =>
      dsimp [allocFreshNames] at hc hl hb ⊢
      exact ⟨⟨st, hb nv (List.mem_cons_self ..)⟩,
        ih (nv + 1) hc (fun x h => hl x (List.mem_cons_of_mem nv h))
          (fun b h => hb b (List.mem_cons_of_mem nv h))⟩

/-- **Decision Equivalence `(8.2)` (`decision`, lines 1602–1608)**:
    `\Vdash [bindings; Δ] ↔` no tuple of selected names makes all members of `Δ` selected! -/
theorem selected_command_iff_no_selected_witness
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (bindings : List (Nat × ParamSort)) (Δ : List CondTest) :
    SelectedTest θ params arityY (.command bindings Δ) ↔
      ¬ ∃ ws : List Nat,
          SelectedWitnessTuple θ params arityY bindings ws ∧
          ∀ B : CondTest, B ∈ Δ → SelectedTest θ params arityY (substOpt bindings ws B) := by
  constructor
  · intro hcmd ⟨ws, htuple, hallΔ⟩
    obtain ⟨hc_ws, hl_ws, hb_ws⟩ := witnessTuple_selected_mem bindings ws htuple
    let st := substTupleMaps id id bindings ws
    let q : Condition :=
      { cellNames := witnessTupleCells bindings ws
        labelNames := witnessTupleLabels bindings ws
        bottomNames := witnessTupleBottoms bindings ws
        tests := (.command bindings Δ) :: Δ.map (substOpt bindings ws)
        cellPairings := []
        labelPairings := []
        records := []
        pinsInit := true }
    have hopen := selected_common_realization hsupply q hc_ws hl_ws hb_ws
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | hm
        · exact hcmd
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hm
          exact hallΔ B hB)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 1 6 (Nat.le_refl 1)
    have hcmd_ev := (hreal.2.2.2.2.2.1 (.command bindings Δ) (List.mem_cons_self ..)).2
    have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le 1)
    have hr_le_H : (CondTest.command bindings Δ).rk ≤ tr.H :=
      (hreal.2.2.2.2.2.1 (.command bindings Δ) (List.mem_cons_self ..)).1
    have hid_unsat : E.sys.actPos E.sys.idRow (tr.cols 0 (CondTest.command bindings Δ).rk) < s := by
      rw [E.sys.act_id]; exact hcol0.entry_lt_s hr_le_H
    apply hcmd_ev E.sys.idRow hid_unsat
    rw [asg.actBy_id hreal.1, E.sys.actCol_id]
    have hT0_s : tr.cols 0 0 < s := hcol0.entry_lt_s (Nat.zero_le tr.H)
    have heval_st : EvalCondTest.evalAll E tr.H Δ (asg.compVars st.1 st.2) (tr.cols 0) := by
      rw [evalAll_to_mem]
      intro B hB
      have hmem_q : substOpt bindings ws B ∈ q.tests :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hB)
      have hBev := (hreal.2.2.2.2.2.1 _ hmem_q).2
      exact (evalCondTest_substOpt E bindings ws B asg (tr.cols 0)).mp hBev
    have hasg_id : asg = asg.compVars id id := rfl
    rw [hasg_id]
    exact validBindingStep_of_witnessTuple E hT0_s asg bindings ws id id _
      (selectedWitnessTuple_length htuple)
      hreal.2.2.1 hreal.2.2.2.1 hreal.2.2.2.2.1 heval_st
  · intro hno_wit
    obtain ⟨code, hcode⟩ := decodeRequest_surj (.decideCommand bindings Δ)
    obtain ⟨N, _, hN⟩ := unpairDiag_infinitely_often code 0
    let p := stageCond θ params arityY N
    have hstep : stageCond θ params arityY (N + 1) =
        processRequest θ params arityY p (.decideCommand bindings Δ) := by
      dsimp [stageCond]; rw [hN, hcode]
    by_cases hwit : IsOpenCond θ params arityY (p.addCommandWitness bindings Δ)
    · exfalso
      apply hno_wit
      have hsub : (p.addCommandWitness bindings Δ).Subset (stageCond θ params arityY (N + 1)) := by
        rw [hstep]
        dsimp only [processRequest]; split
        · exact Condition.Subset.refl _
        · next hneg => exact False.elim (hneg hwit)
      let M := 1 + max p.maxVar (CondTest.command bindings Δ).maxVar
      let af := allocFreshNames M bindings
      refine ⟨af.1, ?_, ?_⟩
      · exact allocFreshNames_gives_selectedTuple (N + 1) bindings M
          (fun c hc => hsub.2.1 c (List.mem_append_right _ hc))
          (fun x hx => hsub.2.2.1 x (List.mem_append_right _ hx))
          (fun b hb => hsub.2.2.2.1 b (List.mem_append_right _ hb))
      · intro B hB
        exact ⟨N + 1, hsub.2.2.2.2.1 _ (List.mem_append_right _ (List.mem_map_of_mem hB))⟩
    · refine ⟨N + 1, ?_⟩
      rw [hstep]
      dsimp only [processRequest]; split
      · next hpos => exact False.elim (hwit hpos)
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **Rejection Dichotomy (`selected_xor_reject`, line 1609)**:
    For every test `A`, `\Vdash K A ↔ ¬ \Vdash A`! -/
theorem selected_xor_reject
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) (A : CondTest) :
    SelectedTest θ params arityY (rejectTest A) ↔ ¬ SelectedTest θ params arityY A := by
  dsimp [rejectTest]
  rw [selected_command_iff_no_selected_witness hsupply [] [A]]
  constructor
  · intro hno hA
    exact hno ⟨[], trivial, fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB; exact hA⟩
  · intro hnA ⟨ws, htuple, hall⟩
    cases ws with
    | nil => exact hnA (hall A (List.mem_singleton.mpr rfl))
    | cons _ _ => exact False.elim htuple

/-- **Consequence Closure (`selected_consequence_closed`, lines 1609–1611)**:
    Uniform finite consequences of selected requirements along a realization of length `ℓ₀` and
    height `≥ H₀` are automatically selected! -/
theorem selected_consequence_closed
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (q : Condition)
    (hc : ∀ c ∈ q.cellNames, SelectedCellName θ params arityY c)
    (hl : ∀ x ∈ q.labelNames, SelectedLabelName θ params arityY x)
    (hb : ∀ b ∈ q.bottomNames, SelectedBottomName θ params arityY b)
    (hT : ∀ A ∈ q.tests, SelectedTest θ params arityY A)
    (hCP : ∀ cp ∈ q.cellPairings, SelectedCellPairing θ params arityY cp.1 cp.2)
    (hLP : ∀ lp ∈ q.labelPairings, SelectedLabelPairing θ params arityY lp.1 lp.2)
    (hRec : ∀ r ∈ q.records, SelectedRecord θ params arityY r)
    (B : CondTest) (ℓ₀ H₀ : Nat) (hℓ1 : 1 ≤ ℓ₀)
    (himp : ∀ (s : Nat) (E : TrialLevelEnv s)
      (tr : FailingTrial E θ params arityY (ℓ₀ + 1)) (asg : NameAssignment E),
      H₀ ≤ tr.H → RealizesCond E tr q asg →
      EvalCondTest E tr.H B (asg.extendTo (tr.cols ℓ₀ 0)) (tr.cols ℓ₀)) :
    SelectedTest θ params arityY B := by
  apply Classical.byContradiction
  intro hnB
  have hrejB : SelectedTest θ params arityY (rejectTest B) :=
    (selected_xor_reject hsupply B).mpr hnB
  let q' := q.addTest (rejectTest B)
  have hopen := selected_common_realization hsupply q' hc hl hb
    (fun A hA => by
      dsimp [q', Condition.addTest] at hA
      rcases List.mem_append.mp hA with h1 | h2
      · exact hT A h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hrejB)
    hCP hLP hRec
  obtain ⟨s, E, tr, asg, hH, hreal'⟩ :=
    hopen (ℓ₀ + 1) (max H₀ (rejectTest B).rk) (by omega)
  have hreal_q : RealizesCond E tr q asg :=
    realizesCond_of_subset E tr (q.subset_addTest (rejectTest B)) hreal'
  have hB_end := himp s E tr asg (Nat.le_trans (Nat.le_max_left _ _) hH) hreal_q
  have hreal_adv := open_realization_advance E tr ℓ₀ (Nat.le_refl 1) (Nat.le_refl _) hreal'
  have hrej_mem : rejectTest B ∈ q'.tests :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hrk_rej, hrej_end⟩ := hreal_adv.2.2.2.2.2.1 (rejectTest B) hrej_mem
  dsimp [FailingTrial.advance] at hrej_end
  have hcol_end : IsColumn s tr.H (tr.cols ℓ₀) := tr.col_isColumn ℓ₀ (by omega)
  have hid_unsat : E.sys.actPos E.sys.idRow (tr.cols ℓ₀ (rejectTest B).rk) < s := by
    rw [E.sys.act_id]; exact hcol_end.entry_lt_s hrk_rej
  have hv_end : (asg.extendTo (tr.cols ℓ₀ 0)).ValidAtTime (tr.cols ℓ₀ 0) :=
    asg.validAtTime_extendTo hreal_q.1 (tr.col_zero_mono (Nat.zero_le ℓ₀) (by omega))
  apply hrej_end E.sys.idRow hid_unsat
  rw [(asg.extendTo (tr.cols ℓ₀ 0)).actBy_id hv_end, E.sys.actCol_id]
  exact ⟨hB_end, trivial⟩

theorem selectedTest_substFree_id_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) (A : CondTest) :
    SelectedTest θ params arityY (A.substFree id id) ↔ SelectedTest θ params arityY A := by
  have himp : ∀ {X Y : CondTest},
      (∀ (s H : Nat) (E : TrialLevelEnv s) (asg : NameAssignment E) (T : Nat → Nat),
        EvalCondTest E H X asg T → EvalCondTest E H Y asg T) →
      SelectedTest θ params arityY X → SelectedTest θ params arityY Y := by
    intro X Y hXY hX
    let q : Condition :=
      { cellNames := [], labelNames := [], bottomNames := [],
        tests := [X], cellPairings := [], labelPairings := [], records := [], pinsInit := true }
    refine selected_consequence_closed hsupply q
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun B hB => by simp only [q, List.mem_singleton] at hB; subst hB; exact hX)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      Y 1 6 (Nat.le_refl 1) ?_
    intro s E tr asg _ hreal
    obtain ⟨hrkX, hevX⟩ := hreal.2.2.2.2.2.1 X (List.mem_singleton.mpr rfl)
    have h01 : E.sys.IsEdge tr.H (tr.cols 0) (tr.cols 1) := tr.edges 0 (by omega)
    have hevX1 := evalCondTest_edge E X asg hreal.1 hrkX h01 hevX
    exact hXY s tr.H E (asg.extendTo (tr.cols 1 0)) (tr.cols 1) hevX1
  constructor
  · exact himp (fun _ _ E asg T h => by
      have h1 := (evalCondTest_substFree E A id id asg T).mp h
      rwa [asg.compVars_id] at h1)
  · exact himp (fun _ _ E asg T h => by
      apply (evalCondTest_substFree E A id id asg T).mpr
      rwa [asg.compVars_id])

/-- Every selected cell name eventually receives a paired cell name (`lines 1574 & 1595`). -/
theorem selected_cell_has_pairing
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {c : Nat} (hc : SelectedCellName θ params arityY c) :
    ∃ c' : Nat, SelectedCellName θ params arityY c' ∧
      SelectedCellPairing θ params arityY c c' := by
  obtain ⟨st0, hst0⟩ := hc
  obtain ⟨code, hcode⟩ := decodeRequest_surj (.pairCell c)
  obtain ⟨N, hN_ge, hN_eq⟩ := unpairDiag_infinitely_often code st0
  have hc_N : c ∈ (stageCond θ params arityY N).cellNames :=
    (stageCond_mono θ params arityY hN_ge).2.1 c hst0
  let p := stageCond θ params arityY N
  let cFresh := 1 + max p.maxVar c
  have hstep : stageCond θ params arityY (N + 1) = p.addCellPairing c := by
    dsimp [stageCond]
    rw [hN_eq, hcode]
    dsimp only [processRequest]
    split
    · rfl
    · next hn => exact False.elim (hn hc_N)
  refine ⟨cFresh, ⟨N + 1, ?_⟩, ⟨N + 1, ?_⟩⟩
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Every selected label name eventually receives a paired label name (`lines 1574 & 1595`). -/
theorem selected_label_has_pairing
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {x : Nat} (hx : SelectedLabelName θ params arityY x) :
    ∃ x' : Nat, SelectedLabelName θ params arityY x' ∧
      SelectedLabelPairing θ params arityY x x' := by
  obtain ⟨st0, hst0⟩ := hx
  obtain ⟨code, hcode⟩ := decodeRequest_surj (.pairLabel x)
  obtain ⟨N, hN_ge, hN_eq⟩ := unpairDiag_infinitely_often code st0
  have hx_N : x ∈ (stageCond θ params arityY N).labelNames :=
    (stageCond_mono θ params arityY hN_ge).2.2.1 x hst0
  let p := stageCond θ params arityY N
  let xFresh := 1 + max p.maxVar x
  have hstep : stageCond θ params arityY (N + 1) = p.addLabelPairing x := by
    dsimp [stageCond]
    rw [hN_eq, hcode]
    dsimp only [processRequest]
    split
    · rfl
    · next hn => exact False.elim (hn hx_N)
  refine ⟨xFresh, ⟨N + 1, ?_⟩, ⟨N + 1, ?_⟩⟩
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Every ready record specification eventually produces a selected record label (`lines 1578–1596`). -/
theorem selected_record_exists
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    {cCell dCell hdCell : Nat} (phi : AuxFormula) {uVar yVar : Nat}
    (pCells pLabels : List Nat)
    (hne : uVar ≠ yVar)
    (hc : SelectedCellName θ params arityY cCell)
    (hd : SelectedCellName θ params arityY dCell)
    (hhd : SelectedCellName θ params arityY hdCell)
    (hpair : SelectedCellPairing θ params arityY dCell hdCell)
    (hlt1 : SelectedTest θ params arityY (.atomSign true (.cellLt dCell cCell)))
    (hlt2 : SelectedTest θ params arityY (.atomSign true (.cellLt hdCell cCell)))
    (hpC : ∀ w ∈ pCells, SelectedCellName θ params arityY w)
    (hpL : ∀ w ∈ pLabels, SelectedLabelName θ params arityY w) :
    ∃ zName : Nat,
      SelectedLabelName θ params arityY zName ∧
      SelectedTest θ params arityY (.atomSign true (.labelHasCell zName cCell)) ∧
      SelectedRecord θ params arityY
        { zName := zName, cCell := cCell, dCell := dCell, phi := phi,
          uVar := uVar, yVar := yVar, pCells := pCells, pLabels := pLabels } := by
  let q : Condition :=
    { cellNames := cCell :: dCell :: hdCell :: pCells
      labelNames := pLabels
      bottomNames := []
      tests := [.atomSign true (.cellLt dCell cCell), .atomSign true (.cellLt hdCell cCell)]
      cellPairings := [(dCell, hdCell)]
      labelPairings := []
      records := []
      pinsInit := true }
  obtain ⟨st0, hsub0⟩ := selected_condition_in_stage θ params arityY q
    (fun c h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact hc
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hd
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hhd
          · exact hpC c h3)
    hpL (fun _ h => by cases h)
    (fun A h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact hlt1
      · simp only [List.mem_singleton] at h1; subst h1; exact hlt2)
    (fun cp h => by dsimp [q] at h; simp only [List.mem_singleton] at h; subst h; exact hpair)
    (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨code, hcode⟩ :=
    decodeRequest_surj (.makeRecord cCell dCell hdCell phi uVar yVar pCells pLabels)
  obtain ⟨N, hN_ge, hN_eq⟩ := unpairDiag_infinitely_often code st0
  have hsubN : q.Subset (stageCond θ params arityY N) :=
    Condition.Subset.trans hsub0 (stageCond_mono θ params arityY hN_ge)
  let p := stageCond θ params arityY N
  have hready : p.RecordReady cCell dCell hdCell phi uVar yVar pCells pLabels :=
    ⟨hne,
     hsubN.2.1 cCell (List.mem_cons_self ..),
     hsubN.2.1 dCell (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
     hsubN.2.1 hdCell (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
     hsubN.2.2.2.2.2.1 (dCell, hdCell) (List.mem_singleton.mpr rfl),
     hsubN.2.2.2.2.1 _ (List.mem_cons_self ..),
     hsubN.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)),
     fun w hw => hsubN.2.1 w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))),
     fun w hw => hsubN.2.2.1 w hw⟩
  let zFresh := 1 + max p.maxVar (max cCell (max dCell (max phi.maxVar
    (max uVar (max yVar (max (pCells.foldl max 0) (pLabels.foldl max 0)))))))
  have hstep : stageCond θ params arityY (N + 1) =
      p.addRecord cCell dCell phi uVar yVar pCells pLabels := by
    dsimp [stageCond]
    rw [hN_eq, hcode]
    dsimp only [processRequest]
    split
    · rfl
    · next hn => exact False.elim (hn hready)
  refine ⟨zFresh, ⟨N + 1, ?_⟩, ⟨N + 1, ?_⟩, ⟨N + 1, ?_⟩⟩
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [hstep]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-!
### 7.4 Unique Selected Formula Sign (`Lemma 6.2`, lines 1612–1616) & Domain Closures
(`lines 1617–1625`)
-/

/-- Checks that every unbound label variable occurring inside a `readAtom` of `φ` is a
    selected (hence fully qualified) label name (`Lemma 6.2`, line 1065). -/
def FormulaReadSelected (θ : BoundedArithCode) (params : List Nat) (arityY : Nat)
    (boundLabels : List Nat) : AuxFormula → Prop
  | .atom (.readAtom z x y) =>
    (z ∈ boundLabels ∨ SelectedLabelName θ params arityY z) ∧
    (x ∈ boundLabels ∨ SelectedLabelName θ params arityY x) ∧
    (y ∈ boundLabels ∨ SelectedLabelName θ params arityY y)
  | .atom _ => True
  | .neg ψ => FormulaReadSelected θ params arityY boundLabels ψ
  | .conj ψ₁ ψ₂ =>
    FormulaReadSelected θ params arityY boundLabels ψ₁ ∧
    FormulaReadSelected θ params arityY boundLabels ψ₂
  | .exCell _ ψ => FormulaReadSelected θ params arityY boundLabels ψ
  | .exLabel v ψ => FormulaReadSelected θ params arityY (v :: boundLabels) ψ
  | .exNum v ψ => FormulaReadSelected θ params arityY (v :: boundLabels) ψ

theorem formulaReadSelected_substFree
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat} :
    ∀ (φ : AuxFormula) (bL bL' : List Nat) (σc σl : Nat → Nat),
      FormulaReadSelected θ params arityY bL φ →
      (∀ u : Nat, (u ∈ bL ∨ SelectedLabelName θ params arityY u) →
        (σl u ∈ bL' ∨ SelectedLabelName θ params arityY (σl u))) →
      FormulaReadSelected θ params arityY bL' (φ.substFree σc σl)
  | .atom at_, bL, bL', σc, σl, hφ, hmap => by
    cases at_ with
    | readAtom z x y =>
      dsimp [AuxFormula.substFree, AuxAtom.substVars, FormulaReadSelected] at hφ ⊢
      exact ⟨hmap z hφ.1, hmap x hφ.2.1, hmap y hφ.2.2⟩
    | _ => trivial
  | .neg ψ, bL, bL', σc, σl, hφ, hmap =>
    formulaReadSelected_substFree ψ bL bL' σc σl hφ hmap
  | .conj ψ₁ ψ₂, bL, bL', σc, σl, ⟨h1, h2⟩, hmap =>
    ⟨formulaReadSelected_substFree ψ₁ bL bL' σc σl h1 hmap,
     formulaReadSelected_substFree ψ₂ bL bL' σc σl h2 hmap⟩
  | .exCell v ψ, bL, bL', σc, σl, hφ, hmap => by
    dsimp [AuxFormula.substFree, FormulaReadSelected]
    exact formulaReadSelected_substFree ψ bL bL' _ σl hφ hmap
  | .exLabel v ψ, bL, bL', σc, σl, hφ, hmap => by
    dsimp [AuxFormula.substFree, FormulaReadSelected]
    let v' := 1 + max (max v ψ.maxVar) (maxImgBelow σl (max v ψ.maxVar))
    refine formulaReadSelected_substFree ψ (v :: bL) (v' :: bL') σc
      (updateVarMap σl v v') hφ ?_
    intro u hu
    dsimp [updateVarMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases hu with hmem | hsel
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact False.elim (huv rfl)
        · rcases hmap u (Or.inl htl) with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · rcases hmap u (Or.inr hsel) with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2
  | .exNum v ψ, bL, bL', σc, σl, hφ, hmap => by
    dsimp [AuxFormula.substFree, FormulaReadSelected]
    let v' := 1 + max (max v ψ.maxVar) (maxImgBelow σl (max v ψ.maxVar))
    refine formulaReadSelected_substFree ψ (v :: bL) (v' :: bL') σc
      (updateVarMap σl v v') hφ ?_
    intro u hu
    dsimp [updateVarMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases hu with hmem | hsel
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact False.elim (huv rfl)
        · rcases hmap u (Or.inl htl) with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · rcases hmap u (Or.inr hsel) with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- **Unique Selected Formula Sign (`selected_unique_formula_sign`, lines 1612–1615)**:
    For every auxiliary formula `φ` with qualified read-parameters,
    `\Vdash D_φ^- ↔ ¬ \Vdash D_φ^+` (i.e. exactly one sign of `φ` is selected)! -/
theorem selected_unique_formula_sign
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY) :
    ∀ (e : Nat) (φ : AuxFormula),
      φ.depth ≤ e →
      FormulaReadSelected θ params arityY [] φ →
      (SelectedTest θ params arityY (formulaSignTest false φ) ↔
        ¬ SelectedTest θ params arityY (formulaSignTest true φ))
  | e, .atom at_, _, hread => by
    constructor
    · intro hneg hpos
      by_cases hrat : ∃ z x y, at_ = .readAtom z x y
      · rcases hrat with ⟨z, x, y, rfl⟩
        simp only [FormulaReadSelected, List.not_mem_nil, false_or] at hread
        obtain ⟨hz, hx, hy⟩ := hread
        let q : Condition :=
          { cellNames := [], labelNames := [z, x, y], bottomNames := [],
            tests := [formulaSignTest true (.atom (.readAtom z x y)),
                      formulaSignTest false (.atom (.readAtom z x y))],
            cellPairings := [], labelPairings := [], records := [], pinsInit := true }
        have hopen := selected_common_realization hsupply q
          (fun _ h => by cases h)
          (fun w hw => by
            rcases List.mem_cons.mp hw with rfl | h1
            · exact hz
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hx
              · simp only [List.mem_singleton] at h2; subst h2; exact hy)
          (fun _ h => by cases h)
          (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | h1
            · exact hpos
            · simp only [List.mem_singleton] at h1; subst h1; exact hneg)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 1 6 (Nat.le_refl 1)
        obtain ⟨htz, hqz⟩ := hreal.2.2.2.1 z (List.mem_cons_self ..)
        obtain ⟨htx, hqx⟩ := hreal.2.2.2.1 x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨hty, hqy⟩ := hreal.2.2.2.1 y
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
        have hr_pos := (hreal.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
        have hr_neg := (hreal.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
        exact E.readSign_no_double_true tr.hH6 (tr.edges 0 (by omega))
          htz htx hty hqz hqx hqy hr_pos hr_neg
      · let q : Condition :=
          { cellNames := [], labelNames := [], bottomNames := [],
            tests := [formulaSignTest true (.atom at_), formulaSignTest false (.atom at_)],
            cellPairings := [], labelPairings := [], records := [], pinsInit := true }
        have hopen := selected_common_realization hsupply q
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | h1
            · exact hpos
            · simp only [List.mem_singleton] at h1; subst h1; exact hneg)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 1 6 (Nat.le_refl 1)
        have hr_pos := (hreal.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
        have hr_neg := (hreal.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
        cases at_ with
        | readAtom z x y => exact False.elim (hrat ⟨z, x, y, rfl⟩)
        | cellEq _ _ | cellLt _ _ | cellIsBottom _ | labelHasCell _ _ | labelCellLt _ _
        | numEq _ _ | numLt _ _ | isZero _ | succAtom _ _
        | addAtom _ _ _ | mulAtom _ _ | expAtom _ _ _ | boundedPred _ _ =>
          dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at hr_pos hr_neg
          exact hr_neg hr_pos
    · intro hnot_pos
      apply Classical.byContradiction
      intro hnot_neg
      have hrej_pos := (selected_xor_reject hsupply (formulaSignTest true (.atom at_))).mpr hnot_pos
      have hrej_neg := (selected_xor_reject hsupply (formulaSignTest false (.atom at_))).mpr hnot_neg
      by_cases hrat : ∃ z x y, at_ = .readAtom z x y
      · rcases hrat with ⟨z, x, y, rfl⟩
        simp only [FormulaReadSelected, List.not_mem_nil, false_or] at hread
        obtain ⟨hz, hx, hy⟩ := hread
        let q : Condition :=
          { cellNames := [], labelNames := [z, x, y], bottomNames := [],
            tests := [rejectTest (formulaSignTest true (.atom (.readAtom z x y))),
                      rejectTest (formulaSignTest false (.atom (.readAtom z x y)))],
            cellPairings := [], labelPairings := [], records := [], pinsInit := true }
        have hopen := selected_common_realization hsupply q
          (fun _ h => by cases h)
          (fun w hw => by
            rcases List.mem_cons.mp hw with rfl | h1
            · exact hz
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hx
              · simp only [List.mem_singleton] at h2; subst h2; exact hy)
          (fun _ h => by cases h)
          (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | h1
            · exact hrej_pos
            · simp only [List.mem_singleton] at h1; subst h1; exact hrej_neg)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 1 6 (Nat.le_refl 1)
        obtain ⟨htz, hqz⟩ := hreal.2.2.2.1 z (List.mem_cons_self ..)
        obtain ⟨htx, hqx⟩ := hreal.2.2.2.1 x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨hty, hqy⟩ := hreal.2.2.2.1 y
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
        have hk_pos := (hreal.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
        have hk_neg := (hreal.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).2
        exact E.readSign_no_double_rej tr.hH6 tr.avail0 htz htx hty hqz hqx hqy
          (fun J hJ hr => hk_pos J hJ ⟨hr, trivial⟩)
          (fun J hJ hr => hk_neg J hJ ⟨hr, trivial⟩)
      · let q : Condition :=
          { cellNames := [], labelNames := [], bottomNames := [],
            tests := [rejectTest (formulaSignTest true (.atom at_)),
                      rejectTest (formulaSignTest false (.atom at_))],
            cellPairings := [], labelPairings := [], records := [], pinsInit := true }
        have hopen := selected_common_realization hsupply q
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | h1
            · exact hrej_pos
            · simp only [List.mem_singleton] at h1; subst h1; exact hrej_neg)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 1 6 (Nat.le_refl 1)
        have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le 1)
        obtain ⟨hrk1, hk_pos⟩ := hreal.2.2.2.2.2.1 _ (List.mem_cons_self ..)
        obtain ⟨hrk2, hk_neg⟩ := hreal.2.2.2.2.2.1 _
          (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        have hid1 : E.sys.actPos E.sys.idRow (tr.cols 0 (rejectTest (formulaSignTest true (.atom at_))).rk) < s := by
          rw [E.sys.act_id]; exact hcol0.entry_lt_s hrk1
        have hid2 : E.sys.actPos E.sys.idRow (tr.cols 0 (rejectTest (formulaSignTest false (.atom at_))).rk) < s := by
          rw [E.sys.act_id]; exact hcol0.entry_lt_s hrk2
        have hn1 : ¬ EvalCondTest E tr.H (formulaSignTest true (.atom at_)) asg (tr.cols 0) := by
          intro hp
          apply hk_pos E.sys.idRow hid1
          rw [asg.actBy_id hreal.1, E.sys.actCol_id]
          exact ⟨hp, trivial⟩
        have hn2 : ¬ EvalCondTest E tr.H (formulaSignTest false (.atom at_)) asg (tr.cols 0) := by
          intro hn
          apply hk_neg E.sys.idRow hid2
          rw [asg.actBy_id hreal.1, E.sys.actCol_id]
          exact ⟨hn, trivial⟩
        cases at_ with
        | readAtom z x y => exact False.elim (hrat ⟨z, x, y, rfl⟩)
        | cellEq _ _ | cellLt _ _ | cellIsBottom _ | labelHasCell _ _ | labelCellLt _ _
        | numEq _ _ | numLt _ _ | isZero _ | succAtom _ _
        | addAtom _ _ _ | mulAtom _ _ | expAtom _ _ _ | boundedPred _ _ =>
          dsimp [formulaSignTest, EvalCondTest, EvalAtomSign] at hn1 hn2
          exact hn2 hn1
  | e, .neg ψ, hdep, hread => by
    dsimp [formulaSignTest]
    have ih := selected_unique_formula_sign hsupply e ψ hdep hread
    exact ⟨fun hp hn => (ih.mp hn) hp,
           fun hnn => Classical.byContradiction (fun hnp => hnn (ih.mpr hnp))⟩
  | 0, .conj _ _, hdep, _ => by dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, .conj ψ₁ ψ₂, hdep, ⟨hr1, hr2⟩ => by
    dsimp [AuxFormula.depth] at hdep
    have ih1 := selected_unique_formula_sign hsupply e ψ₁
      (by have := Nat.le_max_left ψ₁.depth ψ₂.depth; omega) hr1
    have ih2 := selected_unique_formula_sign hsupply e ψ₂
      (by have := Nat.le_max_right ψ₁.depth ψ₂.depth; omega) hr2
    have hrej1_iff : SelectedTest θ params arityY (rejectTest (formulaSignTest false ψ₁)) ↔
        SelectedTest θ params arityY (formulaSignTest true ψ₁) := by
      rw [selected_xor_reject hsupply, ih1]
      exact ⟨Classical.byContradiction, fun hp hn => hn hp⟩
    have hrej2_iff : SelectedTest θ params arityY (rejectTest (formulaSignTest false ψ₂)) ↔
        SelectedTest θ params arityY (formulaSignTest true ψ₂) := by
      rw [selected_xor_reject hsupply, ih2]
      exact ⟨Classical.byContradiction, fun hp hn => hn hp⟩
    have hpos_iff : SelectedTest θ params arityY (formulaSignTest true (.conj ψ₁ ψ₂)) ↔
        (SelectedTest θ params arityY (formulaSignTest true ψ₁) ∧
         SelectedTest θ params arityY (formulaSignTest true ψ₂)) := by
      dsimp [formulaSignTest]
      rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hnn
        have hex := Classical.byContradiction hnn
        obtain ⟨ws, htuple, hall⟩ := hex
        cases ws with
        | nil =>
          exact ⟨hall _ (List.mem_cons_self ..),
                 hall _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩
        | cons _ _ => exact False.elim htuple
      · intro ⟨hp1, hp2⟩ hno
        exact hno ⟨[], trivial, fun B hB => by
          rcases List.mem_cons.mp hB with rfl | h1
          · exact hp1
          · simp only [List.mem_singleton] at h1; subst h1; exact hp2⟩
    have hneg_iff : SelectedTest θ params arityY (formulaSignTest false (.conj ψ₁ ψ₂)) ↔
        ¬ (SelectedTest θ params arityY (formulaSignTest true ψ₁) ∧
           SelectedTest θ params arityY (formulaSignTest true ψ₂)) := by
      dsimp [formulaSignTest]
      rw [selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hno ⟨hp1, hp2⟩
        exact hno ⟨[], trivial, fun B hB => by
          rcases List.mem_cons.mp hB with rfl | h1
          · exact hrej1_iff.mpr hp1
          · simp only [List.mem_singleton] at h1; subst h1; exact hrej2_iff.mpr hp2⟩
      · intro hnb ⟨ws, htuple, hall⟩
        cases ws with
        | nil =>
          exact hnb ⟨hrej1_iff.mp (hall _ (List.mem_cons_self ..)),
                     hrej2_iff.mp (hall _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))⟩
        | cons _ _ => exact False.elim htuple
    rw [hneg_iff, hpos_iff]
  | 0, .exCell _ _, hdep, _ => by dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, .exCell v ψ, hdep, hread => by
    dsimp [AuxFormula.depth] at hdep
    have hsub_ih : ∀ w : Nat, SelectedCellName θ params arityY w →
        (SelectedTest θ params arityY
            (rejectTest (formulaSignTest false (ψ.substFree (updateVarMap id v w) id))) ↔
          SelectedTest θ params arityY
            (formulaSignTest true (ψ.substFree (updateVarMap id v w) id))) := by
      intro w _
      have hrw : FormulaReadSelected θ params arityY []
          (ψ.substFree (updateVarMap id v w) id) :=
        formulaReadSelected_substFree ψ [] [] (updateVarMap id v w) id hread (fun _ h => h)
      have hdw : (ψ.substFree (updateVarMap id v w) id).depth ≤ e := by
        rw [ψ.substFree_depth]; omega
      have ih := selected_unique_formula_sign hsupply e _ hdw hrw
      rw [selected_xor_reject hsupply, ih]
      exact ⟨Classical.byContradiction, fun hp hn => hn hp⟩
    have hpos_iff : SelectedTest θ params arityY (formulaSignTest true (.exCell v ψ)) ↔
        ∃ w : Nat, SelectedCellName θ params arityY w ∧
          SelectedTest θ params arityY (formulaSignTest true (ψ.substFree (updateVarMap id v w) id)) := by
      dsimp [formulaSignTest]
      rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hnn
        obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
        cases ws with
        | nil => exact False.elim htuple
        | cons w rest =>
          cases rest with
          | nil =>
            have h1 := hall (formulaSignTest true ψ) (List.mem_singleton.mpr rfl)
            dsimp [substOpt, substTupleMaps] at h1
            rw [formulaSignTest_substFree] at h1
            exact ⟨w, htuple.1, h1⟩
          | cons _ _ => exact False.elim htuple.2
      · intro ⟨w, hcw, hpw⟩ hno
        refine hno ⟨[w], ⟨hcw, trivial⟩, fun B hB => ?_⟩
        simp only [List.mem_singleton] at hB
        subst hB
        dsimp [substOpt, substTupleMaps]
        rwa [formulaSignTest_substFree]
    have hneg_iff : SelectedTest θ params arityY (formulaSignTest false (.exCell v ψ)) ↔
        ¬ ∃ w : Nat, SelectedCellName θ params arityY w ∧
          SelectedTest θ params arityY (formulaSignTest true (ψ.substFree (updateVarMap id v w) id)) := by
      dsimp [formulaSignTest]
      rw [selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hno ⟨w, hcw, hpw⟩
        refine hno ⟨[w], ⟨hcw, trivial⟩, fun B hB => ?_⟩
        simp only [List.mem_singleton] at hB
        subst hB
        dsimp [substOpt, substTupleMaps]
        change SelectedTest θ params arityY
          (rejectTest ((formulaSignTest false ψ).substFree (updateVarMap id v w) id))
        rw [formulaSignTest_substFree]
        exact (hsub_ih w hcw).mpr hpw
      · intro hnex ⟨ws, htuple, hall⟩
        cases ws with
        | nil => exact False.elim htuple
        | cons w rest =>
          cases rest with
          | nil =>
            have h1 := hall (rejectTest (formulaSignTest false ψ)) (List.mem_singleton.mpr rfl)
            dsimp [substOpt, substTupleMaps] at h1
            change SelectedTest θ params arityY
              (rejectTest ((formulaSignTest false ψ).substFree (updateVarMap id v w) id)) at h1
            rw [formulaSignTest_substFree] at h1
            exact hnex ⟨w, htuple.1, (hsub_ih w htuple.1).mp h1⟩
          | cons _ _ => exact False.elim htuple.2
    rw [hneg_iff, hpos_iff]
  | 0, .exLabel _ _, hdep, _ => by dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, .exLabel v ψ, hdep, hread => by
    dsimp [AuxFormula.depth] at hdep
    have hsub_ih : ∀ w : Nat, SelectedLabelName θ params arityY w →
        (SelectedTest θ params arityY
            (rejectTest (formulaSignTest false (ψ.substFree id (updateVarMap id v w)))) ↔
          SelectedTest θ params arityY
            (formulaSignTest true (ψ.substFree id (updateVarMap id v w)))) := by
      intro w hlw
      have hrw : FormulaReadSelected θ params arityY []
          (ψ.substFree id (updateVarMap id v w)) :=
        formulaReadSelected_substFree ψ [v] [] id (updateVarMap id v w) hread (fun u hu => by
          dsimp [updateVarMap]
          by_cases huv : u = v
          · subst huv; simp [hlw]
          · simp only [huv, ↓reduceIte]
            rcases hu with hm | hs
            · simp only [List.mem_singleton] at hm; exact False.elim (huv hm)
            · exact Or.inr hs)
      have hdw : (ψ.substFree id (updateVarMap id v w)).depth ≤ e := by
        rw [ψ.substFree_depth]; omega
      have ih := selected_unique_formula_sign hsupply e _ hdw hrw
      rw [selected_xor_reject hsupply, ih]
      exact ⟨Classical.byContradiction, fun hp hn => hn hp⟩
    have hpos_iff : SelectedTest θ params arityY (formulaSignTest true (.exLabel v ψ)) ↔
        ∃ w : Nat, SelectedLabelName θ params arityY w ∧
          SelectedTest θ params arityY (formulaSignTest true (ψ.substFree id (updateVarMap id v w))) := by
      dsimp [formulaSignTest]
      rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hnn
        obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
        cases ws with
        | nil => exact False.elim htuple
        | cons w rest =>
          cases rest with
          | nil =>
            have h1 := hall (formulaSignTest true ψ) (List.mem_singleton.mpr rfl)
            dsimp [substOpt, substTupleMaps] at h1
            rw [formulaSignTest_substFree] at h1
            exact ⟨w, htuple.1, h1⟩
          | cons _ _ => exact False.elim htuple.2
      · intro ⟨w, hlw, hpw⟩ hno
        refine hno ⟨[w], ⟨hlw, trivial⟩, fun B hB => ?_⟩
        simp only [List.mem_singleton] at hB
        subst hB
        dsimp [substOpt, substTupleMaps]
        rwa [formulaSignTest_substFree]
    have hneg_iff : SelectedTest θ params arityY (formulaSignTest false (.exLabel v ψ)) ↔
        ¬ ∃ w : Nat, SelectedLabelName θ params arityY w ∧
          SelectedTest θ params arityY (formulaSignTest true (ψ.substFree id (updateVarMap id v w))) := by
      dsimp [formulaSignTest]
      rw [selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hno ⟨w, hlw, hpw⟩
        refine hno ⟨[w], ⟨hlw, trivial⟩, fun B hB => ?_⟩
        simp only [List.mem_singleton] at hB
        subst hB
        dsimp [substOpt, substTupleMaps]
        change SelectedTest θ params arityY
          (rejectTest ((formulaSignTest false ψ).substFree id (updateVarMap id v w)))
        rw [formulaSignTest_substFree]
        exact (hsub_ih w hlw).mpr hpw
      · intro hnex ⟨ws, htuple, hall⟩
        cases ws with
        | nil => exact False.elim htuple
        | cons w rest =>
          cases rest with
          | nil =>
            have h1 := hall (rejectTest (formulaSignTest false ψ)) (List.mem_singleton.mpr rfl)
            dsimp [substOpt, substTupleMaps] at h1
            change SelectedTest θ params arityY
              (rejectTest ((formulaSignTest false ψ).substFree id (updateVarMap id v w))) at h1
            rw [formulaSignTest_substFree] at h1
            exact hnex ⟨w, htuple.1, (hsub_ih w htuple.1).mp h1⟩
          | cons _ _ => exact False.elim htuple.2
    rw [hneg_iff, hpos_iff]
  | 0, .exNum _ _, hdep, _ => by dsimp [AuxFormula.depth] at hdep; omega
  | e + 1, .exNum v ψ, hdep, hread => by
    dsimp [AuxFormula.depth] at hdep
    have hsub_ih : ∀ w : Nat, SelectedBottomName θ params arityY w →
        (SelectedTest θ params arityY
            (rejectTest (formulaSignTest false (ψ.substFree id (updateVarMap id v w)))) ↔
          SelectedTest θ params arityY
            (formulaSignTest true (ψ.substFree id (updateVarMap id v w)))) := by
      intro w hbw
      have hlw := selectedBottom_is_selectedLabel hbw
      have hrw : FormulaReadSelected θ params arityY []
          (ψ.substFree id (updateVarMap id v w)) :=
        formulaReadSelected_substFree ψ [v] [] id (updateVarMap id v w) hread (fun u hu => by
          dsimp [updateVarMap]
          by_cases huv : u = v
          · subst huv; simp [hlw]
          · simp only [huv, ↓reduceIte]
            rcases hu with hm | hs
            · simp only [List.mem_singleton] at hm; exact False.elim (huv hm)
            · exact Or.inr hs)
      have hdw : (ψ.substFree id (updateVarMap id v w)).depth ≤ e := by
        rw [ψ.substFree_depth]; omega
      have ih := selected_unique_formula_sign hsupply e _ hdw hrw
      rw [selected_xor_reject hsupply, ih]
      exact ⟨Classical.byContradiction, fun hp hn => hn hp⟩
    have hpos_iff : SelectedTest θ params arityY (formulaSignTest true (.exNum v ψ)) ↔
        ∃ w : Nat, SelectedBottomName θ params arityY w ∧
          SelectedTest θ params arityY (formulaSignTest true (ψ.substFree id (updateVarMap id v w))) := by
      dsimp [formulaSignTest]
      rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hnn
        obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
        cases ws with
        | nil => exact False.elim htuple
        | cons w rest =>
          cases rest with
          | nil =>
            have h1 := hall (formulaSignTest true ψ) (List.mem_singleton.mpr rfl)
            dsimp [substOpt, substTupleMaps] at h1
            rw [formulaSignTest_substFree] at h1
            exact ⟨w, htuple.1, h1⟩
          | cons _ _ => exact False.elim htuple.2
      · intro ⟨w, hbw, hpw⟩ hno
        refine hno ⟨[w], ⟨hbw, trivial⟩, fun B hB => ?_⟩
        simp only [List.mem_singleton] at hB
        subst hB
        dsimp [substOpt, substTupleMaps]
        rwa [formulaSignTest_substFree]
    have hneg_iff : SelectedTest θ params arityY (formulaSignTest false (.exNum v ψ)) ↔
        ¬ ∃ w : Nat, SelectedBottomName θ params arityY w ∧
          SelectedTest θ params arityY (formulaSignTest true (ψ.substFree id (updateVarMap id v w))) := by
      dsimp [formulaSignTest]
      rw [selected_command_iff_no_selected_witness hsupply]
      constructor
      · intro hno ⟨w, hbw, hpw⟩
        refine hno ⟨[w], ⟨hbw, trivial⟩, fun B hB => ?_⟩
        simp only [List.mem_singleton] at hB
        subst hB
        dsimp [substOpt, substTupleMaps]
        change SelectedTest θ params arityY
          (rejectTest ((formulaSignTest false ψ).substFree id (updateVarMap id v w)))
        rw [formulaSignTest_substFree]
        exact (hsub_ih w hbw).mpr hpw
      · intro hnex ⟨ws, htuple, hall⟩
        cases ws with
        | nil => exact False.elim htuple
        | cons w rest =>
          cases rest with
          | nil =>
            have h1 := hall (rejectTest (formulaSignTest false ψ)) (List.mem_singleton.mpr rfl)
            dsimp [substOpt, substTupleMaps] at h1
            change SelectedTest θ params arityY
              (rejectTest ((formulaSignTest false ψ).substFree id (updateVarMap id v w))) at h1
            rw [formulaSignTest_substFree] at h1
            exact hnex ⟨w, htuple.1, (hsub_ih w htuple.1).mp h1⟩
          | cons _ _ => exact False.elim htuple.2
    rw [hneg_iff, hpos_iff]

/-- Tarski negation clause for positive selected formula sign (`line 1613`). -/
theorem selected_pos_neg_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {ψ : AuxFormula} (hread : FormulaReadSelected θ params arityY [] ψ) :
    SelectedTest θ params arityY (formulaSignTest true (.neg ψ)) ↔
      ¬ SelectedTest θ params arityY (formulaSignTest true ψ) :=
  selected_unique_formula_sign hsupply ψ.depth ψ (Nat.le_refl _) hread

/-- Tarski conjunction clause for positive selected formula sign (`line 1614`). -/
theorem selected_pos_conj_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (ψ₁ ψ₂ : AuxFormula) :
    SelectedTest θ params arityY (formulaSignTest true (.conj ψ₁ ψ₂)) ↔
      (SelectedTest θ params arityY (formulaSignTest true ψ₁) ∧
       SelectedTest θ params arityY (formulaSignTest true ψ₂)) := by
  dsimp [formulaSignTest]
  rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
  constructor
  · intro hnn
    obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
    cases ws with
    | nil =>
      exact ⟨hall _ (List.mem_cons_self ..),
             hall _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩
    | cons _ _ => exact False.elim htuple
  · intro ⟨hp1, hp2⟩ hno
    exact hno ⟨[], trivial, fun B hB => by
      rcases List.mem_cons.mp hB with rfl | h1
      · exact hp1
      · simp only [List.mem_singleton] at h1; subst h1; exact hp2⟩

/-- Tarski cell-existential clause for positive selected formula sign (`line 1615`). -/
theorem selected_pos_exCell_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (ψ : AuxFormula) :
    SelectedTest θ params arityY (formulaSignTest true (.exCell v ψ)) ↔
      ∃ w : Nat, SelectedCellName θ params arityY w ∧
        SelectedTest θ params arityY (formulaSignTest true (ψ.substFree (updateVarMap id v w) id)) := by
  dsimp [formulaSignTest]
  rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
  constructor
  · intro hnn
    obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
    cases ws with
    | nil => exact False.elim htuple
    | cons w rest =>
      cases rest with
      | nil =>
        have h1 := hall (formulaSignTest true ψ) (List.mem_singleton.mpr rfl)
        dsimp [substOpt, substTupleMaps] at h1
        rw [formulaSignTest_substFree] at h1
        exact ⟨w, htuple.1, h1⟩
      | cons _ _ => exact False.elim htuple.2
  · intro ⟨w, hcw, hpw⟩ hno
    refine hno ⟨[w], ⟨hcw, trivial⟩, fun B hB => ?_⟩
    simp only [List.mem_singleton] at hB
    subst hB
    dsimp [substOpt, substTupleMaps]
    rwa [formulaSignTest_substFree]

/-- Tarski label-existential clause for positive selected formula sign (`line 1615`). -/
theorem selected_pos_exLabel_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (ψ : AuxFormula) :
    SelectedTest θ params arityY (formulaSignTest true (.exLabel v ψ)) ↔
      ∃ w : Nat, SelectedLabelName θ params arityY w ∧
        SelectedTest θ params arityY (formulaSignTest true (ψ.substFree id (updateVarMap id v w))) := by
  dsimp [formulaSignTest]
  rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
  constructor
  · intro hnn
    obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
    cases ws with
    | nil => exact False.elim htuple
    | cons w rest =>
      cases rest with
      | nil =>
        have h1 := hall (formulaSignTest true ψ) (List.mem_singleton.mpr rfl)
        dsimp [substOpt, substTupleMaps] at h1
        rw [formulaSignTest_substFree] at h1
        exact ⟨w, htuple.1, h1⟩
      | cons _ _ => exact False.elim htuple.2
  · intro ⟨w, hlw, hpw⟩ hno
    refine hno ⟨[w], ⟨hlw, trivial⟩, fun B hB => ?_⟩
    simp only [List.mem_singleton] at hB
    subst hB
    dsimp [substOpt, substTupleMaps]
    rwa [formulaSignTest_substFree]

/-- Tarski bottom-existential clause for positive selected formula sign (`line 1615`). -/
theorem selected_pos_exNum_iff
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    (v : Nat) (ψ : AuxFormula) :
    SelectedTest θ params arityY (formulaSignTest true (.exNum v ψ)) ↔
      ∃ w : Nat, SelectedBottomName θ params arityY w ∧
        SelectedTest θ params arityY (formulaSignTest true (ψ.substFree id (updateVarMap id v w))) := by
  dsimp [formulaSignTest]
  rw [selected_xor_reject hsupply, selected_command_iff_no_selected_witness hsupply]
  constructor
  · intro hnn
    obtain ⟨ws, htuple, hall⟩ := Classical.byContradiction hnn
    cases ws with
    | nil => exact False.elim htuple
    | cons w rest =>
      cases rest with
      | nil =>
        have h1 := hall (formulaSignTest true ψ) (List.mem_singleton.mpr rfl)
        dsimp [substOpt, substTupleMaps] at h1
        rw [formulaSignTest_substFree] at h1
        exact ⟨w, htuple.1, h1⟩
      | cons _ _ => exact False.elim htuple.2
  · intro ⟨w, hbw, hpw⟩ hno
    refine hno ⟨[w], ⟨hbw, trivial⟩, fun B hB => ?_⟩
    simp only [List.mem_singleton] at hB
    subst hB
    dsimp [substOpt, substTupleMaps]
    rwa [formulaSignTest_substFree]

/-- **Domain Closure 1 (`selected_label_has_cell_name`, lines 1617–1621)**:
    Every selected label has a selected cell name for its cell! -/
theorem selected_label_has_cell_name
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {x : Nat} (hx : SelectedLabelName θ params arityY x) :
    ∃ c : Nat, SelectedCellName θ params arityY c ∧
      SelectedTest θ params arityY (.atomSign true (.labelHasCell x c)) := by
  let cmd := CondTest.command [(0, .cellSort)] [.atomSign true (.labelHasCell x 0)]
  have hnot_cmd : ¬ SelectedTest θ params arityY cmd := by
    intro hcmd
    let q : Condition :=
      { cellNames := [], labelNames := [x], bottomNames := [],
        tests := [cmd], cellPairings := [], labelPairings := [], records := [], pinsInit := true }
    have hopen := selected_common_realization hsupply q
      (fun _ h => by cases h)
      (fun w hw => by simp only [q, List.mem_singleton] at hw; subst hw; exact hx)
      (fun _ h => by cases h)
      (fun A hA => by simp only [q, List.mem_singleton] at hA; subst hA; exact hcmd)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 1 7 (Nat.le_refl 1)
    have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le 1)
    obtain ⟨htx, hqx⟩ := hreal.2.2.2.1 x (List.mem_singleton.mpr rfl)
    obtain ⟨hrk, hev_cmd⟩ := hreal.2.2.2.2.2.1 cmd (List.mem_singleton.mpr rfl)
    have hid : E.sys.actPos E.sys.idRow (tr.cols 0 cmd.rk) < s := by
      rw [E.sys.act_id]; exact hcol0.entry_lt_s hrk
    apply hev_cmd E.sys.idRow hid
    rw [asg.actBy_id hreal.1, E.sys.actCol_id]
    have hcelig := tr.prop74.fullQual_cellEligible tr.hH6 hcol0 htx hqx
    exact ⟨E.labelCell (asg.labelVal x), hcelig, rfl, trivial⟩
  have hex := Classical.byContradiction
    (fun hno => hnot_cmd ((selected_command_iff_no_selected_witness hsupply
      [(0, .cellSort)] [.atomSign true (.labelHasCell x 0)]).mpr hno))
  obtain ⟨ws, htuple, hall⟩ := hex
  cases ws with
  | nil => exact False.elim htuple
  | cons c rest =>
    cases rest with
    | nil =>
      have h1 := hall (.atomSign true (.labelHasCell x 0)) (List.mem_singleton.mpr rfl)
      dsimp [substOpt, substTupleMaps, CondTest.substFree, AuxAtom.substVars, updateVarMap] at h1
      exact ⟨c, htuple.1, h1⟩
    | cons _ _ => exact False.elim htuple.2

/-- **Domain Closure 2 (`selected_cells_common_upper`, lines 1617–1622)**:
    Any two selected cells have a selected common strict upper cell! -/
theorem selected_cells_common_upper
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {c₁ c₂ : Nat} (hc₁ : SelectedCellName θ params arityY c₁)
    (hc₂ : SelectedCellName θ params arityY c₂) :
    ∃ c : Nat, SelectedCellName θ params arityY c ∧
      SelectedTest θ params arityY (.atomSign true (.cellLt c₁ c)) ∧
      SelectedTest θ params arityY (.atomSign true (.cellLt c₂ c)) := by
  let v := 1 + max c₁ c₂
  have hne1 : c₁ ≠ v := by dsimp [v]; have := Nat.le_max_left c₁ c₂; omega
  have hne2 : c₂ ≠ v := by dsimp [v]; have := Nat.le_max_right c₁ c₂; omega
  let cmd := CondTest.command [(v, .cellSort)]
    [.atomSign true (.cellLt c₁ v), .atomSign true (.cellLt c₂ v)]
  have hnot_cmd : ¬ SelectedTest θ params arityY cmd := by
    intro hcmd
    let q : Condition :=
      { cellNames := [c₁, c₂], labelNames := [], bottomNames := [],
        tests := [cmd], cellPairings := [], labelPairings := [], records := [], pinsInit := true }
    have hopen := selected_common_realization hsupply q
      (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | h1
        · exact hc₁
        · simp only [List.mem_singleton] at h1; subst h1; exact hc₂)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun A hA => by simp only [q, List.mem_singleton] at hA; subst hA; exact hcmd)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 3 7 (by decide)
    have hreal2 := open_realization_advance E tr 2 (Nat.le_refl 1) (Nat.le_refl 3) hreal
    obtain ⟨hrk2, hev_cmd2⟩ := hreal2.2.2.2.2.2.1 cmd (List.mem_singleton.mpr rfl)
    dsimp [FailingTrial.advance] at hev_cmd2
    have hcol2 : IsColumn s tr.H (tr.cols 2) := tr.col_isColumn 2 (by decide)
    have hid : E.sys.actPos E.sys.idRow (tr.cols 2 cmd.rk) < s := by
      rw [E.sys.act_id]; exact hcol2.entry_lt_s hrk2
    have hv_ext : (asg.extendTo (tr.cols 2 0)).ValidAtTime (tr.cols 2 0) := hreal2.1
    apply hev_cmd2 E.sys.idRow hid
    rw [(asg.extendTo (tr.cols 2 0)).actBy_id hv_ext, E.sys.actCol_id]
    have hbO : E.sys.baseTop < tr.cols 0 0 := E.avail_gt_baseTop tr.avail0
    have ⟨hTop_elig, hTop_gt⟩ :=
      E.strict_upper_cell_two_edges tr.hH6 hbO (tr.edges 0 (by decide)) (tr.edges 1 (by decide))
    let cTop := CellVal.pos (tr.cols 0 0) (fun idx : Fin 6 => tr.cols 1 idx.1)
    refine ⟨cTop, hTop_elig, ?_, ?_, trivial⟩
    · dsimp [EvalCondTest, EvalAtomSign, NameAssignment.bindCell, NameAssignment.extendTo]
      simp only [hne1, ↓reduceIte]
      exact hTop_gt (asg.cellVal c₁) (hreal.1.1 c₁)
    · dsimp [EvalCondTest, EvalAtomSign, NameAssignment.bindCell, NameAssignment.extendTo]
      simp only [hne2, ↓reduceIte]
      exact hTop_gt (asg.cellVal c₂) (hreal.1.1 c₂)
  have hex := Classical.byContradiction
    (fun hno => hnot_cmd ((selected_command_iff_no_selected_witness hsupply
      [(v, .cellSort)]
      [.atomSign true (.cellLt c₁ v), .atomSign true (.cellLt c₂ v)]).mpr hno))
  obtain ⟨ws, htuple, hall⟩ := hex
  cases ws with
  | nil => exact False.elim htuple
  | cons c rest =>
    cases rest with
    | nil =>
      have h1 := hall (.atomSign true (.cellLt c₁ v)) (List.mem_cons_self ..)
      have h2 := hall (.atomSign true (.cellLt c₂ v))
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      dsimp [substOpt, substTupleMaps, CondTest.substFree, AuxAtom.substVars, updateVarMap] at h1 h2
      simp only [hne1, hne2, ↓reduceIte] at h1 h2
      exact ⟨c, htuple.1, h1, h2⟩
    | cons _ _ => exact False.elim htuple.2

/-- **Domain Closure 3 (`selected_bottom_has_succ`, lines 1618–1625)**:
    Every selected bottom number has a selected bottom successor name (via `Lemma 5.2`)! -/
theorem selected_bottom_has_succ
    {θ : BoundedArithCode} {params : List Nat} {arityY : Nat}
    (hsupply : FailingTrialSupply θ params arityY)
    {b : Nat} (hb : SelectedBottomName θ params arityY b) :
    ∃ b' : Nat, SelectedBottomName θ params arityY b' ∧
      SelectedTest θ params arityY (.atomSign true (.succAtom b b')) := by
  let v := b + 1
  have hneb : b ≠ v := by omega
  let cmd := CondTest.command [(v, .bottomSort)] [.atomSign true (.succAtom b v)]
  have hnot_cmd : ¬ SelectedTest θ params arityY cmd := by
    intro hcmd
    let q : Condition :=
      { cellNames := [], labelNames := [], bottomNames := [b],
        tests := [cmd], cellPairings := [], labelPairings := [], records := [], pinsInit := true }
    have hopen := selected_common_realization hsupply q
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun w hw => by simp only [q, List.mem_singleton] at hw; subst hw; exact hb)
      (fun A hA => by simp only [q, List.mem_singleton] at hA; subst hA; exact hcmd)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨s, E, tr, asg, _, hreal⟩ := hopen 2 6 (by decide)
    have hcol0 : IsColumn s tr.H (tr.cols 0) := tr.col_isColumn 0 (Nat.zero_le 2)
    have hT0_s : tr.cols 0 0 < s := hcol0.entry_lt_s (Nat.zero_le tr.H)
    obtain ⟨htb, hcb⟩ := hreal.2.2.2.2.1 b (List.mem_singleton.mpr rfl)
    obtain ⟨n, hen, hbeq⟩ := E.bottom_is_beta (asg.labelVal b) hcb (by rw [htb]; exact hT0_s)
    rw [htb] at hen hbeq
    have hen_succ : E.eNum (n + 1) < tr.cols 0 tr.H :=
      (E.short_edge_chain (by have := tr.hH6; omega) tr.avail0 hen).2
    have h01 : E.sys.IsEdge tr.H (tr.cols 0) (tr.cols 1) := tr.edges 0 (by decide)
    have hen_succ_T1 : E.eNum (n + 1) < tr.cols 1 0 := Nat.lt_trans hen_succ h01.2.2.1
    have hreal1 := open_realization_advance E tr 1 (Nat.le_refl 1) (Nat.le_refl 2) hreal
    obtain ⟨hrk1, hev_cmd1⟩ := hreal1.2.2.2.2.2.1 cmd (List.mem_singleton.mpr rfl)
    dsimp [FailingTrial.advance] at hev_cmd1
    have hcol1 : IsColumn s tr.H (tr.cols 1) := tr.col_isColumn 1 (by decide)
    have hT1_0_s : tr.cols 1 0 < s := hcol1.entry_lt_s (Nat.zero_le tr.H)
    have hid : E.sys.actPos E.sys.idRow (tr.cols 1 cmd.rk) < s := by
      rw [E.sys.act_id]; exact hcol1.entry_lt_s hrk1
    have hv1 : (asg.extendTo (tr.cols 1 0)).ValidAtTime (tr.cols 1 0) := hreal1.1
    apply hev_cmd1 E.sys.idRow hid
    rw [(asg.extendTo (tr.cols 1 0)).actBy_id hv1, E.sys.actCol_id]
    refine ⟨n + 1, hen_succ_T1, ?_, trivial⟩
    have hb_ext : (asg.extendTo (tr.cols 1 0)).labelVal b = E.beta n (tr.cols 1 0) := by
      dsimp [NameAssignment.extendTo, TrialLevelEnv.extLabel]
      rw [hbeq]
      exact E.slot_beta n (tr.cols 0 0) (tr.cols 1 0) E.sys.idRow
        (by rw [E.sys.act_id]; exact tr.col_zero_mono (by decide) (by decide)) hT1_0_s
    have hen_T1 : E.eNum n < tr.cols 1 0 :=
      Nat.lt_of_lt_of_le hen (tr.col_zero_mono (by decide) (by decide))
    dsimp [EvalCondTest, EvalAtomSign, NameAssignment.bindLabel]
    simp only [hneb, ↓reduceIte, hb_ext]
    rw [E.bottomNumOf?_beta n (tr.cols 1 0) hT1_0_s hen_T1,
        E.bottomNumOf?_beta (n + 1) (tr.cols 1 0) hT1_0_s hen_succ_T1]
  have hex := Classical.byContradiction
    (fun hno => hnot_cmd ((selected_command_iff_no_selected_witness hsupply
      [(v, .bottomSort)] [.atomSign true (.succAtom b v)]).mpr hno))
  obtain ⟨ws, htuple, hall⟩ := hex
  cases ws with
  | nil => exact False.elim htuple
  | cons b' rest =>
    cases rest with
    | nil =>
      have h1 := hall (.atomSign true (.succAtom b v)) (List.mem_singleton.mpr rfl)
      dsimp [substOpt, substTupleMaps, CondTest.substFree, AuxAtom.substVars, updateVarMap] at h1
      simp only [hneb, ↓reduceIte] at h1
      exact ⟨b', htuple.1, h1⟩
    | cons _ _ => exact False.elim htuple.2

end LaverTrialModel.Section8
