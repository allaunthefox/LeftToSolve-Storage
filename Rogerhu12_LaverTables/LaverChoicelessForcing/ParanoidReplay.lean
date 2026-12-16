/-
  ParanoidReplay.lean
  Standalone O(V + E) DAG axiom-closure & trustLevel=0 fresh C++ kernel replay executable
  for `LaverChoicelessForcing` (zero-Mathlib, `Init`-only, Lean v4.37.0-rc2).
-/
import Lean

open Lean

abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def headlineTargets : List Name :=
  [ -- Module 1: DependentChoice.lean (Section 15.1 & Section 16.2 Lévy singular upgrade)
    `LaverChoicelessForcing.dc_zero,
    `LaverChoicelessForcing.ac_of_dc,
    `LaverChoicelessForcing.dc_succ_of_dc,
    `LaverChoicelessForcing.dc_nat_all,
    `LaverChoicelessForcing.dc_of_singular_cofinality,
    `LaverChoicelessForcing.dc_first_failure_regular,
    `LaverChoicelessForcing.levy_singular_dc_upgrade,
    `LaverChoicelessForcing.hartogs_succ_regular_of_dc,
    `LaverChoicelessForcing.closed_poset_decides_short_seq,
    `LaverChoicelessForcing.closed_poset_preserves_dc,
    `LaverChoicelessForcing.closed_poset_preserves_regular,
    -- Module 2: WoodinCollapse.lean (Section 15.1 & Section 15.2 Lemma 15.1)
    `LaverChoicelessForcing.lexLt_irrefl,
    `LaverChoicelessForcing.lexLt_trans,
    `LaverChoicelessForcing.lexLt_trichotomous,
    `LaverChoicelessForcing.lexLt_wf,
    `LaverChoicelessForcing.canonical_wellOrder_collapse_unique,
    `LaverChoicelessForcing.woodin_union_is_condition,
    `LaverChoicelessForcing.woodin_column_dense_extend,
    `LaverChoicelessForcing.woodin_generic_injects_rank,
    `LaverChoicelessForcing.joinWoodinCond_exists,
    `LaverChoicelessForcing.woodin_split_iso,
    `LaverChoicelessForcing.woodin_left_factor_fixed,
    `LaverChoicelessForcing.wellOrder_from_earliest_name,
    `LaverChoicelessForcing.lemma15_1_preserves_delta_regular,
    `LaverChoicelessForcing.lemma15_1_self_jump_transfer,
    -- Module 3: TailSpliceAndLift.lean (Section 16: ≤_H, Lemma 16.1, Lemma 16.2, Master, Theorem 16.3)
    `LaverChoicelessForcing.tailLe_refl,
    `LaverChoicelessForcing.tailLe_trans,
    `LaverChoicelessForcing.filter_contains_from_prefix_and_tailLe,
    `LaverChoicelessForcing.lemma16_1_ground_comparison,
    `LaverChoicelessForcing.lemma16_1_directed_tail_union,
    `LaverChoicelessForcing.direct_limit_support_joint_bound,
    `LaverChoicelessForcing.lemma16_2_rank_stabilization,
    `LaverChoicelessForcing.master_condition_base,
    `LaverChoicelessForcing.image_prefix_in_generic,
    `LaverChoicelessForcing.image_tails_directed,
    `LaverChoicelessForcing.master_support_bound,
    `LaverChoicelessForcing.master_coord_value_bound,
    `LaverChoicelessForcing.master_condition_step,
    `LaverChoicelessForcing.master_condition_m_steps,
    `LaverChoicelessForcing.small_stage_generic_inclusion,
    `LaverChoicelessForcing.elementary_name_lift_at_small_stage,
    `LaverChoicelessForcing.theorem16_3_stable_stage_lift,
    `LaverChoicelessForcing.corollary16_4_arithmetic_conservativity,
    -- Module 4: WitnessesAndControls.lean (7 positive witnesses + 7 negative controls)
    `LaverChoicelessForcing.witness_lexLt_3x4_chain,
    `LaverChoicelessForcing.witness_woodin_column_dense_concrete,
    `LaverChoicelessForcing.witness_woodin_union_concrete,
    `LaverChoicelessForcing.witness_woodin_split_iso_concrete,
    `LaverChoicelessForcing.witness_dc_cofinal_split_concrete,
    `LaverChoicelessForcing.witness_two_step_tailLe_concrete,
    `LaverChoicelessForcing.witness_master_m1_final_delta_concrete,
    `LaverChoicelessForcing.neg_ctrl_incompatible_woodin_union,
    `LaverChoicelessForcing.neg_ctrl_domain_overflow_at_size_d,
    `LaverChoicelessForcing.neg_ctrl_dc_omega_not_from_dc_lt_omega,
    `LaverChoicelessForcing.neg_ctrl_tailLe_not_trans_without_directedness,
    `LaverChoicelessForcing.neg_ctrl_projection_filter_fallacy,
    `LaverChoicelessForcing.neg_ctrl_order_drop_necessary_incompleteness,
    `LaverChoicelessForcing.neg_ctrl_cannot_apply_j_to_Q_Lambda ]

/-- Single-pass `O(V + E)` DAG traversal over `cinfo.getUsedConstantsAsSet` with a `NameSet`
    visited cache, collecting all reachable nodes and all reachable axioms across `roots`. -/
private partial def collectPackageDAG (env : Environment) (roots : List Name) :
    NameSet × NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut foundAxioms : NameSet := {}
  let mut stack : List Name := roots
  while !stack.isEmpty do
    match stack with
    | [] => break
    | curr :: rest =>
      stack := rest
      if !visited.contains curr then
        visited := visited.insert curr
        if let some cinfo := env.find? curr then
          match cinfo with
          | .axiomInfo _ =>
            foundAxioms := foundAxioms.insert curr
          | _ => pure ()
          for dep in cinfo.getUsedConstantsAsSet do
            if !visited.contains dep then
              stack := dep :: stack
  return (visited, foundAxioms)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let baseEnv ← importModules #[{ module := `Init }] {} 0
  let fullEnv ← importModules #[{ module := `LaverChoicelessForcing }] {} 0

  -- 1. Verify import closure is strictly `Init` and `LaverChoicelessForcing` (zero Mathlib)
  for modName in fullEnv.header.moduleNames do
    let root := modName.getRoot
    if root != `Init && root != `LaverChoicelessForcing then
      IO.eprintln s!"[ParanoidReplay] FAIL: unexpected external dependency module `{modName}`"
      return 1

  -- 2. Partition newly added constants, forbidding user `unsafe`/`partial`/`axiom`/`opaque`
  --    while skipping compiler-internal IR stubs (`cinfo.isUnsafe || cinfo.isPartial` with `isInternalDetail`)
  let mut allNew : Std.HashMap Name ConstantInfo := {}
  for (nm, ci) in fullEnv.constants.map₂ do
    if !baseEnv.contains nm then
      allNew := allNew.insert nm ci
  for (nm, ci) in fullEnv.constants.map₁ do
    if !baseEnv.contains nm && !allNew.contains nm then
      allNew := allNew.insert nm ci

  if allNew.isEmpty then
    IO.eprintln "[ParanoidReplay] FAIL: zero new constants found in LaverChoicelessForcing"
    return 1

  let mut safeConsts : Std.HashMap Name ConstantInfo := {}
  let mut safeRoots : List Name := []
  let mut internalSkipped : Nat := 0

  for (nm, ci) in allNew do
    if ci.isUnsafe || ci.isPartial then
      if !nm.isInternalDetail then
        IO.eprintln s!"[ParanoidReplay] FAIL: non-internal unsafe/partial declaration `{nm}`"
        return 1
      internalSkipped := internalSkipped + 1
    else
      match ci with
      | .axiomInfo _ =>
        IO.eprintln s!"[ParanoidReplay] FAIL: custom axiom `{nm}` declared in LaverChoicelessForcing"
        return 1
      | .opaqueInfo _ =>
        IO.eprintln s!"[ParanoidReplay] FAIL: opaque declaration `{nm}` declared in LaverChoicelessForcing"
        return 1
      | _ => pure ()
      safeConsts := safeConsts.insert nm ci
      safeRoots := nm :: safeRoots

  -- 3. Single O(V + E) whole-package DAG traversal over all safe declarations
  let (visitedAll, reachableAxioms) := collectPackageDAG fullEnv safeRoots
  if visitedAll.contains ``sorryAx then
    IO.eprintln "[ParanoidReplay] FAIL: `sorryAx` reachable in package DAG"
    return 1
  for u in visitedAll.toList do
    if !baseEnv.contains u then
      if let some uci := fullEnv.find? u then
        if uci.isUnsafe || uci.isPartial then
          IO.eprintln s!"[ParanoidReplay] FAIL: safe declaration depends on unsafe/partial `{u}`"
          return 1
  for ax in reachableAxioms.toList do
    if !allowedAxioms.contains ax then
      IO.eprintln s!"[ParanoidReplay] FAIL: unapproved axiom `{ax}` reachable in package DAG"
      return 1

  -- 4. Fresh C++ kernel replay at trustLevel=0 via `Lean.Kernel.Environment.replay`
  IO.println s!"[ParanoidReplay] Replaying {safeConsts.size} safe kernel declarations (skipping {internalSkipped} compiler-internal IR stubs) at trustLevel=0..."
  let replayedKernelEnv ← Lean.Kernel.Environment.replay safeConsts baseEnv.toKernelEnv
  let replayedEnv := Lean.Environment.ofKernelEnv replayedKernelEnv
  for (nm, _) in safeConsts do
    if replayedEnv.find? nm |>.isNone then
      IO.eprintln s!"[ParanoidReplay] FAIL: safe constant `{nm}` missing after fresh kernel replay"
      return 1
  IO.println s!"[ParanoidReplay] Fresh C++ kernel replay SUCCEEDED ({safeConsts.size}/{safeConsts.size} safe declarations; total env entries = {allNew.size})."

  let mut pkgAxArr : Array String := #[]
  for ax in reachableAxioms.toList do
    pkgAxArr := pkgAxArr.push ax.toString
  pkgAxArr := pkgAxArr.qsort (· < ·)
  IO.println s!"[ParanoidReplay] O(V + E) full-package DAG audit PASSED: modules={fullEnv.header.moduleNames.size}, reachable_axioms={pkgAxArr.toList}"

  -- 5. Per-endpoint `Lean.collectAxioms` audit on all headline theorem targets
  let mut headlineZero : Nat := 0
  for tgt in headlineTargets do
    match fullEnv.find? tgt with
    | none =>
      IO.eprintln s!"[ParanoidReplay] FAIL: missing headline target `{tgt}`"
      return 1
    | some ci =>
      match ci with
      | .thmInfo _ => pure ()
      | _ =>
        IO.eprintln s!"[ParanoidReplay] FAIL: headline target `{tgt}` is not a `theorem`"
        return 1
    if replayedEnv.find? tgt |>.isNone then
      IO.eprintln s!"[ParanoidReplay] FAIL: headline target `{tgt}` missing in replayed kernel env"
      return 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms tgt) fullEnv)
    for ax in axs do
      if !allowedAxioms.contains ax then
        IO.eprintln s!"[ParanoidReplay] FAIL: disallowed axiom `{ax}` in `{tgt}`"
        return 1
    if axs.isEmpty then
      headlineZero := headlineZero + 1
    let mut epAx : Array String := #[]
    for ax in axs do
      epAx := epAx.push ax.toString
    epAx := epAx.qsort (· < ·)
    IO.println s!"  [THM] {tgt} => {epAx.toList}"

  IO.println s!"[ParanoidReplay] Headline theorem endpoints audited via Lean.collectAxioms: {headlineTargets.length}/{headlineTargets.length} ({headlineZero} strictly [])."
  return 0
