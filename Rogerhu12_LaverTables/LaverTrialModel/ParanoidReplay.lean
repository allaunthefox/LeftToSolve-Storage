/-
  ParanoidReplay.lean
  Standalone O(V + E) DAG axiom-closure & trustLevel=0 fresh C++ kernel replay executable
  for `LaverTrialModel` (zero-Mathlib, `Init`-only, Lean v4.37.0-rc2).
-/
import Lean

open Lean

abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def headlineSubstrings : List String := [
  "lemma4_1_upper_layers",
  "prop4_2_trace_algebra_and_period",
  "trace_target_lowering",
  "trace_left_distrib",
  "trace_powers_reach_id",
  "period_ge_two_pow_of_crit_orbit",
  "lemma4_3_wholeness_to_TE_orbit",
  "prop4_4_upper_reflection",
  "open_realization_truncate",
  "open_realization_advance",
  "open_realization_act",
  "open_extend_command_dichotomy",
  "open_extend_pairing",
  "open_extend_record",
  "selected_common_realization",
  "selected_command_iff_no_selected_witness",
  "selected_xor_reject",
  "selected_unique_formula_sign",
  "lemma6_2_no_both_signs",
  "congr_equiv",
  "sat_congr_invariant",
  "lemma8_1_model_h",
  "lemma8_1_raw_separation_8_3",
  "lemma8_2_bottom_cell_induction",
  "bottom_exp_total",
  "lemma8_2_common_numerical_realization",
  "lemma8_2_boundedPred_agreement",
  "theorem5_1_finite_witness_contrapositive",
  "theorem5_1_finite_witness",
  "witness_A3_ld_and_period_ge_four",
  "neg_ctrl_1_noncrossing_no_target_lowering",
  "neg_ctrl_2_period_bound_sharp",
  "neg_ctrl_3_decision_equiv_fails_without_common_realization",
  "neg_ctrl_4_no_fixation_above_critical_cell",
  "neg_ctrl_5_short_edge_descent_fails_insufficient_height",
  "neg_ctrl_6_fixation_fails_without_back_order_monotonicity"
]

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
  let fullEnv ← importModules #[{ module := `LaverTrialModel }] {} 0

  -- 1. Verify import closure is strictly `Init` and `LaverTrialModel` (zero Mathlib)
  for modName in fullEnv.header.moduleNames do
    let root := modName.getRoot
    if root != `Init && root != `LaverTrialModel then
      IO.eprintln s!"[ParanoidReplay] FAIL: unexpected external dependency module `{modName}`"
      return 1

  -- 2. Partition newly added constants, forbidding user `unsafe`/`partial`/`axiom`/`opaque`
  let mut allNew : Std.HashMap Name ConstantInfo := {}
  for (nm, ci) in fullEnv.constants.map₂ do
    if !baseEnv.contains nm then
      allNew := allNew.insert nm ci
  for (nm, ci) in fullEnv.constants.map₁ do
    if !baseEnv.contains nm && !allNew.contains nm then
      allNew := allNew.insert nm ci

  if allNew.isEmpty then
    IO.eprintln "[ParanoidReplay] FAIL: zero new constants found in LaverTrialModel"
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
        IO.eprintln s!"[ParanoidReplay] FAIL: custom axiom `{nm}` declared in LaverTrialModel"
        return 1
      | _ => pure ()
      safeConsts := safeConsts.insert nm ci
      safeRoots := nm :: safeRoots

  -- 3. Single O(V + E) whole-package DAG traversal over all safe declarations
  let (visitedAll, reachableAxioms) := collectPackageDAG fullEnv safeRoots
  if visitedAll.contains ``sorryAx then
    IO.eprintln "[ParanoidReplay] FAIL: placeholder axiom reachable in package DAG"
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

  -- 5. Resolve and audit all 36 headline theorem endpoints via `Lean.collectAxioms`
  let mut headlineTargets : List Name := []
  for sub in headlineSubstrings do
    let matchesForSub := safeRoots.filter fun n =>
      let comps := n.components
      match comps.getLast? with
      | some last => last.toString == sub
      | none => false
    match matchesForSub with
    | [] =>
      IO.eprintln s!"[ParanoidReplay] FAIL: missing headline target `{sub}`"
      return 1
    | h :: _ => headlineTargets := h :: headlineTargets

  let mut headlineZero : Nat := 0
  for tgt in headlineTargets.reverse do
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
    let axs : Array Name := ((Lean.collectAxioms tgt : EnvM (Array Name)).run fullEnv).run
    for ax in axs do
      if !allowedAxioms.contains ax then
        IO.eprintln s!"[ParanoidReplay] FAIL: unapproved axiom `{ax}` on `{tgt}`"
        return 1
    let mut axList : Array String := axs.map (·.toString)
    axList := axList.qsort (· < ·)
    if axs.isEmpty then
      headlineZero := headlineZero + 1
    IO.println s!"  [ENDPOINT] {tgt} : axioms = {axList.toList}"

  IO.println s!"[ParanoidReplay] ALL {headlineTargets.length}/{headlineTargets.length} HEADLINE ENDPOINTS VERIFIED ({headlineZero} strictly zero-axiom `[]`)."
  return 0
