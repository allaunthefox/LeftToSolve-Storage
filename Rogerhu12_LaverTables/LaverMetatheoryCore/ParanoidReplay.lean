/-
  ParanoidReplay.lean
  Standalone kernel-replay and axiom-closure audit executable for `LaverMetatheoryCore`.
  - Loads `Init` as the clean base environment and `LaverMetatheoryCore` as the target;
  - Verifies zero Mathlib / external module imports (only `Init.*` and `LaverMetatheoryCore.*`);
  - Verifies zero user `unsafe` or `partial` declarations (allowing only Lean 4.37 compiler
    internal codegen auxiliaries `Name.isInternalDetail`, and verifying no theorem or safe
    constant transitively references any `unsafe`, `partial`, `opaque`, `sorryAx`, or custom axiom);
  - Replays all kernel constants through `Lean.Kernel.Environment.replay` on top of
    `baseEnv.toKernelEnv` and prints per-endpoint axiom receipts.
-/
import Lean

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def requiredEndpoints : List Name :=
  [ `LaverMetatheoryCore.LabelSegment.W_iff_forall_mem,
    `LaverMetatheoryCore.LabelSegment.W_minimal,
    `LaverMetatheoryCore.LabelSegment.bisim_refl,
    `LaverMetatheoryCore.LabelSegment.bisim_symm,
    `LaverMetatheoryCore.LabelSegment.bisim_trans,
    `LaverMetatheoryCore.LabelSegment.bisim_iff_ext,
    `LaverMetatheoryCore.LabelSegment.W_invariant_of_bisim,
    `LaverMetatheoryCore.LabelSegment.zf_extensionality,
    `LaverMetatheoryCore.LabelSegment.zf_emptyset,
    `LaverMetatheoryCore.LabelSegment.zf_pairing,
    `LaverMetatheoryCore.LabelSegment.zf_union,
    `LaverMetatheoryCore.LabelSegment.zf_separation,
    `LaverMetatheoryCore.LabelSegment.zf_foundation,
    `LaverMetatheoryCore.AdjacentSegments.embedN_inj,
    `LaverMetatheoryCore.AdjacentSegments.mem_embedN_iff,
    `LaverMetatheoryCore.AdjacentSegments.exists_Y0,
    `LaverMetatheoryCore.AdjacentSegments.exists_inductive_in_S1,
    `LaverMetatheoryCore.AdjacentSegments.zf_infinity_of_reflection,
    `LaverMetatheoryCore.AdjacentSegments.replacement_bounded_in_S1,
    `LaverMetatheoryCore.AdjacentSegments.zf_replacement_of_reflection,
    `LaverMetatheoryCore.AdjacentSegments.subset_captured_in_N0,
    `LaverMetatheoryCore.AdjacentSegments.powerset_bounded_in_S1,
    `LaverMetatheoryCore.AdjacentSegments.zf_powerset_of_reflection,
    `LaverMetatheoryCore.AckermannSegment.natAckSegment_all_W,
    `LaverMetatheoryCore.RankChain.LStage_subst,
    `LaverMetatheoryCore.RankChain.LStage_mono,
    `LaverMetatheoryCore.RankChain.refTree_no_pass,
    `LaverMetatheoryCore.RankChain.refTree_root_unsat,
    `LaverMetatheoryCore.RankChain.pure_truth_imp_LStage,
    `LaverMetatheoryCore.RankChain.elementarity_biconditional_passes_LStage,
    `LaverMetatheoryCore.RankChain.bounded_truth_imp_LStage,
    `LaverMetatheoryCore.RankChain.bounded_separation_passes_LStage,
    `LaverMetatheoryCore.StageTruthDemo.sampleRefTree_unsat ]

private partial def collectReachableAxioms
    (env : Environment) (start : Name) : IO (Std.HashSet Name × Std.HashSet Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut axiomsFound : Std.HashSet Name := {}
  let mut worklist : Array Name := #[start]
  while !worklist.isEmpty do
    let curr := worklist.back!
    worklist := worklist.pop
    if !visited.contains curr then
      visited := visited.insert curr
      if let some ci := env.find? curr then
        match ci with
        | ConstantInfo.axiomInfo _ =>
          axiomsFound := axiomsFound.insert curr
        | _ => pure ()
        for dep in ci.getUsedConstantsAsSet do
          if !visited.contains dep then
            worklist := worklist.push dep
  return (axiomsFound, visited)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let baseEnv ← importModules #[{ module := `Init }] {} 0
  let fullEnv ← importModules #[{ module := `LaverMetatheoryCore }] {} 0

  -- 1. Check module import closure: strictly `Init` and `LaverMetatheoryCore`
  for modName in fullEnv.header.moduleNames do
    let root := modName.getRoot
    if root != `Init && root != `LaverMetatheoryCore then
      IO.eprintln s!"FAIL: unexpected non-Init dependency module `{modName}`"
      return 1

  -- 2. Collect all constants added by `LaverMetatheoryCore`
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (nm, ci) in fullEnv.constants.map₂ do
    if !baseEnv.contains nm then
      newConsts := newConsts.insert nm ci
  for (nm, ci) in fullEnv.constants.map₁ do
    if !baseEnv.contains nm then
      if !newConsts.contains nm then
        newConsts := newConsts.insert nm ci

  if newConsts.isEmpty then
    IO.eprintln "FAIL: zero new constants found in LaverMetatheoryCore"
    return 1

  -- 3. Audit safety, compiler-internal flags, and axiom closure
  let mut kernelReplayCount : Nat := 0
  let mut internalCodegenSkipped : Nat := 0
  let mut allAxioms : Std.HashSet Name := {}
  for (nm, ci) in newConsts do
    if ci.isUnsafe || ci.isPartial then
      if !nm.isInternalDetail then
        IO.eprintln s!"FAIL: non-internal unsafe/partial declaration `{nm}`"
        return 1
      internalCodegenSkipped := internalCodegenSkipped + 1
    else
      kernelReplayCount := kernelReplayCount + 1
      match ci with
      | ConstantInfo.axiomInfo _ =>
        IO.eprintln s!"FAIL: custom axiom `{nm}` declared in LaverMetatheoryCore"
        return 1
      | ConstantInfo.opaqueInfo _ =>
        IO.eprintln s!"FAIL: opaque declaration `{nm}` declared in LaverMetatheoryCore"
        return 1
      | _ => pure ()
      let (axs, used) ← collectReachableAxioms fullEnv nm
      if used.contains ``sorryAx then
        IO.eprintln s!"FAIL: `sorryAx` reachable from `{nm}`"
        return 1
      for u in used do
        if !baseEnv.contains u then
          if let some uci := fullEnv.find? u then
            if uci.isUnsafe || uci.isPartial then
              IO.eprintln s!"FAIL: safe constant `{nm}` depends on unsafe/partial `{u}`"
              return 1
      for ax in axs do
        allAxioms := allAxioms.insert ax
        if !allowedAxioms.contains ax then
          IO.eprintln s!"FAIL: unapproved axiom `{ax}` reachable from `{nm}`"
          return 1

  -- 4. Verify all 33 required theorem endpoints exist and are theorem declarations
  for ep in requiredEndpoints do
    match fullEnv.find? ep with
    | none =>
      IO.eprintln s!"FAIL: missing required theorem endpoint `{ep}`"
      return 1
    | some ci =>
      match ci with
      | ConstantInfo.thmInfo _ => pure ()
      | _ =>
        IO.eprintln s!"FAIL: endpoint `{ep}` is not a `theorem` declaration"
        return 1

  -- 5. Fresh kernel replay via `Lean.Kernel.Environment.replay`
  let replayedKernelEnv ← Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  for ep in requiredEndpoints do
    if !(Lean.Environment.ofKernelEnv replayedKernelEnv).contains ep then
      IO.eprintln s!"FAIL: endpoint `{ep}` missing from replayed kernel environment"
      return 1

  let mut axList : Array String := #[]
  for ax in allAxioms do
    axList := axList.push ax.toString
  axList := axList.qsort (· < ·)

  IO.println "PASS: LaverMetatheoryCore zero-Mathlib (`Init`-only) audit & fresh kernel replay succeeded"
  IO.println s!"  modules_in_closure = {fullEnv.header.moduleNames.size}"
  IO.println s!"  total_new_env_entries = {newConsts.size}"
  IO.println s!"  kernel_constants_replayed = {kernelReplayCount}"
  IO.println s!"  compiler_internal_codegen_entries = {internalCodegenSkipped}"
  IO.println s!"  verified_theorem_endpoints = {requiredEndpoints.length}/33"
  IO.println s!"  reachable_axioms = {axList.toList}"
  for ep in requiredEndpoints do
    let (axs, _) ← collectReachableAxioms fullEnv ep
    let mut epAx : Array String := #[]
    for a in axs do
      epAx := epAx.push a.toString
    epAx := epAx.qsort (· < ·)
    IO.println s!"  [THM] {ep} : axioms={epAx.toList}"
  return 0
