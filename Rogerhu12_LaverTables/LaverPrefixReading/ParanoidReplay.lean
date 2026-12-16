import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def headlineTargets : List Name := [
  `LaverPrefixReading.RowSystem.lemma71_cov_id,
  `LaverPrefixReading.RowSystem.zigzag_M_eq,
  `LaverPrefixReading.RowSystem.zigzag_M_act,
  `LaverPrefixReading.lemma51_short_edge,
  `LaverPrefixReading.PrefixTest.lemma53_compression,
  `LaverPrefixReading.PrefixTest.lemma53_compression_reject,
  `LaverPrefixReading.LaverTable.laverRowSystem,
  `LaverPrefixReading.LaverTable.vTrunc_rawMul,
  `LaverPrefixReading.LaverTable.laverA2_J1_zero,
  `LaverPrefixReading.LaverTable.laverA3_J1_orbit,
  `LaverPrefixReading.lemma61_back_order,
  `LaverPrefixReading.lemma62_sign_dual,
  `LaverPrefixReading.guarded_signs_mono,
  `LaverPrefixReading.guarded_complementary,
  `LaverPrefixReading.guarded_clash_opposite_sign,
  `LaverPrefixReading.reject_guarded_down,
  `LaverPrefixReading.reject_guarded_up,
  `LaverPrefixReading.costChain6_closes,
  `LaverPrefixReading.lemma71_read_invariance_all_slots,
  `LaverPrefixReading.lemma72_extract_store,
  `LaverPrefixReading.lemma72_extract_recover,
  `LaverPrefixReading.prop73_record_legal,
  `LaverPrefixReading.prop73_qualify_in_two_edges,
  `LaverPrefixReading.closure1_guarded_to_reading,
  `LaverPrefixReading.closure2_reading_to_guarded,
  `LaverPrefixReading.dual_rejections_clash_at_T,
  `LaverPrefixReading.dual_readings_clash_at_T,
  `LaverPrefixReading.prop74_qualification,
  `LaverPrefixReading.prop74_reading_clash
]

partial def collectReachableAxioms (env : Environment) (roots : List Name) :
    NameSet × NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut foundAxioms : NameSet := {}
  let mut stack : List Name := roots
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if !visited.contains n then
        visited := visited.insert n
        if let some cinfo := env.find? n then
          match cinfo with
          | .axiomInfo _ =>
            foundAxioms := foundAxioms.insert n
          | _ => pure ()
          for dep in cinfo.getUsedConstantsAsSet do
            if !visited.contains dep then
              stack := dep :: stack
  return (visited, foundAxioms)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let baseEnv ← importModules #[{ module := `Init }] {} (trustLevel := 0) (loadExts := false)
  let fullEnv ← importModules #[{ module := `LaverPrefixReading }] {} (trustLevel := 0) (loadExts := false)
  let newConsts : Std.HashMap Name ConstantInfo :=
    fullEnv.constants.fold (init := {}) fun acc name cinfo =>
      if baseEnv.contains name then acc else acc.insert name cinfo
  let kernelConsts : Std.HashMap Name ConstantInfo :=
    newConsts.fold (init := {}) fun acc name cinfo =>
      if cinfo.isUnsafe || cinfo.isPartial then acc else acc.insert name cinfo
  IO.println s!"[ParanoidReplay] Replaying {kernelConsts.size} safe kernel declarations ({newConsts.size} total env entries) of LaverPrefixReading from scratch in fresh C++ kernel..."
  let replayedKernelEnv ← Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  IO.println s!"[ParanoidReplay] Fresh C++ kernel replay SUCCEEDED ({kernelConsts.size}/{kernelConsts.size} safe kernel declarations)."

  let mut violations : List (Name × Name) := []
  let mut rootNames : List Name := []
  for (name, cinfo) in newConsts.toList do
    if !(cinfo.isUnsafe || cinfo.isPartial) then
      rootNames := name :: rootNames
      if (replayedKernelEnv.find? name).isNone then
        violations := (name, `missing_in_kernel) :: violations
    else if !name.isInternalDetail then
      violations := (name, `user_unsafe_or_partial_forbidden) :: violations
    match cinfo with
    | .axiomInfo _ => violations := (name, name) :: violations
    | .opaqueInfo _ =>
      if !(cinfo.isUnsafe || cinfo.isPartial) then
        violations := (name, `opaque_forbidden) :: violations
    | _ => pure ()

  let (_, reachableAxioms) := collectReachableAxioms fullEnv rootNames
  for ax in reachableAxioms.toList do
    if !(allowedAxioms.contains ax) then
      violations := (`package_closure, ax) :: violations

  if !violations.isEmpty then
    IO.eprintln "[ParanoidReplay] FATAL AXIOM/ESCAPE-HATCH VIOLATIONS:"
    for (d, ax) in violations do
      IO.eprintln s!"  {d} -> {ax}"
    return 1

  let pkgAxStr := String.intercalate ", " (reachableAxioms.toList.map Name.toString)
  IO.println s!"[ParanoidReplay] Full-package DAG axiom audit PASSED across all {kernelConsts.size} safe decls: reachable axioms = [{pkgAxStr}]."

  let mut headlineZero : Nat := 0
  for tgt in headlineTargets do
    if !fullEnv.contains tgt then
      IO.eprintln s!"[ParanoidReplay] Missing target {tgt}"
      return 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms tgt) fullEnv)
    for ax in axs do
      if !(allowedAxioms.contains ax) then
        IO.eprintln s!"[ParanoidReplay] Disallowed axiom {ax} in {tgt}"
        return 1
    if axs.isEmpty then
      headlineZero := headlineZero + 1
    let axStr := String.intercalate ", " (axs.toList.map Name.toString)
    IO.println s!"  * {tgt} => [{axStr}]"
  IO.println s!"[ParanoidReplay] Headline targets audited via Lean.collectAxioms: {headlineTargets.length}/{headlineTargets.length} ({headlineZero} strictly [])."
  return 0
