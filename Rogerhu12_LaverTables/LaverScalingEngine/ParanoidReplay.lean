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
  `LaverScalingEngine.lemma_3_1_monogenic,
  `LaverScalingEngine.laver_unique,
  `LaverScalingEngine.laver_left_distrib,
  `LaverScalingEngine.laver_proj_le,
  `LaverScalingEngine.period_lift_succ,
  `LaverScalingEngine.vTrunc_laver_eq_J_vTrunc,
  `LaverScalingEngine.J_strictMono,
  `LaverScalingEngine.fix_iff_le_crit,
  `LaverScalingEngine.row_acteq_comp,
  `LaverScalingEngine.crit_rowApp,
  `LaverScalingEngine.fix_rowApp,
  `LaverScalingEngine.row_id_comp,
  `LaverScalingEngine.row_id_distrib,
  `LaverScalingEngine.pSeq_qThresh,
  `LaverScalingEngine.qThresh_strictMono,
  `LaverScalingEngine.J_one_eq_min_jStar,
  `LaverScalingEngine.edge_transport,
  `LaverScalingEngine.edge_trans,
  `LaverScalingEngine.edge_trunc,
  `LaverScalingEngine.cellEligible_transport,
  `LaverScalingEngine.cellEligible_of_edge,
  `LaverScalingEngine.two_edge_upper_cell,
  `LaverScalingEngine.lemma_5_2_short_edge,
  `LaverScalingEngine.Trial.admits_truncateLength,
  `LaverScalingEngine.lemma_10_1_shift,
  `LaverScalingEngine.laver_shift_row_mul,
  `LaverScalingEngine.lemma_10_1_shift_trans,
  `LaverScalingEngine.lemma_10_2_insert,
  `LaverScalingEngine.corollary_10_3_secondbit_char,
  `LaverScalingEngine.corollary_10_3_secondbit,
  `LaverScalingEngine.stutterBits_trailing_ones,
  `LaverScalingEngine.lemma_11_1_scale,
  `LaverScalingEngine.scale_crossing_triples,
  `LaverScalingEngine.scale_block_bound_at_L,
  `LaverScalingEngine.scale_block_bound_t0_general,
  `LaverScalingEngine.uSeq_eq_partialSum_sub_one,
  `LaverScalingEngine.deltaVal_eq,
  `LaverScalingEngine.workLevel_eq_qThresh,
  `LaverScalingEngine.rescaledU_orbitTriple,
  `LaverScalingEngine.two_mul_jStar_le_succ,
  `LaverScalingEngine.scaledK_orbit_props,
  `LaverScalingEngine.trial_at_fixed_scale,
  `LaverScalingEngine.two_mul_cube_le_two_pow,
  `LaverScalingEngine.proposition_12_1_small,
  `LaverScalingEngine.witness_A2_table,
  `LaverScalingEngine.witness_pSeq_1_to_5,
  `LaverScalingEngine.witness_section5_eVal_rfl,
  `LaverScalingEngine.witness_section5_edge,
  `LaverScalingEngine.witness_lemma_10_1_shift_rfl,
  `LaverScalingEngine.witness_lemma_10_2_insert_rfl,
  `LaverScalingEngine.witness_corollary_10_3_rfl,
  `LaverScalingEngine.witness_lemma_11_1_m0_rfl,
  `LaverScalingEngine.witness_lemma_11_1_m1,
  `LaverScalingEngine.witness_section12_params_rfl,
  `LaverScalingEngine.neg_ctrl_nat_rowComp_truncation,
  `LaverScalingEngine.neg_ctrl_fix_above_level,
  `LaverScalingEngine.neg_ctrl_lemma_10_1_strict_drop_rem,
  `LaverScalingEngine.neg_ctrl_lemma_10_1_drop_isPow2,
  `LaverScalingEngine.scaling_line28_strict_iff_nonStrict,
  `LaverScalingEngine.neg_ctrl_scaling_detached_line33,
  `LaverScalingEngine.neg_ctrl_scaling_block_hypotheses_sharp,
  `LaverScalingEngine.neg_ctrl_block_repeat_vs_stutter,
  `LaverScalingEngine.neg_ctrl_prop12_scale_floor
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
  let baseEnv ← importModules #[{ module := `Init }] {}
  let fullEnv ← importModules #[{ module := `LaverScalingEngine }] {}
  let newConsts : Std.HashMap Name ConstantInfo :=
    fullEnv.constants.fold (init := {}) fun acc name cinfo =>
      if baseEnv.contains name then acc else acc.insert name cinfo
  IO.println s!"[ParanoidReplay] Replaying {newConsts.size} declarations of LaverScalingEngine from scratch in fresh C++ kernel..."
  let _ ← Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  IO.println s!"[ParanoidReplay] Fresh C++ kernel replay SUCCEEDED ({newConsts.size}/{newConsts.size})."

  let mut violations : List (Name × Name) := []
  let mut rootNames : List Name := []
  for (name, cinfo) in newConsts.toList do
    rootNames := name :: rootNames
    match cinfo with
    | .axiomInfo _ => violations := (name, name) :: violations
    | .opaqueInfo _ => violations := (name, `opaque_forbidden) :: violations
    | _ => pure ()

  let (_, reachableAxioms) := collectReachableAxioms fullEnv rootNames
  for ax in reachableAxioms.toList do
    if !(allowedAxioms.contains ax) then
      violations := (`package_closure, ax) :: violations

  if !violations.isEmpty then
    IO.eprintln "[ParanoidReplay] FATAL AXIOM VIOLATIONS:"
    for (d, ax) in violations do
      IO.eprintln s!"  {d} -> {ax}"
    return 1

  let pkgAxStr := String.intercalate ", " (reachableAxioms.toList.map Name.toString)
  IO.println s!"[ParanoidReplay] Full-package DAG axiom audit PASSED across all {newConsts.size} decls: reachable axioms = [{pkgAxStr}]."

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
