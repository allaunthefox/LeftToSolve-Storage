/-
  ParanoidReplay.lean
  Standalone zero-trust (`trustLevel := 0`) kernel replay and `O(V + E)` whole-package
  DAG axiom auditor for `LaverHugeReflection`.
-/

import Lean

open Lean

/-- Minimal `MonadEnv` reader for `Lean.collectAxioms`. -/
abbrev EnvReader := ReaderT Environment Id

instance : MonadEnv EnvReader where
  getEnv := read
  modifyEnv _ := pure ()

def runCollectAxioms (env : Environment) (n : Name) : Array Name :=
  Id.run (ReaderT.run (Lean.collectAxioms n) env)

def isPkgModule (modName : Name) : Bool :=
  modName == `LaverHugeReflection || (`LaverHugeReflection).isPrefixOf modName

def allowedStandardAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def headlineTargets : Array Name := #[
  -- Section 14 (Definition 14.1, Proposition 14.2, Ultrapower & Section 14.1)
  `LaverHugeReflection.Section14.HugeMeasure,
  `LaverHugeReflection.Section14.prop14_2_embedding_to_huge_measure,
  `LaverHugeReflection.Section14.ultrapower_no_omega_descending,
  `LaverHugeReflection.Section14.ultrapower_fixes_below_crit,
  `LaverHugeReflection.Section14.ultrapower_identity_eq_image_tau,
  `LaverHugeReflection.Section14.ultrapower_tau_seq_closure,
  `LaverHugeReflection.Section14.prop14_2_ultrapower_seed_and_closure,
  `LaverHugeReflection.Section14.prop14_3_shifted_crit_reflection,
  `LaverHugeReflection.Section14.prop14_2_scheme_prov_equiv,
  `LaverHugeReflection.Section14.prop14_3_fixed_order_separation,
  -- Sections 17 & 18 (Hilbert calculus, HBL Löb, Prop 17.1, Thm 18.1, (18.4), (18.8))
  `LaverHugeReflection.Section17And18.hilbert_deduction,
  `LaverHugeReflection.Section17And18.syntactic_loeb_proof,
  `LaverHugeReflection.Section17And18.loeb_discharge_neg_LT,
  `LaverHugeReflection.Section17And18.dischargePremisesPi02_extract_witness,
  `LaverHugeReflection.Section17And18.u2_fixed_rank_satisfies_all_orders,
  `LaverHugeReflection.Section17And18.prop17_1_hierarchy_separation,
  `LaverHugeReflection.Section17And18.jeon_question_7_3_equiconsistency,
  `LaverHugeReflection.Section17And18.theorem18_1_comparison_all,
  `LaverHugeReflection.Section17And18.loeb_discharge_all_listed,
  `LaverHugeReflection.Section17And18.theorem18_8_strict_strength_ordering,
  -- Section 18.3 & Unboundedness (Thm 18.2, Cor 18.3, Thm 1.1 / A / B)
  `LaverHugeReflection.Section18Domination.theorem18_2_growth_main,
  `LaverHugeReflection.Section18Domination.run_deterministic_unique,
  `LaverHugeReflection.Section18Domination.output_lt_encodeTrace,
  `LaverHugeReflection.Section18Domination.corollary18_3_register_program_domination,
  `LaverHugeReflection.Section18Domination.theorem1_1_laver_unbounded_of_zf_huge_con,
  `LaverHugeReflection.Section18Domination.theoremA_main,
  `LaverHugeReflection.Section18Domination.theoremB_main,
  -- Concrete Witnesses & All 8 Formal Negative Controls
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_1_loeb_fails_on_non_re_oracle,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_2_no_uniform_threshold_across_programs,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_3_U1_proves_q_total_escaping_q_domination,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_4_identity_not_image_tau_without_normality,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_5_below_crit_moved_without_kappa_completeness,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_6_no_upward_con_implication_goedel2,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_7_bare_con_does_not_imply_LT,
  `LaverHugeReflection.WitnessesAndControls.neg_ctrl_8_n0_principal_ultrafilter_at_tau]

partial def traverseDagAxioms (env : Environment) (worklist : List Name)
    (visited : NameSet) (axioms : NameSet) : NameSet × NameSet :=
  match worklist with
  | [] => (visited, axioms)
  | n :: rest =>
    if visited.contains n then
      traverseDagAxioms env rest visited axioms
    else
      let visited' := visited.insert n
      match env.find? n with
      | none => traverseDagAxioms env rest visited' axioms
      | some cinfo =>
        let axioms' :=
          match cinfo with
          | .axiomInfo _ => axioms.insert n
          | _ => axioms
        let deps := cinfo.getUsedConstantsAsSet.toList
        traverseDagAxioms env (deps ++ rest) visited' axioms'

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let baseEnv ← Lean.importModules #[{ module := `Init }] {} (trustLevel := 0)
  let fullEnv ← Lean.importModules #[{ module := `LaverHugeReflection }] {} (trustLevel := 0)

  let mut pkgAllDecls : Array Name := #[]
  let mut pkgSafeDecls : Array Name := #[]
  let mut pkgCompilerStubs : Nat := 0
  let mut pkgCustomAxioms : Array Name := #[]
  let mut forbiddenDecls : Array Name := #[]
  let mut replayMap : Std.HashMap Name ConstantInfo := {}

  let allConsts : Array (Name × ConstantInfo) := fullEnv.constants.fold (init := #[]) (fun acc name cinfo => acc.push (name, cinfo))
  for (name, cinfo) in allConsts do
    let isNew := !baseEnv.contains name
    let isUnsafeOrPartial := cinfo.isUnsafe || cinfo.isPartial
    if isNew && !isUnsafeOrPartial then
      replayMap := replayMap.insert name cinfo
    match fullEnv.getModuleIdxFor? name with
    | none => pure ()
    | some modIdx =>
      let modName := fullEnv.header.moduleNames[modIdx.toNat]!
      if isPkgModule modName then
        pkgAllDecls := pkgAllDecls.push name
        if isUnsafeOrPartial then
          if !name.isInternalDetail then
            forbiddenDecls := forbiddenDecls.push name
          else
            pkgCompilerStubs := pkgCompilerStubs + 1
        else
          pkgSafeDecls := pkgSafeDecls.push name
          match cinfo with
          | .axiomInfo _ => pkgCustomAxioms := pkgCustomAxioms.push name
          | _ => pure ()

  if !forbiddenDecls.isEmpty then
    IO.eprintln s!"FAIL: Forbidden non-internal unsafe/partial declarations: {forbiddenDecls}"
    return 1

  if !pkgCustomAxioms.isEmpty then
    IO.eprintln s!"FAIL: Package declares custom axioms: {pkgCustomAxioms}"
    return 1

  -- 1. O(V + E) whole-package DAG axiom traversal
  let (visitedNodes, reachableAxiomsSet) :=
    traverseDagAxioms fullEnv pkgSafeDecls.toList {} {}
  let reachableAxioms := reachableAxiomsSet.toList.toArray.qsort (fun a b => a.toString < b.toString)

  for ax in reachableAxioms do
    if !(allowedStandardAxioms.contains ax) then
      IO.eprintln s!"FAIL: Disallowed axiom reachable in package DAG: {ax}"
      return 1

  -- 2. Verify all headlineTargets exist and inspect via Lean.collectAxioms
  IO.println "=== LaverHugeReflection Paranoid Kernel Replay & Axiom Audit ==="
  IO.println s!"Package total declarations: {pkgAllDecls.size}"
  IO.println s!"Package safe kernel declarations: {pkgSafeDecls.size}"
  IO.println s!"Package internal compiler IR stubs skipped: {pkgCompilerStubs}"
  IO.println s!"Replay map size (new safe constants over Init): {replayMap.size}"
  IO.println s!"Whole-package DAG visited constants: {visitedNodes.size}"
  IO.println s!"Whole-package reachable axioms: {reachableAxioms.toList}"
  IO.println s!"Headline targets audited: {headlineTargets.size}"

  for target in headlineTargets do
    match fullEnv.find? target with
    | none =>
      IO.eprintln s!"FAIL: Missing headline target {target}"
      return 1
    | some _ =>
      let axs := (runCollectAxioms fullEnv target).qsort (fun a b => a.toString < b.toString)
      for ax in axs do
        if !(allowedStandardAxioms.contains ax) then
          IO.eprintln s!"FAIL: Target {target} uses disallowed axiom {ax}"
          return 1
      IO.println s!"  [OK] {target} -> axioms: {axs.toList}"

  -- 3. Fresh trustLevel=0 kernel replay from Init via Lean.Kernel.Environment.replay
  let replayedKernelEnv ← Lean.Kernel.Environment.replay replayMap baseEnv.toKernelEnv
  let mut verifiedInKernel : Nat := 0
  for name in pkgSafeDecls do
    match replayedKernelEnv.find? name with
    | none =>
      IO.eprintln s!"FAIL: Safe declaration missing from replayed kernel env: {name}"
      return 1
    | some _ =>
      verifiedInKernel := verifiedInKernel + 1

  IO.println s!"Kernel replay from Init (trustLevel := 0): {verifiedInKernel}/{pkgSafeDecls.size} safe package declarations verified!"
  IO.println "STATUS: PASS"
  return 0
