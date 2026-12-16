import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Out-of-Process Fresh C++ Kernel Replay & Axiom Closure Auditor (`ParanoidReplay`)

Loads compiled `.olean` artifacts of `WhiteheadSection56` in a separate OS process,
extracts every constant outside Lean 4's core `Init` environment, replays every constant
from scratch through `Lean.Kernel.Environment.replay`, verifies global transitive axiom closure
`⊆ {propext, Classical.choice, Quot.sound}`, enforces a strict empty-axiom (`[]`) gate on the
executable multi-level certificates, and prints the exact transitive axiom footprint of every
primary theorem and negative control.
-/

open Lean

/-- Reader monad wrapper providing `MonadEnv` for `Lean.collectAxioms`. -/
abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

/-- Allowed standard Lean 4 axioms. -/
def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Strict empty-axiom (`[]`) computational certificates. -/
def strictZeroAxiomCerts : List Name :=
  [ `WhiteheadSection56.witness_K4_over_C4_st_order,
    `WhiteheadSection56.witness_chain10_4level_computed_st_order,
    `WhiteheadSection56.nc1_claw_has_cut_vertex,
    `WhiteheadSection56.nc5_self_loop_allows_same_partner_labels ]

/-- Primary theorems and negative controls of `WhiteheadSection56` to audit and report. -/
def auditedTheorems : List Name :=
  [ `WhiteheadSection56.pathConnected_iff_connected,
    `WhiteheadSection56.isConnectedBool_iff,
    `WhiteheadSection56.isPendantCard_iff_isPendant,
    `WhiteheadSection56.lemma_5_1_a,
    `WhiteheadSection56.exists_safe_pendant,
    `WhiteheadSection56.lemma_5_1_b,
    `WhiteheadSection56.lemma_5_2_simultaneous_st_ordering,
    `WhiteheadSection56.card_internalIn_add_two,
    `WhiteheadSection56.corollary_4_3_c_internal_dart_bound,
    `WhiteheadSection56.sum_activeTargetFaces_eq_F,
    `WhiteheadSection56.marked_darts_add_two_V_le_two_E,
    `WhiteheadSection56.sum_internal_le_marked_darts,
    `WhiteheadSection56.whitehead_sections_5_6_dart_inequality,
    `WhiteheadSection56.whitehead_sections_5_6_euler_contradiction,
    `WhiteheadSection56.witness_K4_over_C4_st_order,
    `WhiteheadSection56.witness_chain10_4level_computed_st_order,
    `WhiteheadSection56.nc1_claw_has_cut_vertex,
    `WhiteheadSection56.nc1_claw_no_st_ordering,
    `WhiteheadSection56.nc4_balanced_two_faces_two_letters_fails_internal_bound,
    `WhiteheadSection56.nc5_self_loop_allows_same_partner_labels,
    `WhiteheadSection56.nc6_torus_attains_dart_equality,
    `WhiteheadSection56.nc7_decoupled_opposite_darts_violates_internal_bound,
    `WhiteheadSection56.torusMinimalInstance ]

/-- Entry point for `lake exe paranoid_replay`. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  IO.println "[ParanoidReplay] Loading base Init environment..."
  let baseEnv ← importModules #[{ module := `Init }] {}
  IO.println "[ParanoidReplay] Loading compiled WhiteheadSection56 environment..."
  let fullEnv ← importModules #[{ module := `WhiteheadSection56 }] {}
  let newConsts : Std.HashMap Name ConstantInfo :=
    fullEnv.constants.fold (init := {}) fun acc name cinfo =>
      if baseEnv.contains name then acc else acc.insert name cinfo
  IO.println s!"[ParanoidReplay] Replaying {newConsts.size} declarations from scratch in fresh C++ kernel..."
  let _ ← Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  IO.println "[ParanoidReplay] Fresh C++ kernel replay SUCCEEDED."

  let mut violations : List (Name × Name) := []
  let mut zeroAxCount : Nat := 0
  let mut auditedCount : Nat := 0
  for (name, _) in newConsts.toList do
    auditedCount := auditedCount + 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms name) fullEnv)
    if axs.isEmpty then
      zeroAxCount := zeroAxCount + 1
    for ax in axs do
      if !(allowedAxioms.contains ax) then
        violations := (name, ax) :: violations

  if !violations.isEmpty then
    IO.eprintln "[ParanoidReplay] FATAL AXIOM VIOLATIONS DETECTED:"
    for (decl, badAx) in violations do
      IO.eprintln s!"  - {decl} uses forbidden axiom {badAx}"
    return 1

  for zc in strictZeroAxiomCerts do
    if !fullEnv.contains zc then
      IO.eprintln s!"[ParanoidReplay] FATAL: Expected zero-axiom cert {zc} missing!"
      return 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms zc) fullEnv)
    if !axs.isEmpty then
      let axStr := String.intercalate ", " (axs.toList.map Name.toString)
      IO.eprintln s!"[ParanoidReplay] FATAL: Cert {zc} used non-empty axioms [{axStr}]!"
      return 1

  IO.println s!"[ParanoidReplay] Transitive axiom closure audit PASSED across all {auditedCount} declarations ({zeroAxCount} strictly [] zero-axiom; {strictZeroAxiomCerts.length}/{strictZeroAxiomCerts.length} strict [] certificates verified)."

  IO.println "[ParanoidReplay] Primary Theorem Axiom Profiles:"
  for m in auditedTheorems do
    if !fullEnv.contains m then
      IO.eprintln s!"[ParanoidReplay] FATAL: Expected theorem {m} missing from environment!"
      return 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms m) fullEnv)
    let axStr := String.intercalate ", " (axs.toList.map Name.toString)
    IO.println s!"  * {m} => [{axStr}]"
  return 0
