import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Out-of-Process Fresh Kernel Replay & Transitive Axiom Closure Auditor (`ParanoidReplay` `v0.5.0`)

Loads compiled `.olean` artifacts of `DiophantineParanoid` (Sprints 1–26, including all 64
hot-loaded chunks and `Chunks.Assembly`) in a separate OS process, extracts every constant
outside Lean 4's core `Init` environment, replays every constant from scratch through
`Lean.Kernel.Environment.replay` (equivalent to `lean4checker --fresh`), verifies global
transitive axiom closure `⊆ {propext, Classical.choice, Quot.sound}`, and enforces a strict
**empty axiom closure (`[]`)** gate on all 128 hot-loaded chunk certificates and `Assembly` (`129` theorems).
-/

open Lean

/-- Reader monad wrapper providing `MonadEnv` for `Lean.collectAxioms`. -/
abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

/-- Allowed standard Lean 4 axioms under the Paranoid Maximum Standard. -/
def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Strict zero-axiom (`[]`) hot-chunk certificate theorems across Sprints 10, 15, 20 & 26 (`129` theorems). -/
def zeroAxiomChunkCerts : List Name :=
  [ `DiophantineParanoid.Chunks.chunk00_cert,
    `DiophantineParanoid.Chunks.chunk01_cert,
    `DiophantineParanoid.Chunks.chunk02_cert,
    `DiophantineParanoid.Chunks.chunk03_cert,
    `DiophantineParanoid.Chunks.chunk04_cert,
    `DiophantineParanoid.Chunks.chunk05_cert,
    `DiophantineParanoid.Chunks.chunk06_cert,
    `DiophantineParanoid.Chunks.chunk07_cert,
    `DiophantineParanoid.Chunks.chunk08_cert,
    `DiophantineParanoid.Chunks.chunk09_cert,
    `DiophantineParanoid.Chunks.chunk10_cert,
    `DiophantineParanoid.Chunks.chunk11_cert,
    `DiophantineParanoid.Chunks.chunk12_cert,
    `DiophantineParanoid.Chunks.chunk13_cert,
    `DiophantineParanoid.Chunks.chunk14_cert,
    `DiophantineParanoid.Chunks.chunk15_cert,
    `DiophantineParanoid.Chunks.chunk16_cert,
    `DiophantineParanoid.Chunks.chunk17_cert,
    `DiophantineParanoid.Chunks.chunk18_cert,
    `DiophantineParanoid.Chunks.chunk19_cert,
    `DiophantineParanoid.Chunks.chunk20_cert,
    `DiophantineParanoid.Chunks.chunk21_cert,
    `DiophantineParanoid.Chunks.chunk22_cert,
    `DiophantineParanoid.Chunks.chunk23_cert,
    `DiophantineParanoid.Chunks.chunk24_cert,
    `DiophantineParanoid.Chunks.chunk25_cert,
    `DiophantineParanoid.Chunks.chunk26_cert,
    `DiophantineParanoid.Chunks.chunk27_cert,
    `DiophantineParanoid.Chunks.chunk28_cert,
    `DiophantineParanoid.Chunks.chunk29_cert,
    `DiophantineParanoid.Chunks.chunk30_cert,
    `DiophantineParanoid.Chunks.chunk31_cert,
    `DiophantineParanoid.Chunks.chunk32_cert,
    `DiophantineParanoid.Chunks.chunk33_cert,
    `DiophantineParanoid.Chunks.chunk34_cert,
    `DiophantineParanoid.Chunks.chunk35_cert,
    `DiophantineParanoid.Chunks.chunk36_cert,
    `DiophantineParanoid.Chunks.chunk37_cert,
    `DiophantineParanoid.Chunks.chunk38_cert,
    `DiophantineParanoid.Chunks.chunk39_cert,
    `DiophantineParanoid.Chunks.chunk40_cert,
    `DiophantineParanoid.Chunks.chunk41_cert,
    `DiophantineParanoid.Chunks.chunk42_cert,
    `DiophantineParanoid.Chunks.chunk43_cert,
    `DiophantineParanoid.Chunks.chunk44_cert,
    `DiophantineParanoid.Chunks.chunk45_cert,
    `DiophantineParanoid.Chunks.chunk46_cert,
    `DiophantineParanoid.Chunks.chunk47_cert,
    `DiophantineParanoid.Chunks.chunk48_cert,
    `DiophantineParanoid.Chunks.chunk49_cert,
    `DiophantineParanoid.Chunks.chunk50_cert,
    `DiophantineParanoid.Chunks.chunk51_cert,
    `DiophantineParanoid.Chunks.chunk52_cert,
    `DiophantineParanoid.Chunks.chunk53_cert,
    `DiophantineParanoid.Chunks.chunk54_cert,
    `DiophantineParanoid.Chunks.chunk55_cert,
    `DiophantineParanoid.Chunks.chunk56_cert,
    `DiophantineParanoid.Chunks.chunk57_cert,
    `DiophantineParanoid.Chunks.chunk58_cert,
    `DiophantineParanoid.Chunks.chunk59_cert,
    `DiophantineParanoid.Chunks.chunk60_cert,
    `DiophantineParanoid.Chunks.chunk61_cert,
    `DiophantineParanoid.Chunks.chunk62_cert,
    `DiophantineParanoid.Chunks.chunk63_cert,
    `DiophantineParanoid.Chunks.chunk64_cert,
    `DiophantineParanoid.Chunks.chunk65_cert,
    `DiophantineParanoid.Chunks.chunk66_cert,
    `DiophantineParanoid.Chunks.chunk67_cert,
    `DiophantineParanoid.Chunks.chunk68_cert,
    `DiophantineParanoid.Chunks.chunk69_cert,
    `DiophantineParanoid.Chunks.chunk70_cert,
    `DiophantineParanoid.Chunks.chunk71_cert,
    `DiophantineParanoid.Chunks.chunk72_cert,
    `DiophantineParanoid.Chunks.chunk73_cert,
    `DiophantineParanoid.Chunks.chunk74_cert,
    `DiophantineParanoid.Chunks.chunk75_cert,
    `DiophantineParanoid.Chunks.chunk76_cert,
    `DiophantineParanoid.Chunks.chunk77_cert,
    `DiophantineParanoid.Chunks.chunk78_cert,
    `DiophantineParanoid.Chunks.chunk79_cert,
    `DiophantineParanoid.Chunks.chunk80_cert,
    `DiophantineParanoid.Chunks.chunk81_cert,
    `DiophantineParanoid.Chunks.chunk82_cert,
    `DiophantineParanoid.Chunks.chunk83_cert,
    `DiophantineParanoid.Chunks.chunk84_cert,
    `DiophantineParanoid.Chunks.chunk85_cert,
    `DiophantineParanoid.Chunks.chunk86_cert,
    `DiophantineParanoid.Chunks.chunk87_cert,
    `DiophantineParanoid.Chunks.chunk88_cert,
    `DiophantineParanoid.Chunks.chunk89_cert,
    `DiophantineParanoid.Chunks.chunk90_cert,
    `DiophantineParanoid.Chunks.chunk91_cert,
    `DiophantineParanoid.Chunks.chunk92_cert,
    `DiophantineParanoid.Chunks.chunk93_cert,
    `DiophantineParanoid.Chunks.chunk94_cert,
    `DiophantineParanoid.Chunks.chunk95_cert,
    `DiophantineParanoid.Chunks.chunk96_cert,
    `DiophantineParanoid.Chunks.chunk97_cert,
    `DiophantineParanoid.Chunks.chunk98_cert,
    `DiophantineParanoid.Chunks.chunk99_cert,
    `DiophantineParanoid.Chunks.chunk100_cert,
    `DiophantineParanoid.Chunks.chunk101_cert,
    `DiophantineParanoid.Chunks.chunk102_cert,
    `DiophantineParanoid.Chunks.chunk103_cert,
    `DiophantineParanoid.Chunks.chunk104_cert,
    `DiophantineParanoid.Chunks.chunk105_cert,
    `DiophantineParanoid.Chunks.chunk106_cert,
    `DiophantineParanoid.Chunks.chunk107_cert,
    `DiophantineParanoid.Chunks.chunk108_cert,
    `DiophantineParanoid.Chunks.chunk109_cert,
    `DiophantineParanoid.Chunks.chunk110_cert,
    `DiophantineParanoid.Chunks.chunk111_cert,
    `DiophantineParanoid.Chunks.chunk112_cert,
    `DiophantineParanoid.Chunks.chunk113_cert,
    `DiophantineParanoid.Chunks.chunk114_cert,
    `DiophantineParanoid.Chunks.chunk115_cert,
    `DiophantineParanoid.Chunks.chunk116_cert,
    `DiophantineParanoid.Chunks.chunk117_cert,
    `DiophantineParanoid.Chunks.chunk118_cert,
    `DiophantineParanoid.Chunks.chunk119_cert,
    `DiophantineParanoid.Chunks.chunk120_cert,
    `DiophantineParanoid.Chunks.chunk121_cert,
    `DiophantineParanoid.Chunks.chunk122_cert,
    `DiophantineParanoid.Chunks.chunk123_cert,
    `DiophantineParanoid.Chunks.chunk124_cert,
    `DiophantineParanoid.Chunks.chunk125_cert,
    `DiophantineParanoid.Chunks.chunk126_cert,
    `DiophantineParanoid.Chunks.chunk127_cert,
    `DiophantineParanoid.Chunks.monsters_all_chunks_certified ]

/-- Key milestone theorems across Sprints 1–26 whose individual axiom footprints are reported. -/
def auditedMilestones : List Name :=
  [ `DiophantineParanoid.Metric.sq_sum_meas_le_meas_union_mul_corr,
    `DiophantineParanoid.Metric.chung_erdos_lower_bound,
    `DiophantineParanoid.Metric.kochen_stone_tail_lower_bound,
    `DiophantineParanoid.Core.rat_product_formula,
    `DiophantineParanoid.Core.ratPlaceSystem,
    `DiophantineParanoid.Core.projWeilHeight_scale_invariant,
    `DiophantineParanoid.Core.liouville_diff_lower_bound,
    `DiophantineParanoid.Core.rat_weilHeight_eq_max,
    `DiophantineParanoid.Core.rat_northcott_complete,
    `DiophantineParanoid.Core.liouville_int_poly_lower_bound,
    `DiophantineParanoid.Diophantine.dirichlet_approximation_rat,
    `DiophantineParanoid.Diophantine.khinchin_convergence_tail_bound,
    `DiophantineParanoid.Diophantine.khinchin_quasi_indep_tail_lower_bound,
    `DiophantineParanoid.Diophantine.frostman_mass_distribution_lower_bound,
    `DiophantineParanoid.Diophantine.cantor_tree_mass_transference,
    `DiophantineParanoid.Diophantine.bv_critical_exponent_homogeneous,
    `DiophantineParanoid.Transcendental.siegel_lemma_product_box,
    `DiophantineParanoid.Transcendental.siegel_lemma_thue_exponent,
    `DiophantineParanoid.Transcendental.exists_auxiliary_hasse_jet_int_poly,
    `DiophantineParanoid.Transcendental.control_siegel_bound_sharp_1x2,
    `DiophantineParanoid.Transcendental.control_siegel_square_nonsingular_no_kernel,
    `DiophantineParanoid.Transcendental.polyEval_taylorShift,
    `DiophantineParanoid.Transcendental.hasseEval_mul,
    `DiophantineParanoid.Transcendental.taylorShift_comp,
    `DiophantineParanoid.Transcendental.jet_vanishing_factorization,
    `DiophantineParanoid.Transcendental.total_jet_multiplicity_le_deg,
    `DiophantineParanoid.Transcendental.zero_of_jet_multiplicity_gt_deg,
    `DiophantineParanoid.Transcendental.baker_gelfond_extrapolation_zero,
    `DiophantineParanoid.Transcendental.baker_gelfond_global_jet_collapse,
    `DiophantineParanoid.Transcendental.control_zero_estimate_needs_distinct_nodes,
    `DiophantineParanoid.Transcendental.control_extrapolation_strict_lt_sharp,
    `DiophantineParanoid.Cert.expPartial_enclosure,
    `DiophantineParanoid.Cert.artanhLogPartial_enclosure,
    `DiophantineParanoid.Cert.exp_one_quantitative_irrationality,
    `DiophantineParanoid.Cert.control_exp_naive_last_term_bound_falsified,
    `DiophantineParanoid.Transcendental.mahler_partition_exhaustive,
    `DiophantineParanoid.Transcendental.mahler_classes_pairwise_disjoint,
    `DiophantineParanoid.Transcendental.rat_is_mahler_A_and_order_zero,
    `DiophantineParanoid.Transcendental.mahler_to_koksma_deg1,
    `DiophantineParanoid.Transcendental.liouvilleCauchy_transcendental,
    `DiophantineParanoid.Transcendental.liouvilleCauchy_is_mahler_U1,
    `DiophantineParanoid.Transcendental.mahler_U_nonempty,
    `DiophantineParanoid.Transcendental.control_nonlacunary_limit_is_mahler_A_not_U,
    `DiophantineParanoid.Transcendental.intDet_swapAdjRows,
    `DiophantineParanoid.Transcendental.intDet_zero_of_eq_rows,
    `DiophantineParanoid.Transcendental.cramer_grassmann_minors_in_kernel,
    `DiophantineParanoid.Transcendental.cauchy_binet_1x2_gram,
    `DiophantineParanoid.Transcendental.cauchy_binet_2x3_gram,
    `DiophantineParanoid.Transcendental.bombieri_vaaler_codim1_general,
    `DiophantineParanoid.Transcendental.bombieri_vaaler_2x3_gram_bound,
    `DiophantineParanoid.Transcendental.bombieri_vaaler_strictly_beats_siegel_l1,
    `DiophantineParanoid.Transcendental.control_unsigned_minors_not_in_kernel,
    `DiophantineParanoid.Transcendental.two_mul_sq_ne_sq,
    `DiophantineParanoid.Transcendental.qsqrt2_mul_inv,
    `DiophantineParanoid.Transcendental.sqrt2_linear_repulsion,
    `DiophantineParanoid.Transcendental.levequeU2_transcendental,
    `DiophantineParanoid.Transcendental.levequeU2_mahler_deg1_upper_bound,
    `DiophantineParanoid.Transcendental.levequeU2_not_mahler_deg2_bounded,
    `DiophantineParanoid.Transcendental.levequeU2_is_mahler_U2,
    `DiophantineParanoid.Transcendental.leveque_U2_exists,
    `DiophantineParanoid.Transcendental.control_square_discriminant_collapses_repulsion,
    `DiophantineParanoid.Transcendental.ratDet_zero_of_eq_rows,
    `DiophantineParanoid.Transcendental.det_vandermonde_eq_prod_diff,
    `DiophantineParanoid.Transcendental.vandermonde_det_ne_zero_iff,
    `DiophantineParanoid.Transcendental.weilHeight_listSum_le,
    `DiophantineParanoid.Transcendental.laurent_six_exp_exponent_dominance,
    `DiophantineParanoid.Transcendental.laurent_six_exponentials_det_collapse,
    `DiophantineParanoid.Transcendental.control_four_exponentials_barrier,
    `DiophantineParanoid.Transcendental.apery_dirichlet_irrationality_criterion,
    `DiophantineParanoid.Transcendental.pade_det_nonvanishing_dichotomy,
    `DiophantineParanoid.Transcendental.pade_effective_irrationality_window,
    `DiophantineParanoid.Transcendental.pade_cauchy_effective_irrationality_window,
    `DiophantineParanoid.Transcendental.pade_log_8_div_7_det_witness,
    `DiophantineParanoid.Transcendental.control_collinear_pade_pair_fails,
    `DiophantineParanoid.Transcendental.intDet_transpose,
    `DiophantineParanoid.Transcendental.intMul_intAdjugate_right,
    `DiophantineParanoid.Transcendental.intAdjugate_mul_left,
    `DiophantineParanoid.Transcendental.intDet_add_rank1,
    `DiophantineParanoid.Transcendental.cauchy_binet_bilinear,
    `DiophantineParanoid.Transcendental.cauchy_binet_general,
    `DiophantineParanoid.Transcendental.gram_det_nonneg,
    `DiophantineParanoid.Transcendental.gram_det_eq_zero_of_gt,
    `DiophantineParanoid.Transcendental.cauchy_binet_2x4_witness,
    `DiophantineParanoid.Transcendental.control_cauchy_binet_missing_minor_falsified,
    `DiophantineParanoid.Transcendental.gauss_mod_prime_first_nondiv,
    `DiophantineParanoid.Transcendental.gauss_monic_int_factorization,
    `DiophantineParanoid.Transcendental.eisenstein_irreducible_over_Q,
    `DiophantineParanoid.Transcendental.ratPoly_bezout,
    `DiophantineParanoid.Transcendental.adjugate_mod_xmSubTwo_eval_id,
    `DiophantineParanoid.Transcendental.levequeUm_transcendental,
    `DiophantineParanoid.Transcendental.levequeUm_subdegree_repulsion,
    `DiophantineParanoid.Transcendental.levequeUm_not_deg_m_bounded,
    `DiophantineParanoid.Transcendental.levequeUm_is_mahler_Um,
    `DiophantineParanoid.Transcendental.mahler_Um_infinite_hierarchy,
    `DiophantineParanoid.Transcendental.mahler_Um_pairwise_disjoint,
    `DiophantineParanoid.Transcendental.control_reducible_xm_sub_one_det_zero,
    `DiophantineParanoid.Transcendental.mul_certBinom_dvd_lcmUpTo,
    `DiophantineParanoid.Transcendental.lcmUpTo_cube_le_pow29,
    `DiophantineParanoid.Transcendental.aperyB_recurrence,
    `DiophantineParanoid.Transcendental.aperyB_ge_pow30,
    `DiophantineParanoid.Transcendental.apery_two_lcm_cube_integrality,
    `DiophantineParanoid.Transcendental.aperyA_recurrence,
    `DiophantineParanoid.Transcendental.apery_casorati,
    `DiophantineParanoid.Transcendental.apery_casorati_window,
    `DiophantineParanoid.Transcendental.zeta3_irrational,
    `DiophantineParanoid.Transcendental.zeta3_not_rat_cauchy,
    `DiophantineParanoid.Transcendental.control_apery_quadratic_lcm_fails,
    `DiophantineParanoid.Transcendental.det_confluentVandermonde,
    `DiophantineParanoid.Transcendental.det_expPolyWronskian,
    `DiophantineParanoid.Transcendental.expPolyWronskian_ne_zero_of_nodup,
    `DiophantineParanoid.Transcendental.expPoly_jet_zero_estimate,
    `DiophantineParanoid.Transcendental.expPoly_weighted_node_zero_estimate,
    `DiophantineParanoid.Transcendental.control_wronskian_colliding_exponents_zero,
    `DiophantineParanoid.Transcendental.control_expPoly_order_minus_one_has_nonzero_solution,
    `DiophantineParanoid.Transcendental.expPartial_mul_sub_add_tendsToZero,
    `DiophantineParanoid.Transcendental.expPartial_pow_sub_mul_tendsToZero,
    `DiophantineParanoid.Transcendental.hmDiffSum_hasse_ode,
    `DiophantineParanoid.Transcendental.hmDiffSum_expPartial_remainder_bound,
    `DiophantineParanoid.Transcendental.hermite_mahler_pade_det_ne_zero,
    `DiophantineParanoid.Transcendental.mahler_factorial_cascade,
    `DiophantineParanoid.Transcendental.expRat_mahlerUpperBound_ten_mul,
    `DiophantineParanoid.Transcendental.expRat_transcendental,
    `DiophantineParanoid.Transcendental.expRat_is_mahler_S,
    `DiophantineParanoid.Transcendental.expOne_is_mahler_S,
    `DiophantineParanoid.Transcendental.mahler_S_nonempty,
    `DiophantineParanoid.Transcendental.control_expZero_is_mahler_A_not_S,
    `DiophantineParanoid.Transcendental.simultaneous_dirichlet_box_pigeonhole,
    `DiophantineParanoid.Transcendental.nesterenko_linear_independence_window,
    `DiophantineParanoid.Transcendental.nesterenko_dimension_exceeds_subspace,
    `DiophantineParanoid.Transcendental.ball_rivoal_rising_partial_fraction,
    `DiophantineParanoid.Transcendental.ball_rivoal_harmonic_tail_lcm_integrality,
    `DiophantineParanoid.Transcendental.control_nesterenko_without_lower_bound_fails,
    `DiophantineParanoid.Transcendental.control_ball_rivoal_exponent_2a_insufficient,
    `DiophantineParanoid.Transcendental.bivEval_bivShift,
    `DiophantineParanoid.Transcendental.roth_wronskian2_index_lower_bound,
    `DiophantineParanoid.Transcendental.roth_wronskian2_rank2_factorization,
    `DiophantineParanoid.Transcendental.roth_auxiliary_high_index_int_poly,
    `DiophantineParanoid.Transcendental.roth_wronskian2_nonZero_witness,
    `DiophantineParanoid.Transcendental.control_roth_wronskian2_tensor_collapse,
    `DiophantineParanoid.Transcendental.padic_lte_coprime_exp,
    `DiophantineParanoid.Transcendental.padic_lte_odd_prime,
    `DiophantineParanoid.Transcendental.padic_lte_two_mod_four,
    `DiophantineParanoid.Transcendental.padic_unit_power_linear_lower_bound,
    `DiophantineParanoid.Transcendental.baker_multilog_frequency_collision_of_jet_vanishing,
    `DiophantineParanoid.Transcendental.baker_multilog_bounded_height_relation_of_jet_vanishing,
    `DiophantineParanoid.Transcendental.control_padic_lte_two_fails_mod_two,
    `DiophantineParanoid.Analytic.totient_divisor_sum_nat,
    `DiophantineParanoid.Analytic.moebius_divisor_sum,
    `DiophantineParanoid.Analytic.selberg_quadratic_diagonalization,
    `DiophantineParanoid.Analytic.selberg_sieve_minimum_bound,
    `DiophantineParanoid.Analytic.maynardH105_is_admissible,
    `DiophantineParanoid.Analytic.maynard_tao_second_moment_criterion,
    `DiophantineParanoid.Analytic.maynard_tao_level_deduction,
    `DiophantineParanoid.Analytic.gpy_1d_monomial_barrier,
    `DiophantineParanoid.Analytic.mod_q_variance_identity,
    `DiophantineParanoid.Analytic.control_inadmissible_triple_0_2_4,
    `DiophantineParanoid.Chunks.monsters_all_chunks_certified ]

/-- Entry point for `lake exe paranoid_replay`. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  IO.println "[ParanoidReplay] Loading base Init environment..."
  let baseEnv ← importModules #[{ module := `Init }] {}
  IO.println "[ParanoidReplay] Loading compiled DiophantineParanoid v0.5.0 environment..."
  let fullEnv ← importModules #[{ module := `DiophantineParanoid }] {}
  let newConsts : Std.HashMap Name ConstantInfo :=
    fullEnv.constants.fold (init := {}) fun acc name cinfo =>
      if baseEnv.contains name then acc else acc.insert name cinfo
  IO.println s!"[ParanoidReplay] Replaying {newConsts.size} declarations from scratch in fresh C++ kernel..."
  let _ ← Lean.Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  IO.println "[ParanoidReplay] Fresh C++ kernel replay SUCCEEDED."

  let mut violations : List (Name × Name) := []
  let mut auditedCount : Nat := 0
  for (name, _) in newConsts.toList do
    auditedCount := auditedCount + 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms name) fullEnv)
    for ax in axs do
      if !(allowedAxioms.contains ax) then
        violations := (name, ax) :: violations

  if !violations.isEmpty then
    IO.eprintln "[ParanoidReplay] FATAL AXIOM VIOLATIONS DETECTED:"
    for (decl, badAx) in violations do
      IO.eprintln s!"  - {decl} uses forbidden axiom {badAx}"
    return 1

  IO.println s!"[ParanoidReplay] Transitive axiom closure audit PASSED across all {auditedCount} declarations."

  -- Strict zero-axiom (`[]`) gate on all 128 hot-loaded chunk certificates + Assembly
  for zc in zeroAxiomChunkCerts do
    if !fullEnv.contains zc then
      IO.eprintln s!"[ParanoidReplay] FATAL: Expected hot-chunk certificate {zc} missing!"
      return 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms zc) fullEnv)
    if !axs.isEmpty then
      let axStr := String.intercalate ", " (axs.toList.map Name.toString)
      IO.eprintln s!"[ParanoidReplay] FATAL: Hot-chunk certificate {zc} used non-empty axioms [{axStr}]!"
      return 1
  IO.println s!"[ParanoidReplay] Strict ZERO-AXIOM ([]) gate PASSED across all {zeroAxiomChunkCerts.length} hot-chunk & assembly theorems."

  IO.println "[ParanoidReplay] Milestone Theorem Axiom Profiles:"
  for m in auditedMilestones do
    if !fullEnv.contains m then
      IO.eprintln s!"[ParanoidReplay] FATAL: Expected milestone {m} missing from environment!"
      return 1
    let axs : Array Name := Id.run (ReaderT.run (collectAxioms m) fullEnv)
    let axStr := String.intercalate ", " (axs.toList.map Name.toString)
    IO.println s!"  * {m} => [{axStr}]"
  return 0
