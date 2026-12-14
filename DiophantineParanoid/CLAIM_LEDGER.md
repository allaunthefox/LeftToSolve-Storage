# DiophantineParanoid Claim Record & Verification Ledger (`v0.5.0` — Sprints 1–26)

**UTC Audit Timestamp:** `2026-12-14T06:40:00Z` (`2026-12-14 00:40:00 CST`)  
**Toolchain & Kernel:** `leanprover/lean4:v4.37.0-rc2` (commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`, Lake `5.0.0-src+97c12b4`)  
**Compiler & Linter Policy:** `autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`, `linter.unusedVariables = true`, `weak.linter.missingDocs = true`  
**Kernel Replay & Axiom Gate:** Out-of-process fresh replay via `Lean.Kernel.Environment.replay` (`ParanoidReplay.lean`) across all `11,031` declarations outside `Init`; global whitelist `{propext, Classical.choice, Quot.sound}` verified, plus strict **empty axiom closure (`[]`)** verified across all `129` hot-chunk and assembly theorems (`chunk00_cert`..`chunk127_cert` and `monsters_all_chunks_certified`).  
**Independent Adversarial Oracle:** `35,910` exact `fractions.Fraction` / integer checks passed (`0` failures) under `python3 -B -O` and all `26` deliberate mutation negative controls rejected (`scripts/verify_oracles.py`).  
**Hot-Chunk MMR Root:** `b7f25739c9db8d6e4ff045aff40c897da8542e8cd51f4f86a90cc7bcab79760d` (`128` isolated chunk processes, verified live `64`-chunk warm skip-resume upgrade from `v0.4.0`, surgical `3`-chunk recovery on `Chunk07`, `Chunk51` & `Chunk119` skipping `125` cached chunks, peak per-chunk RSS `1,398,656` KiB, zero-computation assembly RSS `351,292` KiB).

## 0. Adversarial Audit Log & Structural Discoveries (`D-01` through `D-08`)

1. **`D-01` (`lakefile.toml` quoted dotted keys — FALSIFIED / REPAIRED in `v0.1.0`):** Replaced quoted `"linter.missingDocs"` with unquoted hierarchical TOML keys `linter.unusedVariables = true` and `weak.linter.missingDocs = true`.
2. **`D-02` (Uncompiled `Mathlib.MeasureTheory` assumptions — REPAIRED in `v0.1.0`):** Formalized constructive `FiniteAtomMeasure` directly over Lean 4 `Init` `Rat`.
3. **`D-03` (Jarník–Besicovitch `2 / (τ + 1)` vs `2 / λ` convention split — DISAMBIGUATED in `v0.1.0`):** Frozen as `jarnikDimHomogeneous` (`τ ≥ 1`) and `jarnikDimAbsolute` (`λ ≥ 2`) with bridge `λ = τ + 1`.
4. **`D-04` (Lean 4.37.0-rc2 `@[irreducible]` `Rat` kernel barrier & Mahler `A`-class degree trap — CAUGHT & SOLVED in `v0.2.0`):**
   - *Kernel barrier:* `Rat.add`, `Rat.mul`, and `Rat.inv` are `@[irreducible]` in Lean 4.37 `Init`. Solved in Sprint 8 (`Cert/IntervalTrans.lean`) via `QPair` (`Int × Nat`) with proven `QPair → Rat` soundness homomorphisms.
   - *Mahler `A`-class hypothesis check:* Pinned `IsMahlerA` to `IsAlgebraicCauchy` while proving `∀ n, ω_n(r) = 0` specifically for `r ∈ ℚ`.
5. **`D-05` (Nested `let rec` `WellFounded.fix` kernel barrier & LeVeque discriminant anisotropy — CAUGHT & SOLVED in `v0.3.0`):**
   - *Kernel reduction barrier:* Replaced nested `let rec` inside chunk determinants with structural top-level recursion, restoring pure `rfl` kernel reduction (`[]` axioms).
   - *LeVeque `U_2` discriminant anisotropy:* Verified that square discriminant `d = 4` collapses `√4 + L_2` out of `U_2` (`control_square_discriminant_collapses_repulsion`).
6. **`D-06` (Apéry `k ≥ 14` WZ growth onset, quadratic `L_4^2` non-clearing witness, & degree-`m` LeVeque shifted-height envelope — CAUGHT & SOLVED in `v0.4.0`):**
   - *Apéry growth onset:* While `(1 + √2)^4 ≈ 33.97056 > 30`, the ratio `b_{k+1} / b_k` approaches `(1 + √2)^4` from below (`b_6 / b_5 ≈ 26.22 < 30`), crossing `30` at `k ≥ 14` (`aperyB_ge_thirty` proved uniformly for `s + 13`, kernel-certified in `Chunk52..55` alongside `lcm(1..k)^3 < 29^k`).
   - *Quadratic LCM insufficiency:* `2 · lcm(1..4)^2 · a_4 = 11424695` is odd (`a_4 = 11424695 / 288`, `L_4^2 = 144`), proving cubic `L_n^3` clearing is genuinely required (`control_apery_quadratic_lcm_fails`, `Chunk51`).
   - *Lean 4.37.0-rc2 `BEq Int` axiom leak caught by `ParanoidReplay`:* `==`/`!=` on `Int` resolves through `Int.instLinearOrderPackage → Std.PreorderPackage.toBEq`, dragging `[propext, Classical.choice, Quot.sound]` into `rfl` proofs (`Chunk37, 40, 41, 42, 47, 51`). Replaced with `decide (_ = _)` (`Int.decEq`), restoring strict `[]` empty axiom closure across all `65` hot-chunk & assembly theorems.
   - *Degree-`m` LeVeque shifted-height envelope:* Replaced heuristic `3^{m+1}` bound (`729` at `m = 5`) with the exact algebraic envelope `2 m · 3^{m-1} + 1` (`811` at `m = 5`) for cleared Taylor-shifted integer polynomials (`intPolyHeight_intShiftPolyCleared_le`).

7. **`D-07` (`List.getD` & overlapping constructor-splitter `[propext, Classical.choice]` leak + dual-list `WellFounded.fix` barrier — CAUGHT & SOLVED in `v0.5.0`):**
   - *Equation-compiler discoveries caught by `ParanoidReplay`:* (a) Two-list recursive equality tests (`| [], b :: bs => ... | a :: as, [] => ...`) compile via `WellFounded.fix` in Lean `v4.37.0-rc2`, blocking `rfl` kernel reduction and pulling `[propext, Classical.choice, Quot.sound]`; solved via 1-argument `listAllZero` + strict first-list `List.rec`. (b) `List.getD` and nested constructor matches with trailing `| _ => ...` wildcards compile via `Decidable`/overlapping splitters pulling `[propext, Classical.choice]`; solved via disjoint structural `nthInt`/`nthPair` accessors, restoring strict `[]` empty axiom closure across all `129` hot-chunk & assembly theorems.
8. **`D-08` (Maynard `k = 105` `42 × 42` monomial ill-conditioning precision cliff & division-free rising-quotient containment — CAUGHT & VERIFIED in `v0.5.0`):**
   - *Precision transition:* On Maynard's `42`-element degree-`11` symmetric basis `{(1 - P_1)^a P_2^b : a + 2b ≤ 11}` over `Δ_{105}`, 36–48-bit rounded eigenvector weights collapse below the prime-pair threshold (`M_{105}(w^{(48)}) ≈ 3.74114 < 4`, preserved as `Chunk115` negative control), whereas 52-bit exact integer weights achieve `M_{105}(w^{(52)}) = 4.0020693422 > 4.002069 > 4`, kernel-certified division-free via rising factorial quotients `(12!)^2 · 128! / D!` across 7 row-isolated 6-row subprocess chunks (`Chunk116..122`) and zero-matrix-recomputation block sum (`Chunk123`).

## 1. Dated Literature-Discovery Ledger (`2026-12-12` & `2026-12-13 UTC`, Sprints 1–20)

| Source Family | Query / Target | Route | Status | Primary Match & Access Level |
|---|---|---|---|---|
| **Consensus** | Bombieri–Vaaler / LeVeque `U_m` / Apéry `ζ(3)` / Confluent Wronskian / Cauchy–Binet | Connector check | `unavailable` | No Consensus connector provisioned in runtime; gap recorded explicitly without relabeling public web search. |
| **alphaXiv** | `site:alphaxiv.org ("zeta(3)" OR "Apery" OR "LeVeque" OR "Wronskian" OR "Lean 4")` | Web search | `searched` | Liu, Zhang & Zhi `arXiv:2503.07625` (*A Formal Proof of the Irrationality of `ζ(3)` in Lean 4*, Mathlib-dependent; our `AperyZeta3Kernel.lean` is 100% zero-Mathlib `Init`-only); Mahboubi, Sibut-Pinote & Tassi `arXiv:1912.06611` (Coq `ζ(3)`); `arXiv:2610.06838` (Oct 15, 2026); `2612.carlitz-factorial-series-period`. |
| **arXiv** | `arXiv:2610.03988`, `arXiv:2505.20530`, `arXiv:2603.24823`, `arXiv:0908.4024`, `arXiv:1912.10381` | Web search | `searched` | `arXiv:2610.03988` (Oct 2, 2026, *On Mahler `U`-numbers under rational maps*); `arXiv:2505.20530`; Karatarakis & Wiedijk `arXiv:2603.24823v1`; Waldschmidt `arXiv:0908.4024v1`; Zeilberger & Zudilin `arXiv:1912.10381v1`. |
| **HexagonMath** | `site:hexagonmath.org ("zeta(3)" OR "irrationality measure" OR "Mahler" OR "determinant")` | Web search | `searched` | Morley Davidson `hexagon:2612.01584v1` (Dec 13, 2026, *Explicit irrationality measures for `ζ(2), ζ(3)` and `ζ(5)`*, `μ(ζ(3)) < 4.610094828700`); `hexagon:2612.01348v1`; `hexagon:2612.01200v1` (Catalan's constant in Lean 4); `hexagon:2611.01464v1`. |
| **Specialist Math & Formal Docs** | Mathlib4 (`Polynomial.Eisenstein.Criterion`, `Polynomial.Wronskian`), EuDML, Astérisque, Canad. Math. Bull. | Web search | `searched` | R. Apéry, *Astérisque* 61 (1979), 11–13; A. van der Poorten, *Math. Intelligencer* 1 (1979), 195–203; D. Hanson, *Canad. Math. Bull.* 15 (1972), 33–37; W. J. LeVeque, *J. London Math. Soc.* 28 (1953), 220–229 (`DOI: 10.1112/jlms/s1-28.2.220`); E. Bombieri & J. Vaaler, *Invent. Math.* 73 (1983), 11–32; M. Laurent, *Acta Arith.* 66 (1994), 181–199. |


### Wave `v0.5.0` Literature-Discovery Update (`2026-12-14 UTC`, Sprints 21–26)

| Source Family | Query / Target | Route | Status | Primary Match & Access Level |
|---|---|---|---|---|
| **Consensus** | Hermite–Mahler `e ∈ S` / Nesterenko / Ball–Rivoal / Roth Wronskian / `p`-adic LTE / Maynard `k = 105` | Connector check | `unavailable` | No Consensus connector provisioned in runtime; coverage gap logged explicitly. |
| **alphaXiv** | `2608.31126`, `1405.5486`, `2601.11376`, `2503.07625` | Web search | `searched` | Julia Stadlmann `2608.31126` (Aug 31, 2026, *Bounded gaps between primes*, `https://www.alphaxiv.org/abs/2608.31126`); `1405.5486` (`https://www.alphaxiv.org/abs/1405.5486`); `2601.11376` (Feb 4, 2026, *From ABC to Effective Roth and Ridout Constants for Cubic Roots*); Liu, Zhang & Zhi `2503.07625`. |
| **arXiv** | `2611.36944v1`, `2610.06838`, `2610.27799v1`, `2408.15403v2`, `2105.05809v1`, `2610.08965`, `2612.13303v1` | Web search | `searched` | `arXiv:2611.36944v1` (Nov 27, 2026); `arXiv:2610.06838`; `arXiv:2610.27799v1` (Oct 21, 2026, *New Directions in Irrationality*); `arXiv:2408.15403v2`; `arXiv:2105.05809v1`; `arXiv:2610.08965` (Oct 6, 2026, uses 3 unverified search axioms in Lean 4, contrasting our zero-custom-axiom `Init` kernel proofs); `arXiv:2612.13303v1` (Dec 9, 2026). |
| **HexagonMath** | `2612.01611v1`, `2612.00427`, `2612.01584v1`, `2612.01024v1` | Web search | `searched` | Zhao Song & Song Yue `hexagon:2612.01611v1` (Dec 13, 2026, *Bounded Gaps Between Primes: An Upper Bound of 168*); Allahyar & Yianni `hexagon:2612.00427` (Dec 4, 2026, conditional Lean 4 deduction assuming 18 axioms A1–A4 & N1–N14); Morley Davidson `hexagon:2612.01584v1`; `hexagon:2612.01024v1`. |
| **Specialist Math & Formal Docs** | `Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart`, Crelle, Invent. Math., Mathematika, Ann. of Math. | Web search | `searched` | Ch. Hermite, *C. R. Acad. Sci. Paris* 77 (1873); K. Mahler, *J. Reine Angew. Math.* 166 (1932), 118–150; Yu. V. Nesterenko, *Vestnik Moskov. Univ. Ser. I* (1985), no. 1, 46–49; K. Ball & T. Rivoal, *Invent. Math.* 146 (2001), 193–207; K. F. Roth, *Mathematika* 2 (1955), 1–20; J. Maynard, *Ann. of Math.* 181 (2015), 383–413. |

## 2. Per-Sprint Claim Records (`SPRINT-1` through `SPRINT-26`)

### Claim `DP-SPRINT1-CE-KS` (`r1`) — Chung–Erdős & Kochen–Stone Quasi-Independent Borel–Cantelli
- **Module:** `DiophantineParanoid/Metric/ChungErdos.lean`
- **Core Theorems:** `sq_sum_meas_le_meas_union_mul_corr`, `chung_erdos_lower_bound`, `kochen_stone_tail_lower_bound`; negative control `control_uncorrelated_bound_falsified`.
- **Oracle & Replay:** `300` exact checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Chung–Erdős 1952; Kochen–Stone 1964) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT2-PLACES-PF` (`r1`) — Tier-0 `PlaceSystem` & Unconditional `ℚ` Product Formula
- **Module:** `DiophantineParanoid/Core/Places.lean`
- **Core Theorems:** `IsPrimeNat.dvd_mul`, `prod_pPartNat_eq_self`, `padicNormRat_add_le_max`, `rat_product_formula`, `ratPlaceSystem`; negative controls `control_incomplete_support_falsified`, `control_archimedean_not_ultrametric`.
- **Oracle & Replay:** `3,200` exact checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Artin–Whaples / Ostrowski) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT3-WEIL-LIOUVILLE` (`r1`) — Projective Weil Height, Global Liouville Bound & Northcott on `ℚ`
- **Module:** `DiophantineParanoid/Core/WeilHeight.lean`
- **Core Theorems:** `projWeilHeight_scale_invariant`, `liouville_place_bounds`, `liouville_diff_lower_bound`, `rat_weilHeight_eq_max`, `rat_northcott_complete`, `liouville_int_poly_lower_bound`; sharpness negative control `control_liouville_arch_factor_two_sharp`.
- **Oracle & Replay:** `1,483` exact checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Northcott 1949; Weil 1951; Liouville 1844) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT4-DIRICHLET-KHINCHIN` (`r1`) — Constructive Dirichlet & Khinchin 0–1 Engine
- **Module:** `DiophantineParanoid/Diophantine/DirichletKhinchin.lean`
- **Core Theorems:** `dirichlet_approximation_rat`, `khinchin_farey_level_measure_le`, `khinchin_convergence_tail_bound`, `khinchin_quasi_indep_tail_lower_bound`; negative controls `control_farey_unclipped_sum_exceeds_two_psi`, `control_duffin_schaeffer_noncoprime_inclusion`.
- **Oracle & Replay:** `11,399` exact checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Dirichlet 1842; Khinchin 1924) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT5-FROSTMAN-JB` (`r1`) — Frostman Mass Distribution, Cantor Transference & Jarník–Besicovitch Scaling
- **Module:** `DiophantineParanoid/Diophantine/MassTransference.lean`
- **Core Theorems:** `frostman_mass_distribution_lower_bound`, `cantor_tree_mass_transference`, `bv_critical_exponent_homogeneous`, `bv_homogeneous_absolute_bridge`, `jarnik_upper_cover_degree_threshold`; negative control `control_jarnik_convention_confusion_falsified`.
- **Oracle & Replay:** `425` exact checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Jarník 1929; Besicovitch 1934; Frostman 1935; Beresnevich–Velani 2006) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT6-SIEGEL-AUX` (`r1`) — Constructive Siegel's Lemma & Thue–Siegel–Baker Auxiliary Hasse Jets
- **Module:** `DiophantineParanoid/Transcendental/SiegelLemma.lean`
- **Core Theorems:** `siegel_lemma_product_box`, `siegel_lemma_thue_exponent`, `exists_auxiliary_hasse_jet_int_poly`; sharpness controls `control_siegel_bound_sharp_1x2`, `control_siegel_square_nonsingular_no_kernel`.
- **Oracle & Replay:** `164` checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Thue 1909; Siegel 1929) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT7-ZERO-EST-EXTRAP` (`r1`) — Hasse–Schmidt Multiplicity Algebra, 1D Zero Estimate & Baker–Gelfond Extrapolation
- **Module:** `DiophantineParanoid/Transcendental/ZeroEstimate.lean`
- **Core Theorems:** `polyEval_taylorShift`, `hasseEval_mul`, `taylorShift_comp`, `jet_vanishing_factorization`, `total_jet_multiplicity_le_deg`, `zero_of_jet_multiplicity_gt_deg`, `baker_gelfond_extrapolation_zero`, `baker_gelfond_global_jet_collapse`; controls `control_zero_estimate_needs_distinct_nodes`, `control_extrapolation_strict_lt_sharp`.
- **Oracle & Replay:** `865` checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Hasse 1936; Schmidt 1936; Gelfond 1934; Baker 1966) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT8-INTERVAL-BAKER-PADE` (`r1`) — Zero-Axiom `QPair` Kernel Layer, Certified `exp`/`log` Enclosures & Quantitative `e` Irrationality
- **Module:** `DiophantineParanoid/Cert/IntervalTrans.lean`
- **Core Theorems:** `qpLeBool_sound`, `qpLtBool_sound`, `expPartial_enclosure`, `artanhLogPartial_enclosure`, `exp_one_quantitative_irrationality`; control `control_exp_naive_last_term_bound_falsified`.
- **Oracle & Replay:** `4,283` checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]` (`[]` on `QPair` kernel layer).
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Fourier 1815; Alladi–Robinson 1980) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT9-MAHLER-KOKSMA` (`r1`) — Mahler (1932) & Koksma (1939) Classification, Full Liouville Transcendence & `U₁` Existence
- **Module:** `DiophantineParanoid/Transcendental/MahlerKoksma.lean`
- **Core Theorems:** `mahler_partition_exhaustive`, `mahler_classes_pairwise_disjoint`, `rat_is_mahler_A_and_order_zero`, `mahler_to_koksma_deg1`, `liouvilleCauchy_transcendental`, `liouvilleCauchy_is_mahler_U1`, `mahler_U_nonempty`; control `control_nonlacunary_limit_is_mahler_A_not_U`.
- **Oracle & Replay:** `568` checks + `1` mutation control; fresh kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Liouville 1844; Mahler 1932; Koksma 1939) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT10-HOT-CHUNKS` (`r1`) — First 16 Process-Isolated Zero-Axiom (`[]`) Hot-Chunk Certificates (`Chunk00..15`)
- **Modules:** `DiophantineParanoid/Chunks/Chunk00.lean` … `Chunk15.lean`
- **Core Theorems:** `chunk00_cert` … `chunk15_cert` (`e`, `√e`, `log 2`, `log(3/2)`, `log(4/3)`, 2/3-logarithm Baker up to 665-TET, Legendre `P_6`, Alladi–Robinson `log(8/7)`, Thue–Siegel jets, Mahler `U_1`).
- **Oracle & Replay:** `62` checks + `1` coarse-width failure control; fresh kernel replay passed; **strict empty axiom closure `[]`**.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `PARTIAL_OVERLAP` | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT11-BOMBIERI-VAALER` (`r1`) — Cramer–Grassmann Minors, Cauchy–Binet Gram Identities & GCD-Divided Bombieri–Vaaler Siegel Bound
- **Module:** `DiophantineParanoid/Transcendental/BombieriVaaler.lean`
- **Statement:**
  1. `intDet_swapRow01`, `intDet_swapAdjRows`, `intDet_zero_of_eq_rows`, & `cramer_grassmann_minors_in_kernel`: Arbitrary-dimension Row-0 integer Laplace determinant, adjacent row-swap anti-symmetry, equal-row vanishing, and universal kernel annihilation `∑_{k=0}^M A i k * (-1)^k det(A^{\setminus k}) = 0` for any `M × (M + 1)` integer matrix.
  2. `cauchy_binet_1x2_gram` & `cauchy_binet_2x3_gram`: Exact Cauchy–Binet Gram determinant identities `det(A A^T) = ∑ Δ_k^2`.
  3. `bombieri_vaaler_codim1_general`, `bombieri_vaaler_2x3_gram_bound`, & `bombieri_vaaler_strictly_beats_siegel_l1`: Constructive GCD-divided primitive kernel vector `y_k = m_k / D` (`gcd = 1`) satisfying `|y_k| ≤ ⌊√(det(A A^T) / D^2)⌋` with `ratPlaceSystem` Weil height control, achieving height `2` on `[[3,3,3],[3,-3,0]]` where classic `L^1` Siegel requires `B ≥ 52`.
- **Controls, Oracle & Replay:** `161` exact checks + `1` mutation control; Lean zero-axiom negative control `control_unsigned_minors_not_in_kernel` (`[]` axioms); fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Bombieri & Vaaler, *Invent. Math.* 73 (1983), 11–32) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT12-LEVEQUE-U2` (`r1`) — Exact `ℚ(√2)` Field, Quadratic Repulsion & LeVeque's Theorem (`U₂ ≠ ∅`, `U₂ ⊈ U₁`)
- **Module:** `DiophantineParanoid/Transcendental/LeVequeU2.lean`
- **Statement:**
  1. `two_mul_sq_ne_sq`, `qsqrt2_mul_inv`, & `sqrt2_linear_repulsion`: Constructive infinite-descent proof of `p^2 ≠ 2 q^2`, exact `ℚ(√2)` division ring via Galois norm `a^2 - 2 b^2 ≠ 0`, and uniform rational linear repulsion `|√2 - p/q| ≥ 1 / (10 q^2)` via dyadic `sqrt2Approx`.
  2. `levequeU2_transcendental`: Full transcendence of `ξ₂ = √2 + ∑_{j=1}^∞ 2^{-j!}` over all polynomial degrees `d ≥ 1` via Galois conjugate polynomial `N(P)(X) = P(X + √2) P(X - √2) ∈ ℤ[X]` evaluated at `liouvilleCauchy 2`.
  3. `levequeU2_mahler_deg1_upper_bound`, `levequeU2_not_mahler_deg2_bounded`, `levequeU2_is_mahler_U2`, & `leveque_U2_exists`: Degree-1 Mahler exponent bound `w = 9` (`ξ₂ ∉ U_1`) paired with degree-2 super-polynomial approximation (`∀ w, ¬ MahlerUpperBound ξ₂ 2 w`), establishing `ξ₂ ∈ U_2 ⊆ U` and `U_1 ≠ U_2`.
- **Controls, Oracle & Replay:** `7,980` exact checks + `1` mutation control; Lean negative control `control_square_discriminant_collapses_repulsion` (`d = 4` collapse); fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (LeVeque, *J. London Math. Soc.* 28 (1953), 220–229) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT13-LAURENT-SIX-EXP` (`r1`) — Exact `L × L` Vandermonde Product Theorem & Laurent's Six-Exponentials (`2 × 3`) Determinant Collapse
- **Module:** `DiophantineParanoid/Transcendental/LaurentSixExp.lean`
- **Statement:**
  1. `ratDet_zero_of_eq_rows`, `det_vandermonde_eq_prod_diff`, & `vandermonde_det_ne_zero_iff`: Arbitrary-dimension `L × L` rational Vandermonde determinant `det([x_i^j]) = ∏_{0 ≤ i < j < L} (x_j - x_i)` proved by Row-0 polynomial interpolation + Sprint 7's 1D Zero Estimate (`zero_of_jet_multiplicity_gt_deg`).
  2. `weilHeight_listSum_le`, `laurent_six_exp_exponent_dominance`, & `laurent_six_exponentials_det_collapse`: Multi-term `PlaceSystem K` Weil height triangle-product bound and Laurent's `(d, ℓ) = (2, 3)` (`L = N^6, S = N^3, T = N^2`) exponent dominance `C · N^{11} < binom(N^6, 2)` for all `N ≥ 2 C + 2`, forcing `Δ_N = 0` at every place `v` of `K`.
  3. `control_four_exponentials_barrier`: Proves `binom(N^4, 2) < N^8` for all `N ≥ 1`, certifying the exact degree-8 obstruction blocking pure Laurent determinant collapse on `(d, ℓ) = (2, 2)` (the open Four Exponentials Conjecture).
- **Controls, Oracle & Replay:** `276` exact checks + `1` barrier negative control; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Laurent, *Acta Arith.* 66 (1994), 181–199; Waldschmidt 2000) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT14-PADE-INDEPENDENCE` (`r1`) — Apéry–Dirichlet Irrationality Criterion & 2-Step Padé Determinant Non-Proportionality Engine
- **Module:** `DiophantineParanoid/Transcendental/PadeIndependence.lean`
- **Statement:**
  1. `apery_dirichlet_irrationality_criterion`: Any `ξ : CauchyReal` admitting strictly positive decaying linear forms `0 < δ ≤ |q ξ - p| ≤ ε` for every `ε > 0` (`1 / (2 D)` vs `3 / (4 D)` denominator gap) is irrational (`¬ IsRatCauchy ξ`).
  2. `pade_det_nonvanishing_dichotomy`, `pade_effective_irrationality_window`, & `pade_cauchy_effective_irrationality_window`: Any integer pair `(A₁, B₁), (A₂, B₂)` with non-zero determinant `A₁ B₂ - A₂ B₁ ≠ 0` and approximation error `|B_i ξ - A_i| ≤ E` enforces `|q ξ - p| ≥ 1 / (2 B_max)` across the entire rational window `1 ≤ q` with `q E ≤ 1 / 2`, instantiated on Alladi–Robinson `(n = 4, 5)` for `log(8/7)` (`det = -288`, `pade_log_8_div_7_det_witness`).
- **Controls, Oracle & Replay:** `1,405` exact checks + `1` collinear mutation control; Lean zero-axiom negative control `control_collinear_pade_pair_fails` (`[]` axioms); fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Apéry 1979; Alladi–Robinson 1980) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT15-HOT-CHUNKS-32` (`r1`) — 32-Chunk Zero-Axiom (`[]`) MMR Hot-Containment Suite & 4-Logarithm Baker Certificates
- **Modules:** `DiophantineParanoid/Chunks/Chunk16.lean` … `Chunk31.lean`, `DiophantineParanoid/Chunks/Assembly.lean`, `scripts/hot_chunk_runner.py`
- **Statement:**
  1. Expanded hot-chunk containment suite to `32` isolated `.olean` modules (`mmr_root = 9011300ca0212abccb02d170d4c9f4923b4cc48348f781bd1256d56081096c94`), verifying live incremental skip-resume (`16` `v0.2.0` chunks skipped without spawning `lean` while `16` new `v0.3.0` chunks compiled in isolated OS processes) and dual surgical recovery (`Chunk07.olean` + `Chunk23.olean` deletion rejected by `--verify-only` with exit code `2` and healed in `2` isolated recompiles while skipping `30`).
  2. Certifies `2 × 3` and `3 × 4` Bombieri–Vaaler Cauchy–Binet Gram identities and primitive height witnesses (`2 << 80`, `3 << 511`), `360`-point `ℚ(√2)` quadratic norm grid, LeVeque `U_2` `K = 3` super-approximation and `348`-form degree-1 linear repulsion grid, `4 × 4` (`4320`) and `5 × 5` (`1440`) Vandermonde determinants, Laurent Six-Exponentials `N = 13` crossover vs `N = 1..64` Four-Exponentials barrier, Alladi–Robinson Padé `log(8/7)` (`q ≤ 500,000`) and `log(5/4)` (`q ≤ 45,454`) windows, Legendre `P_7` moment orthogonality (`j = 0..6`, top moment `-1/51480`), and 4-logarithm Baker separations in `{log 2, log 3, log 5, log 7}`: `4 log 7 - 5 log 2 - log 3 - 2 log 5 ≥ 4165 / 10^7` (`2401/2400`) and `4 log 5 + log 7 - log 2 - 7 log 3 ≥ 2285 / 10^7` (`4375/4374`).
- **Controls, Oracle & Replay:** `370` exact checks + `1` coarse `N = 1` 4-logarithm straddling control (also kernel-certified in `Chunk31`) + dual missing-`.olean` preflight negative control; fresh C++ kernel replay passed; **strict empty axiom closure `[]` verified across all `33` declarations (`chunk00_cert`..`chunk31_cert` and `monsters_all_chunks_certified`)**.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `PARTIAL_OVERLAP` | Adoption: `RESEARCH_ONLY`.


### Claim `DP-SPRINT16-EXTERIOR-CAUCHY-BINET` (`r1`) — Arbitrary-Dimension Integer Adjugate, Matrix Determinant Lemma & General `M × N` Cauchy–Binet Theorem
- **Module:** `DiophantineParanoid/Transcendental/ExteriorCauchyBinet.lean`
- **Statement:**
  1. `intDet_transpose`, `intMul_intAdjugate_right`, `intAdjugate_mul_left`, & `intDet_add_rank1`: Full row/column Laplace expansion equivalence, transpose invariance `det(B^T) = det(B)`, two-sided arbitrary-dimension integer adjugate law `B · adj(B) = adj(B) · B = det(B) I_L`, and the Matrix Determinant Lemma `det(B + u w^T) = det(B) + w^T adj(B) u`.
  2. `cauchy_binet_bilinear`, `cauchy_binet_general`, `gram_det_nonneg`, & `gram_det_eq_zero_of_gt`: General `M × N` Cauchy–Binet compound determinant theorem `det(A B^T) = ∑_{|I|=M} det(A_I) det(B_I)` proved over `ℤ` for arbitrary dimensions `M, N` by induction on `N` via `intDet_add_rank1`, yielding `det(A A^T) = ∑ Δ_I(A)^2 ≥ 0` and rank-deficiency vanishing `det(A A^T) = 0` whenever `M > N`.
- **Controls, Oracle & Replay:** `84` exact checks + `1` missing-minor mutation control; Lean zero-axiom negative control `control_cauchy_binet_missing_minor_falsified` (`125 ≠ 225`); fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Cauchy 1815; Binet 1812) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT17-LEVEQUE-INFINITE-UM` (`r1`) — General Eisenstein Irreducibility (`Y^m - 2`) & LeVeque's Infinite Mahler `U_m` Hierarchy (`∀ m ≥ 1, U_m ≠ ∅`)
- **Module:** `DiophantineParanoid/Transcendental/LeVequeGeneralUm.lean`
- **Statement:**
  1. `gauss_mod_prime_first_nondiv`, `gauss_monic_int_factorization`, `eisenstein_irreducible_over_Q`, & `ratPoly_bezout`: Gauss's mod-`p` primitive product lemma, monic `ℚ[Y] → ℤ[Y]` factorization descent, general Eisenstein Irreducibility Criterion proving `Y^m - 2` irreducible over `ℚ` for every `m ≥ 1`, and Euclidean division + Bézout coprimality in `ℚ[Y]`.
  2. `adjugate_mod_xmSubTwo_eval_id` & `levequeUm_transcendental`: Exact `m × m` multiplication-matrix norm-adjugate anisotropy in `ℚ[Y]/(Y^m - 2)` (`det(M_A) ≠ 0` for every non-zero `A` with `deg A < m`), constructive integer `m`-th root `root2Approx m` defining `ξ_m = 2^{1/m} + L_2`, and full transcendence of `ξ_m` across all degrees via resultant/norm polynomial `umNormPoly`.
  3. `levequeUm_subdegree_repulsion`, `levequeUm_not_deg_m_bounded`, `levequeUm_is_mahler_Um`, `mahler_Um_infinite_hierarchy`, & `mahler_Um_pairwise_disjoint`: Sub-degree repulsion (`∀ d < m, ∃ w_d, MahlerUpperBound ξ_m d w_d`) paired with degree-`m` lacunary super-approximation (`∀ w, ¬ MahlerUpperBound ξ_m m w`), proving `∀ m ≥ 1, ξ_m ∈ U_m ⊆ U` and `U_{m₁} ∩ U_{m₂} = ∅` for `m₁ ≠ m₂`.
- **Controls, Oracle & Replay:** `526` exact checks + `1` non-Eisenstein zero-divisor control; Lean negative control `control_reducible_xm_sub_one_det_zero`; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Eisenstein 1850; LeVeque, *J. London Math. Soc.* 28 (1953), 220–229) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT18-APERY-ZETA3` (`r1`) — Roger Apéry's Unconditional Irrationality of `ζ(3)` (`ζ(3) ∉ ℚ`)
- **Module:** `DiophantineParanoid/Transcendental/AperyZeta3Kernel.lean`
- **Statement:**
  1. `aperyB_recurrence`, `aperyA_recurrence`, & `apery_casorati`: Complete zero-Mathlib `Init`-only WZ creative-telescoping proofs that both primary `b_n = ∑_{k=0}^n C(n,k)^2 C(n+k,k)^2` and secondary `a_n = ∑_{k=0}^n C(n,k)^2 C(n+k,k)^2 c_{n,k}` satisfy `(n+1)^3 u_{n+1} - (34 n^3 + 51 n^2 + 27 n + 5) u_n + n^3 u_{n-1} = 0`, yielding the exact Casorati identity `b_n a_{n+1} - b_{n+1} a_n = 6 / (n+1)^3`.
  2. `mul_certBinom_dvd_lcmUpTo`, `apery_two_lcm_cube_integrality`, `lcmUpTo_cube_le_pow29`, & `aperyB_ge_pow30`: Prime-exponent Beta-binomial divisibility `m · C(k, m) ∣ lcm(1..k)`, cubic denominator clearing `2 · lcm(1..n)^3 · a_n ∈ ℤ`, unconditional Sylvester–Hanson multinomial `42^n` prime-product bound proving `lcm(1..n)^3 ≤ C_0 · 29^n`, and recurrence lower bound `b_n ≥ c_0 · 30^n` (`b_{k+1} ≥ 30 b_k` for `k ≥ 14`).
  3. `zeta3_irrational` & `zeta3_not_rat_cauchy`: Combines `0 < |b_n ζ(3) - a_n| = O(30^{-n})` with `2 L_n^3 |q ζ(3) - p|` integer gap and `(29 / 30)^n → 0` via `apery_dirichlet_irrationality_criterion` to establish `¬ IsRatCauchy zeta3Cauchy` unconditionally.
- **Controls, Oracle & Replay:** `398` exact checks + `1` quadratic-LCM failure control; Lean negative control `control_apery_quadratic_lcm_fails` (`2 L_4^2 a_4 = 11424695` odd); fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Apéry, *Astérisque* 61 (1979), 11–13; Hanson 1972; zero-Mathlib `Init` formalization contrasting Mathlib-based `arXiv:2503.07625`) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT19-WRONSKIAN-MULTIPLICITY` (`r1`) — Confluent Vandermonde–Wronskian Closed-Form Determinant & Exponential-Polynomial Jet Zero Estimate
- **Module:** `DiophantineParanoid/Transcendental/WronskianMultiplicity.lean`
- **Statement:**
  1. `det_confluentVandermonde` & `det_expPolyWronskian`: Exact closed-form determinant identities `det V_conf((x_a, m_a)) = ∏_{a < b} (x_b - x_a)^{m_a m_b}` and `det W((β_a, m_a))(X_0) = (∏_a ∏_{r < m_a} r!) ∏_{a < b} (β_b - β_a)^{m_a m_b}` proved for arbitrary block counts and multiplicities over `ℚ` via Hasse–Taylor shift and Sprint 7's 1D Multiplicity Zero Estimate.
  2. `expPolyWronskian_ne_zero_of_nodup`, `expPoly_jet_zero_estimate`, & `expPoly_weighted_node_zero_estimate`: Non-vanishing Wronskian for pairwise distinct exponents `β_a` and single-node order-`N` (`N = ∑(d_k + 1)`) jet zero estimate forcing every polynomial coefficient `P_k ≡ 0`.
- **Controls, Oracle & Replay:** `7` exact block-family checks + `1` colliding-exponent/order-`(N-1)` control; Lean negative controls `control_wronskian_colliding_exponents_zero` and `control_expPoly_order_minus_one_has_nonzero_solution`; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Hermite 1873; Mahler 1932; Waldschmidt 2000) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT20-HOT-CHUNKS-64` (`r1`) — 64-Chunk Zero-Axiom (`[]`) MMR Hot-Containment Suite & 5-Logarithm 11-Limit Baker Separations
- **Modules:** `DiophantineParanoid/Chunks/Chunk32.lean` … `Chunk63.lean`, `DiophantineParanoid/Chunks/Assembly.lean`, `scripts/hot_chunk_runner.py`
- **Statement:**
  1. Doubled hot-chunk containment suite from `32` to `64` isolated `.olean` modules (`mmr_root = 5997bfaebf6adf197b9226bda18457fda03ebbe0f295208acdf00b4a3ca579d3`), verifying live incremental skip-resume (`32` `v0.3.0` chunks warm-skipped via MMR leaf + `.olean` SHA-256 verification while `32` new `v0.4.0` chunks compiled in isolated OS subprocesses) and triple surgical recovery (`Chunk07.olean`, `Chunk23.olean`, & `Chunk51.olean` deletion rejected by `--verify-only` with exit code `2` and healed in `3` isolated recompiles while skipping `61`).
  2. Certifies `2 × 4`, `2 × 5`, `3 × 4`, `3 × 5`, and `2 × 6` Cauchy–Binet identities + rank-deficiency `det(A^T A) = 0`, `3 × 3` & `4 × 4` two-sided integer adjugates and Matrix Determinant Lemma, `ℚ(2^{1/3})`, `ℚ(2^{1/4})`, and `ℚ(2^{1/5})` multiplication-matrix norm anisotropy grids (`124` cubic, `80` quartic, `32` quintic vectors), `10^{-6}` `2^{1/3..1/6}` enclosures, LeVeque `U_3, U_4, U_5` stage-`K = 3` root brackets, Eisenstein quadratic-factor non-divisibility (`156` candidates), Apéry `ζ(3)` exact `n = 1..4` Casorati & `k = 14..17` WZ/`30^k` vs `29^k`/Beta-binomial rows, `4 × 4`, `5 × 5`, and `6 × 6` Confluent Vandermonde–Wronskian jet determinants, and four 5-logarithm 11-limit Størmer superparticular Baker separations in `{log 2, log 3, log 5, log 7, log 11}`: `385/384`, `9801/9800`, `441/440`, and `540/539` (each paired with its `N = 1` straddling negative control).
- **Controls, Oracle & Replay:** `579` exact checks + `1` coarse `N = 1` 5-logarithm `9801/9800` straddling control + triple missing-`.olean` preflight negative control; fresh C++ kernel replay passed; **strict empty axiom closure `[]` verified across all `65` declarations (`chunk00_cert`..`chunk63_cert` and `monsters_all_chunks_certified`)**.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `PARTIAL_OVERLAP` | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT21-HERMITE-MAHLER-S` (`r1`) — Zero-Calculus Hermite–Mahler Simultaneous Padé Engine, Transcendence of `exp(r)` & Mahler's `e ∈ S` (`S ≠ ∅`)
- **Module:** `DiophantineParanoid/Transcendental/HermiteMahlerS.lean` (SHA-256 `67adb3968405c2e42afb1186b0461c466c9ff4abfbe4d39c8dafbb9a11bec8f1`)
- **Core Theorems:** `expPartial_mul_sub_add_tendsToZero`, `expPartial_pow_sub_mul_tendsToZero`, `hmDiffSum_hasse_ode`, `hmDiffSum_expPartial_remainder_bound`, `hermite_mahler_pade_det_ne_zero` (`∀ n ≥ 1, ∀ m ≥ 1, ∀ r ∈ ℚ \ {0}`, zero Bertrand-prime gap hypotheses), `mahler_factorial_cascade`, `expRat_mahlerUpperBound_ten_mul`, `expRat_transcendental`, `expRat_is_mahler_S`, `expOne_is_mahler_S`, `mahler_S_nonempty`; negative control `control_expZero_is_mahler_A_not_S`.
- **Oracle & Replay:** `304` exact checks + `1` colliding-node `r = 0` singular control; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Hermite 1873; Mahler, *Crelle* 166 (1932), 118–150) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT22-NESTERENKO-BALL-RIVOAL` (`r1`) — Simultaneous `k`-D Dirichlet Box Pigeonhole, Nesterenko's Linear Independence Criterion & Ball–Rivoal Odd-Zeta Integrality
- **Module:** `DiophantineParanoid/Transcendental/NesterenkoBallRivoal.lean` (SHA-256 `6a73dd50203cbe90cdf60648d2d57dfe9602c06daee571f0e99f2b2c9c33f127`)
- **Core Theorems:** `simultaneous_dirichlet_box_pigeonhole`, `nesterenko_linear_independence_window`, `nesterenko_dimension_exceeds_subspace`, `ball_rivoal_rising_partial_fraction`, `ball_rivoal_harmonic_tail_lcm_integrality`; negative controls `control_nesterenko_without_lower_bound_fails`, `control_ball_rivoal_exponent_2a_insufficient`.
- **Oracle & Replay:** `69` exact checks + `1` dependent-subspace mutation control; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Nesterenko 1985; Beukers 1979; Ball & Rivoal, *Invent. Math.* 146 (2001), 193–207) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT23-ROTH-WRONSKIAN-INDEX` (`r1`) — Bivariate Hasse–Taylor Shift, Siegel–Roth Auxiliary Jets & Roth's `2 × 2` Wronskian Index-Inheritance Engine
- **Module:** `DiophantineParanoid/Transcendental/RothWronskianIndex.lean` (SHA-256 `25c9e9e2db277f59fa16d3c84043d51bd0d3ec6ff00cb5f0814936d47fe68b8b`)
- **Core Theorems:** `bivEval_bivShift`, `bivCoeff_bivPartial`, `roth_wronskian2_index_lower_bound` (`idx(W_2(P)) ≥ 2θ - 1/r_1 - 1/r_2`), `roth_wronskian2_rank2_factorization`, `roth_auxiliary_high_index_int_poly`, `roth_wronskian2_nonZero_witness`; negative control `control_roth_wronskian2_tensor_collapse`.
- **Oracle & Replay:** `39` exact checks + `1` rank-1 tensor-collapse control; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Roth, *Mathematika* 2 (1955), 1–20) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT24-BAKER-MULTILOG-PADIC` (`r1`) — Ultrametric `p`-adic Lifting-the-Exponent (`LTE`), Linear-in-`B⁻¹` Unit Lower Bound & Multi-Logarithm Confluent Wronskian Descent
- **Module:** `DiophantineParanoid/Transcendental/BakerMultiLog.lean` (SHA-256 `0dfbb6156bfe42271f67934154a2efcffee442162f061e85071e70e908fe8dd2`)
- **Core Theorems:** `padic_lte_coprime_exp`, `padic_lte_odd_prime`, `padic_lte_two_mod_four`, `padic_unit_power_linear_lower_bound` (`|u^b - 1|_p ≥ p^{-k} / B`), `baker_multilog_frequency_collision_of_jet_vanishing`, `baker_multilog_bounded_height_relation_of_jet_vanishing`; negative control `control_padic_lte_two_fails_mod_two` (`[propext]`).
- **Oracle & Replay:** `810` exact checks + `1` `p = 2, α = 3, b = 2` (`v_2(9 - 1) = 3 ≠ 2`) control; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Yu 1994; Baker & Wüstholz 1993) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT25-SELBERG-MAYNARD-SIEVE` (`r1`) — Selberg's `Λ²` Quadratic Sieve, Diameter-`600` Admissible `105`-Tuple, Maynard–Tao Second-Moment Engine & BDH Variance Identity
- **Module:** `DiophantineParanoid/Analytic/SelbergMaynardSieve.lean` (SHA-256 `28f38976f501fa52e4092553f638ce4c92bd636f4bcb515b0dbd1f1f5ee4c25b`)
- **Core Theorems:** `totient_divisor_sum_nat`, `moebius_divisor_sum`, `selberg_quadratic_diagonalization`, `selberg_sieve_minimum_bound` (`≥ 1 / V_R`), `maynardH105_is_admissible` (diameter `600`, `105` shifts, admissible across all primes), `maynard_tao_second_moment_criterion`, `maynard_tao_level_deduction`, `gpy_1d_monomial_barrier` (`< 4`), `mod_q_variance_identity`; negative control `control_inadmissible_triple_0_2_4`.
- **Oracle & Replay:** `149` exact checks + `1` `{0, 2, 4} mod 3` inadmissibility & 48-bit simplex collapse control; fresh C++ kernel replay passed; axioms `[propext, Classical.choice, Quot.sound]`.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `KNOWN` (Selberg 1947; Goldston–Pintz–Yıldırım 2009; Maynard, *Ann. of Math.* 181 (2015), 383–413; unconditional finite/algebraic engines without unverified analytic axioms contrasting `hexagon:2612.00427` and `arXiv:2610.08965`) | Adoption: `RESEARCH_ONLY`.

### Claim `DP-SPRINT26-HOT-CHUNKS-128` (`r1`) — 128-Chunk Zero-Axiom (`[]`) MMR Hot-Containment Suite, Row-Isolated `42 × 42` Maynard `M_{105} > 4.002069` Certificate & 6/7-Logarithm Størmer Commas
- **Modules:** `DiophantineParanoid/Chunks/Chunk64.lean` … `Chunk127.lean`, `DiophantineParanoid/Chunks/Assembly.lean` (SHA-256 `abf9addddbce0fb2730d67679afbd552948f430efa3d2a3721fd81e863881624`)
- **Statement:**
  1. Doubled hot-chunk containment suite from `64` to `128` isolated `.olean` modules (`mmr_root = b7f25739c9db8d6e4ff045aff40c897da8542e8cd51f4f86a90cc7bcab79760d`), verifying live `64`-chunk warm skip-resume from `v0.4.0` and triple surgical recovery (`Chunk07.olean`, `Chunk51.olean`, & `Chunk119.olean` deletion rejected by `--verify-only` with exit code `2` and healed in `3` isolated recompiles while skipping `125`).
  2. Certifies `10` Hermite–Mahler Type II simultaneous Padé matrices (`n = 1..3, m = 1..5`, fractional `r = 1/2`, mod-`5` congruence, and `r = 0` singular control), `10` simultaneous 3D/4D Dirichlet + Nesterenko + Beukers–Ball–Rivoal `ζ(3), ζ(5), ζ(7)` partial-fraction & `lcm(1..n)^{2a+1}` chunks, `10` Roth bivariate 2D Hasse–Taylor + `W_2(P)` index-inheritance + rank-2 Cauchy–Wronskian chunks (with rank-1 tensor-collapse control), `10` `p`-adic LTE (`p ∈ {2, 3, 5, 7, 11, 13, 17}`) + multi-logarithm confluent Wronskian chunks, `20` Selberg–Maynard sieve chunks (including full 27-prime verification of `maynardH105`, Maynard `k = 5` `M_5 > 2`, 48-bit quantization collapse `M_{105}(w^{(48)}) ≈ 3.74114 < 4` negative control in `Chunk115`, and 7 process-isolated 6-row chunks `Chunk116..122` + `Chunk123` certifying `10^6 ∑ J_{105}^{(m)}(w) > 4002069 I_{105}(w) > 4 · 10^6 I_{105}(w)` division-free), and `4` 6-logarithm & 7-logarithm Størmer superparticular Baker separations (`1716/1715`, `2080/2079`, `715/714`, `12376/12375`).
- **Controls, Oracle & Replay:** `4` 6/7-log exact checks + `N = 1` `12376/12375` straddle control + 48-bit simplex precision control + triple missing-`.olean` preflight negative control; fresh C++ kernel replay passed; **strict empty axiom closure `[]` verified across all `129` declarations (`chunk00_cert`..`chunk127_cert` and `monsters_all_chunks_certified`)**.
- **Verdicts:** Claim: `FORMAL_VERIFIED` | Novelty: `PARTIAL_OVERLAP` | Adoption: `RESEARCH_ONLY`.

## 3. Reproducible Verification Gate

```bash
LAKE_JOBS=1 bash scripts/paranoid_gate.sh
```
