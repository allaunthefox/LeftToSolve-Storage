# Claim Record: Standalone Zero-Mathlib Lean 4 Formalization of `arXiv:2612.22493v1` (§5–§6)

- **Claim ID / revision:** `WHITEHEAD-2612.22493-SEC56-r1` (`2026-12-15 UTC`)
- **Research scope / exclusions:** Standalone `Init`-only (zero-Mathlib) Lean `v4.37.0-rc2` formalization and 5-kernel verification of Sections 5 and 6 of Bartholdi–Ionin–Kuzminskiy–Mikhailov (`arXiv:2612.22493v1`). Kept isolated from `DiophantineParanoid` (`RESEARCH_ONLY`).
- **Baseline:**
  - Manuscript LaTeX source `Whitehead_elementary__3_.tex` (`772` lines, SHA-256 `f737a2b04ef4b720e1e330f263a56edf833b49eaf5aaeb5fe7d00ba465cfe8f4`).
  - Authors' Mathlib `v4.36.0` repository `madoka-wizard/whitehead-conjecture` (`HEAD = 1672926`).
- **Statement:**
  1. **Lemma 5.1(a,b) & Lemma 5.2 (`lemma_5_2_simultaneous_st_ordering`)**: For all `N, L : Nat` and any nested chain `Γ : Nat → Nat → Nat → Bool` of symmetric graphs on `{0, ..., N - 1}` whose connected components at each level `d < L` have no cut vertices (`NestedCutFreeChain N L Γ`), there exists an injective ranking `rank : Nat → Nat` bounded by `N` (`IsSimultaneousStOrder N L Γ rank`) such that every non-minimum vertex in any component of any `Γ d` has an earlier `Γ d`-neighbour and every non-maximum vertex has a later `Γ d`-neighbour.
  2. **Sections 5 + 6 Master Contradiction (`whitehead_sections_5_6_dart_inequality`, `whitehead_sections_5_6_euler_contradiction`)**: Every `MinimalCounterexampleCombinatorics` instance `M` satisfies `2 * M.F + 2 * M.V ≤ 2 * M.E`, hence `M.E < M.V + M.F → False` (refuting positive Euler characteristic `χ(P) = V - E + F > 0`).
- **Adversarial test design & Negative Controls:**
  - Independent exact Python verifier `scripts/verify_arxiv_2612_22493.py` (`0` floats, `0` `assert`s; byte-identical under `python3 -B` and `python3 -B -O`, stdout SHA-256 `6dc6b2837027e4785734229404bb717afd7ba0b32b5141e5168cdcdb5ea728a8`): **`2,211` positive checks passed**, **`7/7` negative controls rejected**.
  - Kernel-verified Lean 4 negative controls & non-vacuity (`WhiteheadSection56/WitnessesAndControls.lean`):
    - `nc1_claw_no_st_ordering`: `∀ rank, ¬ IsSimultaneousStOrder 4 1 (fun _ => clawGraph) rank` (cut-vertex necessity).
    - `nc4_balanced_two_faces_two_letters_fails_internal_bound`: `#I₁ = 2 < 4` when strict Hall `> m` is relaxed to `= m`.
    - `nc5_self_loop_allows_same_partner_labels`: self-loop in `Γ₀` (`a a⁻¹`) breaks partner label distinctness.
    - `torusMinimalInstance` & `nc6_torus_attains_dart_equality`: explicit kernel inhabitant of all 23 fields of `MinimalCounterexampleCombinatorics` on `T²` (`V = 1, E = 2, F = 1, χ = 0`), proving strict non-vacuity and necessity of `H₁(X; ℚ) = 0 ⟹ E < V + F`.
    - `nc7_decoupled_opposite_darts_violates_internal_bound`: `w₁ = abc, w₂ = a c⁻¹ b⁻¹` (`Γ₁ = C₄ ⊔ K₂`, loopless, cut-vertex-free, `3 > 2` letters on `2` faces, opposite darts `b⁻, b⁺` decoupled) yields `#I₁ = 2 < 4`, proving Corollary 4.3(b) is load-bearing.
- **Independent Multi-Kernel Verification (`leanprover/lean4:v4.37.0-rc2`):**
  1. `lake build` (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`, `linter.unusedVariables = true`, `weak.linter.missingDocs = true`): `18/18` jobs, `exit 0`, `0` warnings; `0` banned tokens across `5` library files (`2963` lines).
  2. `lake exe paranoid_replay` (`Lean.Kernel.Environment.replay` in fresh C++ kernel): **`421/421` declarations replayed from scratch (`exit 0`)**, `210` strictly `[]` zero-axiom (including `4/4` `rfl` multi-level certificates `witness_K4_over_C4_st_order` and `witness_chain10_4level_computed_st_order`), global axiom closure `⊆ {propext, Classical.choice, Quot.sound}`.
  3. `lake env leanchecker WhiteheadSection56`: `PASSED (exit 0)`.
  4. `lake env leanchecker-paranoid WhiteheadSection56`: `PASSED (exit 0)`.
  5. `con-ron` (external Rust typechecker on `leanexport` cone): `con-ron: accepted 1997 declarations (--verified)

con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul` (`exit 0`).
  6. `nanoda_bin 0.4.31` (external Rust typechecker, `unpermitted_axiom_hard_error: true`, `permitted_axioms: [propext, Classical.choice, Quot.sound]`): `Checked 2206 declarations with no typechecker errors, 1 pretty printer errors: [` (`exit 0`).
- **Prior art (`2026-12-15 UTC` literature gate):**
  - `arXiv`: `2612.22493v1` (14 Dec 2026, full LaTeX inspected), `2610.10074v1` (Bartholdi–Mikhailov), `2612.00596v1` (Ivanov); classical single-graph `st`-numbering due to Lempel–Even–Cederbaum (1967).
  - `alphaXiv`, `HexagonMath` (`.org`/`.com`), `MathOverflow`, `zbMATH`, `google-deepmind/formal-conjectures` (`#2189`, `#1794`): searched; `Consensus`: `unavailable` in environment.
- **Claim verdict / novelty verdict / adoption status:**
  - Claim verdict: **`FORMAL_VERIFIED`** (5 independent kernels + exact Python adversarial oracle + non-vacuity inhabitant).
  - Novelty verdict: **`KNOWN_SPECIALIZATION`** (standalone zero-Mathlib `Init`-only formalization of §§5–6 of `arXiv:2612.22493v1`).
  - Adoption status: **`RESEARCH_ONLY`**.
