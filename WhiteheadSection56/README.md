# `WhiteheadSection56` — Zero-Mathlib (`Init`-Only) Lean 4 Formalization of `arXiv:2612.22493v1` (§5–§6)

Standalone, zero-dependency (`Init`-only) Lean 4 (`leanprover/lean4:v4.37.0-rc2`) formalization and multi-kernel replay package for **Section 5 (Simultaneous `st`-ordering)** and **Section 6 (Counting darts & Euler-characteristic contradiction)** of:

> Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy, and Roman Mikhailov, *On the Whitehead asphericity conjecture*, `arXiv:2612.22493v1` (submitted December 14, 2026).

## Formalized Results

1. **`WhiteheadSection56/FiniteGraph.lean`**:
   - Constructive finite set cardinality `card`, `sumFin`, Fubini swap `sumFin_swap`, fiber partitioning `sumFin_fiber_card`, constructive min/max witnesses (`exists_min_on_set`, `exists_max_on_set`), explicit induced graph walks `IsWalkIn`, clopen-cut `Connected`, equivalence `pathConnected_iff_connected`, computable reachability `isConnectedBool_iff`, and canonical connected components `compOf`.
2. **`WhiteheadSection56/SimultaneousStOrder.lean` (Paper Section 5)**:
   - `isPendantCard_iff_isPendant`: Equivalence between `|boundary(U) ∩ (W \ U)| ≤ 1` and single-exit-vertex characterization.
   - `lemma_5_1_a` & `exists_safe_pendant`: Removing any vertex of an inclusion-minimal pendant subset `U ⊆ W` preserves connectedness of `W \ {u}`, plus constructive `O(N²)` safe-pendant descent.
   - `lemma_5_1_b`: In a connected cut-vertex-free block `D` with proper subset `W ⊂ D`, every pendant subset `U ⊆ W` has an edge into `D \ W`.
   - `lemma_5_2_simultaneous_st_ordering`: Every nested chain `Γ₀ ⊇ Γ₁ ⊇ ⋯ ⊇ Γ_{L-1}` of symmetric cut-vertex-free graphs on `{0, ..., N - 1}` admits a single injective total order `rank` that is simultaneously an `st`-ordering on every component of every `Γ_d`.
3. **`WhiteheadSection56/DartCountingContradiction.lean` (Paper Section 6)**:
   - `card_internalIn_add_two` & `corollary_4_3_c_internal_dart_bound`: `2 * F_d ≤ |I_d|` at each level `d`.
   - `sum_activeTargetFaces_eq_F`: `∑_{d=0}^{F-1} F_{d+1} = F`.
   - `sum_internal_le_marked_darts`: `∑_{d=0}^{F-1} |I_{d+1}| ≤ #marked` via Lemma 5.2 + Lemma 6.1 split-minimality.
   - `marked_darts_add_two_V_le_two_E`: `#marked + 2V ≤ 2E` via distinct min/max-rank unmarked darts at every vertex of `P` (using looplessness of `Γ₀`).
   - `whitehead_sections_5_6_dart_inequality` (`2F + 2V ≤ 2E`) and `whitehead_sections_5_6_euler_contradiction` (`E < V + F → False`).
4. **`WhiteheadSection56/WitnessesAndControls.lean`**:
   - Executable `O(L · N³)` engine `computeSimultaneousStRank` + strictly `[]`-axiom `rfl` certificates on `K₄ ⊇ C₄` (`N = 4, L = 2`) and a 4-level 10-vertex multi-block chain (`N = 10, L = 4`).
   - Full non-vacuity certificate `torusMinimalInstance` (`T²`, `V = 1, E = 2, F = 1, χ = 0`, `2F + 2V = 4 = 2E`) and kernel-proved negative controls `NC-1`, `NC-4`, `NC-5`, `NC-6`, and `NC-7`.

## Build & Multi-Kernel Verification

```bash
lake build
lake exe paranoid_replay
bash scripts/paranoid_gate.sh
```
