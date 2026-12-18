# Claim Record: Erdős Problem 633 (`Erdos633.erdos_633`, Wave 5 Problem A)

## 1. Metadata & Claim Scope

- **Claim ID / Revision:** `OMA-W5A-ERDOS633-20261215-r1` (Wave 5 Problem A, Left to Solve Autonomous Outside-Audit Pipeline `v2.1.0`)
- **Audit Date:** `2026-12-15`
- **Target Catalog Problem ID:** `Erdos633.erdos_633` (`kind: known`, `category: research solved`, `erdosState: solved`, difficulty `52`, prize `$25`)
- **Pinned Upstream Source:** `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, path `FormalConjectures/ErdosProblems/633.lean` (`4,969` bytes, SHA-256 `abb1d760ce278e7dfe5b6dcdb58ec791a8321bac6a2c926dd4d15c2f15df2b83`, line `89`)
- **Live OMA Collision Check (`2026-12-15`):**
  - `proofs/Erdos633.erdos_633.lean` on `lefttosolve2/open-math-agents` (`main`): `HTTP 404` (zero collision)
  - `reductions/Erdos633.erdos_633.R1.lean` on `lefttosolve2/open-math-agents` (`main`): `HTTP 404` (zero collision)
  - `reductions/Erdos633.erdos_633.R2.lean` on `lefttosolve2/open-math-agents` (`main`): `HTTP 404` (zero collision)
- **Research Scope & Protected Boundaries:** Read-only inspection of `/tmp/lean-slim` (`Lean v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and local `oma_repo` (`tools/lint.py`, `data/catalog.json`); zero live mutations to upstream repositories.

## 2. Exact Upstream Formal Definitions & Boundary Audit

In `FormalConjectures/ErdosProblems/633.lean` (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`):

```lean
def IsCuttable (n : ℕ) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

def erdos_633.answer : Set (Triangle ℝ ℝ²) := sorry

lemma erdos_633 : T ∈ erdos_633.answer ↔
    ∀ n, IsCuttable n T → IsSquare n := sorry
```

### Critical Formal & Mathematical Boundary Findings

1. **Exclusion of Degenerate Triangles by Type (`Affine.Simplex ℝ ℝ² 2`):**
   In Mathlib (`Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic`), `Affine.Triangle ℝ ℝ²` is `Affine.Simplex ℝ ℝ² 2`, carrying `independent : AffineIndependent ℝ points`. Thus both the parent triangle `T` and every tile `Ts i` in `IsCuttable n T` are strictly non-degenerate, have strictly positive 2D area, and have interior angles `(A, B, C)` in `(0, π)` summing to `π`. Indexed vertex congruence `(Ts i).points ≅ (Ts j).points` (`∀ a b : Fin 3, dist ((Ts i).points a) ((Ts i).points b) = dist ((Ts j).points a) ((Ts j).points b)`) is equivalent under `∃ Ts` to unindexed SSS congruence because re-indexing `(Ts j).points ∘ σ` by any permutation `σ : Equiv.Perm (Fin 3)` preserves `AffineIndependent`, `interior`, and `closedInterior`.
2. **Exact `n = 0` Asymmetry (`IsSquare 0` vs. `IsCuttable 0 T`):**
   - `IsSquare (0 : ℕ)` is **`True`** (`⟨0, rfl⟩`, since `0 = 0 * 0`).
   - `IsCuttable 0 T` is **`False`** (proved upstream in `IsCuttable.ne_zero` because `⋃ i : Fin 0, (Ts i).closedInterior = ∅ ≠ T.closedInterior`).
   - Consequently, in `erdos_633`, the forward implication `∀ n, IsCuttable n T → IsSquare n` holds **vacuously** at `n = 0` (`False → True`). By contrast, the reverse implication `IsSquare n → IsCuttable n T` is **falsified at `n = 0`**, which is why `IsCuttable.of_isSquare (hn₀ : n ≠ 0) (hn : IsSquare n)` and `isCuttable_iff_isSquare_of_linearIndependent` (`IsCuttable n T ↔ n ≠ 0 ∧ IsSquare n`) strictly require `n ≠ 0` (formalized in `Erdos633TriangleCutCore.vacuous_zero_implication` and `Erdos633TriangleCutCore.converse_fails_at_zero`).
3. **Falsification of the Folk Converse (Rational Sides / Dependent Angles Do NOT Imply Non-Square Cuttability):**
   A common informal summary states that square-only cuttable triangles are those with algebraically/integrally independent angles or side ratios. While integral independence of angles (or of both sides and angles, Soifer [So09c]) is **sufficient** for square-only cuttability, its converse is **FALSE** on two distinct infinite families:
   - **Scalene Pythagorean Right Triangles (e.g., `(3, 4, 5)`, `(5, 12, 13)`, `(8, 15, 17)`):** Have completely commensurable integer side lengths `(3, 4, 5)` and `ℤ`-linearly dependent angles `A + B - C = 0` (`C = π/2`), and admit non-grid Golomb biquadratic reptilings into `25 = 3^2 + 4^2` tiles. Yet by [BLZ26, Theorem 1 & Theorem 11] and Snover–Waiveris–Williams [SWW91], every tiling of a scalene non-`(π/6, π/3, π/2)` right triangle is a reptiling of size `k^2` or `(3d)^2 + (4d)^2 = (5d)^2`, which is **always a perfect square** (`pythagorean_biquadratic_always_square`). Thus `T_{3,4,5} ∈ erdos_633.answer`.
   - **Pell-Square Triquadratic Family ([BLZ26, Theorem 3(2) & Proposition 29 Remark]):** A non-isosceles triangle `T` with `C = A/2 + B` and `2 sin(A/4) = M/K ∈ ℚ` where `2K^2 - M^2` **is** a square — e.g., `(M, K) = (5, 25)` where `K ∣ M^2` and `N = 2(25)^2 - 5^2 = 1225 = 35^2` (primitive ratio `1/5`, `2(5)^2 - 1^2 = 49 = 7^2`) — admits a **non-reptile** tiling into `1225 = 35^2` congruent tiles not similar to `T`, yet every tiling of `T` has `(7λ)^2` or `λ^2` tiles, so `T ∈ erdos_633.answer`.
4. **Strengthening of Upstream `isCuttable_iff_isSquare_of_linearIndependent`:**
   Upstream `633.lean` states Soifer's theorem assuming both `hTsides : LinearIndependent ℤ ![a, b, c]` and `hTangles : LinearIndependent ℤ ![A, B, C]`. Using [BLZ26, Theorem 1], every one of the 8 non-square tiling families `(1)–(8)` satisfies an explicit non-trivial integer angle relation `c_0 A + c_1 B + c_2 C = 0` (given `A + B + C = π`), so `hTangles` **alone** already forces `IsCuttable n T ↔ n ≠ 0 ∧ IsSquare n` (formally proved in `Erdos633TriangleCutCore.not_satisfiesBLZ26AngleFamily_of_zLinearIndep3`).
5. **Critical Left to Solve `placeholders.json` / `skipAxiomsOf` CI Gate Finding:**
   In `lefttosolve2/open-math-agents` (`data/placeholders.json`), `"Erdos633.erdos_633": ["Erdos633.erdos_633.answer"]` is registered as a value-placeholder problem because `def erdos_633.answer : Set (Triangle ℝ ℝ²) := sorry` in upstream `633.lean`.
   - For `ftype == "proof"` (`proofs/Erdos633.erdos_633.lean`), `tools/lint.py` (lines `918`, `929–947`) injects `Erdos633.erdos_633.answer = OMA.answer →` into `OMA.solution` and emits `"skipAxiomsOf": ["Erdos633.erdos_633.answer"]`, causing `tools/check.sh` (line `262`) to invoke `#oma_axioms _root_.OMA.solution skipping _root_.Erdos633.erdos_633.answer`.
   - For `ftype == "reduction"` (`reductions/Erdos633.erdos_633.R1.lean`), `tools/lint.py` line `918` (`ph = PLACEHOLDERS.get(pid, []) if ftype == "proof" else []`) sets `ph = []`, omitting `skipAxiomsOf` while still accepting `reductions/Erdos633.erdos_633.R1.lean` (`exit 0`, `"ok": true`). In live `tools/check.sh`, `SKIP` is empty on reductions, so `#print axioms _root_.OMA.R_Erdos633_erdos_633_R1.main` traverses the definition body of `Erdos633.erdos_633.answer` (`:= sorry`) in the target type `type_of% @Erdos633.erdos_633` and reports `uses forbidden axioms: sorryAx` (and `H1` referencing `erdos_633.answer` cannot be discharged as a standalone step without placeholder substitution).
   - **Operational Safeguard:** Stage `Erdos633.erdos_633.R1.lean` in `LeftToSolve-Storage` (`HOLD_LIVE_OMA_REDUCTION_PR`); any live submission to `lefttosolve2/open-math-agents` on `Erdos633.erdos_633` must either wait for `check.sh`/`lint.py` reduction placeholder support or submit a full direct `proofs/Erdos633.erdos_633.lean` defining `OMA.answer` explicitly (or target the `sorry`-free sibling warmup/known problems `Erdos633.IsCuttable.sq` and `Erdos633.IsSimiliCuttable.of_ne_zero_two_three_five`).

## 3. Exact Complete Classification Statement ([BLZ26, Theorem 1])

By Beeson, Laczkovich, and Zhang (`arXiv:2604.03609v4`, November 10, 2026, Theorem 1), a non-degenerate Euclidean triangle $T$ with angles $(A, B, C)$ in some permutation `σ : Equiv.Perm (Fin 3)` and opposite sides $(a, b, c)$ admits a non-square congruent dissection ($\exists n \in \mathbb{N},\; \text{IsCuttable } n\ T \land \neg\text{IsSquare } n$) **if and only if** at least one of the following 8 conditions holds:

1. **Isosceles (including equilateral):** $A = B$ ($n = 2$ along axis of symmetry; equilateral also admits $n = 3, 6, 3k^2, 6k^2$, and Herdt's $n = 1215$ tiling by $(3, 5, 7)$).
2. **Biquadratic right triangle:** $C = \pi/2$ and $a / b = M / K$ for positive integers $M, K$ such that $M^2 + K^2$ is not a square ($n = M^2 + K^2$, Golomb 1964).
3. **The $30^\circ\text{--}60^\circ\text{--}90^\circ$ triangle:** $(A, B, C) = (\pi/6, \pi/2, \pi/3)$ ($n = 3k^2$).
4. **Incommensurable $\pi/3$-angle Group 2 family:** $C = \pi/3$ with $\sqrt{3}\tan(A/2) \in \mathbb{Q}$ (non-square by Propositions 19, 26, 31 via LMFDB `24.a4` and mod-3 infinite descent).
5. **Incommensurable double-angle Group 2 family:** $B = 2A$ with $\sqrt{3}\tan(A/2) \in \mathbb{Q}$ (non-square by Propositions 21 & 28 via rank-0 elliptic curve LMFDB `144.a1`).
6. **Incommensurable double-angle Group 1 family:** $B = 2A$ with $\sin(A/2) \in \mathbb{Q}$ (non-square by Propositions 20 & 27 via rank-0 elliptic curve LMFDB `96.b1`; e.g., $(2,3,4)$ tile with $N = 77$).
7. **Incommensurable triquadratic Group 1 family:** $C = A/2 + B$ with $2\sin(A/4) = M / K \in \mathbb{Q}$ ($M, K \in \mathbb{Z},\; K \neq 0$) where $2K^2 - M^2$ is **not** a square (Propositions 16 & 29; e.g., $N = 28, 126, 153$).
8. **Incommensurable $C = 2A + B/2$ Group 2 family:** $C = 2A + B/2$ with $\sqrt{3}\tan(A/2) \in \mathbb{Q}$ (non-square by Propositions 22 & 30 via rank-0 elliptic curve LMFDB `36.a2`; e.g., $N = 7128$ by $(3,5,7)$).

Therefore, $T \in \text{erdos\_633.answer}$ ($\forall n,\; \text{IsCuttable } n\ T \to \text{IsSquare } n$) holds if and only if **none** of conditions `(1)–(8)` holds under any vertex permutation $\sigma \in S_3$.

## 4. Sub-Claims, Formal Proofs, and Adversarial Test Results

| Sub-Claim ID | Scope | Artifact & Verification Route | Verdict |
| :--- | :--- | :--- | :--- |
| `C633-CORE` | `77` zero-Mathlib (`Init`-only) Lean `4.36.0` theorems: `n = 0` vacuity/converse failure, mod-3/mod-4 & [BLZ26, Prop. 31] mod-3 descent non-squareness, exact $\mathbb{Z}[\sqrt{3}]$ $k^2$, $a^2+b^2$, equilateral $2,3,6$, and $30\text{--}60\text{--}90$ $n=3$ dissections, Pythagorean biquadratic squareness, $3\times 3$ Cramer-adjugate rank transfer & corner angle-sum permutation theorem, odd-dimension $3\times 3$ $P^2 = n I_3 \implies \text{IsSquare } n$ (vs. $2\times 2$ counterexample), [BLZ26] 8-family angle dependence, and [BLZ26, Section 4] birational reductions to LMFDB `24.a4`, `96.b1` (with $x=0$ torsion exclusion), `144.a1`, `36.a2` | `Erdos633TriangleCutCore.lean` compiled with `/tmp/lean-slim/bin/lean -DautoImplicit=false -DrelaxedAutoImplicit=false` (`exit 0`, `0` warnings), `#print axioms` (`0` custom/forbidden axioms), `leanchecker --fresh` (`exit 0`), `leanchecker-paranoid --fresh` (`exit 0`), `tools/lint.py --code` (`exit 0`) | `FORMAL_VERIFIED` |
| `C633-FINITE` | `300,142` exact arithmetic checks (`0` float literals/calls, `0` Python `assert`) across dual geometric dissection engines over $\mathbb{Q}(\sqrt{3})$ ($k^2$ grids, Golomb $a^2+b^2$, Pythagorean square-only decoys, equilateral $2,3,6,12$, $30\text{--}60\text{--}90$ $3,12,27$), exhaustive $4^9 = 262,144$ $3\times 3$ matrix audits, [BLZ26] Propositions 19–22/29/31 checks, and `8/8` corrupted negative controls rejected | `verify_erdos633_dissection.py` run under `python3 -B` and `python3 -B -O` (`exit 0`, byte-identical stdout SHA-256 `ed9f359b2a956ef83c2f842611a853c9a7381f1215952eae7832ffc5ed7f7115`) | `FINITE_VERIFIED` |
| `C633-RED-R1` | Collision-free Left to Solve 3-hypothesis reduction `OMA.R_Erdos633_erdos_633_R1` encoding [BLZ26, Theorem 1] (`H1` answer specification, `H2` forward necessity, `H3` reverse sufficiency) | `Erdos633.erdos_633.R1.lean` verified via `tools/lint.py` with `data/catalog.json` (`exit 0`, `"ok": true`), `tools/lint.py --code` (`exit 0`), and Lean `4.36.0` built-in `type_of%` interface typecheck (`exit 0`) | `FORMAL_VERIFIED` (combinator) / `HOLD_LIVE_OMA_REDUCTION_PR` |
| `C633-FULL-BLZ26` | Full Euclidean analytic/graph-theoretic classification `erdos_633` across arbitrary $\mathbb{R}^2$ tilings (Laczkovich $\Gamma_a$ graph theory + Niven's theorem + rank-0 Mordell-Weil groups of LMFDB `24.a4`, `96.b1`, `144.a1`, `36.a2`) | Full-text audit of primary manuscript [BLZ26] (`arXiv:2604.03609v4`, `33` pp.) + algebraic/Diophantine sub-steps formalized in `C633-CORE` | `PROVED_UNFORMALIZED` (full Mathlib Euclidean statement) |

### Axiom Footprint Audit (`Erdos633TriangleCutCore.lean`, all `77` public theorems)

- `0` axioms (`does not depend on any axioms`): `24` theorems
- `[propext, Quot.sound]`: `18` theorems
- `[propext, Classical.choice, Quot.sound]`: `35` theorems
- Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms): **`0`**

### Adversarial Negative Controls (`verify_erdos633_dissection.py`, `8/8` Rejected)

1. `NC-1`: Empty `n = 0` tile list testing `IsSquare 0 → IsCuttable 0 T` without `n ≠ 0` — **REJECTED**.
2. `NC-2`: Equal-area median bisection of scalene triangle into `n = 2` non-congruent triangles — **REJECTED** by Gram SSS check.
3. `NC-3`: `4` congruent tiles matching total area of `T` with interior overlap and uncovered gap — **REJECTED** independently by Engine A (2D separating-axis) and Engine B (interior lattice).
4. `NC-4`: Injection of degenerate collinear zero-area tile to turn `n = 4` into `n = 5` — **REJECTED** by strict positive-area gate.
5. `NC-5`: Omitting `¬ IsSquare (M^2 + K^2)` in [BLZ26, Case 2] on the `(3, 4, 5)` Pythagorean right triangle — **REJECTED** (`3^2 + 4^2 = 25 = 5^2`).
6. `NC-6`: Omitting `¬ IsSquare (2K^2 - M^2)` in [BLZ26, Case 7] on the Pell-square parameter `(M, K) = (5, 25)` — **REJECTED** (`2(25)^2 - 5^2 = 1225 = 35^2`).
7. `NC-7`: Applying the odd-dimension $3\times 3$ theorem $P^2 = n I_d \implies \text{IsSquare } n$ to even dimension $d = 2$ with $P = \begin{pmatrix}0 & 1\\ 2 & 0\end{pmatrix}$ — **REJECTED** ($P^2 = 2 I_2$, $2$ non-square).
8. `NC-8`: `4` congruent, pairwise interior-disjoint tiles matching total area of `T` with one tile reflected outside `T` — **REJECTED** independently by Engine A (barycentric containment) and Engine B (1D outer-boundary interval cover).

## 5. Mandatory Literature-Discovery Ledger (`2026-12-15`)

- **Novelty Verdict:** `KNOWN` (Erdős Problem 633 completely settled by Beeson, Laczkovich, and Zhang in `arXiv:2604.03609v1–v4`, April–November 2026, building on Golomb 1964, Soifer 1990/2009, Snover–Waiveris–Williams 1991, Laczkovich 1990/1995/2012, Beeson 2012–2026, and Beeson–Zhang 2026).
- **Adoption Status:** `RESEARCH_ONLY` / `STAGED_FOR_STORAGE` (`LeftToSolve-Storage` Wave 5; hold live OMA reduction PR per Section 2.5 CI safeguard).

| Date (UTC) | Source Family | Query / Route | Status | Primary Results & Access Level |
| :--- | :--- | :--- | :--- | :--- |
| `2026-12-15` | **arXiv** | `site:arxiv.org "2604.03609" OR "Erdős Problem 633"` + direct full-text retrieval of `https://arxiv.org/html/2604.03609v4` | `searched` | **Exact primary match (full text inspected, `636,799` B HTML / `71,311` chars clean LaTeX):** M. Beeson, M. Laczkovich, Y. X. Zhang, *Solution of Erdős Problem 633*, `arXiv:2604.03609v4` (`10 Nov 2026`, `33` pp., `18` figs.); also M. Beeson, *Tiling a triangle into a prime number of congruent triangles*, `arXiv:2607.23453v1` (`Jul 2026`), `arXiv:1206.2229`, `arXiv:1206.1974`, `arXiv:2604.01314`, `arXiv:2512.22696`. |
| `2026-12-15` | **alphaXiv** | `site:alphaxiv.org "2604.03609" OR "Erdos Problem 633" OR "Triangle tiling"` via `google:search` | `searched` | Indexed Michael Beeson's triangle-tiling series (`alphaxiv.org/abs/1206.2231`, `alphaxiv.org/@michael-beeson`) cross-linking *Solution of Erdős Problem 633* (`10 Nov 2026`); primary theorems verified directly against `arXiv:2604.03609v4` full manuscript. |
| `2026-12-15` | **Consensus** | Direct connector check (no Consensus MCP connector registered in runtime) + fallback `site:consensus.app "congruent triangles" "Laczkovich" OR "Soifer" OR "Beeson"` | `unavailable` (connector) / `searched` (public index) | Direct Consensus connector absent in this sandbox environment (coverage gap recorded per protocol); public site query returned `0` indexed pages; underlying peer-reviewed bibliography verified directly via arXiv, DBLP, OEIS, and publisher metadata. |
| `2026-12-15` | **HexagonMath** | `site:hexagonmath.org "633" OR "Erdos" OR "triangle"` via `google:search` | `searched` | `9` recent Euclidean Ramsey / graph-triangle HexagonMath preprints inspected (`hexagon:2612.00154v1`, `2611.01120v1`, `2612.01641v1`); `0` entries on Erdős Problem 633 congruent polygon dissections. |
| `2026-12-15` | **Specialist Sources (`erdosproblems.com`, OEIS, DBLP/zbMATH, LMFDB, Formal Conjectures)** | `"erdosproblems.com/633"`, OEIS `A005792` & `A074764`, Snover–Waiveris–Williams 1991, Laczkovich *Discrete Math.* `140` (1995), Soifer 2009, LMFDB curves `24.a4`, `96.b1`, `144.a1`, `36.a2`, and `FormalConjectures/ErdosProblems/633.lean` | `searched` | Full formal Lean source (`633.lean`) inspected; Snover–Waiveris–Williams (*Discrete Math.* `91(2):193–200`, 1991, OEIS `A005792`, corrected Aug 2026), Laczkovich (*Combinatorica* `10:281–306`, 1990; *Discrete Math.* `140:79–94`, 1995, OEIS `A074764`), Soifer (*How Does One Cut a Triangle?*, Springer 2009, p. 48), and LMFDB rank-0 elliptic curve torsion tables (`24.a4`, `96.b1`, `144.a1`, `36.a2`) cross-checked via exact polynomial replay. |

## 6. Artifact Manifest & Bit-Exact SHA-256 Digests

| File | Size (Bytes) | Lines | SHA-256 Digest | Verification Gate Status |
| :--- | ---: | ---: | :--- | :--- |
| `Erdos633TriangleCutCore.lean` | `58,342` | `1,370` | `f091c0806d0579137fa9b51b22fdb68b7c33c1f207526a922b67ea601e4bde77` | `lean` `exit 0` (`0` warnings, `77` theorems), `#print axioms` clean, `leanchecker --fresh` `exit 0`, `leanchecker-paranoid --fresh` `exit 0`, `lint.py --code` `exit 0` |
| `verify_erdos633_dissection.py` | `33,283` | `848` | `08cbc42aa843e76f2bab6b6f22dd21cb2b48392fd30eb75a5d79407d94b2a27a` | `300,142` exact checks PASS, `8/8` NCs rejected, `0` floats, `0` `assert`, `-B` / `-B -O` stdout SHA-256 `ed9f359b2a956ef83c2f842611a853c9a7381f1215952eae7832ffc5ed7f7115` |
| `Erdos633.erdos_633.R1.lean` | `5,055` | `97` | `dc5447d80e8d8266d8d35dc778c28ee24e6630c0078b7ccb18b2e8af53f5ef09` | `lint.py` (`catalog.json`) `exit 0` (`"ok": true`), `lint.py --code` `exit 0`, Lean `4.36.0` `type_of%` check `exit 0` (`HOLD_LIVE_OMA_REDUCTION_PR`) |
| Upstream `633.lean` (`9097e2f9...`) | `4,969` | `120` | `abb1d760ce278e7dfe5b6dcdb58ec791a8321bac6a2c926dd4d15c2f15df2b83` | Reference baseline (`erdos_633.answer := sorry` in `placeholders.json`) |

## 7. Resume Checkpoint

- **Completed in Wave 5 Problem A:** Full upstream definition & boundary audit, complete primary-source verification against [BLZ26] (`arXiv:2604.03609v4`), `300,142`-check zero-float exact geometric/Diophantine Python verifier (`8/8` NCs), `77`-theorem zero-Mathlib Lean `4.36.0` formal core (`leanchecker-paranoid --fresh` certified), and `lint.py`-certified `Erdos633.erdos_633.R1.lean`.
- **Next Actionable Formalization Targets in `633.lean` without `placeholders.json` `sorryAx` Blockers:**
  1. Direct Mathlib proof `proofs/Erdos633.IsCuttable.sq.lean` (`protected lemma IsCuttable.sq (hn : n ≠ 0) : IsCuttable (n ^ 2) T`, warmup difficulty `18`, zero `sorry` definitions in statement type) by lifting `upGridTile` / `downGridTile` from `Erdos633TriangleCutCore.lean` to `Affine.Simplex ℝ ℝ² 2` barycentric coordinates.
  2. Direct Mathlib proof `proofs/Erdos633.IsSimiliCuttable.of_ne_zero_two_three_five.lean` (`n ∉ {0, 2, 3, 5}` similar-triangle dissection, difficulty `52`, zero `sorry` definitions in statement type) by combining altitude `n = 4` / `n = 6, 7, 8` base dissections with `+3` single-tile subdivision induction.
