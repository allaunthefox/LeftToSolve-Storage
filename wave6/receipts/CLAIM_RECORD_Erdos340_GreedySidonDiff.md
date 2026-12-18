# Claim Record: Erdős Problem 340 (`sub_hasPosDensity`) — Difference Set Density of the Mian–Chowla Greedy Sidon Sequence

## 1. Claim Identity and Scope

- **Claim ID / Revision:** `LTS-W6-B-ERDOS340-SUB-POS-DENSITY` (`r1`, superseding falsified growth-alone and lower-density decoys `r0-decoy-A`, `r0-decoy-B`, `r0-decoy-C`)
- **Audit Date (UTC):** `2026-12-15`
- **Target Problem ID:** `Erdos340.erdos_340.variants.sub_hasPosDensity` (`FormalConjectures/ErdosProblems/340.lean`, line 117, `kind: open`, `category: research open`, `difficulty: 47`)
- **Upstream Baseline:** `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`leanprover/lean4:v4.33.1`; pre-staged file `Erdos340.lean`, `5,705` B, SHA-256 `f946f83d51e7c1dede868cf41b2ea6c3ab6389fd8c477c38f3a28546b76efd50`)
- **Live OMA Status & Zero-Collision Check (`2026-12-15`):**
  - `proofs/Erdos340.erdos_340.variants.sub_hasPosDensity.lean`: `HTTP 404` on `lefttosolve2/open-math-agents` `main`.
  - `reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean`: `HTTP 404` on `lefttosolve2/open-math-agents` `main`; GitHub PR/issue search `total_count = 0`.
  - `data/placeholders.json` & Pipeline `v2.2.0` CI `sorryAx` Shield (`detect_oma_ci_axiom_hazards`): **CLEAN** (`hold_live_reduction: false`, `hazards: []`). Unlike `Erdos340.erdos_340.variants.isTheta`, `sub_hasPosDensity` references no `.answer` placeholder and no `sorry`-backed upstream definition (`Finset.greedySidon` and `Set.HasPosDensity` are completely `sorry`-free in `FormalConjecturesForMathlib`).
- **Exclusions & Project Boundaries:** Read-only inspection of `open-math-agents` and pre-staged `Erdos340.lean`; no external `git push`, no `POST /dump`, and no public PR submission executed in this isolated Wave 6 audit turn.

## 2. Frozen Statement, Type Audit, and Operator Semantics

In `FormalConjectures/ErdosProblems/340.lean` (lines 29–32, 117–119):

```lean
open Filter Finset
open scoped Real Pointwise

namespace Erdos340

@[category research open, AMS 5]
theorem erdos_340.variants.sub_hasPosDensity :
    Set.HasPosDensity (Set.range greedySidon - Set.range greedySidon) := by
  sorry
```

### Critical Type & Operator Audit (`FormalConjecturesForMathlib` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)

1. **Sequence Definition (`FormalConjecturesForMathlib/Combinatorics/Basic.lean`, lines 235–260):**
   - `Finset.greedySidon : ℕ → ℕ` is 0-indexed (`greedySidon 0 = 1`, `greedySidon 1 = 2`, `greedySidon 2 = 4`, `greedySidon 3 = 8`, `greedySidon 4 = 13`, `greedySidon 5 = 21`, ..., `greedySidon 10 = 97`, `greedySidon 13 = 182`, `greedySidon 14 = 204`; shifted by index 1 from 1-indexed OEIS `A005282`).
   - At step `k + 1`, `greedySidon.aux` searches from `A.max' h + 1` via `Nat.find` (`Finset.IsSidon.exists_insert_ge`), so `greedySidon` is strictly increasing (`StrictMono greedySidon`) and `IsSidon (Set.range greedySidon)` holds unconditionally.
2. **Truncated `Nat.sub` Pointwise Set Difference (`open scoped Pointwise` on `Set ℕ`):**
   - Because `Set.range greedySidon : Set ℕ`, the pointwise difference `S - S` is `Set.image2 (· - ·) S S` using **truncated natural subtraction** `Nat.sub` (`a - b = 0` whenever `a ≤ b`).
   - Because `Set.range greedySidon` is nonempty (`1 = greedySidon 0 ∈ Set.range greedySidon`) and `greedySidon` is strictly increasing:
     - Whenever `i ≤ j`, `greedySidon i - greedySidon j = 0`.
     - Whenever `i < j`, `greedySidon i < greedySidon j`, so `greedySidon j - greedySidon i ≥ 1` in `ℕ` coincides **identically** with the exact positive integer difference `(greedySidon j : ℤ) - (greedySidon i : ℤ)`.
   - Thus `(Set.range greedySidon - Set.range greedySidon : Set ℕ) = {0} ∪ {greedySidon j - greedySidon i | i < j}` (`natSubDiffSet_iff_zero_or_posDiffSet` in `Erdos340GreedySidonDiffCore.lean`). Because the single point `{0}` contributes `1 / N → 0` to partial density on `[0, N)`, truncated subtraction on `Set ℕ` introduces **zero asymptotic distortion** relative to positive differences in `ℤ`, while adding an exact `+ 1` at every finite cutoff `N ≥ 1`.
3. **Natural Density Existence vs. Lower Density (`FormalConjecturesForMathlib/Data/Set/Density.lean`, lines 39–106):**
   - `Set.partialDensity S A b := (((S ∩ A) ∩ Set.Iio b).ncard : ℝ) / ((A ∩ Set.Iio b).ncard : ℝ)`.
   - `Set.HasDensity S α A := Filter.Tendsto (fun b => S.partialDensity A b) Filter.atTop (𝓝 α)`.
   - `Set.HasPosDensity S A := ∃ α > 0, S.HasDensity α A` (with default `A = Set.univ`).
   - **Critical Fidelity Finding:** `Set.HasPosDensity S` asserts **both** that the natural density limit $\alpha = \lim_{N \to \infty} |S \cap [0, N)| / N$ **exists** (`Tendsto`) **and** that $\alpha > 0$. It is strictly stronger than positive lower density `0 < Set.lowerDensity S` (`r0-decoy-C` below).

## 3. Preserved Falsified Decoys (`r0-decoy-*`) and Mathematical Findings

### 3.1 Falsified Revision `r0-decoy-A` (`FALSIFIED`: Cube-Root Growth Sufficiency Decoy)

- **Candidate Decoy Claim:** Because `greedySidon` satisfies the Mian–Chowla textbook lower bound $|A \cap [1, N]| \gg N^{1/3}$ (`Erdos340.erdos_340.variants.third`, equivalently $a_n = O(n^3)$), any strictly increasing Sidon set $B \subseteq \mathbb{N}$ with $|B \cap [1, N]| \gg N^{1/3}$ satisfies `Set.HasPosDensity (B - B)`.
- **Two-Fold Disproof (In-Window Sublinearity + Explicit `gapGreedySeq` Counterexample):**
  1. **In-window pairs contribute $O(D^{2/3}) = o(D)$:** By `pairCountUpTo_eq_inWindow_add_far` and `inWindowPairCount_eq_binom2_countElemUpTo`, elements inside $[1, D]$ contribute only $\binom{|A \cap [1, D]|}{2}$ positive differences $\le D$. Under cube-root growth $|A \cap [1, D]| = \Theta(D^{1/3})$, in-window pairs give only $\Theta(D^{2/3}) = o(D)$ differences; any positive density of $A - A$ must come from **far-horizon pairs** $(a_i, a_j)$ with $a_j > D$ and $a_j - a_i \le D$.
  2. **Kernel-Verified Counterexample (`gapGreedySeq`):** Define $b_0 = 1$ and $b_n = \min \{ m \ge b_{n-1} + n^2 \mid \{b_0, \dots, b_{n-1}, m\} \text{ is Sidon} \}$.
     - *Sidon & Strict Monotonicity:* `gapGreedySeq_strictMono`, `gapGreedySeq_isSidonSeq`.
     - *Exact $\Theta(n^3)$ / $\Theta(N^{1/3})$ Sandwich (`gapGreedySeq_cubic_lower_bound`, `gapGreedySeq_cubic_upper_bound`):* Partitioning $\{1, \dots, b_n - 1\}$ into prefix terms ($n$), forced gap windows ($\sum_{k=1}^n (k^2 - 1) = \frac{n(n+1)(2n+1)}{6} - n$), and triple obstructions ($\le \binom{n+1}{3}$) yields for **all** $n \in \mathbb{N}$:
       $$1 + \frac{n(n+1)(2n+1)}{6} \;\le\; b_n \;\le\; 1 + \frac{n^2(n+1)}{2}.$$
     - *Exact $O(D^{2/3})$ Difference Bound (`gapGreedySeq_pairCount_sublinear_bound`):* Splitting at $j \le 2K$ ($\le \binom{2K+1}{2} = 2K^2 + K$ pairs) and $j > 2K$ (where $b_j - b_i \le K^3$ forces $j - i \le K$ and $j - i \le \lfloor 4K^3 / (j(j+1)) \rfloor$, telescoping via `teleFloorSum_scaled_bound` to $\le 2K^2$) proves unconditionally for **every** $K \ge 1$, $D \le K^3$, and horizon $M$:
       $$|(B_M - B_M) \cap \{1, \dots, D\}| \;\le\; 4 K^2 + K,$$
       so $|(B - B) \cap [1, K^3]| / K^3 \le (4K + 1)/K^2 \to 0$ (**natural density $0$**).
  3. **Polynomial / Base-5 Sub-Decoys Also Falsified:** Naive cubic polynomial $n \mapsto (n+1)^3$ fails `IsSidon` at Ramanujan's taxicab collision $1^3 + 12^3 = 9^3 + 10^3 = 1729$ (`posCubeSeq_not_isSidonSeq`); dyadic parabola $16 \cdot 8^k + 4 \cdot 4^k x + x^2$ fails across blocks at $77066$ (`dyadicParabola_cross_block_collision`); base-5 $\{0,1\}$-digits fail at $0 + 6 = 1 + 5$ (`base5_zero_one_quadruple_not_sidon`); whereas base-4 lacunary powers $4^n$ are Sidon (`pow4Seq_isSidonSeq`) with logarithmic growth and density-0 differences.

### 3.2 Falsified Revision `r0-decoy-B` (`FALSIFIED`: Sparsity Alone Forces Zero Density Decoy)

- **Candidate Decoy Claim:** Conversely, because smooth local-density heuristics $\int \rho(x)\rho(x-d)\,dx \asymp d^{-(1-2/\alpha)}$ decay to $0$ when $a_n \asymp n^\alpha$ ($\alpha > 2$), an upper bound $|S \cap [1, N]| = O(N^{1/3})$ (or slower) on a Sidon set $S$ forces `Set.HasDensity (S - S) 0`.
- **Exact Disproof (`sidon_adjoin_far_pair`, Cilleruelo–Nathanson 2008):** Iteratively adjoining far-out pairs $\{x_k, x_k + (k+1)\}$ with $x_k > 2 \max(S_k) + (k+1) + f(k)$ whenever $k + 1 \notin \Delta^+(S_k)$ preserves `IsSidonSet` while inserting every positive integer $d \ge 1$ into $S - S$ (natural density $1$) with $|S \cap [0, f(m))| \le 2m$ for any prescribed growth function $f$. Verified computationally on $f(m) = m^4$ (`T6` / `NC5`). Any resolution of `sub_hasPosDensity` must therefore exploit the **greedy selection rule** of `greedySidon`, not counting-function bounds alone.

### 3.3 Falsified Revision `r0-decoy-C` (`FALSIFIED`: Positive Lower Density Implies `Set.HasPosDensity` Decoy)

- **Candidate Decoy Claim:** `∃ c > 0, ∀ᶠ N in atTop, c * N ≤ ((S ∩ Iio N).ncard : ℝ)` suffices for `Set.HasPosDensity S` on Sidon difference sets $S = E - E$.
- **Exact Disproof (`oscillatingSidon` in `T6` / `NC6`):** Placing far-out Sidon pairs $\{x_d, x_d + d\}$ only on even binary-exponent bands $\lfloor \log_2 d \rfloor \equiv 0 \pmod 2$ yields a Sidon set $E$ whose partial densities on $[0, 2^r)$ alternate between $86/128 = 43/64 \approx 2/3$ ($r = 7$), $86/256 = 43/128 \approx 1/3$ ($r = 8$), and $342/512 = 171/256 \approx 2/3$ ($r = 9$), with $\liminf = 1/3 > 0 < 2/3 = \limsup$, failing `Set.HasDensity`.

### 3.4 Verified Structural Theorems for `greedySidon` and Equivalence of Reduction `R1`

1. **Exact Greedy Triple-Obstruction & Mian–Chowla Cubic Bound (`Section 2` & `Section 3` of `Erdos340GreedySidonDiffCore.lean`):**
   - For $m > a_{n-1}$, $\{a_0, \dots, a_{n-1}, m\}$ is Sidon iff $m \ne a_i + a_j - a_k$ for all $0 \le k < i \le j < n$ (`extend_gt_max_sidon_iff_not_obstructed`). Neither $2m = a_i + a_j$ nor $k \ge i$ can occur above $a_{n-1}$.
   - Greedy minimality partitions $\{1, \dots, a_n - 1\}$ into $\{a_0, \dots, a_{n-1}\}$ ($n$ terms) and $\{a_i + a_j - a_k \mid 0 \le k < i \le j < n\}$ ($\binom{n}{3} + \binom{n}{2} = \binom{n+1}{3}$ triples), proving unconditionally for all $n \in \mathbb{N}$:
     $$a_n \;\le\; \binom{n+1}{3} + n + 1$$
     (`mcSeq_cubic_upper_bound`), tight for $n \in \{0, 1, 2, 3\}$ (`1, 2, 4, 8`) and strict for $n \ge 4$ (`a_4 = 13 < 15`).
2. **Sidon Ordered-Pair Bijection & Infinite-Horizon Stabilization (`Section 4` & `R1.lean`):**
   - By `sidonSeq_ordered_pair_diff_inj`, $(i < j) \mapsto a_j - a_i$ is injective on $\{(i, j) \in \mathbb{N}^2 \mid i < j\}$, bounding `pairCountUpTo a M D ≤ D` uniformly for all $M$ (`sidonSeq_pairCountUpTo_le_D`) and forcing finite-horizon stabilization (`sidonSeq_pairCountUpTo_stabilizes`).
   - Our collision-free 3-step OMA reduction `reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean` decomposes `Erdos340.erdos_340.variants.sub_hasPosDensity` into an **exact logical equivalence** `(H1 ∧ H2 ∧ H3) ↔ Set.HasPosDensity (Set.range greedySidon - Set.range greedySidon)`:
     - `H1`: Unconditionally true combinatorial bijection `((Set.range greedySidon - Set.range greedySidon) ∩ Set.Iio N).ncard = 1 + {p : ℕ × ℕ | p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 < N}.ncard` for all $N \ge 1$ (eliminating truncated `Nat.sub` and `{0}`).
     - `H2`: Existence of the asymptotic natural pair-density limit $\alpha = \lim_{N \to \infty} |P(N)| / N$ (true under both positive-density and zero-density outcomes).
     - `H3`: Uniform linear ordered-pair lower bound $\exists c > 0,\; \forall^\infty N,\; c N \le |P(N)|$ (isolating the open Erdős–Graham positivity question; note empirical heuristics up to $n = 10^5$ in MathOverflow Q518238 suggest $a_n \sim n^3 / \log^2 n$ and $|P(N)| / N \approx N^{-0.30} \to 0$, leaving `H3` genuinely open).

## 4. Deliverables, Exact Paths, Digests, and Verification Gates

All verified artifacts reside in ``:

| Artifact | Absolute Path | Size (Bytes) | SHA-256 Digest | Verification Gate & Observed Result |
|---|---|---:|---|---|
| `Erdos340GreedySidonDiffCore.lean` | `Erdos340GreedySidonDiffCore.lean` | `89,744` | `ee9d93153ef5e22082d2d82592bc9141c937e0167f71b340232e01eff36d5a50` | `Init`-only Lean `4.36.0` (`150` public theorems, `0` `sorry`/`admit`/`native_decide`/custom axioms): `lean -DautoImplicit=false -DrelaxedAutoImplicit=false` `exit 0` (`0` warnings), `#print axioms` on `150/150` theorems (`44` zero-axiom, `106` $\subseteq$ `{propext, Classical.choice, Quot.sound}`, `0` forbidden), `leanchecker --fresh` `exit 0` (`77.96s`), `leanchecker-paranoid --fresh` `exit 0` (`86.12s`), `tools/lint.py --code` `exit 0` (`"ok": true`) |
| `verify_erdos340_greedy_sidon.py` | `verify_erdos340_greedy_sidon.py` | `27,378` | `7cd35ab3a573aebcffabf002cd83456377c2da888cf8bc722c439453ba9ea1f8` | `79,715` exact checks (`T1: 336`, `T2: 6,650`, `T3: 53,173`, `T4: 18,452`, `T5: 1,005`, `T6: 89`, `T7: 10`), `10/10` negative controls rejected, `0` AST `Assert` nodes, `0` AST `float` constants/calls; `python3 -B` & `python3 -B -O` `exit 0` (`0.90s`), byte-identical stdout SHA-256 `22ac745f30105ff031b481a85e3da46ff0a2a32c0b7dbb9ff6e39385f30ea274` |
| `reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean` | `reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean` (mirrored at `output/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean`) | `4,502` | `5a5b6fbb74774a58f48a3af349076bc0293696a8ddb3cc0a7695ca979728237b` | Collision-free 3-step equivalent reduction (`H1 → H2 → H3 → type_of% @Erdos340.erdos_340.variants.sub_hasPosDensity`): official `tools/lint.py` with `data/catalog.json` `exit 0` (`"ok": true`, `"errors": []`), Pipeline `v2.2.0` CI `sorryAx` hazard shield `exit 0` (`hold_live_reduction: false`, `hazards: []`), Lean `4.36.0` `-DautoImplicit=false -DrelaxedAutoImplicit=false` proof-body typecheck `exit 0` |

### Adversarial Negative Controls Executed (`10/10` Deterministically Rejected)

1. `NC1_taxicab_cubic_polynomial_sidon_decoy`: $f(n) = n^3$ ($n \ge 1$) rejected at $1^3 + 12^3 = 9^3 + 10^3 = 1729$.
2. `NC2_dyadic_parabola_cross_block_sidon_decoy`: $f(k, x) = 16 \cdot 8^k + 4 \cdot 4^k x + x^2$ rejected at cross-block collision $f(1,1) + f(4,11) = f(3,1) + f(4,3) = 77066$.
3. `NC3_base5_zero_one_digits_sidon_decoy`: Base-5 $\{0, 1\}$-digit subset $\{0, 1, 5, 6\}$ rejected at $0 + 6 = 1 + 5$.
4. `NC4_cube_root_growth_implies_pos_density_decoy`: Claim that $\Theta(N^{1/3})$ Sidon growth forces $|(B - B) \cap [1, D]| \ge D / 10$ rejected by `gapGreedySidon` at $D = 30^3 = 27000$ ($1411 / 27000 < 1/10$).
5. `NC5_subquadratic_growth_forces_zero_density_decoy`: Claim that $|S \cap [1, N]| \le 2 N^{1/4}$ forces $\ge 1/2$ missing differences in $[1, 40]$ rejected by `sparseCoverSidon` ($40 / 40$ covered).
6. `NC6_lower_density_pos_implies_limit_exists_decoy`: Claim that positive lower density ($\ge 1/4$) implies Cauchy stabilization ($< 1/5$ dyadic swing) rejected by `oscillatingSidon` ($43/64 \to 43/128 \to 171/256$, swing $> 1/3$).
7. `NC7_omitted_zero_nat_sub_decoy`: Omitting `1 +` for `0 ∈ Set.range greedySidon - Set.range greedySidon` in `H1` rejected at $N = 1$ ($1 \ne 0$).
8. `NC8_off_by_one_mian_chowla_cubic_bound_decoy`: Corrupted upper bound $\binom{n+1}{3} + n$ (omitting $+ 1$) rejected at $n = 3$ ($a_3 = 8 > 7$).
9. `NC9_33_in_first_600_mian_chowla_diffs_decoy`: Claim that $33 \in A_{600} - A_{600}$ rejected ($33 \notin A_{600} - A_{600}$, matching OEIS `A080200`).
10. `NC10_in_window_pairs_alone_pos_density_decoy`: Claim that in-window pairs $a_i < a_j \le D$ cover $\ge 1/4$ of $[1, D]$ at $D = 16384$ rejected ($3240 / 16384 < 1/5$).

## 5. Dated Literature-Discovery Ledger (`2026-12-15 UTC`)

| Source Family | Query / Route | Status | Primary Results & Access Level | Comparison to `Erdos340.erdos_340.variants.sub_hasPosDensity` |
|---|---|---|---|---|
| **Consensus** | `site:consensus.app "Mian-Chowla" OR "Sidon" "difference set" density` (scholarly web fallback; no live Consensus MCP connector in sandbox) | `searched` (connector unavailable; site-restricted fallback logged) | No indexed Consensus synthesis page for Erdős #340; primary manuscripts retrieved directly via arXiv, OpenAlex, PNAS, OEIS, and MathOverflow below | Coverage gap on Consensus synthesis noted; primary sources inspected directly |
| **alphaXiv** | `site:alphaxiv.org "Mian-Chowla" OR "Sidon" "difference set"` | `searched` | `alphaxiv:2510.19804` (Alexeev & Mixon, Jan 2026, forbidden Sidon subsets of perfect difference sets, showing Mian–Chowla prefix $\{1,2,4,8,13\}$ does not extend to a finite cyclic perfect difference set); `alphaxiv:2610.17160` (Chowla cosine problem, Dec 2026); `alphaxiv:1409.5276` (Kovačević, Sidon sets in $A_n$ lattices) | `2510.19804` treats modular cyclic perfect difference set extensions (Erdős #707), confirming #340 remains open |
| **arXiv** | `site:arxiv.org` + arXiv Atom API `all:"Mian-Chowla" OR all:"greedy Sidon"` | `searched` (**full HTML/text inspected**) | 1. B. Alexeev & D. G. Mixon, `arXiv:2510.19804v1` (Oct 2025; *PNAS* 2026, DOI `10.1073/pnas.2531760123`, full HTML inspected: Problem 3 explicitly cites Erdős #340 as open). 2. R. Salvia, `arXiv:1412.7157v3` (*J. Integer Seq.* **18**, 2015, reciprocal sum bounds on Mian–Chowla). 3. S. R. Finch, `arXiv:2001.00578v4` (2024, Mian–Chowla reciprocal constant). 4. K. O'Bryant, `arXiv:2312.10910` (2023) | Confirms no proof or disproof of positive density of $A - A$ exists on arXiv through `2026-12-15` |
| **HexagonMath** | `site:hexagonmath.org "Mian-Chowla" OR "Sidon" OR "340"` | `searched` | `hexagon:2611.01336v1` (Nov 29, 2026, Sidon window-table witnesses), `hexagon:2612.01492v1` (Dec 12, 2026, $(4,5)$-sets), `hexagon:2611.01437v1` (fourth powers), `hexagon:2612.01079v1` (Dec 10, 2026, finite Sidon windows, Erdős #30) | Zero preprints resolving or reducing Erdős #340 difference-set density |
| **Specialist Sources (OpenAlex, OEIS, MathOverflow, Erdős Problems)** | OpenAlex API `Mian-Chowla Sidon sequence`; OEIS JSON API (`A005282`, `A080200`, `A394212`, `A080933`); MathOverflow `Q518238` + GitHub Gist API `3fcee547c88a0b7af24e5dc52bcc0ccd`; `teorth/erdosproblems` `problems.yaml` (`erdosproblems.com/340` direct HTTP blocked by WAF) | `searched` (**primary data, code, and write-ups inspected**) | 1. A. M. Mian & S. Chowla, *Proc. Nat. Acad. Sci. India Sect. A* **14** (1944), 3–4 (original greedy sequence & $O(n^3)$ bound). 2. P. Erdős & R. L. Graham, *Monogr. Enseign. Math.* **28** (1980), p. 53 (original $A - A$ positive-density & $22 \in A - A$ questions). 3. K. O'Bryant, *Electron. J. Combin.* DS11 (2004), DOI `10.37236/32`. 4. J. Cilleruelo & M. B. Nathanson, *Combinatorica* **28** (2008), 543–555 (arbitrary-sparsity perfect-difference Sidon construction). 5. Y. C. Cheng, *J. Number Theory* (2024), DOI `10.1016/j.jnt.2024.07.010`. 6. OEIS `A005282` (Reichert 100,000 terms), `A080200` (50 conjectured missing differences starting `33, 88, 98, ...`, verified to $n = 10^5$ May 2026), `A394212`. 7. N. Tarhouni, MathOverflow Q518238 (Nov 26–28, 2026, unanswered as of Dec 15, 2026) & Gist `3fcee547c88a0b7af24e5dc52bcc0ccd`: dyadic coverage $c_N(k)$ across $N = 10^5$ terms drops from $0.89$ ($k = 6$) to $0.0116$ ($k = 30$), decaying as $\approx d^{-0.30}$ under local growth $a_n \approx n^{2.89}$, plus `SparseSidon.lean` formalizing Cilleruelo–Nathanson sparsity | Confirms `Erdos340.erdos_340.variants.sub_hasPosDensity` is **genuinely open** as of `2026-12-15`, with recent empirical evidence pointing toward density $0$ rather than positive density, while our `gapGreedySeq` (`r0-decoy-A`) provides the complementary $\Theta(N^{1/3})$ zero-density greedy counterexample and `R1.lean` provides an exact equivalent 3-step OMA decomposition |

## 6. Verdicts and Resume Checkpoint

- **Claim Verdicts (by scope):**
  - `Erdos340GreedySidonDiffCore.lean` (`150` `Init`-only theorems: Sidon sum/difference equivalences, truncated `Nat.sub` decomposition, Mian–Chowla triple-obstruction sieve, unconditional $a_n \le \binom{n+1}{3} + n + 1$ bound, computable `mcSeq` uniqueness & prefix certificates `a_0..a_15` + `22 ∈ A - A`, infinite-horizon Sidon pair-count stabilization, near-vs-far pair decomposition, base-4 lacunary Sidon, Cilleruelo–Nathanson far-pair step, and `gapGreedySeq` cubic-growth $O(D^{2/3})$ zero-density counterexample): **`FORMAL_VERIFIED`**
  - `verify_erdos340_greedy_sidon.py` (`79,715` exact integer/rational checks across 3 independent Mian–Chowla oracles and 3 counterexample families, `10/10` negative controls rejected): **`FINITE_VERIFIED`**
  - `reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean` (3-step equivalent reduction `H1 → H2 → H3 → sub_hasPosDensity`, where `H1` is unconditionally true and provable while `H2` and `H3` isolate asymptotic natural pair-density convergence and linear pair-count positivity): **`INCONCLUSIVE` on truth value of open target `sub_hasPosDensity` (open conjecture; empirical decay suggests `¬ H3`) / `FINITE_VERIFIED` & `lint.py`-verified as an exact equivalent OMA reduction**
- **Novelty Verdict:** **`PARTIAL_OVERLAP`** (Mian–Chowla 1944 cubic bound and Cilleruelo–Nathanson 2008 far-pair sparsity are **`KNOWN`**; the kernel-certified `Init`-only `gapGreedySeq` quadratic-gap greedy Sidon $\Theta(N^{1/3})$ construction with exact `4K^2 + K` telescoping certificate and the 3-step `Nat.sub`-eliminating OMA reduction `R1.lean` had **`NO_EXACT_MATCH_FOUND_IN_SEARCH`**).
- **Adoption Status:** **`RESEARCH_ONLY`** (clean on Pipeline `v2.2.0` CI `sorryAx` hazard shield and `tools/lint.py`; ready for archival in `allaunthefox/LeftToSolve-Storage` and eligible for live OMA reduction PR submission upon coordinator authorization, followed immediately by `proofs/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.H1.lean`).
- **Resume Checkpoint:**
  1. Replay all gates from ``:
     - `python3 -B verify_erdos340_greedy_sidon.py` and `python3 -B -O verify_erdos340_greedy_sidon.py`
     - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false Erdos340GreedySidonDiffCore.lean && leanchecker-paranoid --fresh Erdos340GreedySidonDiffCore`
     - `python3 -I open-math-agents/tools/lint.py reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean open-math-agents/data/catalog.json`
  2. When authorized by the Wave 6 coordinator, ingest into `LeftToSolve-Storage` / `fox-research-intake` and submit `reductions/Erdos340.erdos_340.variants.sub_hasPosDensity.R1.lean` (plus a Mathlib step proof of `R1.H1` discharging `H1` via `Finset.IsSidon.eq_of_tsub` and `StrictMono greedySidon`).
