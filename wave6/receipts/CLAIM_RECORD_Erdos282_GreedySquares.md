# Claim Record: Erdős Problem #282 (Square-Denominator Greedy Egyptian Fractions)

- **Claim ID / Revision:** `OMA-WAVE6-ERDOS282-SQ-20261215-REV1`
- **Audit Date (UTC):** `2026-12-15`
- **Target Catalog ID:** `Erdos282.erdos_282.variants.sq` (`kind: open`, `category: research open`, `difficulty: 48`)
- **Research Scope & Exclusions:** Wave 6 Problem C outside falsification-first audit for `lefttosolve2/open-math-agents` against pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Protected upstream and OMA repositories are read-only; no `git push` and no `POST /dump` executed.

---

## 1. Frozen Upstream Statement & Operator Semantics

From `formal-conjectures/FormalConjectures/ErdosProblems/Erdos282.lean` (`4,778` bytes, SHA-256 `4533688d6305f09fc60e33202f610d5ccc38b1cfcab7e52619b4f3bd43cae18a`, lines 42–48 and 111–114):

```lean
noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

@[category research open, question, AMS 5]
theorem erdos_282.variants.sq :
    ∀ x : ℚ, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6) →
      greedyUnitFractionRem { n | IsSquare n } x =ᶠ[atTop] 0 := by
  sorry
```

### Exact Operator & Edge-Case Audit

1. **`0 ∈ { n | IsSquare n }` & Lean Zero-Division Audit (`PASS — NO UPSTREAM BUG`):**
   - In Mathlib, `IsSquare (0 : ℕ)` holds (`0 = 0 * 0`), and in `ℚ`, `1 / (0 : ℚ) = 0`.
   - At `x = 0` (or `x ≤ 0`), the outer `if x ≤ 0 then 0` fires prior to `sInf`, returning `0` for every `t : ℕ`.
   - For `x > 0`, `1 / x > 0` in `ℚ`, so `1 / x ≤ (0 : ℚ)` is **false** (`0 ∉ { n | n ∈ A ∧ 1 / x ≤ (n : ℚ) }`). Thus `n = 0` is never selected. Had upstream written `1 / (n : ℚ) ≤ x` instead of `1 / x ≤ n`, `n = 0` would satisfy `1 / 0 = 0 ≤ x` and trap every `x > 0` in an infinite `0`-subtraction loop (isolated and rejected as **Negative Control NC1** and formalized in `zero_sq_ineligible_under_inv_bound` vs `corrupted_zero_div_orientation_accepts_zero`).
2. **Upper Component `[1, π^2/6)` & Exact Step-0 Folding (`PASS — REDUCED UNCONDITIONALLY`):**
   - At `x = 1`, `sInf { n | IsSquare n ∧ 1 ≤ n } = 1`, yielding `rem = 1 - 1 / 1 = 0` at `t = 0` (`Erdos282.greedyUnitFractionRem_sq_one`).
   - For `x ∈ (1, π^2/6) ⊂ (1, 2)`, step `0` selects `n = 1 = 1^2` and leaves `y = x - 1 ∈ (0, π^2/6 - 1) ⊂ (0, 1)`. Since every subsequent remainder satisfies `0 < r ≤ y < 1`, `1 / r > 1` permanently excludes `1`, giving the exact shift identity
     $$\operatorname{greedyUnitFractionRem} \{n \mid \operatorname{IsSquare} n\} \, x \, (t + 1) = \operatorname{greedyUnitFractionRem} \{n \mid \operatorname{IsSquare} n\} \, (x - 1) \, t$$
     for all `1 < x < 2` and `t : ℕ` (proved both in `Erdos282GreedySquareEgyptianCore.greedyUsedRem_coprime_interval_fold` and in `Glue.rem_sq_shift_of_one_lt_lt_two` of `R2.lean`; failure at `x = 2` certified as **NC8**).
3. **Tail-Capacity Feasibility & Absence of Interior Greedy Traps for All $m \ge 3$ (`PASS`):**
   - For $m = 2$, $1 / (2 - 1)^2 = 1 > \sum_{k=2}^\infty 1 / k^2 = \pi^2 / 6 - 1 \approx 0.6449340668$, creating the unique forbidden gap $[\pi^2 / 6 - 1, 1)$ (`unique_m2_gap_strict_lt_one`, **NC3**).
   - For **every** $m \ge 3$, skipping $(m - 1)^2$ when $x < 1 / (m - 1)^2$ never exhausts the remaining square tail because
     $$\frac{1}{(m - 1)^2} < \frac{1}{m} - \frac{1}{2m^2 + 1} < \sum_{k=m}^{2m^2} \frac{1}{k^2},$$
     governed by the strictly positive quartic $(2m^2 + 1 - m)(m - 1)^2 - m(2m^2 + 1) = 2m^4 - 7m^3 + 5m^2 - 4m + 1 > 0$ for all $m \ge 3$ (`poly_no_interior_gap_bridge`, `no_interior_greedy_gap_ge_three`).
   - By contrast, the naive `[0, ζ(p) - 1) ∪ [1, ζ(p))` generalization fails already for cubes $p = 3$ (`{n^3}`): at $x = 1 / 10 < 1 / 8 + 1 / 27 = 35 / 216 < \zeta(3) - 1$, $1 / 10 < 1 / 2^3$ skips $2^3 = 8$ while $\sum_{k=3}^N 1 / k^3 < 1 / 12 < 1 / 10$ for all $N \ge 3$ (`cube_decoy_one_tenth_refutation`, **NC5**), matching Graham (1964, *Pacific J. Math.* 14, Corollary 2) where $t_3 = 2$ splits $P(H_3)$ into $2^2 = 4$ disjoint intervals.
4. **Sharp Memoryless Collision-Free Threshold $x < 1 / 9$ ($m \ge 4$) vs. $(3/2)^t$ Bit-Growth Law:**
   - For $m \ge 4$, $2(m - 1)^2 - m^2 = m^2 - 4m + 2 \ge 2 > 0$, so $0 < r < 1 / 9 \implies m = \lceil \sqrt{1/r} \rceil \ge 4 \implies 0 \le r - 1/m^2 < 1/(m-1)^2 - 1/m^2 < 1/m^2 < 1/9$. Every trajectory from `(0, π^2/6 - 1)` either terminates or exits its initial prefix (which takes $\Theta(1 / ((\pi^2/6 - 1) - x))$ consecutive steps near $\pi^2/6 - 1$, e.g., step index `47` for `5/8` and `~5,073` steps for `49/76`) into `(0, 1/9)` where `A \ {n}` set-deletion is permanently inactive (`small_tail_rem_lt_chosen_unit`, `small_tail_next_root_strictly_grows`). Relaxing `1/9` to `1/4` fails at `x = 2/9` (`2/9 - 1/9 = 1/9` collides on `3^2 = 9`, **NC6**).
   - Once inside `(0, 1/9)`, unreduced numerators satisfy $p m^2 - q < p(2m - 1) \approx 2\sqrt{p q}$ (`unreduced_numerator_lt_two_m_minus_one`), yielding the log-bit evolution matrix $\begin{pmatrix} 1/2 & 1/2 \\ -1 & 2 \end{pmatrix}$ with dominant eigenvalue $\lambda = 3/2$ and eigenvector $(1, 2)^T$. Among the `315` reduced rationals $p/q \in (0, 0.644934)$ with $q \le 40$, only `25` terminate within 30 steps / 80,000 denominator bits (e.g., `1/8` and `7/16` terminating at `121212^2`), while `290` enter $(3/2)^t$ bit-explosion (e.g., `x = 1/2` reaches a `32,980`-bit numerator and `66,157`-bit denominator at step `25`, whereas Graham's 1964 non-greedy representation writes `1/2` in `10` smooth squares ending at `180^2`). Neither universal termination nor any proven non-terminating rational witness is known as of `2026-12-15`.

---

## 2. Mandatory Literature-Discovery Ledger (`user:math-conjecture-audit` §1a)

Search cutoff date: `2026-12-15 UTC`.

| Source Family | Route & Queries Executed | Status | Primary Results & Access Level | Comparison to `Erdos282.erdos_282.variants.sq` |
|---|---|---|---|---|
| **Consensus** | Checked `<available_deferred_tools>` for Consensus connector | `unavailable` (no connector in session; public bibliographic APIs OpenAlex + Crossref queried as documented fallback, not labeled Consensus) | N/A | Coverage gap recorded per `literature-search.md` §1. |
| **arXiv** | `export.arxiv.org/api/query` (`"unit fractions" AND greedy AND squares`) + Google `site:arxiv.org` (`"greedy" "Egyptian" "squares" "Graham"`) | `searched` | Kovač & Tang `arXiv:2607.28387` (2026-07-30, abstract); `arXiv:2109.12217` (2021); `arXiv:2210.04496` (2022); `arXiv:2305.02689` / *Proc. Roy. Soc. Edinburgh A* (2024); `arXiv:2405.07681v3` (2024) | `arXiv:2607.28387` resolves Erdős–Graham eventual greedy best underapproximations over $\mathbb{N}$ (`Erdős–Graham 1980` p. 31 bottom), **distinct** from square-denominator greedy termination (p. 31 top). |
| **alphaXiv** | Google `site:alphaxiv.org` (`"unit fractions" "greedy" "squares" OR "Erdos 282"`) | `searched` | No square-denominator Erdős #282 preprints indexed | No resolution or counterexample found. |
| **HexagonMath** | Google `site:hexagonmath.org` (`"282" OR "unit fractions" OR "Egyptian"`) | `searched` | `hexagon:2612.00039v1` (Erdős #287), `2611.00949v1` (counting odd unit fractions), `2611.01225v1`, `2611.01226v1`, `2611.01130v1` | Related Egyptian fraction problems (#287, odd counting, capacity); none resolve #282 or its squares variant. |
| **Specialist: Primary PDFs (UCSD / PJM)** | Direct PDF retrieval & page-image inspection (`graham_1964_plms.pdf`, `graham_1964_pjm.pdf`, `erdos_graham_1980.pdf`) | `searched` (**full text inspected**) | 1. R. L. Graham, *On finite sums of unit fractions*, *Proc. London Math. Soc.* (3) **14** (1964), 193–207, DOI `10.1112/plms/s3-14.2.193` (p. 193 states $[0, \pi^2/6-1) \cup [1, \pi^2/6)$).<br>2. R. L. Graham, *On finite sums of reciprocals of distinct $n$th powers*, *Pacific J. Math.* **14** (1964), 85–92, DOI `10.2140/pjm.1964.14.85` (Theorem 4, Cor. 1 squares, Cor. 2 cubes, p. 92 smooth decompositions of $1/2$ and $1/3$).<br>3. P. Erdős & R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monogr. Enseign. Math. **28** (1980), pp. 30–31 & p. 122. | **Exact primary-source match** for subset-sum characterization and greedy non-termination heuristic (p. 31: *"It seems likely that there are rationals in this range for which the corresponding greedy algorithm does not terminate. Perhaps this is so for almost all the rationals in $I$."*). **Phantom-citation catch:** `[Stei (58)]` on p. 30 / p. 122 is `STEIN, S. K. (Personal communication)`, **not** a 1958 paper titled *"An algorithm for the representation of rationals as sums of unit fractions"* (contrast Erdős & Stein 1963, *Proc. Amer. Math. Soc.* **14**, 126–131, DOI `10.1090/s0002-9939-1963-0142502-9`). |
| **Specialist: OpenAlex / Crossref / Zenodo** | `api.openalex.org/works` & `api.crossref.org/works` (`greedy unit fractions square denominators`, `Sherman K. Stein A5076290868`) | `searched` | Yi Yu (2026-12-01..03): `10.5281/zenodo.24719251`, `10.5281/zenodo.24732745`, `10.5281/zenodo.24765705` (abstracts inspected; AI-generated unreviewed Zenodo notes); Martin & Shi *Involve* **18** (2025), DOI `10.2140/involve.2025.18.1`; Pihko *Fibonacci Quart.* **39** (2001) & **48** (2010); Louwsma & Martino *Integers* **25** (2025), A46. | Yi Yu constructs two-term reciprocal-square inputs $1 / (5 m^2)$ (even $m$) whose greedy square expansion begins with $L$ positive unit-fraction remainders (independently verified at $m = 4, N = 80$ in both our Python verifier and Lean core `cert_yiyu_n80_two_step_unit_prefix`); explicitly notes full termination remains open. |
| **Specialist: ErdosProblems / OEIS / MathOverflow / OMA Repo** | `teorth/erdosproblems` `data/problems.yaml`, `erdosproblemaday.com/report/282`, `OEIS A013661`, `mathoverflow.net`, `api.github.com/repos/lefttosolve2/open-math-agents` | `searched` | `problems.yaml` `#282`: `state: open` (`formalized: yes`, `2026-04-16`).<br>Live `lefttosolve2/open-math-agents` `main` HTTP checks: `proofs/...sq.lean` (`404`), `reductions/...sq.R1.lean` (`404` on `main`, open PR `#168861` by `@UCHAkerman`), `reductions/...sq.R2.lean` (`404` on `main` and absent from all open PRs incl. `#193878`, `#220697`). | Confirmed problem remains **OPEN** and `reductions/Erdos282.erdos_282.variants.sq.R2.lean` is **100% collision-free** (`hold_live_reduction: False`). Also audited PR `#168861` (`R1.lean`), which retains `ℝ`, `π`, and `[1, π^2/6)` in both `H1` and `H2` via a `2^(2^n)` denominator split, whereas our `R2.lean` eliminates `[1, π^2/6)`, `x = 0`, `x = 1`, `ℝ`, `π`, and prefix history `U` down to pure-`ℚ` `(0, 1/9)`. |

---

## 3. Adversarial Dual-Oracle Verification & Negative Controls

- **Script:** `verify_erdos282_greedy_squares.py`
- **AST Static Audit:** `0` `ast.Assert` nodes, `0` `float` literal constants, `0` `ast.Div` (`/`) operators.
- **Execution Command & Reproducibility:**
  ```bash
  python3 -B verify_erdos282_greedy_squares.py > /tmp/erdos282_out_B.txt
  python3 -B -O verify_erdos282_greedy_squares.py > /tmp/erdos282_out_BO.txt
  cmp -s /tmp/erdos282_out_B.txt /tmp/erdos282_out_BO.txt
  ```
  - Exit status: `0` under both `-B` and `-B -O`, byte-identical stdout (`911` bytes, SHA-256 `45bd08e841789012adb6b900d755f57ed9b8c0eca6bc3f319a12469579acc95b`).
  - Trajectory SHA-256 digest: `efcdd9b213c705c396fcbf4bd746d4443276f5783fb98a503219c4fb39149409`.
  - **Total Exact Rational Checks:** `29,738` across 5 positive suites + `9/9` corrupted negative controls:
    - **Suite 0 (`9/9` Negative Controls):**
      - `NC1`: Corrupted `1 / (n : ℚ) ≤ x` zero-division orientation (`1 / 0 = 0`) traps `x = 1/4` at `n = 0` (`rem = 1/4 ≠ 0`) — rejected.
      - `NC2`: Omitted distinctness deletion (`A` instead of `A \ {n}`) repeats `4` on `x = 1/2` (`rem_1 = 0` vs true `5/36`) — rejected.
      - `NC3`: Forbidden gap rational `x = 4/5 ∈ [π^2/6 - 1, 1)` violates remaining Basel tail upper bound — rejected.
      - `NC4`: Overflow rational `x = 7/4 > π^2/6` violates remaining Basel tail upper bound — rejected.
      - `NC5`: Cube power-set generalization decoy `{n^3}` on `[0, ζ(3) - 1)` fails at `x = 1/10` (`1/12 < 1/10 < 1/8 < 35/216`) — rejected.
      - `NC6`: Relaxed memoryless threshold `x < 1/4` (instead of sharp `x < 1/9`) collides on `3^2 = 9` at `x = 2/9` — rejected.
      - `NC7`: Fibonacci strict numerator-descent conjecture `p_{t+1} < p_t` fails on `x = 1/2` (`[1, 5, 11, 131, 31]`) — rejected.
      - `NC8`: Step-0 shift identity without `x < 2` upper bound fails at `x = 2` (`3/4 ≠ 0`) — rejected.
      - `NC9`: Truncated interior-gap sum `N = m` (instead of `N = 2m^2`) fails at `m = 3` (`1/9 < 1/4 < ∑_{k=3}^{18} 1/k^2`) — rejected.
    - **Suite 1 (`13,815` checks):** Boundary checks (`x ≤ 0`, `x = 0`, `x = 1`) + lockstep equality between Oracle A (set-based `Fraction`) and Oracle B (pure integer cross-multiplied cursor) + exact `[1, π^2/6)` step-0 shift identity across all `919` reduced rationals `p/q < S_{500} + 1/501 - 1` with `2 ≤ q ≤ 68` and `t = 0..6`.
    - **Suite 2 (`6,978` checks):** Quantitative `H2` prefix release within `max(3, N - 1) = 59` steps across all `1,401` reduced rationals `p/q < ∑_{k=2}^{60} 1/k^2` with `2 ≤ q ≤ 85` (`9` early terminations, `1,392` releases into `(0, 1/9)`), verifying post-release history erasure and memoryless agreement over `4` continuation steps.
    - **Suite 3 (`4,954` checks):** Exact Basel telescoping upper/lower bounds for `N ∈ [2, 1200]`, exact finite tail verification `1/(m-1)^2 < ∑_{k=m}^{2m^2} 1/k^2` for `m ∈ [3, 60]`, and quartic bridge verification for `m ∈ [3, 2500]`.
    - **Suite 4 (`1,478` checks):** `16` benchmark rational trajectories in `(0, π^2/6 - 1)` + `16` shifted `(1, π^2/6)` counterparts (up to `121212^2`), `1,431` two-term sums `1/a^2 + 1/b^2` (`553` exact recoveries vs `878` greedy downward jumps), Yi Yu `N = 80` two-step unit-fraction prefix, and Graham (1964, p. 92) smooth decompositions of `1/2` and `1/3` vs greedy `(3/2)^t` denominator bit-growth on `1/2`.
    - **Suite 5 (`2,498` checks):** Cube interior-gap telescoping upper bound `∑_{k=3}^N 1/k^3 < 1/12 - 1/(2N(N+1)) < 1/10 < 1/8` across `N ∈ [3, 2500]`.

---

## 4. Formal Verification & Independent Kernel Replay

### A. Standalone Zero-Mathlib (`Init`-Only) Lean 4 Core
- **File:** `Erdos282GreedySquareEgyptianCore.lean`
- **Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Theorem Count:** `84` public `theorem` declarations + `15` `private theorem` declarations = **`99` kernel-verified theorems** (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s, `0` Mathlib imports).
- **Verification Gates Observed:**
  1. `lean -o Erdos282GreedySquareEgyptianCore.olean Erdos282GreedySquareEgyptianCore.lean` → **`EXIT 0` (`0` errors, `0` warnings)**.
  2. `LEAN_PATH=. leanchecker --fresh Erdos282GreedySquareEgyptianCore` → **`EXIT 0`**.
  3. `LEAN_PATH=. leanchecker-paranoid --fresh Erdos282GreedySquareEgyptianCore` → **`EXIT 0`**.
  4. `python3 -I open-math-agents/tools/lint.py --code Erdos282GreedySquareEgyptianCore.lean` → **`EXIT 0` (`{"ok": true, "checked": ["Erdos282GreedySquareEgyptianCore.lean"], "errors": []}`)**.
  5. `#print axioms` audit across all `84` public theorems:
     - `19 / 84` depend on **zero axioms** (`does not depend on any axioms`).
     - `2 / 84` depend only on `[propext]`.
     - `24 / 84` depend only on `[propext, Quot.sound]`.
     - `39 / 84` depend only on `[propext, Classical.choice, Quot.sound]`.
     - `0 / 84` depend on `sorryAx`, `Lean.ofReduceBool`, or any non-standard axiom.

### B. Collision-Free OMA Reduction (`R2.lean`)
- **File:** `reductions/Erdos282.erdos_282.variants.sq.R2.lean`
- **Declarations:** `3` hypotheses (`H1`, `H2`, `H3`) + `10` unconditional `Glue` theorems + `theorem main : H1 → H2 → H3 → type_of% @Erdos282.erdos_282.variants.sq` (`11` theorems total, `0` `sorry`).
- **OMA Static Gate:**
  `python3 -I open-math-agents/tools/lint.py reductions/Erdos282.erdos_282.variants.sq.R2.lean open-math-agents/data/catalog.json` → **`EXIT 0` (`"ok": true`, `"errors": []`)**.
- **Independence Boundary Disclosure:** Local environment has `Init`-only Lean `4.36.0` / `4.37.0-rc2` without prebuilt `FormalConjectures.olean` / `Mathlib.olean`; `R2.lean` passed OMA `lint.py` in full and its equation-compiler unfolding was verified on a standalone Lean `4.36.0` mock harness, while full Mathlib/FormalConjectures Lake compilation occurs on OMA CI.

---

## 5. Verdicts & Resume Checkpoint

- **Claim Verdict (Target Conjecture `Erdos282.erdos_282.variants.sq`):** `INCONCLUSIVE` (genuinely open mathematics problem; Erdős and Graham 1980 p. 31 conjecture non-termination almost everywhere due to $(3/2)^t$ numerator/denominator bit-growth, while statement edge cases at `n = 0`, `x = 0`, `x = 1`, `[1, π^2/6)`, and interior `m ≥ 3` square gaps exhibit zero formalization defects).
- **Claim Verdict (`Erdos282GreedySquareEgyptianCore.lean` 99-theorem structural & decoy-refutation core):** `FORMAL_VERIFIED` (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `#print axioms`, `lint.py --code` all `exit 0`).
- **Claim Verdict (Finite Rational Grid & 9 Negative Controls):** `FINITE_VERIFIED` (`29,738` exact rational checks, `9/9` negative controls).
- **Novelty Verdict:** `PARTIAL_OVERLAP` (subset-sum characterization and cube interior gap due to Graham 1964; greedy non-termination heuristic due to Erdős–Graham 1980; two-term unit-fraction prefix witnesses overlap Yi Yu Dec 2026; `Init`-only kernel-verified prefix-erasure/interval-folding/quartic gap-closure formalization and `R2.lean` pure-`ℚ` `(0, 1/9)` reduction are newly formalized).
- **Adoption Status:** `RESEARCH_ONLY` (ready for human-authorized OMA `.R2.lean` submission and `R2.H1` / `R2.H2` step closures; `hold_live_reduction: False`).
- **Resume Checkpoint:** Upon OMA merge of `reductions/Erdos282.erdos_282.variants.sq.R2.lean`, close `proofs/Erdos282.erdos_282.variants.sq.R2.H1.lean` directly from Mathlib's `hasSum_zeta_two` and `proofs/Erdos282.erdos_282.variants.sq.R2.H2.lean` by finite consecutive-prefix induction bounded by `M`, isolating the open frontier problem cleanly inside pure-`ℚ` `R2.H3`.

---

## 6. Bit-Exact SHA-256 Artifact Manifest

| Role | Absolute Path | Bytes | SHA-256 Digest |
|---|---|---:|---|
| Pinned Upstream Reference | `formal-conjectures/FormalConjectures/ErdosProblems/Erdos282.lean` | `4,778` | `4533688d6305f09fc60e33202f610d5ccc38b1cfcab7e52619b4f3bd43cae18a` |
| Dual-Oracle Exact Verifier | `verify_erdos282_greedy_squares.py` | `26,611` | `b28925efe07f8eff6d96524c13a611aa9fda74b15944caed339f36eaa45905be` |
| Verifier `-B` / `-B -O` Stdout | `/tmp/erdos282_out_B.txt` | `911` | `45bd08e841789012adb6b900d755f57ed9b8c0eca6bc3f319a12469579acc95b` |
| `Init`-Only Lean 4 Core (`99` thms) | `Erdos282GreedySquareEgyptianCore.lean` | `65,682` | `935e8534aa7a83d4d1582a69987f9320ff8ca4a9b0a19cd90b1bceb9dd29f1ec` |
| Collision-Free OMA Reduction | `reductions/Erdos282.erdos_282.variants.sq.R2.lean` | `13,818` | `59b1ec4585d0cc055286385ba6bba48ddfeaf97ef256a7fbbab9dd768a2daded` |
