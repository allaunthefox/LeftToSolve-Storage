# Claim Record: Erdos Problem #416 — Maier-Pomerance Totient-Value Asymptotic

## 1. Claim ID, Revision, and Scope

- **Claim ID / Revision:** `OMA-WAVE5B-ERDOS416-MAIER-POMERANCE` (`rev 1.0`, 2026-12-15)
- **Target Catalog ID:** `Erdos416.erdos_416.variants.Maier_Pomerance`
- **Upstream Repository & Commit:** `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/416.lean`, line 106)
- **Live OMA Collision Check (2026-12-15 UTC):** Verified zero-collision `HTTP 404` on both `proofs/Erdos416.erdos_416.variants.Maier_Pomerance.lean` and `reductions/Erdos416.erdos_416.variants.Maier_Pomerance.R1.lean` on `lefttosolve2/open-math-agents` (`main`).
- **Research Scope & Exclusions:** Autonomous Left to Solve outside-audit pipeline (`Wave 5 Problem B`). Protected upstream files and shared repository directories are treated strictly read-only. All formal cores, exact verifiers, reduction files, and audit records are generated and verified inside the isolated workspace.

## 2. Frozen Upstream Statements and Definitions

In `FormalConjectures/ErdosProblems/416.lean` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):

```lean
noncomputable abbrev V (x : ℝ) : ℝ :=
  open scoped Classical in
  (Finset.Icc 1 ⌊x⌋₊ |>.filter (fun n => ∃ (m : ℕ), m.totient = n)).card

-- TODO: define the constant from the paper, 0.8178146... here and add it in the statement
def erdos_416.variants.Maier_Pomerance.answer : ℝ := sorry

@[category research solved, question value, AMS 11]
theorem erdos_416.variants.Maier_Pomerance :
    0 < erdos_416.variants.Maier_Pomerance.answer ∧ ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ᶠ x in Filter.atTop, (V x : ℝ) = x / x.log *
        (rexp <| (erdos_416.variants.Maier_Pomerance.answer + f x) * x.log.log.log ^ 2) := by
  sorry

-- TODO: add the constants `C₁, C₂, C₃` from the paper here
def erdos_416.variants.Ford.answer : ℝ × ℝ × ℝ := sorry

@[category research solved, question value, AMS 11]
theorem erdos_416.variants.Ford :
    let (C₁, C₂, C₃) : ℝ × ℝ × ℝ := erdos_416.variants.Ford.answer
    0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    let G (x : ℝ) : ℝ := x / x.log * (rexp <| C₁ * (x.log.log.log - x.log.log.log.log) ^ 2
        + C₂* x.log.log.log - C₃ * x.log.log.log.log)
    V =Θ[atTop] G := by
  sorry
```

### Primary Mathematical Constants (Maier-Pomerance 1988; Ford 1998)

Define the generating power series on $[0, 1)$:
$$F(y) = \sum_{k=1}^{\infty} a_k y^k, \qquad a_k = (k+1)\log(k+1) - k\log k - 1 = \int_k^{k+1} \log t \, dt > 0.$$
Because $a_k > 0$ and $a_k \sim \log k$, $F$ is real-analytic, strictly increasing, and strictly convex on $(0, 1)$ with $F(0) = 0$ and $\lim_{y \to 1^-} F(y) = +\infty$. Let $\varrho \in (0, 1)$ be the unique root of $F(\varrho) = 1$. Then:

- $\varrho = 0.542598586098471021959\dots \in \left(\frac{27}{50}, \frac{6}{11}\right) \subset \left(\frac{1}{2}, 1\right)$
- $C_1 = C = \frac{1}{2 |\log \varrho|} = \frac{-1}{2 \log \varrho} = \frac{1}{2 \log(1/\varrho)} = 0.8178146400836322\dots \in \left(\frac{4}{5}, \frac{5}{6}\right)$
- $F'(\varrho) = 5.6977589342301926\dots$
- $C_2 = D = 2 C_1 \bigl(1 + \log F'(\varrho) - \log(2 C_1)\bigr) - \frac{3}{2} = 2.1769687435594103\dots > 0$
- $C_3 = D + \frac{1}{2} - 2 C_1 = 1.0413394507577376\dots > 0$

## 3. Critical Technical & CI Audit Findings

1. **Preimage Domain Note (`m : ℕ` with `m = 0` Allowed in `Erdos416.V`):** In Mathlib, `Nat.totient 0 = 0`, whereas `Finset.Icc 1 ⌊x⌋₊` restricts target integers to $n \ge 1$. Hence `∃ m : ℕ, m.totient = n` and `∃ m ≥ 1, m.totient = n` define the identical subset of `[1, ⌊x⌋₊]`.
2. **Sign Audit on $C_1 = 1 / (2 |\log \varrho|)$:** Since $0 < \varrho < 1$, $\log \varrho < 0$. Writing $1 / (2 \log \varrho)$ without absolute value or negation yields $-0.81781464\dots < 0$, violating `0 < Maier_Pomerance.answer`. The exact positive expression is $-1 / (2 \log \varrho) = 1 / (2 \log(1/\varrho))$ (enforced and tested by `NC2`).
3. **Published Decimal Typo Detected in Ford (`arXiv:1104.3264v2`, eq. 1.5):** Equation (1.5) of Ford's revised preprint prints `C = 1 / (2 |log \varrho|) = 0.81781464640083632231...`, duplicating the digit pair `64`. Independent outward-rounded `fractions.Fraction` interval arithmetic (`width < 10^{-15}`) from Ford's equation (1.4) root $\varrho = 0.5425985860984710\dots$ certifies:
   $$C_1 \in \left(\frac{817814640083632}{10^{15}}, \frac{817814640083633}{10^{15}}\right),$$
   confirming the true expansion $0.8178146400836322\dots$ (matching OEIS `A234614`) and strictly refuting `0.8178146464...` (`NC9`).
4. **Direct Asymptotic Implication (`Ford` $\implies$ `Maier_Pomerance` and Constant Uniqueness):** Setting $L_3(x) = \log\log\log x$ and $L_4(x) = \log\log\log\log x$, Ford's two-sided $\Theta$-bound $c_- G(x) \le V(x) \le c_+ G(x)$ ($0 < c_- \le c_+$) yields, via the explicit witness
   $$f(x) := \frac{\log\bigl(V(x) \cdot \frac{\log x}{x}\bigr)}{L_3(x)^2} - C_1,$$
   the exact identity $V(x) = \frac{x}{\log x} \exp\bigl((C_1 + f(x)) L_3(x)^2\bigr)$ for all $x > e^{e^e}$ together with the two-sided squeeze
   $$\frac{\log c_-}{L_3^2} - 2 C_1 \frac{L_4}{L_3} + C_1 \frac{L_4^2}{L_3^2} + \frac{C_2}{L_3} - C_3 \frac{L_4}{L_3^2} \le f(x) \le \frac{\log c_+}{L_3^2} - 2 C_1 \frac{L_4}{L_3} + C_1 \frac{L_4^2}{L_3^2} + \frac{C_2}{L_3} - C_3 \frac{L_4}{L_3^2}.$$
   Since $L_3(x) \to +\infty$ and $L_4(x)/L_3(x) \to 0$ as $x \to +\infty$, $f(x) \to 0$ (`f =o[atTop] 1`), and uniqueness forces `Maier_Pomerance.answer = C₁` (`ford_theta_implies_maier_pomerance` and `maier_pomerance_constant_unique` in `Erdos416TotientValuesCore.lean`).
5. **OMA `placeholders.json` / `skipAxiomsOf` CI Safeguard (`HOLD_LIVE_OMA_REDUCTION_PR`):**
   - `lefttosolve2/open-math-agents/main/data/placeholders.json` lists `"Erdos416.erdos_416.variants.Maier_Pomerance": ["Erdos416.erdos_416.variants.Maier_Pomerance.answer"]` (as well as `Ford.answer` and `parts.ii.answer`).
   - In `tools/lint.py` line 918 (`ph = PLACEHOLDERS.get(pid, []) if ftype == "proof" else []`), `OMA.answer` substitution and `skipAxiomsOf` are emitted **only** for `proofs/<id>.lean` (`ftype == "proof"`), **not** for `reductions/<id>.R<n>.lean` (`ftype == "reduction"`) or `proofs/<id>.R<n>.H<k>.lean` (`ftype == "step"`).
   - Consequently, while `reductions/Erdos416.erdos_416.variants.Maier_Pomerance.R1.lean` passes `tools/lint.py` (`exit 0`, `"ok": true`), `tools/check.sh` runs unskipped `#print axioms` on `reductions/`, which detects `sorryAx` through the occurrence of `Erdos416.erdos_416.variants.Maier_Pomerance.answer := sorry` in `main`'s return type (verified empirically on Lean `v4.36.0`). Furthermore, `lint.py` line 944 forbids `Classical.choose`, `sInf`, `sSup`, and `Function.invFun` in `OMA.answer` for direct `proofs/` value submissions (requiring a Bochner interval-integral definition $\varrho = \int_0^1 \mathbf{1}_{\{F(y) \le 1\}}\,dy$ if answered directly via `proofs/`).
   - **Pipeline Action:** Archive `Erdos416.erdos_416.variants.Maier_Pomerance.R1.lean` in `LeftToSolve-Storage` and hold live OMA reduction PR submission (`HOLD_LIVE_OMA_REDUCTION_PR`) until upstream defines `Maier_Pomerance.answer` without `sorry`; note that sibling variants `Erdos416.erdos_416.variants.Pillai` and `Erdos416.erdos_416.variants.Erdos` carry zero `sorry` answer placeholders.

## 4. Mandatory Literature-Discovery Ledger (2026-12-15 UTC)

| Source Family | Query / Route | Status | Primary Results & Comparison |
| :--- | :--- | :--- | :--- |
| Consensus | `site:consensus.app` scholarly queries (`"Maier" "Pomerance" "totient"`, `"totients" "Pomerance"`); native MCP connector not provisioned in sandbox | `unavailable` (public site index `searched`, 0 indexed pages) | Disclosed connector gap; primary manuscripts inspected directly via arXiv, EuDML, and Dartmouth archive. |
| alphaXiv | `site:alphaxiv.org` (`"1104.3264"`, `"totients" "Pomerance"`) | `searched` | Indexed `alphaxiv.org/abs/2506.08503` (Erdos-Kac / $\omega(\varphi(m))$ extensions) and `1710.04705` (Booker-Pomerance smooth squarefree numbers). |
| arXiv | `arXiv:1104.3264v2` (`https://arxiv.org/html/1104.3264v2`, 14 Jul 2013; also `arXiv:2005.05475`, `arXiv:2201.09287`) | `searched` (full-text HTML Section 1.1 inspected) | Kevin Ford, *The distribution of totients*, revised version of *Ramanujan J.* **2** (1998), 67-151. Inspected eqs. (1.1)-(1.6) and Theorem 1; caught duplicated-`64` decimal typo in eq. (1.5). |
| HexagonMath | `site:hexagonmath.org` (`"totient" OR "totients" OR "Pomerance"`) | `searched` | Found `hexagonmath.org/2612.00353v1` (factorial sums of totients), `2610.00454v1` (Lehmer totient problem), `2612.00526v1` (citing OpenAI Sept 2026 totient fibers preprint). No overlap with Maier-Pomerance Lean reduction. |
| Specialist Sources (EuDML / *Acta Arith.* / OEIS / ErdosProblems) | EuDML `206084` / *Acta Arith.* **49**:3 (1988), 263-275 (`10.4064/aa-49-3-263-275`); OEIS `A002202`, `A005277`, `A234614`; `erdosproblems.com/416`; `thsis.org/board/2635` | `searched` (primary paper snippets + OEIS tables replayed) | H. Maier & C. Pomerance (1988) establishes $V(x) = (x/\log x)\exp((C+o(1))(\log_3 x)^2)$ with $F(\varrho)=1$, $C = 1/(2|\log \varrho|)$. S. S. Pillai, *Bull. Amer. Math. Soc.* **35** (1929), 832-836 gives $V(x)=o(x)$. `thsis.org/board/2635` confirms 0 existing submissions on unit 2635. |

## 5. Exact Adversarial Verification (`verify_erdos416_totient_values.py`)

- **Execution Command:** `python3 -B verify_erdos416_totient_values.py` and `python3 -B -O verify_erdos416_totient_values.py` (Python 3.11)
- **Purity Gates:** `0` Python `assert` statements, `0` `float` literals, `0` `float(...)` calls (enforced by runtime `ast` self-audit); byte-identical stdout across `-B` and `-B -O` (`SHA-256: aebe939c4280edc7c3f2eecda7d4b9904ffc11ed6a6270eeb17bb3c6df5c9b5d`).
- **Dual-Oracle Design & Observed Counts (`98,865` exact positive checks, `exit 0`):**
  1. **Preimage Ceiling Proof & Guard (`1 <= x <= 5000`):** Certified $(2-1)(3-1)(5-1)(7-1)(11-1)(13-1) = 5760 > 5000 \implies \omega(m) \le 5 \implies m/\varphi(m) \le 77/16 \implies m \le 24062 < 25000$, and verified zero preimages in guard band $(24062, 30000]$. Maximal least preimage for $n \le 5000$ occurs at $\min \varphi^{-1}(4688) = 8805$.
  2. **Independent Totient & Inverse-Totient Oracles:** Cross-checked direct GCD counting vs linear multiplicative sieve ($1 \le m \le 2500$), Gauss divisor-sum identity $\sum_{d \mid m} \varphi(d) = m$ ($1 \le m \le 5000$), and complete sieve preimage buckets $[1, 25000]$ vs Rytin-Ford recursive divisor-tree inverse-totient enumerator $\varphi^{-1}(n)$ ($1 \le n \le 5000$). Milestone counts: $V(10)=6, V(50)=21, V(100)=38, V(500)=158, V(1000)=291, V(2000)=543, V(5000)=1262$; Carmichael multiplicity $A(n) \ne 1$ verified for all $n \le 5000$.
  3. **Parity, OEIS & Pillai Compression:** Verified $\varphi(m)$ even for $3 \le m \le 25000$, exact match to OEIS `A002202` ($\le 176$) and `A005277` ($\le 100$), Pillai 2-adic valuation $v_2(\varphi(m)) \ge \omega_{\text{odd}}(m) + \mathbf{1}_{4 \mid m}$ ($3 \le m \le 25000$), and Pillai compression $V(x) \le \lfloor x / 2^k \rfloor + |\{\varphi(m) \le x : \omega_{\text{odd}}(m) < k\}|$ ($k \in \{1,2,3,4\}, 1 \le x \le 5000$).
  4. **Exact Outward-Rounded Rational Interval Enclosures (`SCALE = 10^24`, `K = 95`, `J = 28`, 58 bisection steps):**
     - $\lfloor 10^{15} \varrho \rfloor = 542598586098471$ ($\varrho \in (27/50, 6/11)$)
     - $\lfloor 10^{15} C_1 \rfloor = 817814640083632$ ($C_1 \in (4/5, 5/6)$, width $< 10^{-15}$)
     - $F'(\varrho) \in (56977589/10^7, 56977590/10^7)$, Ford $C_2 \in (2176968/10^6, 2176969/10^6) > 0$, Ford $C_3 \in (1041339/10^6, 1041340/10^6) > 0$.
- **Negative Controls Rejected (`9/9`):**
  - `NC1`: Truncating preimage sieve ceiling at $M = 5000$ instead of $25000$ (misses totients with $\min \varphi^{-1}(n) > 5000$ such as $n = 4688$).
  - `NC2`: Omitting absolute value in $1 / (2 \log \varrho)$ (yields negative $C_1 < 0$).
  - `NC3`: Dropping `- 1` in $a_k = (k+1)\log(k+1) - k\log k - 1$ (violates $F(1/2) < 1$).
  - `NC4`: Claiming all positive even integers $\le 100$ are totients (refuted at $n = 14$).
  - `NC5`: Claiming an odd integer $\ge 3$ lies in $\operatorname{Im}(\varphi)$ (refuted on $[3, 5000]$).
  - `NC6`: Overclaiming $v_2(\varphi(m)) \ge \omega_{\text{odd}}(m) + 1$ without $4 \mid m$ (refuted at $m = 3$).
  - `NC7`: Shifting $C_1$ interval enclosure from $(4/5, 5/6)$ to $(5/6, 7/8)$ (refuted by $C_{1,\text{hi}} < 5/6$).
  - `NC8`: Dropping cross term $-2 C_1 L_4 / L_3$ in Ford $\to$ Maier-Pomerance exponent identity (breaks exact rational equality).
  - `NC9`: Asserting Ford `arXiv:1104.3264v2` eq. (1.5) literal decimal $C \ge 0.8178146464$ (strictly refuted by $C_{1,\text{hi}} < 817814641 / 10^9$).

## 6. Formal Verification & Kernel Replay (`Erdos416TotientValuesCore.lean` & `R1.lean`)

- **Toolchain:** Lean `v4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero-Mathlib `Init`-only).
- **Public Theorems Proved in `Erdos416TotientValuesCore.lean`:** `156` theorems across 4 pillars:
  1. Involution parity collapse (`totient_even_of_ge_three`, `not_isTotient_odd_ge_three`, `countIndicatorUpTo_le_half_plus_one`, `countIndicatorUpTo_le_half_of_not_14`).
  2. `Init`-only pigeonhole Chinese Remainder Theorem totient multiplicativity (`totient_mul_of_coprime`), prime-power totients (`totient_prime_pow`), safe-prime characterization (`isTotient_two_mul_prime_iff_safe_prime`) giving unconditional proofs over all `m : Nat` of `not_isTotient_14`, `not_isTotient_26`, `not_isTotient_34`, `not_isTotient_38`, and Pillai's $2^k$-divisibility & finite compression (`pillai_two_pow_dvd_totient`, `pillai_finite_image_compression`).
  3. Exact `QNN` artanh and Maier-Pomerance power-series monotonicity, geometric and arithmetico-geometric tail telescoping (`artanhPartialQ_le_tail`, `akExactQ_lower_bound`, `akExactQ_upper_bound`, `mpPartialQ_le_tail`), and certified `D6 = 10^6` outward-rounded interval bridge proving **uniformly for all $K' \ge 14, J' \ge 5$** that `maier_pomerance_F_half_lt_one`, `maier_pomerance_F_27_50_lt_one`, `maier_pomerance_one_lt_F_6_11`, `maier_pomerance_rho_enclosure` ($1/2 < 27/50 < \varrho < 6/11 < 1$), and `maier_pomerance_C1_in_four_fifths_five_sixths` ($0 < 4/5 < C_1 < 5/6$).
  4. Exact asymptotic reduction (`ford_exponent_decomposition`, `ford_theta_implies_maier_pomerance`, `maier_pomerance_constant_unique`).
- **Kernel & Replay Audit Gates:**
  - `/tmp/lean-slim/bin/lean -o Erdos416TotientValuesCore.olean Erdos416TotientValuesCore.lean`: `exit 0` (`0` warnings, `0` errors)
  - `/tmp/lean-slim/bin/leanchecker --fresh Erdos416TotientValuesCore`: `exit 0`
  - `/tmp/lean-slim/bin/leanchecker-paranoid --fresh Erdos416TotientValuesCore`: `exit 0`
  - `tools/lint.py --code Erdos416TotientValuesCore.lean`: `exit 0` (`"ok": true`)
  - `#print axioms` across all `156` public theorems: `0` forbidden axioms (`0` `sorryAx`, `0` `admit`, `0` custom `axiom`, `0` `Lean.ofReduceBool`/`Lean.trustCompiler`); axioms strictly subset of `{propext, Classical.choice, Quot.sound}` (with pure arithmetic theorems using `[]` zero axioms).
- **Left to Solve Reduction Gate (`Erdos416.erdos_416.variants.Maier_Pomerance.R1.lean`):**
  - Decomposes target into `H1` (generating-series root characterization $F(\rho)=1$, $\rho \in (1/2, 1)$, $C = -1/(2\log\rho)$), `H2` (Maier-Pomerance upper bound), and `H3` (Maier-Pomerance lower bound), proving `theorem main : H1 → H2 → H3 → type_of% @Erdos416.erdos_416.variants.Maier_Pomerance` using version-invariant core Mathlib lemmas (`-DautoImplicit=false -DrelaxedAutoImplicit=false` clean).
  - `tools/lint.py reductions/Erdos416.erdos_416.variants.Maier_Pomerance.R1.lean data/catalog.json`: `exit 0` (`"ok": true`).

## 7. Artifact Manifest, Verdicts, and Resume Checkpoint

| File | Size (Bytes) | SHA-256 Digest | Gate Status |
| :--- | ---: | :--- | :--- |
| `Erdos416TotientValuesCore.lean` | `117,920` | `53f43f908522f3941cfb5a4ff96ce26f58c13433d97e727eb8691665efb144bd` | `FORMAL_VERIFIED` (`156` theorems; `lean` + `leanchecker` + `leanchecker-paranoid` + `lint --code` `exit 0`) |
| `verify_erdos416_totient_values.py` | `26,147` | `642e38a4aeb1aa129850a354158ad1ba3155823b92408ac26cf7e0a644321ce0` | `FINITE_VERIFIED` (`98,865` checks; `9/9` NCs; `-B`/`-B -O` stdout `aebe939c...`) |
| `Erdos416.erdos_416.variants.Maier_Pomerance.R1.lean` | `10,508` | `65e8e57a6cf59c0922dbbebdf7e25b6049154b6b4ca2c600bf4f471a3e800aca` | `LINT_VERIFIED` (`lint.py` `exit 0`, `"ok": true`; `HOLD_LIVE_OMA_REDUCTION_PR`) |

- **Claim Verdict:**
  - Zero-Mathlib Formal Core (`Erdos416TotientValuesCore.lean`): `FORMAL_VERIFIED`
  - Finite Totient & Rational Interval Certificate (`verify_erdos416_totient_values.py`, $x \le 5000$ and 15-digit $C_1$ enclosure): `FINITE_VERIFIED`
  - Full Asymptotic Theorem (`Erdos416.erdos_416.variants.Maier_Pomerance`): `PROVED_UNFORMALIZED` in published literature (Maier & Pomerance 1988; sharpened by Ford 1998 and [OAI26a]); formal Mathlib reduction `R1.lean` `LINT_VERIFIED` and staged pending upstream removal of `Maier_Pomerance.answer := sorry`.
- **Novelty Verdict:** `KNOWN` (Maier & Pomerance, *Acta Arith.* **49**:3 (1988), 263-275; Ford, *Ramanujan J.* **2** (1998), 67-151 / `arXiv:1104.3264v2`, with eq. (1.5) decimal typo correction documented).
- **Adoption Status:** `RESEARCH_ONLY` (staged in `LeftToSolve-Storage`; `HOLD_LIVE_OMA_REDUCTION_PR` due to `placeholders.json` / `skipAxiomsOf` restriction in `tools/lint.py` line 918).
- **Resume Checkpoint:** Stage all 4 Wave 5 Problem B files into `LeftToSolve-Storage`; for live OMA submission without placeholder blockers on Erdos #416, target `Erdos416.erdos_416.variants.Pillai` (`V =o[atTop] id`) using Pillai's $2^k$-divisibility compression from Section 2 of `Erdos416TotientValuesCore.lean`.
