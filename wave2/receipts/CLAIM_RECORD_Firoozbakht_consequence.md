# Claim Record — `Firoozbakht.firoozbakht_conjecture_consequence`

- **Audit Date:** `2026-12-14`
- **Track / Problem ID:** `Firoozbakht.firoozbakht_conjecture_consequence` (`kind: known`, `FormalConjectures/Wikipedia/Firoozbakht.lean` @ `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
- **Primary Literature Anchors:**
  1. Nilotpal Kanti Sinha, *"On a new property of primes that leads to a generalization of Cramér's conjecture"*, `arXiv:1010.1399` (2010), Lemmas 2.2–2.3 (asymptotic derivation of $p_{k+1} - p_k < \log^2 p_k - \log p_k$ from Firoozbakht's conjecture for sufficiently large $k$).
  2. Alexei Kourbatov, *"Upper Bounds for Prime Gaps Related to Firoozbakht's Conjecture"*, `arXiv:1506.03042v4` / *J. Integer Seq.* **18** (2015), Article 15.11.2, Theorem 1 (proves $p_{k+1} - p_k < \log^2 p_k - \log p_k - 1$ from Firoozbakht's conjecture for all 1-indexed $k > 9$, i.e. 0-indexed $n \ge 9$, $p_n \ge 29$, via Axler's explicit 4-term PNT lower bound $\pi(x) > \frac{x}{\log x - 1 - 1/\log x - 1/\log^2 x}$ for $x \ge 1,772,201$ plus finite prime table verification; notes exceptions at 1-indexed $k \in \{1,2,3,4\}$ for the weak bound and $k \in \{1,2,3,4,6,9\}$ for the $-1$ bound).
  3. Pierre Dusart, *"Estimates of Some Functions Over Primes without R.H."*, `arXiv:1002.0442` (2010), inequality (6.6): $\frac{x}{\log x - 1} \le \pi(x)$ for all $x \ge 5393$.
  4. OEIS `A245396`, `A246778`, `A182134`, `A235402`.

## 1. Exact Mathematical Statement & Coercion / Indexing Audit

Upstream Lean 4 declaration (`FormalConjectures/Wikipedia/Firoozbakht.lean`, lines 37–56):
```lean
noncomputable def firoozbakhtSeq (n : ℕ) : ℝ :=
  (n.nth Prime)^(1/(n + 1) : ℝ)

theorem firoozbakht_conjecture (n : ℕ) :
    firoozbakhtSeq (n+1) < firoozbakhtSeq n

theorem firoozbakht_conjecture_consequence (n : ℕ) (hn : 3 < n) (P : type_of% firoozbakht_conjecture) :
    (n+1).nth Prime - n.nth Prime < (log (n.nth Prime))^2 - log (n.nth Prime)
```
- **0-Indexed `Nat.nth Prime` Alignment:** `0 ↦ 2`, `1 ↦ 3`, `2 ↦ 5`, `3 ↦ 7`, `4 ↦ 11`, `5 ↦ 13`, `6 ↦ 17`, `7 ↦ 19`, `8 ↦ 23`, `9 ↦ 29`. Thus `3 < n` (`n ≥ 4`, $p_n \ge 11$) matches 1-indexed $k = n + 1 > 4$ ($k \ge 5$, $p_k \ge 11$).
- **Coercion Semantics:** Under `open Real`, `(log (n.nth Prime))^2 - log (n.nth Prime)` has type `ℝ`, so `<` is `LT.lt` on `ℝ` and `(n+1).nth Prime - n.nth Prime` elaborates as `((n+1).nth Prime : ℝ) - (n.nth Prime : ℝ)` (no truncating `ℕ`-subtraction hazard; moreover $p_n < p_{n+1}$ makes `ℝ`-subtraction and cast `ℕ`-subtraction agree). `_root_.Prime` on `ℕ` coincides with `Nat.Prime` via `Nat.prime_iff`.
- **Attribution Finding:** Prompt note citing "Sinha 2015 `arXiv:1506.03042` Theorem 2" conflates Sinha (`arXiv:1010.1399`, 2010) with Kourbatov (`arXiv:1506.03042`, 2015); Kourbatov Theorem 1 is the conditional prime-gap implication, whereas Kourbatov Theorem 2 cites unconditional verification of Firoozbakht below $4 \times 10^{18}$.

## 2. Exact Regime Thresholds & Negative Controls

- **Excluded Indices (`n = 0, 1, 2, 3`) — All 4 Fail (`3 < n` is Sharp):**
  - `n = 0` ($p_0 = 2, p_1 = 3$): gap $1 > (\log 2)^2 - \log 2 \approx -0.212694 < 0$.
  - `n = 1` ($p_1 = 3, p_2 = 5$): gap $2 > (\log 3)^2 - \log 3 \approx +0.108337$.
  - `n = 2` ($p_2 = 5, p_3 = 7$): gap $2 > (\log 5)^2 - \log 5 \approx +0.980852$.
  - `n = 3` ($p_3 = 7, p_4 = 11$): gap $4 > (\log 7)^2 - \log 7 \approx +1.840656$.
- **Razor-Thin `n = 5` ($p_5 = 13, p_6 = 17$, gap `4`):**
  - $(\log 13)^2 - \log 13 = 4.01401584885\ldots$, margin $+0.01401584885\ldots \in (1401/100000, 1402/100000)$.
  - Kourbatov's `- 1` strengthening fails at `n = 5` ($3.014015\ldots < 4$) and `n = 8` ($p_8 = 23$, gap $6 > 5.695836\ldots$), and holds from `n = 9` ($p_9 = 29$) onward.
- **Pure Firoozbakht Envelope Crossover ($f_n = p_n(p_n^{1/(n+1)} - 1)$ vs $\ell_n = (\log p_n)^2 - \log p_n$):**
  - $4 \le n \le 400$ ($11 \le p_n \le 2749$): $f_n > \ell_n$ for all $397$ primes (pure root-envelope without PNT fails!).
  - $401 \le n \le 1410$ ($2753 \le p_n \le 11779$): intermittent zone ($714$ passes, $296$ failures; first pass $n = 401, p = 2753$; last failure $n = 1410, p = 11779$).
  - $n \ge 1411$ ($p_n \ge 11783$, 1-indexed $k \ge 1412$): $f_n < \ell_n$ permanently ($590/590$ verified through $n = 2000$).
- **Dusart Consecutive-Prime Threshold (`R3`):** $(p_{n+1}-1)/(\log(p_{n+1}-1)-1) \le n+1$ fails last at $n = 709$ ($p_{709} = 5387, p_{710} = 5393$) and holds for all $n \ge 710$ ($p_n \ge 5393$).
- **Synthetic Non-Prime Firoozbakht Counterexample (`NC-7`):** $q_n = 3^{n+1} + 1$ satisfies $(q_{n+1})^{n+1} < (q_n)^{n+2}$ for all $n \ge 0$, yet at $n = 4$ has $q_5 - q_4 = 486 > (\log 244)^2 - \log 244 < 30$, proving PNT density with leading constant $1$ is indispensable.

## 3. Verdict Separation

| Dimension | Verdict | Scope & Justification |
| :--- | :--- | :--- |
| **Mathematical Truth Verdict** | `KNOWN_THEOREM_TRUE` | True mathematical theorem (Sinha 2010 `arXiv:1010.1399`; Kourbatov 2015 `arXiv:1506.03042v4` Theorem 1 + finite prime checks for $n \in \{4..8\}$). |
| **Exact-Rational Computational Audit** | `VERIFIED_EXACT_DUAL_ORACLE` | `verify_firoozbakht_consequence.py`: `12,394` exact `int`/`Fraction` checks (`0` `assert`, `0` floats), `8/8` negative controls rejected, byte-identical under `python3 -B` and `python3 -B -O`. |
| **Zero-Mathlib Lean 4 Algebraic & Padé Core** | `KERNEL_VERIFIED_INIT_ONLY` | `FiroozbakhtSinhaCore.lean`: `34` theorems compiled under Lean `v4.36.0` (`exit 0`), replayed from scratch by `leanchecker --fresh` (`exit 0`) and `leanchecker-paranoid --fresh` (`exit 0`), axioms strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`. |
| **Left-to-Solve Top-Level `proofs/` Closure** | `OPEN_ANALYTIC_PNT_CAMPAIGN` | Top-level `proofs/Firoozbakht.firoozbakht_conjecture_consequence.lean` and all 11 open leaf `H`s on `open-math-agents` `main` require unformalized explicit unconditional PNT / Turing–Lehman / Gabcke RS2 / `32,672,085` RS sign certificates; per `user:math-conjecture-audit`, no uncompilable or `sorry`-bearing `proofs/` file is fabricated. |
| **Left-to-Solve Collision-Free `reductions/` Submission** | `LINT_VERIFIED_COLLISION_FREE` | Authored 4 collision-free frontier reductions (`R3.H1.R1.H1.R1`, `R3.H1.R1.H2.R1`, `R3.H1.R1.H3.R1`, `R3.H1.R2.H3.R1`) unbundling finite rational sign certificates (`LOW`, `TAIL`, `PBLK_LOW`) from analytic bounds (`EXPLICIT_DUSART`, `RS1`, `RS2`, `TURTH`) with pure definitional `And.intro` proof terms; all 4 pass official `tools/lint.py` (`exit 0`, `"ok": true`) and token-exact parent-conjunct verification (`4/4` `True`), though full `v4.33.1` + `Mathlib` `.olean` compilation is deferred to CI because this VM lacks disk for a Mathlib `.olean` cache. |
