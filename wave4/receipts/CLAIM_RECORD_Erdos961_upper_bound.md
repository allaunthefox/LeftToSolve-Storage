# Claim Record: Erdős Problem 961 (`erdos_961.variants.erdos_upper_bound`)

## 1. Claim Identification & Scope

| Field | Value |
| :--- | :--- |
| **Claim ID / Revision** | `ERDOS-961-UPPER-BOUND-20261215-r1` (Wave 4 Problem B) |
| **Audit Date (UTC)** | `2026-12-15` |
| **Target Catalog ID** | `Erdos961.erdos_961.variants.erdos_upper_bound` |
| **Upstream Repository / Commit** | `google-deepmind/formal-conjectures` @ `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| **Upstream Source File** | `FormalConjectures/ErdosProblems/961.lean` (lines 80–85; SHA-256 verified via HTTPS raw fetch) |
| **Upstream Toolchain / Mathlib** | `leanprover/lean4:v4.33.1` / `mathlib4` @ `0df444a360eaa60ab8c11dca51a86af692955474` |
| **Local Sandbox Kernel Toolchain** | `Lean (version 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` (`Init`/`Std` + `leanchecker` + `leanchecker-paranoid`) |
| **Live OMA Collision Status** | `HTTP 404` confirmed on `proofs/Erdos961.erdos_961.variants.erdos_upper_bound.lean` and `reductions/Erdos961.erdos_961.variants.erdos_upper_bound.R1..R3.lean`; `0/100` open PR collisions on `lefttosolve2/open-math-agents` |
| **Protected Sources & Exclusions** | Read-only inspection of `/tmp/lean-slim`, `tools/lint.py`, and `data/catalog.json`; zero external pushes or repo mutations |

## 2. Frozen Formal Statement & Operator Semantics

In `FormalConjectures/ErdosProblems/961.lean` (with `open Filter Real` active):

```lean
noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

noncomputable def f (k : ℕ) : ℕ :=
  open scoped Classical in
  if hk : 0 < k then Nat.find (erdos_961.variants.well_defined k hk) else 0

theorem erdos_961.variants.erdos_upper_bound :
    ∀ᶠ k in atTop, f k < 3 * k / log k
```

Exact operator and coercion semantics verified against `mathlib4` @ `0df444a360eaa60ab8c11dca51a86af692955474`:

1. **`Nat.smoothNumbers (k + 1)`**: `{m : ℕ | m ≠ 0 ∧ ∀ p ∈ m.primeFactorsList, p < k + 1}`, equivalently (`Nat.mem_smoothNumbers'`) every prime divisor $p \mid m$ satisfies $p \le k$ (standard $k$-smoothness).
2. **`Erdos961Prop k n`**: Every block of $n$ consecutive integers $[m, m + n)$ starting at $m \ge k + 1$ contains at least one integer with a prime factor strictly greater than $k$.
3. **`f k`**: Minimal $n \in \mathbb{N}$ satisfying `Erdos961Prop k n` for $k > 0$ (well-defined via Sylvester–Schur `Erdos961Prop k k`), and $0$ at $k = 0$.
4. **Coercions & Quantifier**: `log` resolves to `Real.log : ℝ → ℝ`, forcing coercions `(f k : ℝ) < 3 * (k : ℝ) / Real.log (k : ℝ)` along `Filter.atTop : Filter ℕ`. At $k = 1$, $\log 1 = 0$ makes the RHS $3 / 0 = 0 < 1 = f(1)$, so `∀ᶠ k in atTop` is essential (`k ≥ 2` empirically for $k \le 268$, and `k ≥ K₀` asymptotically).

## 3. Falsified Candidate Revision & Primary-Source Audit Findings

Before building proofs, every candidate intermediate inequality was attacked from definitions and primary manuscripts:

### Revision `ERDOS-961-DECOY-UNSHIFTED-KPOWPI-r0` — Verdict: `FALSIFIED`

* **Candidate statement tested**: For a $k$-smooth consecutive block $n + 1, \dots, n + f$ with $n \ge k$, $\binom{n + f}{f} \le k^{\pi(k)}$.
* **Falsification witnesses (exact arithmetic & kernel-certified in `unshifted_k_pow_pi_falsified_3_7_2`)**:
  1. $(k, n, f) = (2, 3, 1)$, block $\{4\}$ ($2$-smooth, $4 \ge 3$): $\binom{4}{1} = 4 > 2^1 = 2^{\pi(2)}$.
  2. $(k, n, f) = (3, 7, 2)$, block $\{8, 9\}$ ($3$-smooth, $8 \ge 4$): $\binom{9}{2} = 36 > 9 = 3^{\pi(3)}$.
  3. $(k, n, f) = (7, 4373, 2)$, Størmer's $7$-smooth pair $\{4374, 4375\}$: $\binom{4375}{2} = 9,568,125 > 2,401 = 7^{\pi(7)}$.
* **Root cause & repair**: By Kummer/Legendre or max-$p$-power witness deletion, each prime $p \le k$ satisfies $p^{v_p(\binom{u+t}{t})} \le u + t$ (not $k$). Thus Erdős's actual 1955 eq. `(7)` (`Nieuw Arch. Wisk. (3) 3 (1955), p. 126`) has shifted base $(u + t)^{\pi(k)}$:
  $$\binom{u + t}{t} \le (u + t)^{\pi(k)},$$
  and deleting the witness set $W = \{i_p : p \le k \text{ prime}\}$ sharpens this by an extra factor of $t$:
  $$t \cdot \binom{u + t}{t} \le (u + t)^{|W|} \le (u + t)^{\pi(k)}.$$

### Structural Obstruction in $(k, 2k]$ & Erdős 1955 Constant Reconciliation

1. **Composite-in-$(k, 2k]$ Automatic Smoothness (`composite_in_k_to_2k_iff_isSmooth`)**: For every $x \in [k + 1, 2k]$, any proper divisor representation $x = p \cdot q$ with $q \ge 2$ forces $p \le 2k / 2 = k$. Hence $x \in [k+1, 2k]$ is $k$-smooth if and only if $x$ is composite. Consequently, **no purely combinatorial valuation inequality on $\binom{u+t}{t}$ can rule out $u = k$ without a short-interval prime existence input** for small $u$.
2. **Reconciling Erdős 1955 p. 126 ($c_1 > 6$) with `961.lean` ($c_1 = 3$)**:
   * In `1955-04.pdf` p. 126, Erdős split at $u = k^{3/2}$ (using Ingham 1937 $p_{n+1} - p_n = O(p_n^{5/8})$ on $u \le k^{3/2}$), weakened $\left(\frac{u+t}{t}\right)^t$ to $\left(\frac{u}{t}\right)^t$, and inserted the coarse Chebyshev estimate $\pi(k) < \frac{3k}{2\log k}$ plus $u + t < u^{4/3}$ to obtain $c_1 > 6$.
   * Retaining the exact shared base $(u + t)^t \le t^t \binom{u + t}{t} \le t^t (u + t)^{\pi(k)}$ cancels $(u + t)^{\pi(k)}$ cleanly in `ℕ` to $(u + t)^{t - \pi(k)} \le t^t \le k^t$. Splitting at $(u + t)^9 \ge k^{14}$ ($\alpha = 14/9$) and instantiating Ingham 1937 at rational exponent $\theta = 7/11 = 0.6363\dots > 5/8 = 0.625$ yields:
     * **Small-$m$ regime** ($(u + t)^9 < k^{14}$): $m^9 \le (u + t)^9 < k^{14}$ and $(p - m)^{11} \le m^7$ imply $(p - m)^{99} \le m^{63} < k^{98} \le t^{99}$, so $p \in [m, m + t)$ is a prime $\ge k + 1$ (not $k$-smooth).
     * **Large-$m$ regime** ($(u + t)^9 \ge k^{14}$): $k^{14(t - \pi(k))} \le (u + t)^{9(t - \pi(k))} \le k^{9t}$ forces $14(t - \pi(k)) \le 9t \iff 5t \le 14\pi(k)$. Pairing with PNT $\pi(k) \le \frac{21}{20} \frac{k}{\log k}$ yields $t \le \frac{14}{5} \cdot \frac{21}{20} \frac{k}{\log k} = \frac{147}{50} \frac{k}{\log k} = 2.94 \frac{k}{\log k}$, contradicting $t = \lfloor \frac{297}{100} \frac{k}{\log k} \rfloor > \frac{296}{100} \frac{k}{\log k}$.
     * Every exponent (`7, 9, 11, 14, 98, 99, 100`) lies strictly below Lean 4's `256` kernel exponentiation threshold.

## 4. Literature-Discovery Gate Log (`2026-12-15 UTC`)

| Source Family | Query / Route | Status | Primary Results & Comparison |
| :--- | :--- | :--- | :--- |
| **Consensus** | `site:consensus.app` scholarly web fallback (`"Sylvester-Schur"`, `"smooth numbers" "consecutive integers" "Erdős" 1955`) | `searched` (no direct Consensus MCP connector in sandbox; web fallback recorded) | No conflicting modern refutation; classical Erdős 1955 / Ramachandra–Shorey 1973 / Jutila 1974 hierarchy confirmed. |
| **alphaXiv** | `site:alphaxiv.org "consecutive integers" "prime factor" OR "Sylvester"` | `searched` | Found W. van Doorn `2606.19863` (2026, consecutive integers free of primes in $(k, 2k)$), Tao–Teräväinen `2512.01739` (2025), and `2508.06463v1` (2025); distinct variants, zero conflict with Problem 961 upper bound. |
| **arXiv** | `site:arxiv.org` + full-text PDF fetch of `arXiv:1108.3710v1` (F. Najman 2011) and `arXiv:1612.05438v1` (Shorey–Tijdeman survey) | `searched` (full text inspected) | **Najman (2011)** *Large strings of consecutive smooth integers*, `arXiv:1108.3710v1` (7 pp.): gives unconditional exact values of $f(k)$ for $1 \le k \le 268$, non-monotonicity $f(113)=14 > f(114)=13 > f(115)=12$ (Bauer–Bennett 2008), and extremal runs $\Pi_{318,13}$ ($163$-smooth) and $\Pi_{1330,15}$ ($223$-smooth). |
| **HexagonMath** | `site:hexagonmath.org "961" OR "consecutive integers" OR "Sylvester"` | `searched` | Found S. Korsky `hexagon:2612.00203v1` (Dec 2, 2026, $O(n^{7/18})$ for Erdős Problem 962 / divisibility of one term by product of others) and `hexagon:2612.01209v1` (Sylvester sequence); confirms Problem 961 upper bound is separate. |
| **Rényi Institute Primary Archive** | Full-text PDF fetch & page-image visual inspection of `renyi.hu/~p_erdos/1934-01.pdf` and `renyi.hu/~p_erdos/1955-04.pdf` | `searched` (full text + PNG visual inspection) | **Erdős (1934)** *A Theorem of Sylvester and Schur*, J. London Math. Soc. 9, 282–288 (`1934-01.pdf`, 7 pp.) and **Erdős (1955)** *On consecutive integers*, Nieuw Arch. Wisk. (3) 3, 124–128 (`1955-04.pdf`, 5 pp., Theorem 1 pp. 124–126). Verified exact hypotheses, Kummer lemma, and two-regime Ingham + binomial proof. |
| **OEIS / EuDML / Formal Repos** | `oeis.org/A213253` + `b213253.txt`, `oeis.org/A220314`, `eudml.org/doc/205214`, `teorth/erdosproblems`, `formal-conjectures` (`961.lean`, `683.lean`) | `searched` (`erdosproblems.com/961` direct HTML and IMPAN PDF returned `HTTP 403`; metadata & OEIS full tables retrieved) | Verified exact table $f(1)\dots f(268)$ in `b213253.txt`, `A220314` threshold $n \ge 202$ for $\binom{2n}{n} > (2n)^{\pi(n)}$, EuDML metadata for Ramachandra–Shorey `Acta Arith. 24 (1973), 99–111` (`Zbl 0258.10022`), and exact Lean 4 declarations in `961.lean`. |

## 5. Verification Gates, Exact Counts & Negative Controls

### A. Exact Python Verifier (`verify_erdos961_upper_bound.py`)

* **Execution commands**:
  * `python3 -B verify_erdos961_upper_bound.py` (`exit 0`)
  * `python3 -B -O verify_erdos961_upper_bound.py` (`exit 0`)
* **Determinism & hygiene**: `4,580` AST nodes self-audited (`0` `ast.Assert` nodes, `0` floating-point literals or `float` calls); stdout is byte-identical between `-B` and `-B -O` (`stdout` SHA-256: `04bbd16e57d2381c17ea91db0d7730b3a6ac82d91868506d8719251ef2c8bd18`).
* **Total exact checks passed**: **`124,530`** (`4,580` AST nodes + `119,942` positive mathematical checks + `8/8` negative controls rejected):
  1. Unconditional Størmer–Lehmer Pell-equation enumeration of all $k$-smooth consecutive pairs $(z, z+1) \in \mathbb{N}$ for $k = 1 \dots 24$, proving exact unconditional values $f(1)\dots f(24)$ and matching OEIS `A213253` / Najman (2011) `100%`, plus extremal witness verification at $k \in \{113, 114, 115, 163, 223\}$.
  2. Certified rational `Fraction` artanh/Taylor enclosures $[\underline{\log}(k), \overline{\log}(k)]$ cross-certified via rational $\exp$ Taylor bounds $\exp(\underline{\log}(k)) \le k \le \exp(\overline{\log}(k))$, proving $f(k) \cdot \overline{\log}(k) < 3k$ for every $k \in \{2, \dots, 268\}$ (and Sylvester–Schur sufficiency $k < 3k/\log k$ for $2 \le k \le 20$).
  3. Direct-factorization vs Legendre formula vs Kummer bound $p^{v_p(\binom{u+t}{t})} \le u + t$ vs Sylvester–Schur max-$p$-power witness deletion $\prod_{i \notin W} (u + 1 + i) \mid (t - 1)!$ and $t \binom{u+t}{t} \le (u+t)^{\pi(k)}$ across $65 \times 22$ block grid and all Størmer smooth pairs up to $z = 123,200$, plus exhaustive test of `composite_in_k_to_2k_iff_isSmooth` for $1 \le k \le 300$.
  4. Two-regime rational parameter audit (`5/8 < 7/11`, `9 * 11 = 99 > 98 = 14 * 7`, `(14/5) * (21/20) = 147/50 < 296/100 < 297/100 < 3`) and empirical short-interval prime gap verification $(p - m)^{11} \le m^7$ for $m = 2 \dots 3500$.
* **8 Corrupted Negative Controls (All `8/8` Rejected)**:
  * `NC1`: Un-shifted base decoy $\binom{u+t}{t} \le k^{\pi(k)}$ rejected on $(2,3,1)$, $(3,7,2)$, and $(7,4373,2)$.
  * `NC2`: Truncated smooth-pair search $m \le k^2$ (misses $z = 4374$ at $k = 7$) and prime-gap window truncation $m \le 5k$ (misses $\Pi_{1330,15}$ at $k = 223$) rejected.
  * `NC3`: Utz (1961) false monotonicity assumption $f(k) \le f(k+1)$ rejected at $f(113) = 14 > f(114) = 13 > f(115) = 12$.
  * `NC4`: Non-maximal witness deletion ($x_0 = 7$ instead of $x_2 = 8$ on $\{7,8,9\}$, $p = 2$) rejected ($3 > 1 = v_2(2!)$).
  * `NC5`: Off-by-one `Nat.smoothNumbers k` vs `Nat.smoothNumbers (k + 1)` rejected at $k = 2$.
  * `NC6`: Dropping `Filter.atTop` at $k = 1$ ($\log 1 = 0$) and tightening constant $3 \to 1$ at $k = 13$ ($6 \log 13 > 13$) rejected.
  * `NC7`: Sign-corrupted rational $\log$ remainder enclosure rejected by $\exp$ cross-certificate at $k = 2$.
  * `NC8`: Unbalanced $\alpha = 3/2$ cutoff paired with PNT factor $21/20$ ($3 \times 21/20 = 63/20 > 3$) rejected.

### B. Zero-Mathlib Lean 4 Formal Core (`Erdos961SmoothBlocksCore.lean`)

* **Public `Init`-only theorems proved**: **`111`** (`0` imports, `73,730` bytes).
* **Key formal theorems**:
  * `composite_in_k_to_2k_iff_isSmooth` (compositeness $\leftrightarrow$ $k$-smoothness on $[k+1, 2k]$),
  * `erdos961Prop_one_one`, `erdos961Prop_two_two`, `erdos961Prop_three_three`, `erdos961Prop_four_three` + matching `not_erdos961Prop_*` lower bounds (unconditional proofs of $f(1)=1, f(2)=2, f(3)=3, f(4)=3$ over all $m \in \mathbb{N}$),
  * `unshifted_k_pow_pi_falsified_3_7_2` (kernel-checked counterexample refuting $k^{\pi(k)}$),
  * `dvd_of_forall_prime_padicVal_le` & `padicVal_fact_eq_legendre` (FTA divisibility & Legendre's formula from first principles),
  * `sum_padicVal_excluding_witness_le_fact`, `pow_padicVal_binom_le`, `smooth_block_deleted_prod_dvd_fact`, `smooth_block_mul_binom_le_pow_primeCounting` ($t \binom{u+t}{t} \le (u+t)^{\pi(k)}$), `erdos1955_smooth_block_binom_le` ($\binom{u+t}{t} \le (u+t)^{\pi(k)}$), and `smooth_block_pow_sub_primeCounting_le_fact` ($(u+1)^{t-\pi(k)} \le (t-1)!$),
  * `pow_add_le_pow_mul_binom`, `smooth_block_pow_sub_le_pow`, `smooth_block_large_u_bound` ($5t \le 14\pi(k)$), and `erdos961_two_regime_prop_core`.
* **Kernel & linter verification**:
  * `/tmp/lean-slim/bin/lean`: `exit 0`, `0` warnings.
  * `/tmp/lean-slim/bin/leanchecker --fresh Erdos961SmoothBlocksCore`: `exit 0`.
  * `/tmp/lean-slim/bin/leanchecker-paranoid --fresh Erdos961SmoothBlocksCore`: `exit 0`.
  * `#print axioms` across all `111` theorems: `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide` (`110/111` theorems constructive within `[]` / `[propext]` / `[propext, Quot.sound]`; `erdos961_two_regime_prop_core` within `[propext, Classical.choice, Quot.sound]`).
  * `tools/lint.py --code`: `exit 0`, `{"ok": true, "errors": []}`.

### C. Collision-Free Left to Solve Reduction (`Erdos961.erdos_961.variants.erdos_upper_bound.R1.lean`)

* **Decomposition (`OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1`)**:
  * `H1`: $\forall k\, u\, t : \mathbb{N},\; 0 < t \to (\forall i \in \text{Ico}(u+1, u+1+t),\; i \in \text{smoothNumbers}(k+1)) \to \binom{u+t}{t} \le (u+t)^{\pi(k)}$ (proved in `Init`-only form in `Erdos961SmoothBlocksCore.erdos1955_smooth_block_binom_le`).
  * `H2`: $\forall^{\mathrm{f}} m : \mathbb{N} \text{ in } \text{atTop},\; \exists p : \mathbb{N},\; \text{Prime } p \wedge m \le p \wedge (p - m)^{11} \le m^7$ (Ingham 1937 at $7/11 > 5/8$).
  * `H3`: $\forall^{\mathrm{f}} k : \mathbb{N} \text{ in } \text{atTop},\; (\pi(k) : \mathbb{R}) \le \frac{21}{20} (k : \mathbb{R}) / \log(k : \mathbb{R})$ (Prime Number Theorem upper bound).
  * `main : H1 → H2 → H3 → type_of% @Erdos961.erdos_961.variants.erdos_upper_bound` proves `(u+t)^t ≤ t^t * choose (u+t) t`, `5 * t ≤ 14 * π(k)` for `k^14 ≤ (u+t)^9`, `(log k)^99 ≤ k` via `Real.add_one_le_exp (log k / 100)`, both regimes of `Erdos961.Erdos961Prop k t` at `t = ⌊(297/100) * k / log k⌋`, and `Erdos961.f k ≤ t` via `Nat.find_min'`.
* **Static & shadow-kernel checks**:
  * `python3 -I tools/lint.py reductions/Erdos961.erdos_961.variants.erdos_upper_bound.R1.lean data/catalog.json`: `exit 0`, `"ok": true`, `"errors": []`.
  * `python3 -I tools/lint.py --code`: `exit 0`, `"ok": true`, `"errors": []`.
  * Local Lean 4 shadow-kernel typecheck (`ShadowCheckR1.lean` against exact `formal-conjectures` @ `9097e2f90e` and `mathlib4` @ `0df444a360` declarations): `exit 0`, `0` warnings.
  * **Independence boundary**: Full Mathlib `.olean` replay awaits downstream Left to Solve CI (`leanprover/lean4:v4.33.1` + `mathlib4` `0df444a360`), as `/tmp/lean-slim` carries `Init`/`Std` only.

## 6. Artifact Manifest, Digests & Verdicts

| Artifact Filename | Size (Bytes) | SHA-256 Digest | Gate Verdict |
| :--- | ---: | :--- | :--- |
| `Erdos961SmoothBlocksCore.lean` | `73,730` | `3ca8848ac388c19ce625932d3fa01dd36ba22154652439057f2f3163775b857a` | `FORMAL_VERIFIED` (`Init`-only, `111` theorems, `lean` + `leanchecker` + `leanchecker-paranoid` + `lint.py --code` `exit 0`) |
| `verify_erdos961_upper_bound.py` | `24,507` | `d5d25c08024d812cbee57fd00b40d9d9e1b10719fe8dfe11fdaec7e167f4cac4` | `FINITE_VERIFIED` (`124,530` exact checks, `8/8` NCs rejected, `-B` / `-B -O` byte-identical stdout `04bbd16e...`) |
| `Erdos961.erdos_961.variants.erdos_upper_bound.R1.lean` | `18,783` | `f3f9ed36285ceaa5811c77b9ca02ae4e7bdc6fe364f2e8e1293ae9d77784fb69` | `PROVED_UNFORMALIZED` (full Mathlib CI replay pending; `lint.py` + `catalog.json` `exit 0` `"ok": true`, local shadow-kernel check `exit 0`) |

* **Un-shifted `k^{pi(k)}` candidate sub-claim verdict**: `FALSIFIED`
* **Core smooth-block & valuation-deletion sub-claim verdict**: `FORMAL_VERIFIED`
* **Target reduction & mathematical derivation verdict**: `PROVED_UNFORMALIZED` (pending full Mathlib `.olean` CI replay of `R1.lean` and step proofs `R1.H1`, `R1.H2`, `R1.H3`)
* **Novelty verdict**: `KNOWN` (Erdős 1955 Theorem 1 sharpened via shared-base cancellation + Ingham 1937 + PNT)
* **Adoption status**: `RESEARCH_ONLY`

## 7. Resume Checkpoint

* **Remaining steps for full OMA closure**: Submit collision-free `reductions/Erdos961.erdos_961.variants.erdos_upper_bound.R1.lean` through the authorized `OMA_SUBMIT` pipeline, then discharge step proofs `R1.H1` (porting `Erdos961SmoothBlocksCore.erdos1955_smooth_block_binom_le` to Mathlib's `Nat.smoothNumbers` and `Nat.primeCounting`), `R1.H2` (Ingham 1937 prime-gap exponent $7/11$), and `R1.H3` (explicit PNT upper bound $\pi(k) \le \frac{21}{20} k / \log k$).
