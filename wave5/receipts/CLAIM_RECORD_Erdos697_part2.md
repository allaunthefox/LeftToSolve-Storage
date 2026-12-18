# Claim Record: Erdős Problem 697 Part (ii) — Hall (1992) Supercritical Multiples Density Threshold

## 1. Claim Identity and Scope

- **Claim ID / Revision:** `LTS-W5-C-ERDOS697-PART2` (`r1`, superseding falsified naive prime-only decoy `r0-decoy`; sibling to Wave 4 Problem A `LTS-W4-A-ERDOS697-DELTA-LT`)
- **Audit Date (UTC):** `2026-12-15`
- **Target Problem ID:** `Erdos697.erdos_697.parts.ii` (`FormalConjectures/ErdosProblems/697.lean`, line 64)
- **Upstream Baseline:** `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`)
- **Live OMA Status & Zero-Collision Check (`2026-12-15`):**
  - `proofs/Erdos697.density_exists.lean`: `HTTP 200` (`2,009` B, SHA-256 `1bb06535f69961658570110206930858a5966ba161175361f212fb812f69d6cd`) — **SOLVED on `lefttosolve2/open-math-agents` `main`** via `⌈Real.exp ((m : ℝ) ^ α)⌉₊.factorial` periodicity (`Nat.count_add'`, `tendsto_nat_floor_mul_div_atTop`, `tendsto_mod_div_atTop_nhds_zero_nat`).
  - `proofs/Erdos697.erdos_697.parts.ii.lean`: `HTTP 404` (verified zero collision).
  - `reductions/Erdos697.erdos_697.parts.ii.R1.lean`: `HTTP 404` (verified zero collision).
- **Protected Sources & CI Safeguard (`HOLD_LIVE_OMA_REDUCTION_PR`):**
  - Although `proofs/Erdos697.density_exists.lean` is merged on `open-math-agents` `main`, `tools/check.sh` compiles submissions against a fresh checkout of `google-deepmind/formal-conjectures` at pinned `upstreamCommit = 9097e2f90e66d2f6244209cb1c07f7120d17ec53`, where `Erdos697.density_exists` still carries `by sorry` and `Erdos697.δ m α := (Erdos697.density_exists m α).choose`.
  - Because `Erdos697.erdos_697.parts.ii` is absent from `data/placeholders.json` (and `tools/lint.py` only emits `skipAxiomsOf` for `ftype == "proof"`), `#print axioms` on any declaration whose type references `Erdos697.δ` still traverses `Erdos697.density_exists` and reports `sorryAx` under `tools/check.sh`.
  - Accordingly, `reductions/Erdos697.erdos_697.parts.ii.R1.lean` is constructed with **100% $\delta$-free hypotheses** `H1`, `H2`, `H3` (each step type carries `0` `sorryAx` dependencies) and is marked **`HOLD_LIVE_OMA_REDUCTION_PR`** (stage in `allaunthefox/LeftToSolve-Storage` until `formal-conjectures` merges `Erdos697.density_exists` and OMA bumps `upstreamCommit`).

## 2. Frozen Statement and Definitions

In `FormalConjectures/ErdosProblems/697.lean` (`2,508` B, SHA-256 `f92ddcaa48b46f8e97b92e4fece910aac632d806a6acab72dc5fd6f79176ac97`):

```lean
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ

noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / log (2 : ℝ) < α) :
    Tendsto (δ · α) atTop (𝓝 1)
```

- **Operators and Conventions (`FormalConjecturesForMathlib/Data/Set/Density.lean`):**
  - `Set.partialDensity S A b := ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard` (on `ℕ` with default `A = Set.univ`, `((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ)`).
  - `Set.HasDensity S d := Filter.Tendsto (fun b => S.partialDensity Set.univ b) Filter.atTop (𝓝 d)`.
  - `d ≡ 1 [MOD m]` is `Nat.ModEq m d 1` (`d % m = 1 % m`).
  - `(d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α))` enforces strict endpoints $1 < d < \exp(m^\alpha)$, excluding the trivial divisor $d = 1$.
  - Quantifier order: for each fixed $(m, \alpha)$, $\delta(m, \alpha)$ is the $X \to \infty$ natural density of the finite-period set of multiples $A(m, \alpha)$; then $m \to \infty$ at fixed $\alpha > 1 / \log 2$.

## 3. Preserved Falsified Decoy (`r0-decoy`) vs. True Mathematical Mechanism (`r1`)

### 3.1 Falsified Revision `r0-decoy` (`FALSIFIED`)

- **Candidate Decoy Claim:** For $\alpha > 1 / \log 2$, the prime divisors $P_1(m, \alpha) = \{p \text{ prime} : 1 < p < \exp(m^\alpha),\; p \equiv 1 \pmod m\}$ have diverging reciprocal sum as $m \to \infty$, so Turán-Kubilius Chebyshev variance concentration on $\omega_{P_1}(n)$ forces $\delta(m, \alpha) \to 1$.
- **Exact Disproof (Asymptotic + Finite Kernel Witnesses):**
  1. By Mertens' theorem in arithmetic progressions, $\log\log(\exp(m^\alpha)) = \alpha \log m$, so
     $$\sum_{\substack{p < \exp(m^\alpha) \\ p \equiv 1 \pmod m}} \frac{1}{p} = \frac{\alpha \log m}{\varphi(m)} + O\left(\frac{1}{\varphi(m)}\right) \longrightarrow 0 \quad \text{as } m \to \infty$$
     for **every** fixed $\alpha > 0$ (since $\varphi(m) \gg m / \log\log m \gg \log m$). By the union bound (`union_multiples_upper`), the prime-only multiples density $\delta_{\mathrm{prime}}(m, \alpha)$ tends to $0$, never $1$.
  2. Kernel-certified finite witnesses in `Erdos697HallSupercriticalCore.lean`:
     - At $m = 3, B = 7$ (`decoy_m3_B7_prime_zero`, `decoy_m3_B7_full_pos`): $\delta_{\mathrm{prime}} = 0/12 = 0$, whereas composite $d = 4 = 2 \cdot 2 \equiv 1 \pmod 3$ gives $\delta = 3/12 = 1/4 > 0$.
     - At $m = 3, B = 11$ over exact period $L = 140 = \operatorname{lcm}(4, 7, 10)$ (`decoy_m3_B11_prime_count`, `decoy_m3_B11_full_count`, `decoy_m3_B11_exact_ratio`): prime-only $\{7\}$ gives $20/140 = 1/7$, whereas composite subset products $\{4, 7, 10\}$ give $56/140 = 2/5 = \frac{14}{5} \cdot \frac{1}{7}$.
     - At supercritical $\alpha = 3/2 > 1/\log 2, m = 3$ ($d_{\max} = 180$, `verify_erdos697_part2_hall.py` Track 3): $\delta_{\mathrm{prime}}(3, 3/2) \approx 0.38965$ vs. $\delta(3, 3/2) \approx 0.63374$, and at $m = 397, X = 200{,}000$, $\sum_{p \le X, p \equiv 1 (397)} 1/p < 1/50$.

### 3.2 True Proof Derivation (`r1`: Hall 1992 + Erdős–Rényi 1965 + Turán–CRT)

Fix $\alpha > \frac{1}{\log 2}$ and set $\Delta := \alpha - \frac{1}{\log 2} > 0$, $\alpha_2 := \frac{1}{\log 2} + \frac{2\Delta}{3} < \alpha$, $\varepsilon_0 := \frac{\Delta}{9} > 0$, $\mu_0 := \alpha_2 - \varepsilon_0 = \frac{1}{\log 2} + \frac{5\Delta}{9}$, and $\eta_0 := (\mu_0 - \varepsilon_0)\log 2 - 1 = \frac{4\Delta \log 2}{9} > 0$.

1. **Prime Window Inside Unconditional Siegel–Walfisz Range:**
   For $m \ge 2$, let $y_m := \exp(m^{\varepsilon_0})$, $z_m := \exp(m^{\alpha_2})$, and $\mathcal{P}_m := \{p \text{ prime} : y_m < p \le z_m\}$.
   - For large $m$, $y_m > m$, so every $p \in \mathcal{P}_m$ satisfies $\gcd(p, m) = 1$, i.e., $p \bmod m \in G_m := (\mathbb{Z}/m\mathbb{Z})^\times$ ($N := |G_m| = \varphi(m)$).
   - For every $x \in [y_m, z_m]$, $\log x \ge m^{\varepsilon_0}$, hence $m \le (\log x)^{1/\varepsilon_0}$. Unconditional Siegel–Walfisz with fixed exponent $A = 1/\varepsilon_0$ applies on the **entire** interval $[y_m, z_m]$ without any Siegel-zero exceptional-character split, giving for every $g \in G_m$:
     $$u_g := \sum_{\substack{p \in \mathcal{P}_m \\ p \equiv g \pmod m}} \frac{1}{p - 1} = \frac{\mu_0 \log m}{\varphi(m)} + O_{\varepsilon_0}\!\left(\exp(-c m^{\varepsilon_0 / 2})\right).$$
2. **Exact CRT Product Measure on $\mathbb{Z}/L_m\mathbb{Z}$:**
   Let $L_m := \prod_{p \in \mathcal{P}_m} p$. By the Chinese Remainder Theorem, under the uniform measure $\mathbb{P}_m$ on $\{0, 1, \dots, L_m - 1\}$, the divisibility indicators $\{\mathbf{1}_{p \mid r}\}_{p \in \mathcal{P}_m}$ are **algebraically independent** Bernoulli$(1/p)$ random variables, and each subset $T = \{p \in \mathcal{P}_m : p \mid r\}$ has exact weight $\Pi_0 \prod_{p \in T} \frac{1}{p - 1}$ where $\Pi_0 = \prod_{p \in \mathcal{P}_m} (1 - 1/p)$.
3. **Erdős–Rényi (1965) Pairwise Independence & One-Step Paley–Zygmund Bound (`H1`):**
   On any finite group $G$ of order $N \ge 1$ and tuple length $k \ge 1$, let $P_e(a) = \prod_{i : e_i = 1} a_i$ for $e \in \{0, 1\}^k \setminus \{0\}$ and $R_b(a) = \#\{e \ne 0 : P_e(a) = b\}$.
   - **Single-mask uniformity (`erdos_renyi_single_mask_count`):** For every $e \ne 0$ and $b \in G$, $\#\{a \in G^k : P_e(a) = b\} = N^{k-1}$, hence $\sum_{a \in G^k} R_b(a) = (2^k - 1) N^{k-1}$ (`erdos_renyi_first_moment`).
   - **Exact pairwise independence (`erdos_renyi_pairwise_independence`):** For any two distinct non-zero masks $e_1 \ne e_2$ and any $b_1, b_2 \in G$, $\#\{a \in G^k : P_{e_1}(a) = b_1 \wedge P_{e_2}(a) = b_2\} = N^{k-2}$, hence $N \sum_{a \in G^k} R_b(a)^2 = (2^k - 1) N^{k-1}(N + 2^k - 2)$ (`erdos_renyi_second_moment`).
   - **Paley–Zygmund concentration (`erdos_renyi_paley_zygmund_good_lower`, `erdos_renyi_h1_good_bound`):** Unlike Erdős (1965) Theorem 1 (which hits **all** $b \in G$ simultaneously and requires two-stage smoothing), hitting the **single** target $b = 1_G \in (\mathbb{Z}/m\mathbb{Z})^\times$ follows in one step from discrete Cauchy–Schwarz (`paley_zygmund_nat`):
     $$\frac{\#\{a \in G^k : R_1(a) > 0\}}{N^k} \ge \frac{2^k - 1}{N + 2^k - 2} \ge 1 - \frac{N}{2^k}.$$
4. **Three-Failure Covering & Divisor Bound (`H2` + `H3`):**
   Let $t_{\min}(m) := \lceil (\mu_0 - \varepsilon_0)\log m \rceil$ and $t_{\max}(m) := \lfloor (\mu_0 + \varepsilon_0)\log m \rfloor$. Every residue $r \in \{0, \dots, L_m - 1\}$ outside:
   - $F_1$: $|S(r)| \notin [t_{\min}(m), t_{\max}(m)]$ ($\mathbb{P}_m(F_1) \le \frac{\mu_m}{(\varepsilon_0 \log m)^2} = O(1 / \log m) \to 0$ by Turán–Chebyshev, `chebyshev_distNat_bound`),
   - $F_2$: $\exists p < q \in S(r),\; p \equiv q \pmod m$ ($\mathbb{P}_m(F_2) \le \frac{1}{2}\sum_{g \in G_m} (\sum_{p \in \mathcal{P}_{m,g}} 1/p)^2 = O((\log m)^2 / \varphi(m)) \to 0$, `countPairMultiples_coprime_exact`, `union_multiples_upper`),
   - $F_3$: $t_{\min}(m) \le |S(r)| \le t_{\max}(m)$, $S(r)$ distinct mod $m$, and no non-empty subset product of $S(r)$ is $\equiv 1 \pmod m$ ($\mathbb{P}_m(F_3) \le (1 + o(1)) \frac{\varphi(m)}{2^{t_{\min}(m)}} \le (1 + o(1)) m^{-\eta_0} \to 0$),
   possesses a non-empty subset $J \subseteq S(r)$ ($1 \le |J| \le t_{\max}(m)$) of **distinct** (hence pairwise coprime) primes dividing $r$, so $d := \prod_{p \in J} p$ divides $r$ (`pairwise_coprime_listProd_dvd`) and every $r + q L_m$, satisfies $d \equiv 1 \pmod m$, and satisfies
   $$1 < y_m < d \le z_m^{t_{\max}(m)} = \exp\!\left(t_{\max}(m) m^{\alpha_2}\right) \le \exp\!\left((\mu_0 + \varepsilon_0)(\log m) m^{\alpha_2}\right) < \exp(m^\alpha)$$
   for all sufficiently large $m$ (since $\alpha_2 < \alpha$). Thus $1 - (\mathbb{P}_m(F_1) + \mathbb{P}_m(F_2) + \mathbb{P}_m(F_3)) \le \delta(m, \alpha) \le 1$, proving $\lim_{m \to \infty} \delta(m, \alpha) = 1$.

## 4. Deliverables, Digests, and Verification Gates

| Artifact | Size (Bytes) | SHA-256 Digest | Verification Gate & Observed Result |
|---|---:|---|---|
| `Erdos697HallSupercriticalCore.lean` | `77,320` | `eadcb0a89bc61120f997dab0f322f662b911ba715617dcb7984d678ac2ba89f9` | `Init`-only Lean `4.36.0` (`89` public + `7` private = `96` theorems): `lean` `exit 0` (`0` warnings), `#print axioms` `0` `sorryAx`/custom/`native_decide` (`12/89` zero-axiom, `77/89` $\subseteq$ `{propext, Classical.choice, Quot.sound}`), `leanchecker --fresh` `exit 0`, `leanchecker-paranoid --fresh` `exit 0` (`214.93s`), `lint.py --code` `exit 0` (`"ok": true`) |
| `verify_erdos697_part2_hall.py` | `35,873` | `fb87f47452cc4666b5eeee6fb1d8de94d44a4054090641146426d9a48f34fdf7` | `12,324` exact checks (`T1: 35`, `T2: 485`, `T3: 17`, `T4: 11,561`, `T5: 218`, `T6_NC: 8`), `8/8` negative controls rejected, `0` `assert` AST nodes/tokens, `0` `float` literals/calls; `python3 -B` & `python3 -B -O` `exit 0`, byte-identical stdout SHA-256 `b1775e14605d333b0edaf7c09a47cfff475d844b56bb112871ca81852ba0ec45` |
| `Erdos697.erdos_697.parts.ii.R1.lean` | `4,669` | `7f0726ceaed52f1c235834a18cc4e03327159d7892cb5ababaab7cb86d0baa9b` | Collision-free 3-step $\delta$-free reduction (`H1 → H2 → H3 → type_of% @Erdos697.erdos_697.parts.ii`): `tools/lint.py` with `data/catalog.json` `exit 0` (`"ok": true`), strict `-DautoImplicit=false -DrelaxedAutoImplicit=false` structure typecheck `exit 0` |

### Adversarial Negative Controls Executed (`8/8` Deterministically Rejected)

1. `NC1_single_prime_turan_kubilius_decoy`: Asserts prime-only divisors $p \equiv 1 \pmod m$ achieve $\delta(m, \alpha)$ (rejected at $m = 3, B = 11$: $\delta_{\mathrm{prime}} = 1/7 \ne 2/5 = \delta_{\mathrm{full}}$).
2. `NC2_empty_subset_mask_included_decoy`: Includes empty mask $e = (0,\dots,0)$ in $R_b(a)$ (rejected at $m = 3, k = 2, b = 2$: sum $6 \ne 2^2 \cdot 2^1 = 8$, and $d = 1 \notin (1, B)$).
3. `NC3_subcritical_alpha_4_5_tendsto_one_decoy`: Claims $\delta(m, \alpha) \to 1$ at subcritical $\alpha = 4/5 < 1/\log 2$ (rejected at $m = 243$: certified upper bound $\delta(243, 4/5) < 82/243 < 1/2$).
4. `NC4_critical_boundary_2k_eq_phi_decoy`: Claims Paley–Zygmund lower bound $(2^k - 1)/(\varphi(m) + 2^k - 2)$ approaches $1$ at critical scale $2^k = \varphi(m)$ (rejected at $N = 2^{10} = 1024$: exact value $1023/2046 = 1/2$, matching de la Bretèche's Gaussian midpoint $\Phi(0) = 1/2$).
5. `NC5_non_unit_monoid_Z_mod_4_decoy`: Applies group first-moment formula $(2^k - 1) M^{k-1}$ to full residue monoid $\mathbb{Z}/4\mathbb{Z}$ instead of unit group $(\mathbb{Z}/4\mathbb{Z})^\times$ (rejected at $k = 2, b = 1$: actual hits $10 \ne 12$).
6. `NC6_corrupted_second_moment_off_by_one_decoy`: Corrupts $(N + 2^k - 2)$ to $(N + 2^k - 1)$ in $N \sum R_1^2$ (rejected at $m = 3, k = 2$: actual $24 \ne 30$).
7. `NC7_inclusive_left_endpoint_d_eq_1_decoy`: Replaces `Set.Ioo 1 B` by `Set.Ico 1 B` allowing $d = 1$ (rejected at $m = 5, \alpha = 4/5$: forces density $1$, violating `erdos_697.variants.delta_lt`).
8. `NC8_repeated_prime_square_divisibility_decoy`: Assumes ordered prime tuples $(p_1, p_2)$ with $p_1 = p_2$ satisfy $p_1 p_2 \mid r$ on squarefree CRT period $L = \prod p$ (rejected at $m = 3, L = 10, r = 2, p = 2$: $2 \mid 2$ and $2^2 = 4 \equiv 1 \pmod 3$, yet $4 \nmid 2$).

## 5. Dated Literature-Discovery Ledger (`2026-12-15 UTC`)

| Source Family | Query / Route | Status | Primary Results & Access Level | Comparison to `Erdos697.erdos_697.parts.ii` |
|---|---|---|---|---|
| **Consensus** | `site:consensus.app` scholarly web fallback (`"sets of multiples"`, `"divisors" "arithmetic progression" Hall`) | `searched` (no direct MCP connector in environment; site-restricted fallback executed) | No indexed Consensus summary page for Hall (1992); underlying primary papers retrieved directly via Crossref, arXiv, and Rényi Institute archive | Coverage gap on Consensus synthesis noted; primary manuscripts inspected directly below |
| **alphaXiv** | `site:alphaxiv.org "sets of multiples" OR "divisors" "arithmetic progression"` | `searched` | `alphaxiv:2209.06900` (Iannucci small divisors in AP), `alphaxiv:2606.14340`, `alphaxiv:2608.18892` (metadata/abstracts) | Disjoint divisor-progression questions; no post-1992 errata or counterexample to Hall (1992) |
| **arXiv** | `site:arxiv.org` + `arxiv.org/e-print/math/0604036` + arXiv Atom API | `searched` (**full LaTeX source inspected**) | W. D. Banks, J. B. Friedlander, F. Luca, *Integers without divisors from a fixed arithmetic progression*, `arXiv:math/0604036v1` (Forum Math. **20**, 2008, DOI `10.1515/forum.2008.045`), full `.tex` (`74,963` chars) | Explicitly cites Hall (1992) `[Ha]`, Erdős–Tenenbaum (1999) `[ET]`, and de la Bretèche (2000) `[B]` giving Gaussian transition $\Phi(z_N)$ at $m = (\log N)^{\log 2} 2^{-z_N \sqrt{\log\log N}}$, confirming $z_N \to +\infty \implies \Phi(z_N) \to 1$ when $\alpha > 1/\log 2$ |
| **HexagonMath** | `site:hexagonmath.org "697" OR "sets of multiples" OR "Hall"` | `searched` | `hexagon:2611.01097v1` (Boran, Nov 26, 2026, Erdős Problem 710 Hall deficiency), `hexagon:2611.01435v1` (Hall polynomials) | Unrelated to Problem 697; zero competing formalizations or modifications |
| **Specialist Sources (Crossref, OpenAlex, Rényi Institute Erdős Archive, Erdős Problems)** | Crossref/OpenAlex DOI `10.1016/0022-314x(92)90096-8`; full PDF extraction from `renyi.hu/~p_erdos` (`1979-21.pdf`, `1965-15.pdf`, `1965-10.pdf`, `1976-40.pdf`); `erdosproblemaday.com/problem/697` | `searched` (**4 foundational primary full-text PDFs + Hall 1992 bibliography inspected**) | 1. P. Erdős, *Astérisque* **61** (1979), 73–82 (`1979-21.pdf`, p. 81: original problem statement for $A(d, \alpha)$). 2. R. R. Hall, *J. Number Theory* **42** (1992), 313–319 (`DOI: 10.1016/0022-314x(92)90096-8`, metadata + full 9-item bibliography + theorem summary in `arXiv:math/0604036`; Elsevier PDF landing HTML-gated). 3. P. Erdős & A. Rényi, *J. Analyse Math.* **14** (1965), 127–138 (`1965-15.pdf`, full text pp. 127–138). 4. P. Erdős, *Bull. Soc. Math. Grèce* **6** (1965), 27–36 (`1965-10.pdf`, full text). 5. P. Erdős & R. R. Hall, *Math. Proc. Camb. Phil. Soc.* **79** (1976), 281–287 (`1976-40.pdf`, full text). 6. R. de la Bretèche, *Bull. London Math. Soc.* **32** (2000), 257–262. | Exact match: Erdős (1979) p. 81 posed the threshold $\alpha_0$ for $A(d, \alpha)$; Hall (1992) proved $\alpha_0 = 1/\log 2$ ($\delta \to 0$ for $\alpha < 1/\log 2$, $\delta \to 1$ for $\alpha > 1/\log 2$); de la Bretèche (2000) refined the critical window around $1/\log 2$ to the normal law $\Phi(z_N)$ |

## 6. Verdicts and Resume Checkpoint

- **Claim Verdict (by scope):**
  - `Erdos697HallSupercriticalCore.lean` (Erdős–Rényi finite-group subset-product moments, pairwise independence, Paley–Zygmund concentration `H1`, Davenport–Erdős finite-period arithmetic, Turán–CRT divisibility moments, Chebyshev `F1` bound, `F2` union bound, master 3-failure horizon lower bound, and `r0-decoy` falsification witnesses): **`FORMAL_VERIFIED`**
  - `verify_erdos697_part2_hall.py` (exact rational & finite-group verification across `12,324` checks and `8/8` negative controls): **`FINITE_VERIFIED`**
  - Full asymptotic Mathlib target `Erdos697.erdos_697.parts.ii` (decomposed into collision-free $\delta$-free `H1 → H2 → H3` in `reductions/Erdos697.erdos_697.parts.ii.R1.lean`, with `H1` proved in `Init`-only form, `H3` reducible to `Erdos697.density_exists` + `Set.HasDensity.mono`, and analytic Siegel–Walfisz prime-sum equidistribution isolated in `H2`): **`PROVED_UNFORMALIZED`**
- **Novelty Verdict:** **`KNOWN`** (R. R. Hall, *J. Number Theory* **42** (1992), 313–319; refined by R. de la Bretèche, *Bull. London Math. Soc.* **32** (2000), 257–262).
- **Adoption Status:** **`RESEARCH_ONLY`** (`HOLD_LIVE_OMA_REDUCTION_PR` on live `lefttosolve2/open-math-agents` until `formal-conjectures` merges `Erdos697.density_exists` and OMA bumps `upstreamCommit` past `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; ready for immediate archival in `allaunthefox/LeftToSolve-Storage`).
- **Resume Checkpoint:**
  1. Archive Wave 5 Problem C artifacts in `allaunthefox/LeftToSolve-Storage`.
  2. Once `google-deepmind/formal-conjectures` merges a `sorry`-free proof of `Erdos697.density_exists` (such as `proofs/Erdos697.density_exists.lean` from OMA `main`) and OMA updates `catalog.json` `meta.upstreamCommit`, submit `reductions/Erdos697.erdos_697.parts.ii.R1.lean`, followed immediately by `proofs/Erdos697.erdos_697.parts.ii.R1.H1.lean` (porting `erdos_renyi_h1_good_bound` to `Units (ZMod m)`) and `proofs/Erdos697.erdos_697.parts.ii.R1.H3.lean` (porting periodic `HasDensity` monotonicity), leaving `H2` (Siegel–Walfisz prime-reciprocal equidistribution) as an atomic open leaf.
