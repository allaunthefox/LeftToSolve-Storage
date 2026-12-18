# Claim Record: `Erdos697.erdos_697.variants.delta_lt` (Wave 4 Problem A)

- **Claim ID / revision:** `CLAIM-ERDOS697-DELTA-LT-v1.0` (initial audit & zero-Mathlib core verification; 2026-12-15)
- **Research scope / exclusions:** Left to Solve (`lefttosolve2/open-math-agents`) autonomous outside-audit pipeline Wave 4 Problem A targeting `Erdos697.erdos_697.variants.delta_lt` from `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/697.lean`, line 52). Unattended sandbox-only verification; no unauthorized external PR submission or protected-repo mutation.

## 1. Exact Statement and Operator Semantics

Upstream Lean 4 declaration (`FormalConjectures/ErdosProblems/697.lean`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):

```lean
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  sorry

noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  sorry
```

Frozen operator definitions (`FormalConjecturesForMathlib/Data/Set/Density.lean` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, `leanprover/lean4:v4.33.1`):

- `d ≡ 1 [MOD m]` (`Nat.ModEq m d 1`): `d % m = 1 % m` on `ℕ`.
- `Set.Ioo (1 : ℝ) (Real.exp ((m : ℝ) ^ α))`: open real interval $\{x \in \mathbb{R} \mid 1 < x < \exp(m^\alpha)\}$, where `^` is `Real.rpow : ℝ → ℝ → ℝ`.
- `Set.HasDensity S δ` (default `A = Set.univ` on `β = ℕ`): `Filter.Tendsto (fun b : ℕ => ((S ∩ Set.univ ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ)) Filter.atTop (nhds δ)`.
- `(m ^ α + 1) / m`: `(((m : ℝ) ^ α) + (1 : ℝ)) / (m : ℝ)`.

## 2. Boundary Analysis and Mathematical Derivation

Let $m \in \mathbb{N}$ satisfy $0 < m$ ($m \ge 1$) and let $\alpha \in \mathbb{R}$ be arbitrary.

1. **Positivity of $m^\alpha$ and $\exp(m^\alpha) > 1$ for all $\alpha \in \mathbb{R}$:** Since $m \ge 1$, $(m : \mathbb{R}) \ge 1 > 0$, so $(m : \mathbb{R})^\alpha = \exp(\alpha \log m) > 0$ for every $\alpha \in \mathbb{R}$ (positive, zero, negative, rational, or irrational). Consequently, $X := \exp(m^\alpha) > \exp(0) = 1$, and $\frac{X - 1}{m} > 0$.
2. **Uniform arithmetic-progression parameterization (including $m = 1$):**
   - When $m = 1$, `d ≡ 1 [MOD 1]` holds for all $d \in \mathbb{N}$ (`0 = 0`), and $1 < d$ is equivalent to $d = k \cdot 1 + 1$ with $k = d - 1 \ge 1$. Moreover, $1^\alpha = 1$, so $X = e \in (2, 3)$, the divisor set is $D(1, \alpha) = \{2\}$ for all $\alpha \in \mathbb{R}$, $S(1, \alpha) = 2\mathbb{N}$, and $\delta(1, \alpha) = \frac{1}{2} < 1 = \frac{1^\alpha}{1} < 2 = \frac{1^\alpha + 1}{1}$.
   - When $m \ge 2$, $1 \bmod m = 1$, so $d \equiv 1 \pmod m \land 1 < d$ iff $d = k m + 1$ with $k = d / m \ge 1$.
   - At the excluded boundary $m = 0$, `d ≡ 1 [MOD 0]` forces $d = 1$, which fails $1 < d$; hence $D(0, \alpha) = \emptyset$ and $\delta(0, \alpha) = 0$, while Lean real division by zero gives $((0 : \mathbb{R})^\alpha + 1) / 0 = 0$, violating strict `<`. Thus `hm : 0 < m` is strictly necessary.
   - When $m \ge 2$ and $\alpha \le 0$, $m^\alpha \le 1$, so $\exp(m^\alpha) \le e < 3 \le m + 1$, giving $D(m, \alpha) = \emptyset$ and $\delta(m, \alpha) = 0 < \frac{m^\alpha + 1}{m}$.
3. **Existence of natural density (`Erdos697.density_exists`) and union bound (`H1`):** Set $K := \lfloor (\exp(m^\alpha) - 1) / m \rfloor \in \mathbb{N}$. Then $(K : \mathbb{R}) m + 1 \le \exp(m^\alpha)$, and $D(m, \alpha) \subseteq D_K(m) := \{k m + 1 \mid 1 \le k \le K\}$. Because $D(m, \alpha)$ is finite, $S(m, \alpha)$ is periodic with period $L = \operatorname{lcm}(D(m, \alpha)) \ge 1$, so its natural density exists and equals the exact rational $|S(m, \alpha) \cap [0, L)| / L \in [0, 1)$. Over $[0, b)$ for $b \ge 1$, $|S(m, \alpha) \cap [0, b)| \le \sum_{k=1}^K (\lfloor b / (k m + 1) \rfloor + 1) \le b \sum_{k=1}^K \frac{1}{k m + 1} + K$; dividing by $b$ and taking $b \to \infty$ gives $\delta(m, \alpha) \le H_K(m) := \sum_{k=1}^K \frac{1}{k m + 1}$.
4. **Telescoping exponential bound (`H2`) and strict conclusion:** For every $k \ge 1$, let $s_k = \frac{m}{k m + 1} \in (0, 1)$. Using $1 - s_k \le \exp(-s_k)$ (`Real.add_one_le_exp (-s_k)`),
   $$\frac{(k - 1) m + 1}{k m + 1} = 1 - \frac{m}{k m + 1} \le \exp\left(-\frac{m}{k m + 1}\right) \implies \exp\left(\frac{m}{k m + 1}\right) \le \frac{k m + 1}{(k - 1) m + 1}.$$
   Multiplying over $k = 1, \dots, K$ telescopes to $\exp(m \cdot H_K(m)) \le K m + 1 \le \exp(m^\alpha)$ (valid for $K = 0$ as $\exp(0) = 1 \le \exp(m^\alpha)$). Monotonicity of $\exp$ yields $m \cdot H_K(m) \le m^\alpha$, hence the stronger uniform inequality
   $$\delta(m, \alpha) \le H_K(m) \le \frac{m^\alpha}{m} < \frac{m^\alpha + 1}{m}.$$

## 3. Critical Upstream Formalization Hazard (`formal-conjectures#8549`)

- Live HTTP check against `https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main` confirmed `HTTP 404` on `proofs/Erdos697.erdos_697.variants.delta_lt.lean` and `reductions/Erdos697.erdos_697.variants.delta_lt.R1.lean`, `R2.lean`, `R3.lean`.
- Live inspection of `https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/data/placeholders.json` and `tools/check.sh` together with `google-deepmind/formal-conjectures#8549` revealed why this problem must be gated before live OMA PR submission:
  1. In `FormalConjectures/ErdosProblems/697.lean` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), `Erdos697.δ` is defined as `(Erdos697.density_exists m α).choose`, while `Erdos697.density_exists` is proved `by sorry`.
  2. Unlike placeholder-value problems listed in OMA's `data/placeholders.json` (which get `skipAxiomsOf` in `tools/check.sh`), `Erdos697.erdos_697.variants.delta_lt` has `skipAxiomsOf = []`.
  3. Experimental verification in Lean `4.36.0` confirmed that `#print axioms` on **any** theorem whose type mentions a `Classical.choose` wrapper of a `sorryAx`-backed theorem (both a direct proof and a reduction `theorem main : H1 → H2 → type_of% @Erdos697.erdos_697.variants.delta_lt`) includes `sorryAx` in its transitive axiom report, which `tools/check.sh` rejects with `uses forbidden axioms: sorryAx`.
- **Actionable pipeline safeguard:** `Erdos697.erdos_697.variants.delta_lt.R1.lean` is formulated so that **neither `H1` nor `H2` mentions `Erdos697.δ` or `Erdos697.density_exists`**, passes `tools/lint.py` (`exit 0`, `"ok": true`), and is archived for storage, but **must not be submitted as a live OMA PR until `Erdos697.density_exists` (whose own type in `catalog.json` is `sorryAx`-free!) is proved upstream in `FormalConjectures` or added to OMA's `skipAxiomsOf`**.

## 4. Adversarial Exact Verifier and Negative Controls

Script: `verify_erdos697_delta_lt.py` (`25,720` B, SHA-256 `9514e1e55a40c3536420344346df717d18ee3d1bd58270f15be516e56c3cdd10`).

- **Static AST audit:** `0` Python `assert` nodes, `0` `float` literals, `0` floating-point calls (`int` and `fractions.Fraction` only).
- **Replay determinism:** `python3 -B verify_erdos697_delta_lt.py` (`exit 0`, `6.35s`) and `python3 -B -O verify_erdos697_delta_lt.py` (`exit 0`, `6.48s`) produced byte-identical stdout across **`20,429` exact checks**:
  - `SIEVE_VS_IE_PAIRS = 135`: exact `Fraction` equality between periodic residue-class sieve over $[0, L)$ ($L \le 80,000$) and pruned recursive LCM inclusion-exclusion, plus strict subadditivity $\delta < H_K(m)$ for $K \ge 2$.
  - `TELESCOPING_EXP_PAIRS = 2,880`: exact step identity, square-gap identity, and rational Taylor exponential upper bound $\exp(m \cdot H_K(m)) \le K m + 1$ over $1 \le m \le 80$, $0 \le K \le 35$.
  - `EXTENDED_IE_PAIRS = 300`: exact pruned LCM inclusion-exclusion on non-coprime divisor progressions $1 \le m \le 25$, $0 \le K \le 11$.
  - `CERTIFIED_M_ALPHA_GRID_PAIRS = 1,550`: $m \in \{1, \dots, 50\} \times 31$ rational and irrational-enclosing exponent brackets (`31` `m = 1` boundary cases, `400` $\alpha \le 0$ boundary cases, `150` super-Hall cases $\alpha > 1 / \ln 2$, cross-checking integer $q$-th root bisection against rational $\exp(\alpha \ln m)$ Taylor intervals).

| Control ID | Corrupted Decoy Tested | Witness / Mechanism | Observed Outcome |
|---|---|---|---|
| `NC1` | Omitted positivity hypothesis `hm : 0 < m` | $m = 0$: $D(0, \alpha) = \emptyset \implies \delta = 0$, Lean $(0^\alpha + 1) / 0 = 0$ (`0 < 0` false) | Rejected |
| `NC2` | Sign corruption $\delta < (m^\alpha - 1) / m$ | $m = 2, \alpha = 0$: $\delta = 0$, RHS $= 0$ (`0 < 0` false) | Rejected |
| `NC3` | Tightened bound $\delta < m^\alpha / (2 m)$ | $m = 1, \alpha = 1$: $\delta(1, 1) = 1/2$, RHS $= 1/2$ (`1/2 < 1/2` false) | Rejected |
| `NC4` | Omitted congruence filter `d ≡ 1 [MOD m]` | $m = 5, \alpha = 0$: $d = 2 \in (1, e)$ gives $\delta = 1/2 > 2/5$ | Rejected |
| `NC5` | Relaxed lower endpoint $0 < d$ instead of $1 < d$ | $m = 3, \alpha = 0$: $d = 1$ divides all $n \implies \delta = 1 > 2/3$ | Rejected |
| `NC6` | Mis-scaled cutoff $\exp(m^{\alpha + 1})$ vs $\exp(m^\alpha)$ | $m = 20, \alpha = 0$: 8-divisor subset $\{21, 41, \dots, 161\} \subset (1, e^{20})$ has $\delta > 1/10$ | Rejected |
| `NC7` | Unsigned sum $\sum 1/d$ in place of alternating IE | $m = 2, K = 2$ ($D = \{3, 5\}$): $8/15 \ne 7/15$ vs periodic sieve | Rejected |
| `NC8` | Product $\prod_{d \in J} d$ in place of $\operatorname{lcm}(J)$ in IE | $m = 2, K = 4$ ($D = \{3, 5, 7, 9\}$, $\gcd(3, 9) = 3$) vs periodic sieve | Rejected |

## 5. Formal Verification Audit

1. **Zero-Mathlib (`Init`-only) Formal Core `Erdos697MultiplesDensityCore.lean`:**
   - **Size / SHA-256:** `35,939` B, `d1da8db7bb7c69c7168dad1f9675e6ae9be784b31312fc711dd66adf2ef01805`.
   - **Public theorems:** `62` proved theorems in `namespace Erdos697Core` covering `modOneGtOne_iff_exists_prog`, `modOneGtOne_zero_false`, `m_eq_one_unique_divisor_below_three`, `isProgMultiple_periodic_mul`, `countProgMultiples_div_mod`, `cesaro_density_lower_bound`, `cesaro_density_upper_bound`, `countProgMultiples_period_lt`, `m_eq_one_exact_period_density`, `countProgMultiples_period_le_quotaSum`, `countProgMultiples_period_lt_quotaSum_of_two_le`, `periodic_density_le_harmonic_cross`, `linExpNum_lt_telescoped`, `taylorProd_lt_telescoped` (all Taylor degrees $D \in \mathbb{N}$), and `erdos697_discrete_delta_lt_synthesis`.
   - **Compiler check:** `/tmp/lean-slim/bin/lean` (`Lean 4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) -> `exit 0`, `0` warnings, `0` errors.
   - **Axiom audit (`#print axioms` on all 62 theorems):** `0` `sorryAx`, `0` `admit`, `0` custom axioms, `0` `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`; axioms used across all 62 theorems are strictly contained in `{propext, Classical.choice, Quot.sound}`.
   - **Fresh kernel replay:** `/tmp/lean-slim/bin/leanchecker --fresh Erdos697MultiplesDensityCore` -> `exit 0` (`110.3s`).
   - **Paranoid kernel replay:** `/tmp/lean-slim/bin/leanchecker-paranoid --fresh Erdos697MultiplesDensityCore` -> `exit 0` (`146.3s`).
   - **OMA static code linter:** `python3 -I tools/lint.py --code Erdos697MultiplesDensityCore.lean` -> `exit 0`, `{"ok": true, "errors": []}`.
2. **Collision-Free Left to Solve Reduction `Erdos697.erdos_697.variants.delta_lt.R1.lean`:**
   - **Size / SHA-256:** `2,536` B, `86744d23329382e5f98cf32ed46417a8a6e644708267d4bc85e8e37188ea0509`.
   - **OMA catalogue linter:** `python3 -I tools/lint.py reductions/Erdos697.erdos_697.variants.delta_lt.R1.lean data/catalog.json` -> `exit 0`, `"ok": true`, `"module": "OMAReductions.R_Erdos697_erdos_697_variants_delta_lt_R1"`, `"theorem": "OMA.R_Erdos697_erdos_697_variants_delta_lt_R1.main"`, `"errors": []`.
   - **Note on Mathlib compilation scope:** Local sandbox provides `/tmp/lean-slim` (`Init`/`Std`/`Lean` without prebuilt `Mathlib`/`FormalConjectures` `.olean`s), so every Mathlib signature used in `R1.lean` (`Nat.ModEq`, `Set.HasDensity`, `Nat.cast_pos`, `div_lt_div_of_pos_right`) was verified directly against pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## 6. Literature-Discovery Ledger (2026-12-15 UTC)

| Source Family | Query / Route | Status | Primary Result & Match Assessment |
|---|---|---|---|
| Consensus | `site:consensus.app` scholarly web search (`sets of multiples`, Hall, Erdős, Besicovitch); dedicated Consensus connector unavailable in sandbox | `searched` (public index fallback; connector `unavailable`) | No indexed page on `consensus.app` for Erdős #697; primary papers retrieved via Crossref/Semantic Scholar |
| alphaXiv | `site:alphaxiv.org "sets of multiples" OR "Besicovitch" "Erdos" density` | `searched` | `alphaxiv.org/abs/1701.09060` cites Besicovitch/Erdős density background; no new preprint on #697 |
| arXiv | `site:arxiv.org "Erdős" "697" OR "sets of multiples" "1 (mod m)" Hall` & `arXiv:1507.00855` | `searched` | `arXiv:1507.00855` cites R. R. Hall, *Sets of Multiples* (1996) and Erdős *Astérisque* background |
| HexagonMath | `site:hexagonmath.org "697" OR "sets of multiples" OR "Erdos"` | `searched` | Checked recent Dec 2026 Erdős entries (`2612.01369v1`, `2612.00213v1`, `2611.01517v2`); no overlap with #697 |
| Specialist (Crossref, ErdosProblems, FormalConjectures, Wikipedia/zbMATH refs) | Crossref bibliographic API + GitHub raw `FormalConjectures/ErdosProblems/697.lean` + `erdosproblemaday.com/problem/697` + `tadamcz` FC audit (`erdosproblems.com/697` live browse blocked by search-index policy) | `searched` | Exact classical match: Erdős (1979) *Astérisque* **61**, 73–82; R. R. Hall (1992), *J. Number Theory* **42**(3), 313–319, DOI `10.1016/0022-314X(92)90096-8`; Besicovitch (1935) *Math. Ann.* **110**, 336–341, DOI `10.1007/BF01448032`; Davenport–Erdős (1936) *Acta Arith.* **2**, 147–151, DOI `10.4064/aa-2-1-147-151`; Hall (1996) *Sets of Multiples*, CUP, DOI `10.1017/CBO9780511566011` |

## 7. Verdicts, Manifest, and Resume Checkpoint

- **Claim verdict (full real-analytic Mathlib statement `Erdos697.erdos_697.variants.delta_lt`):** `PROVED_UNFORMALIZED` (complete mathematical proof for all $m > 0, \alpha \in \mathbb{R}$, paired with `lint.py`-verified `R1.lean` against pinned Mathlib signatures; full Mathlib `.olean` replay deferred to a Mathlib-cached runner and gated on `formal-conjectures#8549` `sorryAx` in `Erdos697.δ`).
- **Claim verdict (discrete periodic-density, subadditive-union, and arbitrary-degree Taylor telescoping core `Erdos697MultiplesDensityCore.lean`):** `FORMAL_VERIFIED` (`62` theorems, `lean` + `leanchecker --fresh` + `leanchecker-paranoid --fresh` + `lint.py --code` all `exit 0`).
- **Claim verdict (bounded computational domain $1 \le m \le 50$, $31$ exponent brackets, $8/8$ negative controls):** `FINITE_VERIFIED` (`20,429` exact integer/rational checks).
- **Novelty verdict:** `KNOWN` (elementary union-bound observation of Erdős 1979 / Hall 1992; labeled `category research solved` in `FormalConjectures`).
- **Adoption status:** `RESEARCH_ONLY` (ready for `LeftToSolve-Storage` outside-audit archival; hold live OMA PR submission on `Erdos697.erdos_697.variants.delta_lt` until `Erdos697.density_exists` is proved upstream in `FormalConjectures` so `Erdos697.δ` no longer carries `sorryAx`).
- **Resume checkpoint:** Prove `Erdos697.density_exists` first on a Mathlib-enabled runner (`proofs/Erdos697.density_exists.lean`, whose statement does not mention `Erdos697.δ` and has zero upstream `sorryAx` contamination), then submit `Erdos697.erdos_697.variants.delta_lt` once upstream `FormalConjectures` incorporates `density_exists` or OMA adds `Erdos697.density_exists` to `data/placeholders.json`.
