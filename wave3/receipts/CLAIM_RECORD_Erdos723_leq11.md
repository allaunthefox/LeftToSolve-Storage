# Claim Record: Erdős Problem #723 (Order $\le 11$ Variant) — Boundary, Bruck–Ryser & Coding Audit

## 1. Claim Identity and Scope

- **Claim ID / Revision:** `OMA-W3C-ERDOS723-LEQ11-r1` (initial outside-audit checkpoint, 2026-12-14)
- **Target Problem ID:** `Erdos723.erdos_723.variants.leq_11`
- **Research Scope & Exclusions:** Autonomous Wave 3 Problem C outside-audit for `lefttosolve2/open-math-agents` pinned to `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`leanprover/lean4:v4.33.1`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`). Read-only external inspection; no unauthorized remote mutations or author contact.
- **Exact Upstream Lean Statement (`FormalConjectures/ErdosProblems/723.lean`, line 54):**

```lean
open Configuration

theorem erdos_723.variants.leq_11 {P L : Type} [Membership P L] [Fintype P] [Fintype L] :
    ∀ pp : ProjectivePlane P L, pp.order ≤ 11 → IsPrimePow pp.order
```

- **Baseline Definitions (`Mathlib/Combinatorics/Configuration.lean` & `Mathlib/Algebra/IsPrimePow.lean` at `0df444a360eaa60ab8c11dca51a86af692955474`):**
  - `Configuration.Nondegenerate P L`: no line contains all points (`exists_point`), no point lies on all lines (`exists_line`), and at most one line/point joins/meets two distinct points/lines (`eq_or_eq`).
  - `Configuration.HasPoints P L` and `Configuration.HasLines P L`: every pair of distinct lines intersects (`mkPoint`) and every pair of distinct points is joined by a line (`mkLine`).
  - `Configuration.ProjectivePlane P L`: extends `HasPoints P L` and `HasLines P L` with `exists_config`:
    $$\exists\, p_1, p_2, p_3 \in P,\; \exists\, l_1, l_2, l_3 \in L,\quad p_1 \notin l_2 \land p_1 \notin l_3 \land p_2 \notin l_1 \land p_2 \in l_2 \land p_2 \in l_3 \land p_3 \notin l_1 \land p_3 \in l_2 \land p_3 \notin l_3.$$
  - `ProjectivePlane.order P L : ℕ`: `lineCount L (Classical.choose exists_config) - 1`, satisfying `pointCount P l = order + 1`, `lineCount L p = order + 1`, `Fintype.card P = Fintype.card L = order ^ 2 + order + 1`, and `ProjectivePlane.one_lt_order : 1 < order P L` under `[Finite P] [Finite L]`.
  - `IsPrimePow (n : ℕ)`: `∃ p k : ℕ, Prime p ∧ 0 < k ∧ p ^ k = n` (`IsPrimePow 0 = False`, `IsPrimePow 1 = False`).

## 2. Falsification Target and Degenerate Boundary Analysis (`order = 0` and `order = 1`)

- **Falsification Question:** Because `IsPrimePow 0` and `IsPrimePow 1` are both `False` in Mathlib, any finite structure `(P, L, ∈)` satisfying `ProjectivePlane P L` with `pp.order = 0` or `pp.order = 1` would refute `Erdos723.erdos_723.variants.leq_11` (and `Erdos723.erdos_723`).
- **Boundary Audit Findings:**
  1. **Without `exists_config` (`NearPlane := Nondegenerate + HasPoints + HasLines`), degenerate counterexamples DO exist at both `order = 0` and `order = 1`:**
     - **`v = 1` (`inc = [[0]]`, 1 point disjoint from 1 line):** Satisfies `exists_point`, `exists_line`, and (vacuously on `Fin 1`) `eq_or_eq`, `HasPoints`, and `HasLines`. Here `lineCount = 0`, so truncated natural subtraction yields `0 - 1 = 0` (`order = 0`).
     - **`v = 3` (`inc[l][p] = (l ≠ p)`, 3-point triangle $K_3$):** All `6` labeled $3 \times 3$ complement-of-identity matrices satisfy `Nondegenerate + HasPoints + HasLines` with `2` points per line (`order = 2 - 1 = 1`).
     - **`v = 4` (`96` labeled 4-point near-pencils $\{\{1,2,3\},\{0,1\},\{0,2\},\{0,3\}\}$):** Satisfy `Nondegenerate + HasPoints + HasLines` with mixed line sizes `3` and `2`.
  2. **`exists_config` (proved equivalent on finite `NearPlane`s to the classical 4-point quadrangle axiom `HasQuadrangle`) eliminates ALL degenerate models:**
     - From `exists_config`, $p_2 \notin l_1$ and $p_2 \in l_2$ force $l_1 \neq l_2$. Their intersection $q = \mathrm{mkPoint}(l_1 \neq l_2) \in l_1 \cap l_2$ is distinct from $p_2$ and $p_3$ (since $p_2, p_3 \notin l_1$), while $p_2 \neq p_3$ (since $p_2 \in l_3, p_3 \notin l_3$). Thus $l_2$ contains at least three distinct points $\{q, p_2, p_3\}$, giving $\mathrm{order} + 1 \ge 3 \implies \mathrm{order} \ge 2$ (`ProjectivePlane.one_lt_order`).
     - Exhaustive enumeration of all $1 + 2 + 16 + 512 + 65{,}536 = 66{,}067$ binary incidence matrices on $0 \le v \le 4$ points/lines found $1 + 0 + 6 + 96 = 103$ labeled `NearPlane`s and **`0`** matrices satisfying `exists_config` or `HasQuadrangle`.
  3. **Conclusion on Formalization Fidelity:** Upstream `FormalConjectures/ErdosProblems/723.lean` has **no** boundary formalization defect. Among $2 \le n \le 11$:
     - $n \in \{2, 3, 4, 5, 7, 8, 9, 11\}$ are all prime powers ($2^1, 3^1, 2^2, 5^1, 7^1, 2^3, 3^2, 11^1$), each realized by Desarguesian $\mathrm{PG}(2, q)$ (`Configuration.ofField` over $\mathbb{F}_q$).
     - $n = 6$ ($v = 43$, $6 \equiv 2 \pmod 4$, $3^1 \parallel 6$) is excluded by the Bruck–Ryser theorem (1949).
     - $n = 10$ ($v = 111$, $10 = 1^2 + 3^2$) satisfies Bruck–Ryser ($c_p(10 I_{111} + J_{111}) = +1$ for all odd primes $p$) and is excluded only by the MacWilliams–Sloane–Thompson (1973) / Lam–Thiel–Swiercz–McKay (1983) / Lam–Thiel–Swiercz (1986, 1989) coding-theoretic computer classification.

## 3. Derivation and Proof Architecture

1. **Zero-Mathlib (`Init`-only) Lean 4 Formal Core (`Erdos723BruckRyserCore.lean`, 82 theorems):**
   - **Equivalence & Non-degeneracy:** Proves `existsConfig_iff_hasQuadrangle` (splitting constructively on $p_1 \in l_1$ vs $p_1 \notin l_1$ via $\{p_1, p_2, p_3, l_1 \cap l_3\}$ vs $\{p_1, p_2, l_1 \cap l_3, l_1 \cap l_2\}$) and `projectivePlane_two_le_order : 2 ≤ order`.
   - **Formal Negative-Control Boundary Theorems:** Proves `disjoint1_is_nearPlane` + `disjoint1_not_existsConfig` ($v = 1$, $\mathrm{order} = 0$), `triangle3_is_nearPlane` + `triangle3_not_existsConfig` ($v = 3$, $\mathrm{order} = 1$), `nearPencil4_is_nearPlane` + `nearPencil4_not_existsConfig` ($v = 4$), and constructive Fano plane `fano7_is_nearPlane` + `fano7_existsConfig` + `fano7_regular_order_two` ($v = 7$, $\mathrm{order} = 2$).
   - **Prime-Power & Descent Certificates:** Proves `primePow_classification_leq_11`, `not_isPrimePowNat_{zero,one,six,ten}`, `not_sum_two_squares_of_mod4_eq_3`, and general strong-induction infinite descent `no_mul_sq_eq_add_sq_mod3` ($3 \mid n, 9 \nmid n \implies n w^2 \neq d^2 + u^2$ for $w \neq 0$, instantiated to $n \in \{6, 21, 30, 42\}$) plus `no_14_mul_sq_eq_add_sq` ($p = 7$).
   - **Unconditional Zero-Mathlib Bruck–Ryser Theorem for $n = 6$ (`no_projective_plane_order_6`):** Proves the general $v \times v$ integer incidence identity $\sum_{l < v} (\sum_{p \in l} x_p)^2 = n \sum_{p < v} x_p^2 + (\sum_{p < v} x_p)^2$, the $11 \times 4 = 44$ block Euler quaternion identity for $6 = 2^2 + 1^2 + 1^2 + 0^2$, a **fraction-free homogeneous integer Witt square-elimination theorem** (`int_witt_elimination`) producing $z \in \mathbb{Z}^{44}$ with $z_{43} \neq 0$ and $(L_i z)^2 = (6 z_i)^2$ for all $0 \le i < 43$, and derives $6 w^2 = d^2 + u^2$ with $w = |x_{43}| \neq 0$, contradicting `no_six_mul_sq_eq_add_sq`.
2. **Left to Solve Reduction (`Erdos723.erdos_723.variants.leq_11.R1.lean` and collision-free `.R3.lean`):**
   - Closes $n \le 1$, all 8 prime powers $\{2,3,4,5,7,8,9,11\}$, and **$n = 6$ directly inside the reduction file** (`lemma no_incidence_six`), isolating **only $n = 10$** into two published coding-theoretic lemmas:
     - `H1`: Non-existence of a $12$-oval in a projective plane of order $10$ (Lam–Thiel–Swiercz–McKay 1983).
     - `H2`: Non-existence of an oval-free projective plane of order $10$ (MacWilliams–Sloane–Thompson 1973; Lam–Thiel–Swiercz 1986, 1989).

## 4. Live Repository Collision Check (`lefttosolve2/open-math-agents`)

Checked against live `lefttosolve2/open-math-agents` `main` branch (`SHA: 4bf6e5b29d4083161e47677d25499497c136347c`) on 2026-12-14:

| Candidate Path on `main` | HTTP Status | Live Status & Distinction |
| :--- | :--- | :--- |
| `proofs/Erdos723.erdos_723.variants.leq_11.lean` | `404` | Open (unsolved in Lean due to Lam's order-10 search) |
| `reductions/Erdos723.erdos_723.variants.leq_11.R1.lean` | `200` (`5,895` B) | Occupied on live `main` (`@avivorly`; left both order 6 and order 10 as hypotheses `H1`, `H2`) |
| `reductions/Erdos723.erdos_723.variants.leq_11.R2.lean` | `200` (`1,317` B) | Occupied on live `main` (`@charlesbreeze`; 3-way split `H1` cases, `H2` order 6, `H3` order 10) |
| `reductions/Erdos723.erdos_723.variants.leq_11.R3.lean` | `404` | **Collision-free top-level slot on live `main`** |
| `reductions/Erdos723.erdos_723.variants.leq_11.R2.H3.R1.lean` | `404` | Collision-free step-reduction slot under `R2.H3` |

Both the prompt-specified filename `Erdos723.erdos_723.variants.leq_11.R1.lean` and the drop-in live collision-free `Erdos723.erdos_723.variants.leq_11.R3.lean` (with matching namespace `OMA.R_Erdos723_erdos_723_variants_leq_11_R3`) are delivered and lint-verified (`exit 0`, `"ok": true`). Unlike live `R1` and `R2`, our reduction proves `order = 6 -> False` unconditionally inside the reduction file itself and splits only `order = 10` along the 1983 hyperoval dichotomy.

## 5. Adversarial Exact Verifier & Negative Controls (`verify_erdos723_leq11.py`)

- **Command:** `python3 -B verify_erdos723_leq11.py` and `python3 -B -O verify_erdos723_leq11.py` (Python 3.11)
- **AST Self-Audit:** `assert_nodes = 0`, `float_literals = 0`, `float_calls = 0`
- **Total Exact Checks Executed:** `93,729` (`exit 0` in `0.90s`)
- **Stdout Byte-Identity (`-B` vs `-B -O`):** Verified byte-identical (`SHA-256: 16cb4ebed00b278d0ff8c1028b9a0f8465cc37ac7240f5f81f99e792ddc6cee0`; report body `SHA-256: 64d119c64673588f449afa8c566c664ec60f5bed0a18895db8d7f8efa0d489f1`)
- **Independent Verification Routes Executed:**
  1. Exhaustive enumeration of all `66,067` binary matrices for $0 \le v \le 4$ (`exists_config` vs `HasQuadrangle` vs `NearPlane`).
  2. Explicit polynomial finite-field constructions $\mathbb{F}_q$ and full incidence/Gram/frame verification of $\mathrm{PG}(2, q)$ for all $q \in \{2, 3, 4, 5, 7, 8, 9, 11\}$ ($v \in \{7, 13, 21, 31, 57, 73, 91, 133\}$), plus Bareiss exact integer determinants $|\det A| \in \{24, 2916, 5242880, 183105468750\}$ for $q \in \{2, 3, 4, 5\}$.
  3. Three independent Bruck–Ryser routes for $n = 6$:
     - Exact $43 \times 43$ rational telescoping congruence $U^{\mathsf T} \mathrm{diag}(d_1,\dots,d_{43}) U = 6 I_{43} + J_{43}$ with $d_k = \frac{6(6+k)}{5+k}$, Bareiss $\det(6 I_{43} + J_{43}) = 49 \cdot 6^{42} = 23{,}580{,}260{,}366{,}520{,}346{,}895{,}667{,}724{,}302{,}680{,}064$, and $3$-adic Hasse–Minkowski invariant $c_3(6 I_{43} + J_{43}) = -1 \neq +1 = c_3(I_{43})$ (plus cross-check against Bruck–Ryser across all $2 \le n \le 25$, isolating `[6, 14, 21, 22]`).
     - Exact $44 \times 44$ quaternion block matrix $B_{44}^{\mathsf T} B_{44} = 6 I_{44}$, full $43 \times 44$ rational Witt elimination + $6 \times 7$ homogeneous integer Witt elimination, and mod-3 descent verification.
     - Assmus–Maher (1978) $\mathbb{Z}/8\mathbb{Z}$ parity-moment check and signed subset sum $\sum_{k=0}^{43} \binom{43}{k} w(k) = -2^{22} = -4{,}194{,}304 < 0$.
  4. Exact $\mathbb{Q}[x]$ MacWilliams polynomial solver across all $112$ degrees $x^0,\dots,x^{111}$ for any $[112, 56, 12]$ doubly-even self-dual extended code of a plane of order $10$, proving $W_{19} = 24{,}675 + 141 W_{12} - 27 W_{15} + 7 W_{16}$ and $\sum_{w} W_w = 2^{56} = 72{,}057{,}594{,}037{,}927{,}936$.
- **Negative Controls (`9/9` Rejected):**
  - `NC1_order0_v1_disjoint_exists_config`: $v = 1$ `[[0]]` (`NearPlane` passes, `exists_config` rejects).
  - `NC2_order1_triangle_exists_config`: $v = 3$ triangle $K_3$ (`NearPlane` passes, `exists_config` rejects).
  - `NC3_v4_near_pencil_exists_config`: $v = 4$ near-pencil (`NearPlane` passes, `exists_config` rejects).
  - `NC4_corrupted_fano_bit_flip`: Single-bit flip in $\mathrm{PG}(2, 2)$ rejected by line-intersection uniqueness.
  - `NC5_reducible_GF4_x2_plus_1`: Reducible $x^2 + 1 \pmod 2$ rejected by missing multiplicative inverses.
  - `NC6_reducible_GF9_x2_minus_1`: Reducible $x^2 + 2 \pmod 3$ rejected by missing multiplicative inverses.
  - `NC7_false_bruck_ryser_on_order_10`: False Hasse–Minkowski obstruction claim on $n = 10$ rejected ($10 = 1^2 + 3^2$, $c_3 = c_5 = c_7 = +1$).
  - `NC8_corrupted_quaternion_sign`: Sign flip in $Q_6(2,1,1,0)$ rejected by $Q^{\mathsf T} Q = 6 I_4$ check.
  - `NC9_perturbed_macwilliams_W19`: Perturbing $24{,}675 \to 24{,}674$ rejected by exact $x^0$ MacWilliams residual $-2 \neq 0$.

## 6. Mandatory Prior-Art and Literature Search Ledger (2026-12-14 UTC)

| Source Family | Query / Route | Status | Primary Matches & Comparison |
| :--- | :--- | :--- | :--- |
| Consensus | `site:consensus.app "projective plane" "Bruck" OR "Lam"` (web index fallback; no dedicated Consensus MCP connector mounted in sandbox) | `searched` (fallback; no direct connector) | Coverage gap noted for private Consensus index; underlying primary journal papers retrieved directly via Cambridge Core / Semantic Scholar / arXiv. |
| alphaXiv | `site:alphaxiv.org "projective plane" "Bruck-Ryser" OR "order 10"` | `searched` | Matched `alphaxiv.org/abs/2001.11973` (Bright et al., *Unsatisfiability Proofs for Weight 16 Codewords in Lam's Problem*), citing Lam–Thiel–Swiercz (1986) weight-16 exclusion. |
| arXiv | `site:arxiv.org "projective plane of order 10" OR "Bruck-Ryser" Lean OR Coq OR Isabelle` and `arxiv.org/html/2001.11974v3` | `searched` | Matched Bright et al. `arXiv:2001.11974v3` (*Nonexistence Certificates for Ovals in a Projective Plane of Order Ten*, 2020) and `arXiv:2001.11973`; no full Lean 4 kernel certificate of Lam's 1989 order-10 search exists in literature. |
| HexagonMath | `site:hexagonmath.org "projective plane" OR "Bruck" OR "723"` | `searched` | Matched `hexagonmath.org/pdf/2611.00389v1` (Tomar, Nov 2026, *Subplanes of order 3 and maximal arcs in projective planes of order 12*, confirming $n \le 11$ settled by Bruck–Ryser + Lam 1989/1991 and $n = 12$ open) and `hexagonmath.org/2610.00457v2` (Dec 2026, sparse binary matrix determinant bounds). |
| Specialist Sources (Cambridge Core CJM, Semantic Scholar, Mathlib4, Erdős Problems, zbMATH) | Exact title/author queries for Bruck–Ryser (1949), MacWilliams–Sloane–Thompson (1973), Assmus–Maher (1978), Lam–Thiel–Swiercz–McKay (1983), Lam–Thiel–Swiercz (1989), `erdosproblems.com/723`, `Configuration.ProjectivePlane` | `searched` | **Exact primary matches:** Bruck & Ryser, *Canad. J. Math.* 1 (1949), 88–93 (`DOI:10.4153/CJM-1949-009-2`); MacWilliams, Sloane & Thompson, *J. Combin. Theory Ser. A* 14 (1973), 66–78 (`DOI:10.1016/0097-3165(73)90064-2`); Assmus & Maher, *Amer. Math. Monthly* 85 (1978), 110–112 (`DOI:10.1080/00029890.1978.11994535`); Lam, Thiel, Swiercz & McKay, *Discrete Math.* 45 (1983), 319–321; Lam, Thiel & Swiercz, *Canad. J. Math.* 41 (1989), 1117–1123 (`DOI:10.4153/CJM-1989-049-4`). |

## 7. Artifact Manifest, Digests, and Verdicts

| Artifact Filename (`artifacts/file_generation/ttl=63d/output/`) | Bytes | SHA-256 Digest | Verification Gates Passed |
| :--- | ---: | :--- | :--- |
| `Erdos723BruckRyserCore.lean` | `57,606` | `4aab8ac83cb3ea468401de2a509133f250da58a6b42b63de673611315ac4f00e` | `lean` (`exit 0`, `0` warnings), `#print axioms` (`82` theorems, standard/empty axioms only, `0` `sorry`/`native_decide`), `leanchecker --fresh` (`exit 0`), `leanchecker-paranoid --fresh` (`exit 0`), `lint.py --code` (`exit 0`) |
| `verify_erdos723_leq11.py` | `41,873` | `e7f865619267a11cb69f281afc3fa0f288d36b3711583f8847e8c9d2134350c2` | `python3 -B` & `python3 -B -O` (`exit 0`, byte-identical stdout `16cb4ebe...`, `93,729` checks, `0` asserts, `0` floats, `9/9` NCs rejected) |
| `Erdos723.erdos_723.variants.leq_11.R1.lean` | `16,925` | `2dd4f8425673f1074d1228c3b36cfc9509d2e08ea68cb26f0835c2f5f1bd622b` | `tools/lint.py ... data/catalog.json` (`exit 0`, `"ok": true`, `2` hypotheses) |
| `Erdos723.erdos_723.variants.leq_11.R3.lean` | `16,925` | `3a334ae555264d7e76017a1a2cb695c1d84ec415618f2cd1325585b4753bd4ca` | Live collision-free `R3` slot on `lefttosolve2/open-math-agents` (`HTTP 404` on `main`); `tools/lint.py ... data/catalog.json` (`exit 0`, `"ok": true`) |

- **Claim Verdict:**
  - `FORMAL_VERIFIED` for non-degeneracy (`2 <= order`), boundary decoy exclusions ($v \in \{1, 3, 4\}$), prime-power classification ($n \in \{2,3,4,5,7,8,9,11\}$), and unconditional Bruck–Ryser non-existence of order $n = 6$ in zero-Mathlib Lean 4.36.0 (`Erdos723BruckRyserCore.lean`).
  - `PROVED_UNFORMALIZED` (in literature: Lam–Thiel–Swiercz 1989 + Bright et al. 2020 SAT certificates; `FINITE_VERIFIED` for the exact rational MacWilliams polynomial enumerator $W_{19} = 24{,}675 + 141 W_{12} - 27 W_{15} + 7 W_{16}$) for the remaining order $n = 10$, cleanly isolated in `H1` and `H2` of `Erdos723.erdos_723.variants.leq_11.R3.lean` (and `.R1.lean`).
- **Novelty Verdict:** `KNOWN` (Bruck–Ryser 1949 for $n = 6$; MacWilliams–Sloane–Thompson 1973 and Lam–Thiel–Swiercz 1983/1986/1989 for $n = 10$; novel zero-Mathlib homogeneous integer Witt-elimination formalization in Lean 4 `Init`).
- **Adoption Status:** `RESEARCH_ONLY` (ready for autonomous outside-audit ingestion; submit `Erdos723.erdos_723.variants.leq_11.R3.lean` rather than `R1.lean` if targeting live `lefttosolve2/open-math-agents` `main`, where `R1` and `R2` are already occupied).
- **Resume Checkpoint:** Formalize SAT/LRAT certificate replay in Lean 4 for `H1` ($12$-oval exclusion, `arXiv:2001.11974`) and `H2` (weight-$15$, weight-$16$, and weight-$19$ exclusions under $W_{12} = 0$) to close `Erdos723.erdos_723.variants.leq_11` end-to-end.
