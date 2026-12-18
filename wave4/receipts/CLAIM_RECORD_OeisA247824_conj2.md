# Claim Record: Wave 4 Problem C — `OeisA247824.conjecture_2`

## 1. Claim Metadata & Scope

- **Claim ID / Revision:** `OMA-W4C-OeisA247824-conj2` / `r1` (`2026-12-15`)
- **Target Problem ID:** `OeisA247824.conjecture_2`
- **Upstream Baseline:** `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file `FormalConjectures/OEIS/247824.lean` (line 125)
- **Research Scope & Exclusions:** Autonomous Left to Solve (`lefttosolve2/open-math-agents`) outside-audit pipeline (Wave 4 Problem C). Protected upstream `formal-conjectures` and `open-math-agents` repositories are inspected read-only; collision-free reduction slot `R3` is selected after live HTTP inspection of `main`.

## 2. Frozen Formal Statement & Indexing Audit

In `FormalConjectures/OEIS/247824.lean` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), the sequence and target theorem are defined as:

```lean
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  sInf { m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }

theorem conjecture_2 : ¬ ∀ n : ℕ, 2 < n → a n < n * (n - 1)
```

### Critical 0-Index vs 1-Index & `m = 0` Falsification Audit

1. **1-Indexed Prime Alignment:** In Mathlib, `Nat.nth Nat.Prime 0 = 2`, `Nat.nth Nat.Prime 1 = 3`, `Nat.nth Nat.Prime 2 = 5`. Because `247824.lean` passes `(m - 1)` and `(n - 1)` while enforcing `0 < m` (and branching `if n = 0 then 0`), `Nat.nth Nat.Prime (k - 1)` for `k ≥ 1` equals the exact 1-indexed $k$-th prime $\mathrm{prime}(k)$ of OEIS A247824.
2. **Exact Empirical Alignment (`n = 1..5000` and `b247824.txt` `n = 1..100000`):**
   - Dual exact integer algorithms (direct sequential scan and monotone quotient-rank trap) match official OEIS `b247824.txt` with `0` mismatches across `n = 1..5000` (and specifically `0` mismatches across `n = 1..1000` in the standalone embedded table, `max_{n ≤ 1000} a(n) = a(919) = 104,381`; `max_{n ≤ 5000} a(n) = a(3708) = 10,583,652`).
   - Across `2 < n ≤ 100,000` in `b247824.txt`, Zhi-Wei Sun's bound $a(n) < n(n - 1)$ has `0` counterexamples; the tightest ratio below $10^5$ occurs at $n = 79,276$ where $a(79,276) = 3,141,281,384 < 6,284,605,300 = 79,276 \cdot 79,275$.
3. **Hypothetical Formalization Bug Decoys (Rejected):**
   - **0-Index Shift (`Nat.nth Nat.Prime m` with `m > 0`):** Evaluates $(m + n) \mid (\mathrm{prime}(m + 1) + \mathrm{prime}(n + 1))$, diverging from OEIS A247824 on **198 / 198** values (`100%`) across `3 ≤ n ≤ 200` (starting at `n = 3`: `9 ≠ 5`).
   - **Allowing `m = 0` (`{ m : ℕ | (m + n) ∣ ... }`):** Because `0 - 1 = 0` in Lean `Nat`, `m = 0` tests `n ∣ (2 + prime(n))`, collapsing `a(n)` to `0` at `n ∈ {1, 11, 71}` below `200` (`11 ∣ 2 + 31 = 33`, `71 ∣ 2 + 353 = 355`).
   - **Omitting `S.Nonempty` (`sInf ∅ = 0`):** Because `sInf (∅ : Set ℕ) = 0` in Mathlib and $0 < n(n - 1)$ for all $n > 2$, proving non-divisibility for all $0 < m < n(n - 1)$ without supplying a witness $w \in S$ cannot refute `a n < n * (n - 1)`.

### Live `open-math-agents/main` Slot Inspection (`2026-12-15`)

| Upstream Path on `lefttosolve2/open-math-agents/main` | HTTP Status | Audit Finding |
| :--- | :--- | :--- |
| `proofs/OeisA247824.conjecture_2.lean` | `HTTP 404` | Open (no merged complete proof) |
| `reductions/OeisA247824.conjecture_2.R1.lean` | `HTTP 200` | Present (`R1.H1`, `R1.H2` are `HTTP 404`); couples `H1` to exact `primeCounting' 81744924555067` and `H2` to `1 ≤ k ≤ 64` block covers |
| `reductions/OeisA247824.conjecture_2.R2.lean` | `HTTP 200` | Present (`R2.H1..H4` are `HTTP 404`); hardcodes `850`-fold `Function.iterate` into `H2`/`H3` and brute-forces odd-slope even numbers with `2` |
| `reductions/OeisA247824.conjecture_2.R3.lean` | `HTTP 404` | **First collision-free slot selected (`R3`)** |
| `reductions/OeisA247824.conjecture_2.R4.lean` | `HTTP 404` | Unused |

## 3. Mathematical Derivation & Modular Sieve Anatomy at `n = 1,322,164`

At Khai-Hoan Nguyen-Dang's counterexample $n_0 = 1,322,164$ ($2 < n_0$, target threshold $B_0 = n_0(n_0 - 1) = 1,748,116,320,732$):

1. **Prime Anchor & Upper Witness (`k = 31`):**
   - $\mathrm{prime}(1,322,164) = 20,868,473$ (certified by exact Eratosthenes sieve and recursive Lucas `(p - 1)` tree $2593 \to 2608559 \to 20868473$).
   - At $m^* = 2,636,932,401,176 > B_0$, $q^* = 81,744,924,555,067$ is prime (certified BOTH by deterministic trial division up to $\lfloor\sqrt{q^*}\rfloor = 9,041,289$ and by recursive Lucas `(p - 1)` tree $51637, 11969 \to 1579909 \to 81744924555067$ with base $a = 2$ and $q^* - 1 = 2 \cdot 3 \cdot 167 \cdot 51637 \cdot 1579909$), and
     $$q^* + p_{n_0} = 81,744,945,423,540 = 31 \times 2,636,933,723,340 = 31 \times (m^* + n_0).$$
   - Hence the witness set $S = \{m > 0 : (m + n_0) \mid (\mathrm{prime}(m) + \mathrm{prime}(n_0))\}$ is nonempty.
2. **Slope-Rank Localization (`16 ≤ k ≤ 30`):**
   - Rewriting $(m + n_0) \mid (p_m + p_{n_0})$ as $p_m = v_k(m) := k(m + n_0) - p_{n_0}$ for integer quotient $k \ge 1$, monotone prime-counting rank iteration (`trap_lower_sound`, `trap_upper_sound`) eliminates $k \le 15$ ($b \to 0$), eliminates $k \ge 31$ below $B_0$ ($a \to B_0$), eliminates $k \in \{18, 20, 21, 27\}$ outright (empty crossing intervals $L_k = U_k + 1$), and confines all remaining $11$ slopes to narrow crossing windows $[L_k, U_k]$ totaling **$1,383$ candidate pairs**.
3. **Modular Parity, Mod-3 & Least-Prime-Factor Sieve Across the $1,383$ Window Candidates:**
   - **Modular Parity (`odd_slope_parity_obstruction` / `odd_slope_forces_even_m`):** Whenever $k$ is odd and $m \ge 2$, $p_m + p_{n_0}$ is even, forcing $m + n_0$ even, hence $m \equiv n_0 \equiv 0 \pmod 2$. This algebraically eliminates all **$523$** odd-$m$ candidates across $k \in \{17, 19, 23, 25, 29\}$ (halving all odd-slope factor tables in `R3.lean`).
   - **Mod-3 Prime-Residue Obstruction (`mod3_obstruction_k_mod3_eq_1`, `mod3_obstruction_k_mod3_eq_2`):** Since $n_0 \equiv 1 \pmod 3$ and $p_{n_0} \equiv 2 \pmod 3$, $3 \mid v_k(m)$ whenever $(k \bmod 3, m \bmod 3) \in \{(1, 1), (2, 0)\}$, eliminating **$269$** additional candidates.
   - **Prime Divisors $5 \le q \le 649,123$:** Small primes $5 \le q \le 29$ eliminate **$284$** candidates, and explicit least prime divisors $31 \le q \le 649,123$ eliminate the remaining **$225$** composites ($523 + 269 + 284 + 225 = 1,301$ composites; slopes $16, 24, 28$ have zero primes left).
   - **82 Prime-Value Survivors (`H3`):** Exactly **$82$** values $v_k(m)$ across $k \in \{17, 19, 22, 23, 25, 26, 29, 30\}$ are prime, and local prime-gap / cluster fluctuations shift $\pi(v_k(m)) \neq m$ at every one of them (verified directly for all $19$ survivors at $k = 17$, where $\pi(v_{17}(m)) - m \in \{-4, -3, -2, -1, +1, +3, +5, +7, +8, +10\}$, jumping across $0$ whenever parity or small factors kill the exact crossing index).

## 4. Adversarial Verification, Negative Controls & Formal Replay

### Python Exact Integer Verifier (`verify_oeis_a247824_conj2.py`)

- **Static AST Audit:** `0` `ast.Assert` nodes (`0` raw `assert` substrings), `0` float literals, `0` `float()` calls, `0` true-division (`/`) nodes.
- **Determinism Gate:** `python3 -B` (`exit 0`) and `python3 -B -O` (`exit 0`) produce byte-identical stdout (`SHA-256: 65767d0e5cb137e461f6216057df2ed11f434d82a83665db2fc390f113a8ff5c`).
- **Total Exact Checks Passed:** `6,185`
- **Corrupted Negative Controls Rejected:** `8 / 8`
  1. `NC1`: 0-indexed `Nat.nth Nat.Prime m` (`m > 0`) rejected at `n = 3` (`9 ≠ 5`, `198/198` divergence on `3..200`).
  2. `NC2`: Omitting `0 < m` (`0 - 1 = 0` in `Nat`) rejected at `n = 11` (`0 ≠ 13`, collapses at `[1, 11, 71]`).
  3. `NC3`: Naive parity conjecture "`m + n` always even for `m, n ≥ 2`" rejected at `n = 2, m = 5` (`m + n = 7` odd, even slope `k = 2`).
  4. `NC4`: Unsound doubling initialization of `trap_upper` rejected at `n = 13, k = 3` (`b = 10` has `28 < 29 = p_{10}` yet misses twin-prime-gap root `m = 11, 31 = p_{11}`).
  5. `NC5`: Mutated composite divisor `d = 11` (replacing `d = 13`) at `k = 17, m = 5,439,832` rejected.
  6. `NC6`: Falsely marking prime survivor `k = 23, m = 1,217,243,860` (`v = 28,006,149,979`) as composite rejected.
  7. `NC7`: Invalid Lucas certificates (Carmichael `561` and quadratic-residue base `a = 4` on `81,744,924,555,067`) rejected.
  8. `NC8`: Empty-set `sInf ∅ = 0 < 1,748,116,320,732` nonemptiness omission rejected.

### Formal Lean 4 & OMA Linter Verification (`Lean 4.36.0`, commit `611c117bfaf7`)

| Gate | Target File | Command | Exit / Result |
| :--- | :--- | :--- | :--- |
| Lean 4 Kernel Compile | `OeisA247824CounterexampleCore.lean` | `/tmp/lean-slim/bin/lean -o ...` | `exit 0` (`0` warnings, `84` public theorems, `Init`-only) |
| Axiom Audit | `OeisA247824CounterexampleCore.lean` | `#print axioms` on 12 core theorems | `exit 0` (`[propext, Classical.choice, Quot.sound]` max; `0` `sorry`/`admit`/custom `axiom`/`native_decide`) |
| Fresh Kernel Replay | `OeisA247824CounterexampleCore.lean` | `/tmp/lean-slim/bin/leanchecker --fresh` | `exit 0` |
| Paranoid Kernel Replay | `OeisA247824CounterexampleCore.lean` | `/tmp/lean-slim/bin/leanchecker-paranoid --fresh` | `exit 0` |
| OMA Static Code Gate | `OeisA247824CounterexampleCore.lean` | `python3 -I tools/lint.py --code` | `exit 0` (`"ok": true, "errors": []`) |
| OMA Reduction Gate | `reductions/OeisA247824.conjecture_2.R3.lean` | `python3 -I tools/lint.py ... data/catalog.json` | `exit 0` (`"ok": true, "errors": []`) |
| Lean 4 Stub Typecheck | `OeisA247824.conjecture_2.R3.lean` | `/tmp/lean-slim/bin/lean` vs exact `247824` signature stub | `exit 0` (`0` warnings) |

## 5. Literature-Discovery Gate Log (`2026-12-15 UTC`)

| Source Family | Query / Route | Status | Primary Results & Access Level | Comparison to Target |
| :--- | :--- | :--- | :--- | :--- |
| Consensus | Direct MCP connector unavailable; web fallback `site:consensus.app "A247824" OR "1409.5685"` | `unavailable` (connector) / `searched` (public index) | No indexed counterexample paper on `consensus.app` | Coverage gap noted; primary OEIS and formal-conjectures sources inspected directly |
| alphaXiv | `site:alphaxiv.org "A247824" OR "1409.5685"`, `site:alphaxiv.org "1409.5685" OR "Zhi-Wei Sun" "prime-counting"` | `searched` | Z.-W. Sun `alphaxiv.org/abs/1211.1588` (related prime-representation conjectures; abstract/metadata) | Background by same proposer; does not contain Oct 2026 disproof |
| arXiv | `site:arxiv.org "A247824" OR "1409.5685"`, `"A247824" Zhi-Wei Sun prime m + n` | `searched` | Z.-W. Sun, `arXiv:1409.5685` / *Ramanujan J.* 42(1) (2017), 59–67; `arXiv:1309.1679v9` (2020) citing A247824 verification to $10^5$ (snippets + OEIS bibliography) | Original conjecture source ($a(n)$ existence + $a(n) < n(n-1)$ for $n > 2$) |
| HexagonMath | `site:hexagonmath.org "A247824" OR "247824" OR "Sun"` | `searched` | Z.-W. Sun profile (`hexagon:2612.00791v1`, etc.); no A247824 disproof preprint posted on HexagonMath as of `2026-12-15` | Confirms disproof was published via OEIS A247824 / author's research page rather than HexagonMath |
| Specialist Sources (OEIS, Nguyen-Dang Page, zbMATH, MathOverflow, OMA) | `oeis.org/search?q=id:A247824&fmt=json`, `oeis.org/A247824/b247824.txt`, `sites.google.com/view/nguyen-dang-khai-hoan/activities/research`, `site:zbmath.org`, `site:mathoverflow.net`, `formal-conjectures` `247824.lean`, `open-math-agents` `R1.lean` & `R2.lean` | `searched` | Full OEIS JSON revision 90 + 100,000-row `b247824.txt` + Khai-Hoan Nguyen-Dang's Oct 30, 2026 OEIS comment & research listing (`A247824: a(n) < n*(n-1) wrong`) + full Lean source of `247824.lean`, `R1.lean`, `R2.lean` (full text + exact replay) | Exact match to counterexample $n = 1,322,164$, $a(1,322,164) = 2,636,932,401,176 > 1,748,116,320,732$ |

## 6. Artifact Manifest, Verdicts & Resume Checkpoint

| Deliverable Filename | Size (Bytes) | SHA-256 Digest |
| :--- | ---: | :--- |
| `OeisA247824CounterexampleCore.lean` | `53,311` | `70f01d9f6767305bd4581435b575d61d08ce96f83480343d65c0aa3c5adb27c2` |
| `verify_oeis_a247824_conj2.py` | `25,567` | `787d1860ad7fd361fdc9bec21a0f339028ae9ec6942e50949744b1f807b9b31e` |
| `OeisA247824.conjecture_2.R3.lean` | `29,250` | `45f5507a5f3aaeb04518bf308ff7589d436dc82e359976d491905de5b74e9cf4` |

- **Claim Verdict:**
  - Raw Zhi-Wei Sun universal bound ($\forall n > 2, a(n) < n(n-1)$): **`FALSIFIED`** (at $n = 1,322,164$, conditional on prime-rank localization `R3.H2` + `R3.H3` beyond our $9.5 \times 10^7$ sieve table; witness divisibility and primality of $20,868,473$ and $81,744,924,555,067$ are unconditionally kernel-certified).
  - Zero-Mathlib `Init`-only formal core (`OeisA247824CounterexampleCore.lean`, `84` public theorems including Lucas primality of $20,868,473$ and $81,744,924,555,067$, parity/mod-3 obstructions, 15-window composite sieve to 82 prime survivors, and conditional master disproof) & `R3` reduction (`OeisA247824.conjecture_2.R3.lean`): **`FORMAL_VERIFIED`**.
  - Computational alignment ($n = 1..5000$ vs `b247824.txt`; dual-oracle $n = 1..1000$ + $k \in \{15, 16, 17\}$ fixed-point traps + 1,383-candidate primality/factor audit): **`FINITE_VERIFIED`** (`6,185` checks, `8/8` negative controls rejected).
- **Novelty Verdict:** `KNOWN` (counterexample discovered by Khai-Hoan Nguyen-Dang, Oct 30, 2026; `R3` provides a cleaner, parity-compressed, iterate-decoupled Left to Solve formal reduction alongside a zero-Mathlib `Init`-only Lucas + modular-sieve core).
- **Adoption Status:** `RESEARCH_ONLY` (ready for human-authorized submission to `lefttosolve2/open-math-agents` as `reductions/OeisA247824.conjecture_2.R3.lean` and archival in `LeftToSolve-Storage`).
- **Resume Checkpoint:** Close step obligations `OeisA247824.conjecture_2.R3.H1` (certify `Nat.nth Nat.Prime 1322163 = 20868473` and witness nonemptiness), `R3.H2` (certify crossing-window bounds via analytic Chebyshev/Dusart brackets + prime-counting endpoints), and `R3.H3` (certify `Nat.primeCounting v ≠ m` at the 82 prime survivors) once `R3.lean` is merged on `main`.
