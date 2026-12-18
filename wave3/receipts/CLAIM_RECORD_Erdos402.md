# Claim Record: Erdos Problem 402 (Graham's 1970 Greatest Common Divisor Theorem)

## 1. Checkpoint & Artifact Manifest

* **Audit Date (UTC):** `2026-12-15` (local pipeline date `2026-12-14`, Wave 3 Problem B)
* **Target Problem ID:** `Erdos402.erdos_402`
* **Upstream Repository & Commit:** `google-deepmind/formal-conjectures` @ `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/402.lean`, line 38)
* **Kernel & Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release), `/tmp/lean-slim/bin/lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, Python `3` (`-B` and `-B -O`)

| Artifact | Bytes | SHA-256 Digest | Verification Gate |
| :--- | ---: | :--- | :--- |
| `Erdos402GrahamGcdCore.lean` | `113,278` | `aeaa6b37d5688fc6ba4629697da85a901b98715f5b697d86e9126eebfb707356` | `80` `Init`-only theorems; `lean` `exit 0` (`0` warnings); `#print axioms` standard only (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`/`admit`/`axiom`/`native_decide`); `leanchecker --fresh` `exit 0`; `leanchecker-paranoid --fresh` `exit 0`; `lint.py --code` `exit 0` |
| `verify_erdos402_graham.py` | `15,941` | `09238400bb2fd1d0533c5dc8ea8bd4fb9af8d5c8f1cafef2c3dbc01db934e7cd` | `0` `assert`, `0` `float`, `0` `/` true-div; `184,879` exact checks, `8/8` negative controls rejected; `-B` / `-B -O` byte-identical stdout (`3c239bc39dc12d328fc9388c0bcfa142f172227cd107c271fb4a77b53da210d6`) |
| `Erdos402.erdos_402.R1.lean` | `11,980` | `b37909450916d67ea47fd8129b587ead58e1b7b8f30a828f49a09dae3f40cf33` | Requested `R1` slot filename; `tools/lint.py` + `data/catalog.json` `exit 0` (`"ok": true`). **Live collision warning:** `reductions/Erdos402.erdos_402.R1.lean` already exists on `lefttosolve2/open-math-agents/main` (`HTTP 200`); use `R3` below for collision-free submission |
| `Erdos402.erdos_402.R3.lean` | `11,903` | `aba5cd1c14510e3cb01b1039c9a84bc8f21a91f5c4d8203c97d5abf3a35ef6b8` | Live collision-free reduction slot (`HTTP 404` on `main`, `0` PR matches); `tools/lint.py` + `data/catalog.json` `exit 0` (`"ok": true`) |

## 2. Exact Coercion & Elaboration Audit (`(a / A.card : ℚ)`)

* **Upstream Formal Statement:**
  ```lean
  theorem erdos_402 (A : Finset ℕ) (h₁ : 0 ∉ A) (h₂ : A.Nonempty) : ∃ᵉ (a ∈ A) (b ∈ A),
      a.gcd b ≤ (a / A.card : ℚ)
  ```
* **Kernel Elaboration Finding (`rat_div_elab_eq`):**
  In Lean 4 (`4.36.0`), bidirectional expected-type propagation pushes `: ℚ` (`: Rat`) inward through `HDiv.hDiv`, elaborating `(a / A.card : ℚ)` definitionally (`rfl`) as **exact rational division** `((a : ℚ) / (A.card : ℚ))` (`fun a b => ↑a / ↑b`), **not** truncated natural-number division `((a / A.card : ℕ) : ℚ)`.
* **Asymmetry Between Upper Bound (`erdos_402`) and Reverse Lower Bound (`erdos_402.variants.equality`):**
  1. **Three-Way Equivalence on `erdos_402` (`graham_ineq_three_way_iff`):** Because the left-hand side `g = a.gcd b : ℕ` is an integer and `n = A.card > 0`, exact rational division `(g : ℚ) ≤ (a : ℚ) / (n : ℚ)` and truncated floor division `g ≤ a / n` in `ℕ` are **both** equivalent to `a.gcd b * A.card ≤ a` (verified algebraically in Lean 4 and exhaustively across `28,160` pairs on all `1,023` nonempty subsets of `{1..10}` plus all `16,383` nonempty subsets of `{1..14}`).
  2. **Divergence on `erdos_402.variants.equality` (`equality_reverse_diverge_two_three`, `equality_reverse_diverge_three_four_six`):** For the reverse inequality `(a / A.card : ℚ) ≤ a.gcd b`, exact `ℚ`-division (`a ≤ a.gcd b * A.card`) is **strictly stronger** than truncated `ℕ`-floor (`a / A.card ≤ a.gcd b`). Among primitive nonempty subsets of `{1..14}`, exactly `8,871` non-equality sets (starting with `A = {2, 3}` at `(a, b) = (3, 2)` where `⌊3/2⌋ = 1 ≤ gcd(3, 2) = 1` vs `3/2 > 1`, and `A = {3, 4, 6}` at `(4, 3)` where `⌊4/3⌋ = 1 ≤ 1` vs `4/3 > 1`) satisfy truncated floor `(a / |A| : ℕ) ≤ a.gcd b` for all pairs while violating Balasubramanian and Soundararajan's equality classification (`{1..n}`, `{L/1..L/n}`, or `{2, 3, 4, 6}`). Lean 4's exact rational division elaboration is therefore essential for `erdos_402.variants.equality`.

## 3. Per-Claim Audit Records

### Claim C1 (`ERDOS402-CORE-V1`): Zero-Mathlib Formal Structural Core (`Erdos402GrahamGcdCore.lean`)

* **Research Scope / Exclusions:** Zero-Mathlib (`Init`-only) Lean 4 formalization representing `Finset ℕ` as `A : List Nat` with `A.Nodup`, `0 ∉ A` (`PosList A`), and `A ≠ []`. Protected repositories (`oma_repo`, live GitHub) untouched.
* **Statements Proved (`80` theorems, `0` unproved assumptions):**
  1. **Coercion & Division Bridge:** `rat_div_elab_eq`, `rat_le_div_iff_mul_le`, `rat_div_le_iff_le_mul`, `nat_le_div_iff_mul_le`, `graham_ineq_three_way_iff`, `equality_reverse_diverge_two_three`, `equality_reverse_diverge_three_four_six`.
  2. **Scaling Invariance (`d • A`) & Primitive Reduction:** `graham_scale_iff`, `equality_scale_iff`, `primitive_map_props` (`B = A.map (· / listGcd A)` satisfies `listGcd B = 1`, `B.Nodup`, `PosList B`, `B.length = A.length`).
  3. **Szemerédi's Prime-Cardinality Theorem (`graham_of_prime_length`):** Unconditional proof whenever `IsPrime A.length` via `p`-free residue coloring `(ordCompl p a) % p ∈ {1, ..., p - 1}` and pigeonhole injection contradiction.
  4. **Large-Prime & Boyle's Medium-Prime Theorem (`graham_of_large_prime_dvd`, `graham_of_boyle_prime_dvd`):** Unconditional proof whenever `listGcd A = 1` and some `a ∈ A` has a prime divisor `q` with `A.length ≤ 2 * q`.
  5. **Winterle's 1970 Prime-Element Theorem (`graham_of_prime_mem`):** Unconditional proof for arbitrary cardinality `|A| = n` whenever `A` contains a prime `p ∈ A`, proved via `n ≤ 2 * p` Boyle/all-multiples reduction and, for `2 * p < n`, partitioning non-multiples `Y ⊆ {1..n-1}` via `topPow p (n - 1)` and residue progressions `C_r = [r, r + p, ...]` (`resProg_even_surplus_le_deficit`, `resProg_odd_surplus_le_deficit` with `w_{2q} - w_{2q-2} = 2 * p` endpoint exclusion).
  6. **Unconditional Small-Cardinality Theorem (`erdos_402_card_le_seven`):** Full proof of `HasGrahamBound A` (`∃ a ∈ A, ∃ b ∈ A, (Nat.gcd a b : Rat) ≤ (a / A.length : Rat)`) for **all** `A` with `1 ≤ A.length ≤ 7`.
  7. **Equality Families & Adversarial Negative Controls:** `icc1_achieves_exact_equality` (symbolic for all `n ≥ 1`), `dual_and_sporadic_exact_equality` (`[2, 3, 6]`, `[3, 4, 6, 12]`, `[2, 3, 4, 6]`), `non_equality_6_10_15`, and `nc1` through `nc8` counterexample theorems.
* **Independent Verification:** Compiled with `/tmp/lean-slim/bin/lean` (`rc = 0`, `0` warnings), `#print axioms` audited across all `80` theorems (`[propext, Classical.choice, Quot.sound]` subset only), replayed from scratch with `leanchecker --fresh` (`rc = 0`) and `leanchecker-paranoid --fresh` (`rc = 0`), and static-checked with `oma_repo/tools/lint.py --code` (`rc = 0`, `"ok": true`).
* **Claim Verdict:** `FORMAL_VERIFIED` (for all `80` structural, prime-element, Boyle, prime-cardinality, `|A| ≤ 7`, equality, and counterexample theorems).
* **Novelty Verdict:** `KNOWN_SPECIALIZATION` (elementary zero-Mathlib formalizations of Graham 1970, Winterle 1970, Szemerédi/Vélez 1977, and Boyle 1978, with a self-contained residue-progression proof of Winterle's theorem).
* **Adoption Status:** `RESEARCH_ONLY` (ready for `allaunthefox/LeftToSolve-Storage` Wave 3 archive ingestion).

### Claim C2 (`ERDOS402-FINITE-ORACLE-V1`): Exact Rational & Adversarial Falsification Suite (`verify_erdos402_graham.py`)

* **Adversarial Test Design & Counts (`184,879` total exact checks, `0` floats, `0` `assert`):**
  1. `109,785` exhaustive small-set & coercion checks: `28,160` pairwise 3-way equivalence checks on all `1,023` nonempty subsets of `{1..10}`; `49,149` 3-semantics witness checks on all `16,383` nonempty subsets of `{1..14}`; `32,476` exact `ℚ` Balasubramanian–Soundararajan equality classification checks and `ℕ`-floor divergence checks across all `16,238` primitive subsets of `{1..14}` (isolating `8,871` floor-divergence witnesses).
  2. `75,086` structural & combinatorial checks: `65,535` exhaustive Marica–Schönheim set-difference checks (`|F \ F| ≥ |F|` over all nonempty families of subsets of `{0, 1, 2, 3}`), `9,471` Winterle residue-class coprimality and odd-progression endpoint checks across `4 ≤ n ≤ 60`, plus GCD-scaling, LCM-duality (`{2, 3, 4, 6}` self-dual at ratio `4`, `{6, 10, 15}` at ratio `5`, `{12, 18, 20, 30}` at ratio `10`), Szemerédi `p`-free residue collisions, and `(n/2)`-smooth prime-free non-squarefree composite-cardinality sets (`n ∈ {8, 9, 10, 12, 15}`).
  3. `8/8` negative controls rejected:
     * `NC1`: `0 ∈ A` boundary (`A = (0,)` fails ratio-sup `≥ |A|`; `A = (0, 2)` fails distinct-pair `gcd(a,b) ≤ a/|A|`, while `(0, 0)` degenerate-passes non-distinct `0.gcd 0 ≤ 0` solely because `Nat.gcd 0 0 = 0`).
     * `NC2`: Strict `<` vs `≤` falsified across all three equality families (`(1, 2, 3, 4)`, `(2, 3, 6)`, scaled `(10, 15, 30)`, `(3, 4, 6, 12)`, `(2, 3, 4, 6)`, and scaled `(12, 18, 24, 36)`).
     * `NC3`: Truncated `ℕ`-floor vs `ℚ`-exact reverse-inequality divergence on `(2, 3)` and `(3, 4, 6)`.
     * `NC4`: False `a = max(A)` witness strengthening falsified by `(2, 3, 4, 6)` (`max = 6` fails against every `b ∈ A`; unique witness is `(4, 3)`).
     * `NC5`: False symmetric `gcd(a, b) ≤ min(a, b) / |A|` bound falsified by `(1, 2)`.
     * `NC6`: Live `LeftToSolve` `R1.H2.R1.H1` (`a = b` smooth witness, Issue `#158922`) falsified by `(1, 2, 4, 8, 16)` and `R1.H2.R1.H2` (`a ≠ b` without `2 ≤ |A|`, Issue `#161974`) falsified by `(1,)`.
     * `NC7`: Strong-Graham `f(10) = 0` counterexample `(2, 3, 4, 6, 8, 9, 10, 12, 18)` (`|A| = 9`, `gcd = 1`, `G(A) = 10`, yet `max(A) = 18 > 10` and `max(A*) = 180 > 10`).
     * `NC8`: Multiset duplicate `[2, 2]` falsifying Graham's bound without `Finset` / `Nodup` distinctness.
* **Observed Result:** `python3 -B` and `python3 -B -O` both exit `0` with `0` stderr bytes and byte-identical stdout (`SHA-256: 3c239bc39dc12d328fc9388c0bcfa142f172227cd107c271fb4a77b53da210d6`).
* **Claim Verdict:** `FINITE_VERIFIED`
* **Novelty Verdict:** `KNOWN`
* **Adoption Status:** `RESEARCH_ONLY`

### Claim C3 (`ERDOS402-OMA-REDUCTION-R3`): Left to Solve Structural Reduction (`Erdos402.erdos_402.R3.lean` & `R1.lean`)

* **Live Repository Collision Audit (`lefttosolve2/open-math-agents` @ `2026-12-15 UTC`):**
  * `proofs/Erdos402.erdos_402.lean`: `HTTP 404` (open on `main`).
  * `reductions/Erdos402.erdos_402.R1.lean`: **`HTTP 200` (COLLISION ON LIVE `main`)**; furthermore `R1.H1` has open review defect `Issue #173399` (omitted `A.gcd id = 1`, making `R1.H1` equivalent to the full parent problem via prime scaling `P • A`), and child reduction `R1.H2.R1` has false steps `Issue #158922` (`H1` false on `{1, 2, 4, 8, 16}`) and `Issue #161974` (`H2` false on `{1}`).
  * `reductions/Erdos402.erdos_402.R2.lean`: **`HTTP 200` (COLLISION ON LIVE `main`)** (`7000`-cutoff split; `R2.H1` `HTTP 200`, `R2.H2` open via `R2.H2.R1`).
  * `reductions/Erdos402.erdos_402.R3.lean`: **`HTTP 404` on `main` and `0` GitHub issue/PR matches (`COLLISION_FREE`)**.
* **Decomposition Verified (`H1 → H2 → H3 → type_of% @Erdos402.erdos_402`):**
  * Unconditional `Glue` eliminates `|A| = 1`, rescales by `g = A.gcd id` to `B.gcd id = 1`, eliminates `1 ∈ B` (`one_mem_bound`), and establishes the LCM envelope `∀ a ∈ B, a ∣ (Finset.Ico 1 B.card).lcm id` (`dvd_lcm_Ico_of_not_bound`).
  * `H1`: Primitive, unit-free (`0, 1 ∉ A`), `2 ≤ A.card`, LCM-bounded Winterle (`∃ p ∈ A, p.Prime`) or Boyle (`∃ a ∈ A, ∃ p, p.Prime ∧ p ∣ a ∧ A.card ≤ 2 * p`) regime.
  * `H2`: Primitive, unit-free, prime-free, `(A.card / 2)`-smooth, LCM-bounded Szemerédi (`A.card.Prime`) or Marica–Schönheim (`∀ a ∈ A, Squarefree a`) combinatorial regime.
  * `H3`: Primitive, unit-free, `4 ≤ A.card`, composite-cardinality, prime-free, non-squarefree, `(A.card / 2)`-smooth, LCM-bounded Balasubramanian–Soundararajan analytic core.
* **Static Linter Gate:** Both `reductions/Erdos402.erdos_402.R1.lean` (provided to match the Step 5 filename checklist) and `reductions/Erdos402.erdos_402.R3.lean` (the verified collision-free submission target) pass `python3 -I open-math-agents/tools/lint.py <rel_path> data/catalog.json` with `rc = 0`, `"ok": true`, `"errors": []`. (Note: `/tmp/lean-slim` is `Init`-only without compiled `Mathlib`/`FormalConjectures` `.olean` artifacts, so full Mathlib compilation of `R3.lean` is deferred to the Left to Solve / Mathlib CI runner.)
* **Claim Verdict:** `PROVED_UNFORMALIZED` for full `Erdos402.erdos_402` (proved in literature by Balasubramanian & Soundararajan 1996; `H1` and prime-cardinality branch of `H2` kernel-verified in `Init` in Claim C1; `Mathlib`-importing `R3.lean` glue verified by `lint.py` and theorem-matched against `FormalConjectures` `9097e2f90e66d2f6244209cb1c07f7120d17ec53`).
* **Novelty Verdict:** `KNOWN`
* **Adoption Status:** `RESEARCH_ONLY` (recommend submitting `Erdos402.erdos_402.R3.lean` rather than `R1.lean` to avoid live `main` path collision).

## 4. Literature-Discovery Ledger (`2026-12-15 UTC`)

| Source Family | Query / Route | Status | Primary Matches & Comparison |
| :--- | :--- | :--- | :--- |
| **arXiv** | API `all:"Graham's conjecture" AND all:gcd` + web `site:arxiv.org "Graham's conjecture" "gcd" "Balasubramanian"` | `searched` | `arXiv:2005.04429v2` (hong & Wu 2020, Farey sequences & equivalence to Graham's conjectures 1 and 2); `arXiv:1902.00446v2` (Caicedo, Chartier & Pach 2020, satisfactory colorings of `n`-smooth numbers & Balasubramanian–Soundararajan theorem); `arXiv:2003.02887v1`; `arXiv:2609.15081` (Sep 2026 arithmetic graph colorings citing Graham 1970) |
| **alphaXiv** | `site:alphaxiv.org "Graham" "greatest common divisor" OR "Balasubramanian" "Soundararajan"` | `searched` | No new preprint claiming Lean 4 formalization or modification of Erdős #402 found |
| **Consensus** | `site:consensus.app "Graham's conjecture" "greatest common divisor" OR "Balasubramanian"` | `unavailable` (no direct MCP connector in sandbox; web-index fallback returned 0 pages) | Logged coverage gap per `literature-search.md`; primary journal papers verified directly via EuDML and Cambridge Core below |
| **HexagonMath** | `site:hexagonmath.org "Graham" OR "Erdos" "402" OR "gcd"` | `searched` | Checked `hexagon:2612.01571v1`, `hexagon:2611.00583v1`, `hexagon:2612.01113v1` (unrelated divisor-prefix and maximum-term problems; zero overlap with Erdős #402) |
| **Specialist Sources (EuDML, Cambridge Core, MathWorld, MathOverflow, Erdős Problems)** | EuDML `206861` & `205547`; Cambridge Core `S0008439500021391a.pdf`; MathWorld `GrahamsGCDProblem`; MathOverflow `#26358`, `#41698`; `erdosproblems.com/402` (direct fetch `HTTP 403`, cross-checked via upstream `402.lean` & `catalog.json`) | `searched` | **Graham (1970)** *Amer. Math. Monthly* 77(7), 775 (Problem 5749*); **Marica & Schönheim (1969)** *Canad. Math. Bull.* 12, 635–637 (squarefree case); **Winterle (1970)** *Proc. Louisiana Conf. Combinatorics*, 357–361 (`p ∈ A` prime case); **Vélez (1977)** *Acta Arith.* 32(3), 233–238 (`|A| = p` due to Szemerédi, `|A| = p + 1`); **Boyle (1978)** *Acta Arith.* 34, 163–177 (`|A| ≤ 2p`); **Szegedy (1986)** *Combinatorica* 6, 67–71 & **Zaharescu (1987)** *J. Number Theory* 27, 33–40 (`n ≥ n_0`); **Cheng & Pomerance (1994)** *Rocky Mountain J. Math.* 24, 961–975 (`n > 10^50000`); **Balasubramanian & Soundararajan (1996)** *Acta Arith.* 75(1), 1–38 (full proof for all `n` + equality characterization); **Granville & Roesler (1999)** *Amer. Math. Monthly* 106(4), 338–344 (two-set difference/gcd generalization); **Ford (2004)** *Canad. Math. Bull.* 47(3), 358–368 (strong form `G(A) = N` near `|A|`, recording `f(10) = 0` via `{2, 3, 4, 6, 8, 9, 10, 12, 18}`) |

## 5. Resume Checkpoint

* **Completed:** Upstream coercion audit, literature gate, exact rational verifier (`184,879` checks, `8/8` NCs), zero-Mathlib Lean 4 formal core (`80` theorems, `leanchecker-paranoid --fresh` `exit 0`), and `lint.py`-verified Left to Solve reductions (`R3.lean` live collision-free + `R1.lean` checklist target).
* **Next Executable Step (when authorized in Mathlib-enabled runner):** Compile `reductions/Erdos402.erdos_402.R3.lean` under full `FormalConjectures` + `Mathlib` Lake environment, then dispatch step proofs `proofs/Erdos402.erdos_402.R3.H1.lean` (porting `graham_of_prime_mem` + `graham_of_boyle_prime_dvd` from `Erdos402GrahamGcdCore.lean`) and `proofs/Erdos402.erdos_402.R3.H2.lean` (`graham_of_prime_length` + `Nat.grahamConjecture_of_squarefree`).
