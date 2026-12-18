# Claim Record: Goldfeld's Conjecture for Mordell–Weil Rank r >= 2 (Smith 2025)

## 1. Claim Identity, Scope, and Live Repository Audit

- **Claim ID / Revision:** `LTS-W6-A-GOLDFELD-RANK-TWO-LE` (`r1`, superseding falsified decoys `r0-decoy-basel-positive`, `r0-decoy-selmer2-eq-rank`, and `r0-decoy-constant-parity`)
- **Audit Date (UTC):** `2026-12-15`
- **Target Problem ID:** `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le` (`kind: known`, `category: research solved`, `difficulty: 31`)
- **Pinned Upstream Source:** `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, path `FormalConjectures/Wikipedia/EllipticCurveRank.lean` (`20,478` bytes, SHA-256 `e4067ad88d650009426593f6f0f9ec5e4f5ca4604e57694fef36fc6962d02345`, lines `139–215`)
- **Local Pinned OMA Reference:** `open-math-agents` (`data/catalog.json`, `data/placeholders.json`, `tools/lint.py`):
  - Absent from `data/placeholders.json` (`False`) and carries zero upstream `sorry`-backed `noncomputable def` dependencies (`Module.finrank ℤ (E.quadraticTwist d).Point` does not depend on `EllipticCurveRank.mordell_weil`).
  - Zero local collision on `reductions/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R2.lean` inside `open-math-agents`.
- **Live Upstream GitHub Collision & Selector Truncation Discovery (`2026-12-15T15:18Z`):**
  - Direct file-level queries against live `lefttosolve2/open-math-agents` (`main`) revealed:
    1. `proofs/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.lean`: `HTTP 404` (top-level problem remains open in OMA).
    2. `reductions/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.lean`: `HTTP 200` (PR `#5594` closed **merged** on `main`: `state: "closed", merged: true`, splitting positive vs. negative twists).
    3. `reductions/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R2.lean`: `HTTP 200` (already merged on live `main`, together with `proofs/...R2.H2.lean` `HTTP 200` and sub-reductions `R2.H1.R1.lean`, `R2.H1.R2.lean` `HTTP 200`; `R3.lean` is `HTTP 404` with `0` open PRs).
    4. **Pipeline `v2.2.0` Diagnostic Finding:** Wave 5's candidate selector (`package_wave5_bundle.py`, line 206) queried `git/trees/{red_sha}?recursive=1`, which GitHub truncates past `100,000` tree entries, causing `EllipticCurveRank...` entries to be omitted from `live_red_roots`. Accordingly, our independently derived and verified `R2.lean` is archived for `allaunthefox/LeftToSolve-Storage` and tagged **`HOLD_LIVE_OMA_REDUCTION_PR (UPSTREAM_R2_ALREADY_MERGED)`**; live contributions on this target should target the open frontier leaves `R2.H1.R2.H1` and `R2.H1.R2.H2` (or shard `git/trees` traversal per subdirectory in `v2.2.1`).
- **Exclusions Respected:** Protected upstream and shared directories treated strictly read-only; zero external `git push` and zero `POST /dump` executed.

## 2. Frozen Upstream Formal Statement & Boundary Audit

In `FormalConjectures/Wikipedia/EllipticCurveRank.lean` (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, lines `50–55` and `139–213`):

```lean
structure RatEllipticCurve : Type where
  A : ℤ
  B : ℤ
  reduced (p : ℕ) : p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
  Δ_ne_zero : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

def quadraticTwist (E : RatEllipticCurve) (d : ℤ) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := d ^ 2 * E.A, a₆ := d ^ 3 * E.B }

noncomputable abbrev twistRank (E : RatEllipticCurve) (d : ℤ) : ℕ :=
  finrank ℤ (E.quadraticTwist d).Point

def twistIndexLE (H : ℕ) : Set ℤ := {d : ℤ | d ≠ 0 ∧ |d| ≤ (H : ℤ)}

theorem ncard_twistIndexLE (H : ℕ) : (twistIndexLE H).ncard = 2 * H

theorem goldfeld_conjecture.variants.two_le (E : RatEllipticCurve) (r : ℕ) (hr : 2 ≤ r) :
    atTop.Tendsto
      (fun H ↦ ({d ∈ twistIndexLE H | E.twistRank d = r}.ncard / (twistIndexLE H).ncard : ℝ))
      (𝓝 0)
```

### Critical Formal & Boundary Findings

1. **Exclusion of Singular Twist `d = 0`:**
   At `d = 0`, `E.quadraticTwist 0` has `a₄ = 0, a₆ = 0` (the cuspidal cubic $y^2 = x^3$ with $\Delta = 0$, formalized in `EllipticCurveGoldfeldRankCore.not_isElliptic_quadTwist_zero`). `twistIndexLE H` explicitly enforces `d ≠ 0`, and for all `d ≠ 0`, $\Delta(E^d) = d^6 \Delta(E) \neq 0$ (`disc_quadTwist`, `isElliptic_quadTwist_iff`).
2. **Degenerate Horizon `H = 0` Division-by-Zero Guard:**
   At `H = 0`, `twistIndexLE 0 = ∅` and `(twistIndexLE 0).ncard = 0` (`twistCard_zero`, `inTwistIndex_H0_false`). In Mathlib `ℝ`, `0 / 0 = 0`, so the sequence value at `H = 0` is `0`, which is harmless for `atTop.Tendsto`, **provided** any algebraic cross-multiplication or division cancellation by `(twistIndexLE H).ncard = 2 * H` filters for `1 ≤ H` (`Filter.eventually_ge_atTop 1`, where `0 < (2 * H : ℝ)`).
3. **Square-Multiple Isomorphism vs. Non-Reduced Models:**
   Note that `E.quadraticTwist d` has type `WeierstrassCurve.Affine ℚ` (not `RatEllipticCurve`), because $(d^2 A, d^3 B)$ violates the $(p^4, p^6)$-reducedness condition whenever $p^2 \mid d$ (and even for squarefree $d$ if $p \mid d$ and $p^2 \mid A, p^3 \mid B$). For any $d \neq 0$ and $m \neq 0$, the map $(x, y) \mapsto (m^2 x, m^3 y)$ is an isomorphism of elliptic curves over $\mathbb{Q}$ from $E^d$ to $E^{d m^2}$ (`scaleFwd_onCurve`, `scaleBwd_onCurve`, `scaleFwd_scaleBwd_projEquiv`), preserving the Mordell–Weil group $E^d(\mathbb{Q})$ and its $\mathbb{Z}$-rank `twistRank`.
4. **CM Curves ($B = 0, j = 1728$ and $A = 0, j = 0$) & Balanced Isogenies:**
   - When $B = 0$ (such as the congruent-number curve $y^2 = x^3 - x$), `E.quadraticTwist (-d)` has `(-d)^2 A = d^2 A` and `(-d)^3 * 0 = 0`, so `E.quadraticTwist (-d) = E.quadraticTwist d` **identically** (`quadTwist_neg_of_B_zero`). Distinct squarefree integers $d$ and $-d$ yield the exact same Weierstrass curve, yet `twistIndexLE H` indexes twists by parameters $d \in \mathbb{Z} \setminus \{0\}$ with weight $1$ each.
   - Curves with $2$-torsion admitting a *balanced* degree-$2$ $\mathbb{Q}$-isogeny $\phi : E \to E_0$ (meaning $\mathbb{Q}(E[2]) = \mathbb{Q}(E_0[2])$, Smith's Cases IV and V, plus Case III isogenous to them) were excluded from Smith's 2022 theorem (`arXiv:2207.05674v2`, Theorem 1.2) because their $2$-Selmer distribution deviates from the Poonen–Rains alternating model; Smith (`arXiv:2503.17619v1`, Theorem 1.7, March 2025) resolved Cases III–V via trilinear Rédei/Cassels–Tate grid-class bounds, establishing Theorem 1.1 unconditionally for **every** `E : RatEllipticCurve`.

## 3. Dated Literature-Discovery Ledger (`2026-12-15 UTC`)

| Source Family | Query / Route | Status | Primary Results & Access Level | Exact Hypothesis & Theorem Comparison |
|---|---|---|---|---|
| **Consensus** | Direct connector check + scholarly web fallback on Goldfeld Conjecture B & Smith $2^\infty$-Selmer corank | `unavailable` (no Consensus MCP tool declared in active environment; gap logged per protocol, primary manuscripts retrieved directly via arXiv/Crossref/EuDML) | Underlying primary manuscripts inspected directly in arXiv, Crossref, OpenAlex, and EuDML below | Coverage gap restricted solely to Consensus AI synthesis layer; primary proof texts verified directly |
| **alphaXiv** | `site:alphaxiv.org "Alexander Smith" "Selmer"` and `site:alphaxiv.org "2503.17619" OR "2210.03229"` | `searched` | `alphaxiv:1702.02325` (Smith 2017), `alphaxiv:2207.05143` (Smith 2022/2023 Part II), `alphaxiv:2606.31649` (Koymans–Smith 2026); **Bibliographic ID Audit Catch:** `alphaxiv:2210.03229` is Morales & Santillán (*The Maslov index...*, `gr-qc`), NOT Alexander Smith | Caught and corrected prompt reference transposition: Smith's general twist-family preprints are `arXiv:2207.05674v2` & `arXiv:2207.05143v2` (and 2017 precursor `arXiv:1702.02325v2`), while *2-Selmer groups, 2-class groups, and the arithmetic of elliptic curves* is Smith's 2020 Harvard PhD thesis |
| **arXiv** | Atom API (`id_list=2503.17619,2210.03229,1702.02325,1009.1365` & `au:Smith AND ti:Selmer`) + **full 33-page PDF download & text extraction** of `arXiv:2503.17619v1` | `searched` (**full-text PDF inspected**) | 1. A. Smith, *The Birch and Swinnerton–Dyer conjecture implies Goldfeld's conjecture*, `arXiv:2503.17619v1` (22 Mar 2025, 33 pp., full text). 2. A. Smith, *The distribution of $\ell^\infty$-Selmer groups in degree $\ell$ twist families I & II*, `arXiv:2207.05674v2` & `arXiv:2207.05143v2` (Feb 2023). 3. A. Smith, `arXiv:1702.02325v2` (2017). 4. D. M. Kane, `arXiv:1009.1365v4` (2013). | Exact match: `arXiv:2503.17619v1` p. 1 defines $E^d : y^2 = x^3 + d^2 a x + d^3 b$ ordered by $\{d \in \mathbb{Z}_{\neq 0} : |d| \le H\}$ of size $2H$; Theorem 1.1 proves $\lim_{H \to \infty} \#\{d \in \mathbb{Z}_{\neq 0} : |d| \le H,\; r_{2^\infty}(E^d) = r\} / (2H) = 1/2$ ($r \in \{0,1\}$) and $0$ ($r \ge 2$); eq. (1.1) $r_{\mathrm{MW}}(E^d) \le r_{2^\infty}(E^d)$ yields `goldfeld_conjecture.variants.two_le` unconditionally |
| **HexagonMath** | `site:hexagonmath.org "Goldfeld" OR "Selmer" OR "EllipticCurveRank"` | `searched` | `hexagon:2612.00556v1` (cubic analogue of Goldfeld, Dec 4, 2026), `hexagon:2612.00036v1` (order-25 Sha classes citing Smith JAMS 39 (2026) 453–514, Dec 1, 2026), `hexagon:2612.00035v1` (2-torsion Sha over quadratic fields, Nov 30, 2026) | Confirms JAMS publication details for Smith Part I (`J. Amer. Math. Soc.` **39** (2026), 453–514); notes unrefereed AI claims in `hexagon:2612.00036v1` ref `[14]` for analytic rank (strictly excluded / not relied upon; analytic rank remains open upstream) |
| **Specialist Sources (Crossref, OpenAlex, EuDML, Annals)** | Crossref REST API, OpenAlex REST API, EuDML & *Annals of Mathematics* PDFs | `searched` (metadata + full-text excerpts) | 1. D. Goldfeld, *Lecture Notes in Math.* **751** (1979), 108–118, DOI `10.1007/bfb0062705` (Conjecture B). 2. A. Smith, *J. Amer. Math. Soc.* (2026), DOIs `10.1090/jams/1062` & `10.1090/jams/1063`. 3. P. Monsky, *Math. Z.* **221** (1996), 415–420, DOI `10.1007/bf02622123`. 4. Z. Klagsbrun, B. Mazur, K. Rubin, *Ann. of Math.* **178** (2013), 287–320. 5. D. R. Heath-Brown, *Invent. Math.* **111** (1993), 171–195 (`eudml:144075`) & **118** (1994), 331–370 (`eudml:144239`, with Appendix by P. Monsky). 6. D. M. Kane, *Algebra Number Theory* **7** (2013), 1253–1279, DOI `10.2140/ant.2013.7.1253`. | Confirms exact Monsky $2$-Selmer parity formula $(-1)^{s_2(E^d)} = w(E^d)$ (`50%/50%` over $\mathbb{Q}$), Heath-Brown / Kane positive-density distribution of $s_2(E^d) \ge 2$ ($\approx 37.09\%$ on $y^2 = x^3 - x$), and necessity of higher $2^k$-Selmer Cassels–Tate alternating pairings to force $r_{2^\infty}(E^d) \ge 2$ to density $0$ |

## 4. Attacked and Falsified Mathematical Decoys (`user:math-conjecture-audit` §2)

### 4.1 Decoy A (`r0-decoy-basel-positive`): Squarefree Twist Ratio Equals Full Nonzero-Twist Ratio at Positive Density (`FALSIFIED`)

- **Decoy Claim:** Because every nonzero integer factors uniquely as $d = s m^2$ ($s$ squarefree, $m \ge 1$) and any square-invariant property $P(s m^2) \iff P(s)$ (such as `E.twistRank d = r`) depends only on $s$, one might claim either (i) the finite-horizon relative squarefree density $\#\{d \in \mathrm{twistIndexLE}(H) : \mathrm{Squarefree}(d) \wedge P(d)\} / \#\{d \in \mathrm{twistIndexLE}(H) : \mathrm{Squarefree}(d)\}$ equals the full density $\#\{d \in \mathrm{twistIndexLE}(H) : P(d)\} / (2H)$, or (ii) `{d ∈ twistIndexLE H | Squarefree d ∧ P d}.ncard / (2 * H)` has the same limit as `{d ∈ twistIndexLE H | P d}.ncard / (2 * H)` even when $\delta_{\mathrm{sf}}(P) > 0$.
- **Exact Refutation & Why Density Zero Is Special:**
  1. **Finite-horizon weighting counterexample (`decoy_positive_density_sf_ne_full_H4`, `NC7`):** At $H = 4$ for the square-invariant predicate $P(d) := (|s(d)| = 1)$, `twistIndexLE 4` has $6$ squarefree elements $\{\pm 1, \pm 2, \pm 3\}$ of which $2$ ($\{\pm 1\}$) satisfy $P$ (squarefree relative density $2/6 = 1/3$), whereas `twistIndexLE 4` has $8$ total elements of which $4$ ($\{\pm 1, \pm 4\}$) satisfy $P$ (full density $4/8 = 1/2 \neq 1/3$), because small $|s|$ receive $\lfloor \sqrt{H / |s|} \rfloor$ square-multiple copies.
  2. **Asymptotic Basel factor $\zeta(2) = \pi^2/6$:** If $S_{\mathrm{sf}}$ has relative density $\alpha > 0$ among squarefree integers, then $\#(S_{\mathrm{sf}} \cap [-H, H]) / (2H) \to \frac{6}{\pi^2} \alpha \neq \alpha$, and only summing over all $m \ge 1$ restores $\sum_{m=1}^\infty \frac{1}{m^2} \cdot \frac{6}{\pi^2} \alpha = \frac{\pi^2}{6} \cdot \frac{6}{\pi^2} \alpha = \alpha$.
  3. **Why $\alpha = 0$ lifts cleanly via elementary Basel truncation (`baselTail_telescoping_exact`, `density_zero_lift_from_squarefree`):** For $\alpha = 0$, no Möbius inversion or $\pi^2/6$ evaluation is needed: splitting at any integer cutoff $M \ge 1$ bounds the head $1 \le m \le M$ by $M \cdot C_{\mathrm{sf}}(H)$ and the tail $m \ge M + 1$ via telescoping $\frac{1}{m^2} < \frac{1}{(m-1)m} = \frac{1}{m-1} - \frac{1}{m}$, which we proved in pure `Nat` arithmetic without rounding loss as $M \cdot K \cdot \sum_{m=M+1}^{K} \lfloor H / m^2 \rfloor \le H (K - M)$, yielding $M \cdot \sum_{m=M+1}^{H} \lfloor H / m^2 \rfloor < H$ (`baselTail_mul_lt_of_pos`).

### 4.2 Decoy B (`r0-decoy-selmer2-eq-rank`): First $2$-Selmer Corank $s_2(E^d) \ge 2$ Has Density $0$ (`FALSIFIED`)

- **Decoy Claim:** Since $\operatorname{rk}(E^d) \le s_2(E^d) := \dim_{\mathbb{F}_2} \operatorname{Sel}_2(E^d) - \dim_{\mathbb{F}_2} E^d(\mathbb{Q})[2]$, one might assume `goldfeld_conjecture.variants.two_le` follows already from $2$-descent (`s_2(E^d) \ge 2` having density $0$).
- **Exact Refutation (`decoy_d17_witness_selmer2_gt_mwRank`, `NC5`, Track 3):**
  - At $D = 17$ on $E : y^2 = x^3 - x$, both Monsky's $2 \times 2$ $\mathbb{F}_2$-matrix and direct $p$-adic local quadric-pair $2$-descent certify $s_2(E^{17}) = 2$ ($\dim_{\mathbb{F}_2} \operatorname{Sel}_2(E^{17}) = 4$), while $\operatorname{rk}(E^{17}(\mathbb{Q})) = 0$ and $\Sha(E^{17}/\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$ ($r_{2^\infty}(E^{17}) = 0$).
  - Across all squarefree $1 \le D \le 1500$, over $1/6$ of twists have $s_2(E^D) \ge 2$ (converging as $D \to \infty$ by Heath-Brown 1994 Theorem 1 to $1 - \frac{3}{2}\prod_{j=1}^\infty (1 + 2^{-j})^{-1} \approx 37.087\%$). Only iterating the higher $2^k$-Selmer Cassels–Tate alternating pairings (whose uniform one-step jump probability into $\{0, 1\}$ satisfies $P^{\mathrm{Alt}}(r \bmod 2 \mid r) > 2/5$ for all $r \ge 2$, driving tail survival below $(3/5)^k \to 0$, Track 4 & `cassels_tate_markov_geometric_decay`) forces $r_{2^\infty}(E^d) \ge 2$ to density $0$.

### 4.3 Decoy C (`r0-decoy-constant-parity`): Constant Parity of $\dim_{\mathbb{F}_2}\operatorname{Sel}_2(E^d)$ & Non-Alternating $\mathbb{F}_2$ Pairing (`FALSIFIED`)

- **Exact Refutation (`decoy_d1_vs_d5_parity_flip`, `decoy_non_alt_sym2_odd_rank`, `NC2`, `NC4`):**
  - On $E : y^2 = x^3 - x$, $s_2(E^1) = 0$ (even, $w(E^1) = +1$) whereas $s_2(E^5) = 1$ (odd, $w(E^5) = -1$); across all squarefree $D \le 1500$, $(-1)^{s_2(E^D)} = w(E^D)$ splits $50\% / 50\%$ within $< 2.5\%$.
  - Over $\mathbb{F}_2$, zero-diagonal alternating matrices (`M_{ii} = 0, M_{ij} = M_{ji}`) always have **even** rank (`alt2_rank_always_even`, `alt3_rank_always_even`, `alt4_kernel_always_even_corank`, and Track 2 exhaustive check over all $33,867$ matrices for $n = 1..6$), whereas relaxing $M_{ii} = 0$ to symmetric bilinear forms over $\mathbb{F}_2$ immediately admits odd rank $1$ (`[[1,0],[0,0]]`, `decoy_non_alt_sym2_odd_rank`), breaking parity conservation $r_{2^\infty}(E^d) \equiv s_2(E^d) \pmod 2$.

## 5. Verified Deliverables, SHA-256 Manifest, and Gate Logs

All final deliverables reside in `` (with `reductions/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R2.lean` also placed in the canonical `reductions/` relative layout):

| Deliverable | Absolute Path | Bytes | SHA-256 Digest | Verification Gates Passed |
|---|---|---:|---|---|
| **Dual-Oracle Exact Verifier** | `verify_goldfeld_rank_two_le.py` | `32,382` | `b957b051f69077cfa608284adc5150ac6807723bf913de26f02df8552695db59` | **`49,584` exact checks** (`T1: 4,428`, `T2: 33,927`, `T3: 1,219`, `T4: 759`, `T5: 9,241`, `T6: 10`), **`10/10` negative controls rejected**, `0` `ast.Assert` nodes, `0` `assert` tokens, `0` `float` AST nodes/calls; `python3 -B` & `python3 -B -O` `exit 0`, byte-identical stdout SHA-256 `491d1132e749735e853bf52a79f628fbd70ddbac3b65b2380228fc0469144b51` |
| **`Init`-Only Lean 4 Formal Core** | `EllipticCurveGoldfeldRankCore.lean` | `44,050` | `8fd9c9e4af48fb97de80c71b7680a7f159fde81dca7288c2eb49b21db8127624` | `Init`-only Lean `4.36.0` (`611c117bfaf7`), **`82` public theorems** (`+ 14` private = `96` total theorems): `lean -DautoImplicit=false -DrelaxedAutoImplicit=false` `exit 0` (`0` warnings, `0` bytes stderr/stdout), `#print axioms` audit `exit 0` (`25/82` zero-axiom, `57/82` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, `0` `sorryAx`/custom/`native_decide`), `leanchecker --fresh` `exit 0`, `leanchecker-paranoid --fresh` `exit 0` (`70.94s`), `tools/lint.py --code` `exit 0` (`"ok": true`) |
| **OMA `.R2` Reduction** | `reductions/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R2.lean` (flat copy at `.../output/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R2.lean`) | `16,038` | `330f16eb2293226384d5f439330019c02ed9475d81bc45f427663bfe4bee6432` | Decomposes target into `H1` (Smith 2025 squarefree `twistRank >= 2` density `0`) and `H2` (square-multiple rank invariance `E.twistRank (s * m^2) = E.twistRank s`), proving `H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le` in `sorry`-free Lean 4; `python3 -I tools/lint.py reductions/...R2.lean data/catalog.json` `exit 0` (`"ok": true, "errors": []`) |

### Adversarial Negative Controls Executed (`10/10` Deterministically Rejected)

1. `NC1_corrupted_twist_exponents`: Perturbs $(d^2 A, d^3 B)$ to $(d A, d^2 B)$, breaking $\Delta(E^d) = d^6 \Delta(E)$ at $E = (-1, 1), d = 3$.
2. `NC2_non_alternating_diagonal_odd_rank`: Allows diagonal $1$ in symmetric $2 \times 2$ $\mathbb{F}_2$-matrix `[[1,0],[0,0]]`, yielding odd rank $1$ and violating even-rank parity conservation.
3. `NC3_corrupted_carlitz_power_factor`: Replaces $2^{k(k-1)}$ by $2^{k^2}$ in Carlitz's alternating matrix rank formula ($112 \neq 28$ at $n = 4, 2k = 4$).
4. `NC4_constant_2selmer_parity_decoy`: Claims $(-1)^{s_2(E^D)}$ is constant across twists of $y^2 = x^3 - x$ (refuted by $D = 1 \implies s_2 = 0$ vs. $D = 5 \implies s_2 = 1$).
5. `NC5_2selmer_equals_mw_rank_decoy`: Claims $s_2(E^D) = \operatorname{rk}(E^D(\mathbb{Q}))$ (refuted at $D = 17$ where $s_2(E^{17}) = 2 > 0 = \operatorname{rk}(E^{17})$ due to $\Sha(E^{17})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$).
6. `NC6_2descent_omitting_2torsion_dim`: Omits $-\dim_{\mathbb{F}_2} E^D(\mathbb{Q})[2]$ from the $2$-descent upper bound (refuted on $E^1 : y^2 = x^3 - x$ where $\dim_{\mathbb{F}_2}\operatorname{Sel}_2(E^1) = 2 > 0 = \operatorname{rk}(E^1)$).
7. `NC7_positive_density_sf_equals_full_decoy`: Claims squarefree relative density equals full `twistIndexLE H` density for positive-density square-invariant predicates (refuted at $H = 4$ for $|s(d)| = 1$: $2/6 = 1/3 \neq 4/8 = 1/2$).
8. `NC8_basel_tail_off_by_one_start`: Starts Basel tail sum at $m = M$ instead of $m = M + 1$ in $M \sum_m \lfloor H / m^2 \rfloor \le H$ (refuted at $H = 4, M = 1$: $5 > 4$).
9. `NC9_twistIndexLE_zero_included`: Includes $d = 0$ in `twistIndexLE H`, producing $2H + 1$ elements and singular curve $\Delta(E^0) = 0$.
10. `NC10_cm_b_zero_distinct_models_decoy`: Claims distinct squarefree $d \neq d'$ always produce distinct Weierstrass models $E^d \neq E^{d'}$ (refuted on $B = 0$ curve $y^2 = x^3 - x$ where $E^1 = E^{-1}$).

## 6. Verdicts and Resume Checkpoint

- **Claim Verdicts (by artifact scope):**
  - `EllipticCurveGoldfeldRankCore.lean` (`82` public theorems, `Init`-only Lean `4.36.0`, fresh `leanchecker` + `leanchecker-paranoid` replay + `#print axioms` audit): **`FORMAL_VERIFIED`**
  - `verify_goldfeld_rank_two_le.py` (`49,584` exact `int`/`Fraction` dual-oracle checks, `10/10` negative controls): **`FINITE_VERIFIED`**
  - `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le` (`R2.lean` formal reduction to `H1` [Smith 2025] and `H2` [square-multiple rank invariance], validated by `tools/lint.py`): **`PROVED_UNFORMALIZED`** (unconditional mathematical proof complete in Smith `arXiv:2503.17619v1` + `arXiv:2207.05674v2` / `2207.05143v2`; full $2^\infty$-Selmer trilinear large sieve not yet formalized in Mathlib)
- **Novelty Verdict:** **`KNOWN`** (Alexander Smith, `arXiv:2503.17619v1`, Theorem 1.1 & eq. (1.1), March 2025, completing `arXiv:2207.05674v2` & `arXiv:2207.05143v2`, *J. Amer. Math. Soc.* 2026; answering the $r \ge 2$ Mordell–Weil rank case of Dorian Goldfeld, *LNM* **751** (1979), Conjecture B).
- **Adoption Status:** **`RESEARCH_ONLY`** (`HOLD_LIVE_OMA_REDUCTION_PR`: archive all Wave 6 Problem A deliverables in `allaunthefox/LeftToSolve-Storage`; do not open a duplicate `.R2.lean` PR on live `lefttosolve2/open-math-agents` since `.R2.lean` and `proofs/...R2.H2.lean` are already merged on live `main`).
- **Resume Checkpoint:**
  1. Patch `package_wave5_bundle.py` / `oma_autonomous_daemon.py` (`v2.2.1`) to check `"truncated"` on GitHub `git/trees?recursive=1` responses (or traverse `reductions/` and `proofs/` subtrees without truncation) so already-merged alphabetically early prefixes like `EllipticCurveRank.*` are never missed.
  2. Archive `verify_goldfeld_rank_two_le.py`, `EllipticCurveGoldfeldRankCore.lean`, `reductions/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R2.lean`, and `CLAIM_RECORD_GoldfeldRankTwoLe.md` into the Wave 6 `LeftToSolve-Storage` bundle.
