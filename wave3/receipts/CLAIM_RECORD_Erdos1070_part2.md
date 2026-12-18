# CLAIM RECORD — `Erdos1070.erdos_1070.parts.ii` (Wave 3 Problem A)

- **Claim ID**: `CL-OMA-WAVE3A-ERDOS1070-PART2-20261214`
- **Audit Date**: `2026-12-14`
- **Target Problem ID**: `Erdos1070.erdos_1070.parts.ii`
- **Upstream Commit**: `google-deepmind/formal-conjectures` @ `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/1070.lean`, line 90)
- **Statement**: `theorem erdos_1070.parts.ii : ¬ ∀ n : ℕ, (n : ℝ) / 4 ≤ (f n : ℝ)`

## 1. Falsification & Literature Audit
- **Falsified Heuristic 1**: Csizmadia (1998) studied *minimum-distance (penny) graphs*, proving $f_{\min}(n) \ge 9n/35 > n/4$, not an upper bound on unit-distance graphs.
- **Falsified Heuristic 2**: By Hughes (Dec 3, 2026, `2612.01312v1`), $\chi(\mathbb{Q}(\sqrt{3}, \sqrt{11})^2) = 4$, ruling out un-blown-up small subgraphs there.
- **Verified Primary Solution**: Á. Dúcz & D. Varga (June 26, 2026, `arXiv:2606.28157v1`) constructed the 29-vertex, 51-edge planar unit-distance graph $G_{29}$ in $K_4 = \mathbb{Q}(\sqrt{3}, \sqrt{11}, \sqrt{5}, \sqrt{830 + 158\sqrt{33}})^2$ with `122` Euclidean congruence motions and dual LP upper bound $998\,944\,341 / 3\,995\,861\,445 < 1/4$ (compact `shift=12` integer witness $D = 244\,179, N = 976\,737, 4D = 976\,716 < N$).

## 2. Verification & Verdict Separation
- **Exact Python Verifier (`verify_erdos1070_part2.py`)**: `FINITE_VERIFIED` — `376285` B, SHA-256 `ec8a74e024ba518803438ef3f384bc4f275fc2056705831915d59cf1c3b1c897`, `0` `assert`, `0` `float`, byte-identical `-B` / `-B -O` stdout (`a736f7bd47a636fea2bbfaadd9c1353978c21a74eb8ea900c2831ac9b17fbeb6`), `1,051,714` exact checks passed (incl. exhaustive evaluation of all `498,168` independent sets across `16,835` rows by two independent methods), `7/7` negative controls rejected.
- **Zero-Mathlib Lean 4.36.0 Core (`Erdos1070UnitDistCore.lean`)**: `FORMAL_VERIFIED` (`2,048` lines, `111486` B, SHA-256 `66f1d2f8ca3e4e48789c78fb405ef09d158ca21fcb7f8bfd1f195ad8cfc60d29`): Moser spindle $M_7$, Dúcz–Varga $G_{29}$ 406-pair distinctness + 51 unit edges + 355 non-edges + 3-coloring + size-15 independent set, all 122 planar anchor isometries + 2D anchor-determination identity, full `UnitDistancePacked` bit-packed fast-zeta SOS dual-LP soundness engine (`37` public theorems `#print axioms` clean, `0` `sorry`/`admit`/custom `axiom`/`native_decide`), and finite Følner blowup deduction `finite_blowup_alpha_lt_quarter`; `lean` `exit 0` (`0` warnings), `leanchecker --fresh` `exit 0`, `leanchecker-paranoid --fresh` `exit 0`, `tools/lint.py --code` `exit 0`.
- **Collision-Free Left to Solve Reduction (`Erdos1070.erdos_1070.parts.ii.R2.lean`)**: `LINT_VERIFIED_COLLISION_FREE` — `2605` B, SHA-256 `661039958b349a820090472fec966f4509bec5a27e3f4035df142a5bf6f43b37`, `HTTP 404` on live `main` (`R1` already merged upstream), `tools/lint.py` `exit 0` (`"ok": true`).
