# Claim Record: `AUDIT-ERD361-DAIZISHENG-20261218-R1`

- **Audit Timestamp:** `2026-12-18 11:48:28 CST`
- **Target Repository:** `https://github.com/daizisheng/erdos-361`
- **HEAD Commit:** `dc36695cea1b1511c37191a15508e228e2da02ea`
- **Paper-Pinned Commit:** `5b5bfaf57d3d5776b5a2466ebcf630b7050a56e2` (`diff` is `README.md` only)
- **Accompanying Manuscript:** Zhong Zhuang, Shisheng Li, Haijiao Cai, Xicheng Yang, *An asymptotic formula for subset sums avoiding a prescribed value, with an extremal theorem on finite abelian groups*, `arXiv:2612.28414` (`math.NT`, Dec 2026, 105 pp.)
- **Lean Toolchain / Mathlib:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## Archived Files & Checksums

| File | SHA-256 / Value |
| :--- | :--- |
| `verify_daizisheng_erdos361_audit.py` | `cd9e3f9d79dfdf90c8f59e6a82e40c90849463663a3e59a093f793db46a057ca` |
| `daizisheng_erdos361_audit_manifest_20261218.txt` | `b28eb4d4dd9d50dc38e11997f6b1678ebe49e5ef0230d95f87796bb89eb980d2` |
| `daizisheng_erdos361_audit_manifest_20261218.sig` | Raw ECDSA-P256-SHA256 binary signature (71 bytes) |
| `daizisheng_erdos361_audit_manifest_20261218.sig.b64` | `MEUCICudpPc6knuq4a6e3VGtgwQrP1ISPfBxs89M8N42WgHFAiEAhrGcuXC1Tss4kPy4plugYGmyQkRDcWemMF7iqZWd4i8=` |
| Verifier Output Digest (`-B` and `-B -O` byte-identical) | `76fb5de0c1c8748dcb63b69f9c1b3fa2f900f2f0a924b7cab87ec1ba130d7ace` |
| Public Signing Key (`../../OMA_SIGNING_PUBKEY.pem` DER SHA-256) | `e33f4c60fd491bac09599d1594970f4a0b5bab1ffb0b24f16b78b930417ece2c` |

## Statement Fidelity & Static Lean 4 Source Audit

- Finite definitions in `Erdos361/Model/Final/Statement.lean` (`AvoidsSubsetSum`, `maxSubsetSumAvoidingCard`, `subsetSumAvoidanceNumber`) match upstream `FormalConjectures/ErdosProblems/361.lean` token-for-token (namespaced under `Erdos361.Final`).
- `MainTheorem := AsymptoticFormula ∧ SharpLowerBound` proves $F_c(n) = n\Gamma_n(c) + o(n)$ and $F_c(n) \ge n\Gamma_n(c) - 2$ for all $c > 0, n \ge 1$, plus `ordinarySup_eq_budget` ($V_G(\nu; d) = B_G(\nu; d)$ for all finite abelian groups $G$, $0 < d \le 1/2$). Exact finite-$n$ $O(1)$ remainder defects for $0 < c < 1$ remain open.
- **Static Audit:** `138/138` Lean modules (`34,928` LOC) reachable from `Erdos361.lean`; `0` orphan modules; `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `constant`, `opaque`, `partial`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `skipKernelTC`; `20` `requireStandardAxioms` compile-time gates and `133` `#print axioms` commands.
- **License & Packaging Defects:** Root `LICENSE` is missing (`license: null`) despite vendoring Apache-2.0 files (`Erdos361/W0/Vendor/Kneser.lean`, `Erdos361/W0/Vendor/MulStab.lean`). Missing `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`.

## Independent Exact Dual-Oracle Verification

- AST self-audit: `0` `assert` nodes, `0` `float` literals, `0` `ast.Div` operators (pure `int` and `fractions.Fraction`).
- **12,778** exact checks passed (byte-identical under `python3 -B` and `python3 -B -O`):
  - `G1` Dual-oracle $F(N,n)$ (`powerset` brute vs. bitset BnB, $1 \le N \le 12, 0 \le n \le 22$): `276/276`
  - `G2` `SFormula` & `S_middle` exact rational interval-union measure ($k \le 260$): `160/160`
  - `G3` `SharpLowerBound` ($F_c(n) - n\Gamma_n(c) \ge -2$, $1 \le n \le 26, 0 \le N \le 25$): `2,002/2,002` (min overall slack `-299/200` at $c=399/200, n=1$; min $0<c<1$ slack `-399/400` at $c=1999/3000, n=15$)
  - `G4` `stair_anti` & `stair_reflect` (primes $2 \le p < q \le 73$, $d=k/40$): `9,471/9,471`
  - `G5` Periodicity (`12` at $c=3/4$, $6 \mid n$ dichotomy `3/10` vs `5/16`; `420` at $c=3/10$; subperiod minimality): `544/544`
  - `G6` Regular range $c \ge 1$ ($F(M,n) = M - \lceil n/2 \rceil$, $1 \le n \le M \le 25$): `325/325`
- **Negative Controls (`5/5` rejected as expected):** `NC-1` (`-1` lower bound refuted at $c=399/200, n=1$), `NC-2` (corner knot `79/280 -> 78/280` rejected at $d=2/7$), `NC-3` (`j/p` reflection & `1/(p-1)` normalization rejected), `NC-4` (all `5` proper divisors of `12` and all `23` proper divisors of `420` rejected), `NC-5` (`M - floor(n/2)` rejected at $M=5, n=3$).

## Separated Verdicts

| Subclaim ID | Claim Verdict | Formal Replay Status | Novelty Verdict (`2026-12-18`) | Adoption Status |
| :--- | :--- | :--- | :--- | :--- |
| `ERD361-FINITE-SUITE` | `FINITE_VERIFIED` | Independent exact Python dual-oracle | `PARTIAL_OVERLAP` (`2611.17205v1` / `2612.28414`) | `RESEARCH_ONLY` |
| `ERD361-ASYMP-MAIN` | `PROVED_UNFORMALIZED` (locally uncompiled Lean proof) | `UNREPLAYED_EXTERNAL` (7,993-job Mathlib `v4.36.0` build not replayed on 2-core VM) | `PARTIAL_OVERLAP` (closes full $0<c<1$ periodic regime) | `RESEARCH_ONLY` |
| `ERD361-EXACT-SUB1` | `UNTESTED` (open $O(1)$ remainder defects) | Not formalized | `NO_EXACT_MATCH_FOUND_IN_SEARCH` | `NOT_ADOPTED` |
| `ERD361-ABELIAN-EXT` | `PROVED_UNFORMALIZED` (locally uncompiled Lean proof) | `UNREPLAYED_EXTERNAL` | `NO_EXACT_MATCH_FOUND_IN_SEARCH` (beyond `2612.28414`) | `RESEARCH_ONLY` |

## Prior Art Summary

- `arXiv:2612.28414` (Zhuang–Li–Cai–Yang, Dec 2026): primary accompanying manuscript.
- `arXiv:2611.17205v1` (Matijasevick, 12 Nov 2026): proved exact $F(M,n) = M - \lceil n/2 \rceil$ for $c \ge 1$, $\limsup = c/2$, and ray-dominated subsequences $q \in \mathcal{Q}(c)$.
- Classical: Erdős–Graham (1980, p. 59), Alon (1987), Alon–Freiman (1988), Lipkin (1989), Tran–Vu–Wood.
- Applicability: Consumes Mathlib's qualitative `rothNumberNat_isLittleO_id` ($r_3(N) = o(N)$) as a black box; does not advance quantitative $r_3(N)$ bounds for Erdős #142.

## Signature Verification

```sh
openssl dgst -sha256 -verify ../../OMA_SIGNING_PUBKEY.pem \
  -signature daizisheng_erdos361_audit_manifest_20261218.sig \
  daizisheng_erdos361_audit_manifest_20261218.txt
```
