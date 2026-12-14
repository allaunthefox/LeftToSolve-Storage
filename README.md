# LeftToSolve-Storage

Storage for formal Lean 4 and exact-arithmetic verification suites of Left To Solve mathematical problems.

## Verified Suites

### 1. [`DiophantineParanoid/`](DiophantineParanoid/CLAIM_LEDGER.md) (`v0.5.0` — Sprints 1–26)

Zero-Mathlib (`Init`-only) Lean `v4.37.0-rc2` formalization and process-isolated 128-chunk `.olean` Merkle Mountain Range (MMR) certificate suite:

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2` (`97c12b4b3a30da846df0acb6ea9bedffa21428ea`)
- **Compiler Flags:** `autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`, `linter.unusedVariables = true`, `weak.linter.missingDocs = true`
- **Fresh Out-of-Process C++ Kernel Replay (`Lean.Kernel.Environment.replay`):** `11,031` declarations replayed from scratch (`0` `sorry`, `0` `native_decide`, `0` custom axioms; global axiom closure `⊆ {propext, Classical.choice, Quot.sound}`)
- **Strict Zero-Axiom (`[]`) Hot-Chunk & Assembly Gate:** `129 / 129` theorems (`chunk00_cert`..`chunk127_cert` + `monsters_all_chunks_certified`) verified with empty axiom closure `[]` (128-chunk MMR root `b7f25739c9db8d6e4ff045aff40c897da8542e8cd51f4f86a90cc7bcab79760d`)
- **Independent Exact-Rational Adversarial Oracle (`python3 -B -O scripts/verify_oracles.py`):** `35,910` positive `fractions.Fraction`/integer checks + `26 / 26` mutation negative controls rejected

#### Reproducible Verification Command

```bash
cd DiophantineParanoid
LAKE_JOBS=1 bash scripts/paranoid_gate.sh
```
