# LeftToSolve-Storage

Storage for formal zero-Mathlib (`Init`-only) Lean 4 and exact-arithmetic verification suites of Left To Solve mathematical problems and external preprint audits.

## Verified Suites

### 1. [`DiophantineParanoid/`](DiophantineParanoid/CLAIM_LEDGER.md) (`v0.5.0` — Sprints 1–26)

Zero-Mathlib (`Init`-only) Lean `v4.37.0-rc2` formalization and process-isolated 128-chunk `.olean` Merkle Mountain Range (MMR) certificate suite:

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2` (`97c12b4b3a30da846df0acb6ea9bedffa21428ea`)
- **Compiler Flags:** `autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`, `linter.unusedVariables = true`, `weak.linter.missingDocs = true`
- **Fresh Out-of-Process C++ Kernel Replay (`Lean.Kernel.Environment.replay`):** `11,031` declarations replayed from scratch (`0` unfinished proofs, `0` `native_decide`, `0` custom axioms; global axiom closure `⊆ {propext, Classical.choice, Quot.sound}`)
- **Strict Zero-Axiom (`[]`) Hot-Chunk & Assembly Gate:** `129 / 129` theorems (`chunk00_cert`..`chunk127_cert` + `monsters_all_chunks_certified`) verified with empty axiom closure `[]` (128-chunk MMR root `b7f25739c9db8d6e4ff045aff40c897da8542e8cd51f4f86a90cc7bcab79760d`)
- **Independent Exact-Rational Adversarial Oracle (`python3 -B -O scripts/verify_oracles.py`):** `35,910` positive `fractions.Fraction`/integer checks + `26 / 26` mutation negative controls rejected

```bash
cd DiophantineParanoid
LAKE_JOBS=1 bash scripts/paranoid_gate.sh
```

### 2. [`WhiteheadSection56/`](WhiteheadSection56/CLAIM_RECORD_WhiteheadSection56.md) (`arXiv:2612.22493v1` — Sections 5 & 6)

Standalone zero-Mathlib (`Init`-only) Lean `v4.37.0-rc2` formalization and 5-kernel audit of Sections 5 and 6 of Bartholdi–Ionin–Kuzminskiy–Mikhailov, *On the Whitehead asphericity conjecture* (`https://arxiv.org/html/2612.22493v1`, 14 Dec 2026):

- **Replayed Safe Kernel Declarations (`trustLevel := 0`):** `421 / 421` declarations verified across `Lean.Kernel.Environment.replay`, `leanchecker`, `leanchecker-paranoid`, `con-ron`, and `nanoda_bin 0.4.31`
- **Independent Exact Python Verifier:** Zero-`assert`, zero-float verification under `python3 -B` and `python3 -B -O`

```bash
cd WhiteheadSection56
bash scripts/paranoid_gate.sh
```

### 3. [`Rogerhu12_LaverTables/`](Rogerhu12_LaverTables/CLAIM_RECORD_LaverTables_FullAudit.md) (`Rogerhu12/math-preprints` @ `3499dfb5` — `lt-n-huge-en.tex` Sections 1–18)

Complete 6-package zero-Mathlib (`Init`-only) Lean `v4.37.0-rc2` formalization (`51,624` library LOC, `52,668` total Lean LOC) and 7-suite zero-`assert`/zero-float Python audit (`946,869` positive checks + `50 / 50` negative controls) covering **all 18 sections** of `laver-tables/lt-n-huge-en.tex` (while recording `NOT_ADOPTED` classifications for `abelian-surfaces` and `periods`):

- **`LaverScalingEngine/`** (Sections 3, 5.1–5.2, 10, 11, 12): `9,437` lib LOC, `2,145 / 2,145` kernel declarations, `63 / 63` endpoints (`4` `[]`)
- **`LaverPrefixReading/`** (Sections 3.1, 5.3, 6, 7 including `Prop 7.3` & `Prop 7.4`): `13,794` lib LOC, `2,494 / 2,494` safe kernel declarations, `29 / 29` endpoints (`3` `[]`)
- **`LaverMetatheoryCore/`** (Sections 9, 13): `2,474` lib LOC, `549 / 549` kernel declarations, `33 / 33` endpoints (`4` `[]`)
- **`LaverTrialModel/`** (Sections 4, 8 + `Theorem 5.1`): `17,244` lib LOC, `3,686 / 3,686` safe kernel declarations, `36 / 36` endpoints (`4` `[]`)
- **`LaverChoicelessForcing/`** (Sections 15, 16): `4,395` lib LOC, `1,074 / 1,074` safe kernel declarations, `57 / 57` endpoints (**`reachable_axioms = [propext]`, zero `Classical.choice`, `43 / 43` core mathematical theorems strictly `[]`**)
- **`LaverHugeReflection/`** (Sections 1, 2, 14, 17, 18): `4,280` lib LOC, `1,643 / 1,643` safe kernel declarations, `35 / 35` endpoints (`6` `[]`)

```bash
cd Rogerhu12_LaverTables
./run_all_gates.sh
```
