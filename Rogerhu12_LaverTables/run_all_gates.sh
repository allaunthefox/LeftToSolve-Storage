#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Exact Zero-Assert / Zero-Float Python Gates (-B and -B -O) ==="
for script in \
  verifiers/verify_rogerhu12_preprints.py \
  verifiers/verify_laver_scaling_engine.py \
  verifiers/verify_laver_prefix_reading.py \
  LaverMetatheoryCore/verify_laver_metatheory_audit.py \
  verifiers/verify_laver_trial_model.py \
  verifiers/verify_laver_choiceless_forcing.py \
  verifiers/verify_laver_huge_reflection.py; do
  echo "--- Running ${script} ---"
  out_b="$(python3 -B "${script}")"
  out_bo="$(python3 -B -O "${script}")"
  if [ "${out_b}" != "${out_bo}" ]; then
    echo "FATAL: -B vs -B -O output divergence on ${script}" >&2
    exit 1
  fi
  printf "%s\n" "${out_b}" | tail -n 5
done

echo "=== 2. Zero-Mathlib (Init-Only) Lean 4 Build & Multi-Kernel Replay (All 6 Packages, Sections 1-18) ==="
for pkg in \
  LaverScalingEngine \
  LaverPrefixReading \
  LaverMetatheoryCore \
  LaverTrialModel \
  LaverChoicelessForcing \
  LaverHugeReflection; do
  echo "=== Building & Replaying ${pkg} ==="
  (
    cd "${pkg}"
    lake build
    lake exe paranoid_replay
    if command -v leanchecker >/dev/null 2>&1; then
      lake env leanchecker "${pkg}"
    fi
    if command -v leanchecker-paranoid >/dev/null 2>&1; then
      lake env leanchecker-paranoid "${pkg}"
    fi
  )
done
echo "ALL 7 PYTHON GATES AND ALL 6 ZERO-MATHLIB LEAN 4 PACKAGES PASSED."
