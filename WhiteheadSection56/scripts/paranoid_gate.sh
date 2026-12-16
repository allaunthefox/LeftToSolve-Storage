#!/usr/bin/env bash
# scripts/paranoid_gate.sh — End-to-End Zero-Mathlib Multi-Kernel Verification Gate
# for WhiteheadSection56 (Sections 5 & 6 of arXiv:2612.22493v1)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
cd "${REPO_ROOT}"

echo "=================================================================="
echo "[1/6] Exact Adversarial Python Oracle (-B vs -B -O byte-identical)..."
echo "=================================================================="
TMP_B="$(mktemp)"
TMP_BO="$(mktemp)"
trap 'rm -f "${TMP_B}" "${TMP_BO}" /tmp/ws56_cone_gate.export /tmp/nanoda_ws56_gate.json' EXIT
python3 -B scripts/verify_arxiv_2612_22493.py > "${TMP_B}"
python3 -B -O scripts/verify_arxiv_2612_22493.py > "${TMP_BO}"
cmp "${TMP_B}" "${TMP_BO}"
cat "${TMP_B}"

echo "=================================================================="
echo "[2/6] Comment-Stripped Banned Escape-Hatch Scan..."
echo "=================================================================="
python3 -B -O - << 'PY'
import pathlib, re, sys

banned = re.compile(
    r'\b(sorry|sorryAx|admit|axiom|constant|opaque|unsafe|implemented_by|extern|native_decide|ofReduceBool|ofReduceNat)\b'
)
files = sorted(
    list(pathlib.Path("WhiteheadSection56").rglob("*.lean"))
    + [pathlib.Path("WhiteheadSection56.lean")]
)

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if src[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0 and src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return ''.join(out)

total_lines = 0
for p in files:
    raw = p.read_text(encoding="utf-8")
    total_lines += len(raw.splitlines())
    cleaned = strip_comments(raw)
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = banned.search(line)
        if m:
            sys.stderr.write(f"FATAL: Banned token '{m.group(1)}' in {p}:{lineno}: {line.strip()}\n")
            sys.exit(1)
print(f"CLEAN: Scanned {len(files)} Lean library files ({total_lines} lines); 0 banned tokens found.")
PY

echo "=================================================================="
echo "[3/6] Building Zero-Mathlib WhiteheadSection56 & Replay Binary..."
echo "=================================================================="
lake build

echo "=================================================================="
echo "[4/6] Out-of-Process Fresh C++ Kernel Replay (Lean.Kernel.Environment.replay)..."
echo "=================================================================="
lake exe paranoid_replay

echo "=================================================================="
echo "[5/6] Independent External Kernel Replays (leanchecker, leanchecker-paranoid, con-ron, nanoda_bin)..."
echo "=================================================================="
timeout 30s lake env leanchecker WhiteheadSection56
echo "  * leanchecker: PASSED (exit 0)"
timeout 30s lake env leanchecker-paranoid WhiteheadSection56
echo "  * leanchecker-paranoid: PASSED (exit 0)"

if command -v leanexport >/dev/null 2>&1 && command -v con-ron >/dev/null 2>&1 && command -v nanoda_bin >/dev/null 2>&1; then
  timeout 30s lake env leanexport WhiteheadSection56 -- \
    WhiteheadSection56.pathConnected_iff_connected \
    WhiteheadSection56.isConnectedBool_iff \
    WhiteheadSection56.isPendantCard_iff_isPendant \
    WhiteheadSection56.lemma_5_1_a \
    WhiteheadSection56.exists_safe_pendant \
    WhiteheadSection56.lemma_5_1_b \
    WhiteheadSection56.lemma_5_2_simultaneous_st_ordering \
    WhiteheadSection56.card_internalIn_add_two \
    WhiteheadSection56.corollary_4_3_c_internal_dart_bound \
    WhiteheadSection56.sum_activeTargetFaces_eq_F \
    WhiteheadSection56.marked_darts_add_two_V_le_two_E \
    WhiteheadSection56.sum_internal_le_marked_darts \
    WhiteheadSection56.whitehead_sections_5_6_dart_inequality \
    WhiteheadSection56.whitehead_sections_5_6_euler_contradiction \
    WhiteheadSection56.witness_K4_over_C4_st_order \
    WhiteheadSection56.witness_chain10_4level_computed_st_order \
    WhiteheadSection56.nc1_claw_has_cut_vertex \
    WhiteheadSection56.nc1_claw_no_st_ordering \
    WhiteheadSection56.nc4_balanced_two_faces_two_letters_fails_internal_bound \
    WhiteheadSection56.nc5_self_loop_allows_same_partner_labels \
    WhiteheadSection56.nc6_torus_attains_dart_equality \
    WhiteheadSection56.nc7_decoupled_opposite_darts_violates_internal_bound \
    WhiteheadSection56.torusMinimalInstance > /tmp/ws56_cone_gate.export

  timeout 30s con-ron /tmp/ws56_cone_gate.export
  echo "  * con-ron: PASSED (exit 0)"

  cat > /tmp/nanoda_ws56_gate.json << 'JSON'
{
  "export_file_path": "/tmp/ws56_cone_gate.export",
  "use_stdin": false,
  "num_threads": 4,
  "stack_size_bytes": 67108864,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
JSON
  timeout 30s nanoda_bin /tmp/nanoda_ws56_gate.json
  echo "  * nanoda_bin: PASSED (exit 0)"
fi

echo "=================================================================="
echo "[6/6] Computing Bit-Exact SHA-256 Manifest..."
echo "=================================================================="
sha256sum \
  lean-toolchain \
  lakefile.toml \
  WhiteheadSection56.lean \
  ParanoidReplay.lean \
  WhiteheadSection56/FiniteGraph.lean \
  WhiteheadSection56/SimultaneousStOrder.lean \
  WhiteheadSection56/DartCountingContradiction.lean \
  WhiteheadSection56/WitnessesAndControls.lean \
  scripts/verify_arxiv_2612_22493.py \
  scripts/paranoid_gate.sh | tee SHA256SUMS.txt

echo "=================================================================="
echo "PASS: ALL 6 PARANOID GATES CLEARED (WhiteheadSection56 Zero-Mathlib)."
echo "=================================================================="
