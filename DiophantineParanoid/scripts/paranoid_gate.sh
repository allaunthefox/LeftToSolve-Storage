#!/usr/bin/env bash
# scripts/paranoid_gate.sh — End-to-End Paranoid Maximum Lean 4 Verification Gate (v0.5.0)
# Fails immediately on:
#  1) Exact-rational independent Python adversarial oracle or negative-control failure (Sprints 1–26, python3 -B -O)
#  2) Any banned keyword (sorry, admit, axiom, constant, unsafe, implemented_by, extern, native_decide)
#     inside DiophantineParanoid/
#  3) Process-isolated 128-chunk MMR build, warm resume, or 3-chunk missing-olean fail-fast negative control
#  4) Any warning or error under autoImplicit=false, relaxedAutoImplicit=false,
#     warningAsError=true, linter.unusedVariables=true, weak.linter.missingDocs=true
#  5) Any failure during fresh out-of-process C++ kernel replay (Lean.Kernel.Environment.replay),
#     global axiom closure audit ({propext, Classical.choice, Quot.sound}), or strict zero-axiom ([])
#     129-theorem hot-chunk & assembly certificate audit

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
cd "${REPO_ROOT}"

export LAKE_JOBS="${LAKE_JOBS:-1}"

echo "=================================================================="
echo "[1/6] Running Independent Exact-Rational Adversarial Oracle Suite (python3 -B -O)..."
echo "=================================================================="
python3 -B -O scripts/verify_oracles.py

echo "=================================================================="
echo "[2/6] Scanning Lean Proof Modules for Banned Escape Hatches..."
echo "=================================================================="
python3 -B -O - << 'PY'
import pathlib, re, sys

banned = re.compile(r'\b(sorry|admit|axiom|constant|unsafe|implemented_by|extern|native_decide)\b')
files = sorted(list(pathlib.Path("DiophantineParanoid").rglob("*.lean")) + [pathlib.Path("DiophantineParanoid.lean")])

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

for p in files:
    cleaned = strip_comments(p.read_text(encoding="utf-8"))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = banned.search(line)
        if m:
            sys.stderr.write(f"FATAL: Banned token '{m.group(1)}' in {p}:{lineno}: {line.strip()}\n")
            sys.exit(1)
print(f"CLEAN: Scanned {len(files)} Lean library files; 0 banned tokens found.")
PY

echo "=================================================================="
echo "[3/6] Compiling Core & Monster Modules (Sprints 1–25) + 128-Chunk Isolated MMR..."
echo "=================================================================="
lake build \
  DiophantineParanoid.Core.RatAlgebra \
  DiophantineParanoid.Core.Places \
  DiophantineParanoid.Core.WeilHeight \
  DiophantineParanoid.Metric.ChungErdos \
  DiophantineParanoid.Diophantine.DirichletKhinchin \
  DiophantineParanoid.Diophantine.MassTransference \
  DiophantineParanoid.Transcendental.SiegelLemma \
  DiophantineParanoid.Transcendental.ZeroEstimate \
  DiophantineParanoid.Cert.IntervalTrans \
  DiophantineParanoid.Transcendental.MahlerKoksma \
  DiophantineParanoid.Transcendental.BombieriVaaler \
  DiophantineParanoid.Transcendental.LeVequeU2 \
  DiophantineParanoid.Transcendental.LaurentSixExp \
  DiophantineParanoid.Transcendental.PadeIndependence \
  DiophantineParanoid.Transcendental.ExteriorCauchyBinet \
  DiophantineParanoid.Transcendental.LeVequeGeneralUm \
  DiophantineParanoid.Transcendental.AperyZeta3Kernel \
  DiophantineParanoid.Transcendental.WronskianMultiplicity \
  DiophantineParanoid.Transcendental.NesterenkoBallRivoal \
  DiophantineParanoid.Transcendental.RothWronskianIndex \
  DiophantineParanoid.Transcendental.BakerMultiLog \
  DiophantineParanoid.Transcendental.HermiteMahlerS \
  DiophantineParanoid.Analytic.SelbergMaynardSieve

if [[ "${HOT_CHUNK_FORCE:-0}" == "1" ]]; then
  python3 -B -O scripts/hot_chunk_runner.py --force
else
  python3 -B -O scripts/hot_chunk_runner.py
fi
python3 -B -O scripts/hot_chunk_runner.py --verify-only

echo "--- [Hot-Chunk Containment Negative Control: Missing Chunk07.olean, Chunk51.olean & Chunk119.olean] ---"
rm -f \
  .lake/build/lib/lean/DiophantineParanoid/Chunks/Chunk07.olean \
  .lake/build/lib/lean/DiophantineParanoid/Chunks/Chunk51.olean \
  .lake/build/lib/lean/DiophantineParanoid/Chunks/Chunk119.olean
if python3 -B -O scripts/hot_chunk_runner.py --verify-only 2>/dev/null; then
  echo "FATAL: --verify-only failed to reject missing Chunk07.olean, Chunk51.olean & Chunk119.olean!"
  exit 1
fi
echo "CLEAN: --verify-only failed fast on missing Chunk07, Chunk51 & Chunk119; running surgical 3-chunk MMR resume..."
python3 -B -O scripts/hot_chunk_runner.py
python3 -B -O scripts/hot_chunk_runner.py --verify-only

echo "=================================================================="
echo "[4/6] Finalizing Full Lake Target & Replay Binary Build..."
echo "=================================================================="
lake build

echo "=================================================================="
echo "[5/6] Replaying All Declarations in Fresh Out-of-Process Kernel..."
echo "=================================================================="
lake exe paranoid_replay

echo "=================================================================="
echo "[6/6] Computing Bit-Exact SHA-256 Artifact Manifest..."
echo "=================================================================="
sha256sum \
  lean-toolchain \
  lakefile.toml \
  DiophantineParanoid.lean \
  ParanoidReplay.lean \
  hot_chunks_manifest.json \
  DiophantineParanoid/Core/RatAlgebra.lean \
  DiophantineParanoid/Core/Places.lean \
  DiophantineParanoid/Core/WeilHeight.lean \
  DiophantineParanoid/Metric/ChungErdos.lean \
  DiophantineParanoid/Diophantine/DirichletKhinchin.lean \
  DiophantineParanoid/Diophantine/MassTransference.lean \
  DiophantineParanoid/Transcendental/SiegelLemma.lean \
  DiophantineParanoid/Transcendental/ZeroEstimate.lean \
  DiophantineParanoid/Cert/IntervalTrans.lean \
  DiophantineParanoid/Transcendental/MahlerKoksma.lean \
  DiophantineParanoid/Transcendental/BombieriVaaler.lean \
  DiophantineParanoid/Transcendental/LeVequeU2.lean \
  DiophantineParanoid/Transcendental/LaurentSixExp.lean \
  DiophantineParanoid/Transcendental/PadeIndependence.lean \
  DiophantineParanoid/Transcendental/ExteriorCauchyBinet.lean \
  DiophantineParanoid/Transcendental/LeVequeGeneralUm.lean \
  DiophantineParanoid/Transcendental/AperyZeta3Kernel.lean \
  DiophantineParanoid/Transcendental/WronskianMultiplicity.lean \
  DiophantineParanoid/Transcendental/NesterenkoBallRivoal.lean \
  DiophantineParanoid/Transcendental/RothWronskianIndex.lean \
  DiophantineParanoid/Transcendental/BakerMultiLog.lean \
  DiophantineParanoid/Transcendental/HermiteMahlerS.lean \
  DiophantineParanoid/Analytic/SelbergMaynardSieve.lean \
  DiophantineParanoid/Chunks/Chunk*.lean \
  DiophantineParanoid/Chunks/Assembly.lean \
  scripts/verify_oracles.py \
  scripts/hot_chunk_runner.py \
  scripts/paranoid_gate.sh | tee SHA256SUMS.txt

echo "=================================================================="
echo "PASS: ALL PARANOID GATES CLEARED (v0.5.0 — SPRINTS 1 THROUGH 26)."
echo "=================================================================="
