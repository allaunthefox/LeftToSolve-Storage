#!/usr/bin/env python3
"""
Process-Isolated Hot-Loaded `.olean` Chunk Builder & Merkle Mountain Range (MMR) Resume Engine
for DiophantineParanoid Sprint 10 (`DP-SPRINT10-HOT-CHUNKS`).

Implements the containment architecture:
1. One certificate obligation per chunk module (`DiophantineParanoid/Chunks/Chunk00..127.lean`),
   compiled to `Chunk{jj}.olean` inside `.lake/build/lib/lean/DiophantineParanoid/Chunks/` in a
   DEDICATED `lean` OS subprocess (`os.wait4` `ru_maxrss` tracked).
   All memory allocated during a chunk's kernel reduction dies immediately when its process exits.
2. Hot-load + Merkle Mountain Range (MMR) resume (`hot_chunks_manifest.json`):
   Hashes `(toolchain, dependency_oleans_sha256, chunk_source_sha256)` as the leaf input and
   records `olean_sha256` + MMR peaks + MMR root. On subsequent runs, verifies every chunk's
   leaf + `.olean` SHA-256 and skips finished rows without spawning `lean`.
3. Fail-fast preflight & zero-computation assembly (`DiophantineParanoid/Chunks/Assembly.lean`):
   `--verify-only` (and assembly preflight) checks all 128 chunk `.olean`s and hashes; if any are
   missing or corrupted, fails fast with exit code 2 and prints the exact missing/corrupted list.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


NUM_CHUNKS = 128
CHUNK_IDS = [f"Chunk{i:02d}" for i in range(NUM_CHUNKS)]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(65536)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def compute_mmr(leaf_hashes: list[str]) -> tuple[list[str], str]:
    """
    Append-only Merkle Mountain Range (MMR) over leaf hashes.
    Returns (peaks_left_to_right, bagged_mmr_root).
    """
    peaks: list[tuple[int, str]] = []
    for leaf in leaf_hashes:
        cur_h = 0
        cur_node = sha256_bytes(("LEAF:" + leaf).encode("utf-8"))
        while peaks and peaks[-1][0] == cur_h:
            _, left_node = peaks.pop()
            cur_node = sha256_bytes((f"NODE:{cur_h}:" + left_node + ":" + cur_node).encode("utf-8"))
            cur_h += 1
        peaks.append((cur_h, cur_node))
    peak_hashes = [h for _, h in peaks]
    if not peak_hashes:
        return ([], sha256_bytes(b"EMPTY_MMR"))
    acc = peak_hashes[-1]
    for p in reversed(peak_hashes[:-1]):
        acc = sha256_bytes(("BAG:" + p + ":" + acc).encode("utf-8"))
    return (peak_hashes, acc)


def find_lean_bin(repo_root: Path) -> Path:
    which_lean = shutil.which("lean")
    if which_lean:
        return Path(which_lean)
    tc = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    sanitized = tc.replace("/", "--").replace(":", "---")
    elan_home = Path(os.environ.get("ELAN_HOME", str(repo_root.parent.parent.parent.parent / ".elan")))
    cand = elan_home / "toolchains" / sanitized / "bin" / "lean"
    if cand.exists():
        return cand
    raise FileNotFoundError(f"Could not locate `lean` binary for toolchain {tc}")


def compile_single_lean_isolated(
    lean_bin: Path,
    repo_root: Path,
    olean_root: Path,
    ir_root: Path,
    rel_mod_parts: list[str],
) -> tuple[float, int]:
    """
    Compiles a single `.lean` file in its OWN isolated subprocess using `LEAN_PATH=olean_root`,
    measuring exact per-process peak RSS (`ru_maxrss` in KiB via `os.wait4`).
    Returns (elapsed_sec, peak_rss_kb).
    """
    src_path = repo_root.joinpath(*rel_mod_parts).with_suffix(".lean")
    olean_path = olean_root.joinpath(*rel_mod_parts).with_suffix(".olean")
    ilean_path = olean_root.joinpath(*rel_mod_parts).with_suffix(".ilean")
    c_path = ir_root.joinpath(*rel_mod_parts).with_suffix(".c")
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    c_path.parent.mkdir(parents=True, exist_ok=True)

    env = dict(os.environ)
    existing_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{olean_root}:{existing_lp}" if existing_lp else str(olean_root)

    lean_cmd = [
        str(lean_bin),
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-DwarningAsError=true",
        "-Dlinter.unusedVariables=true",
        "-Dweak.linter.missingDocs=true",
        "-R",
        str(repo_root),
        str(src_path),
        "-o",
        str(olean_path),
        "-i",
        str(ilean_path),
        "-c",
        str(c_path),
    ]

    t0 = time.monotonic()
    with tempfile.TemporaryFile(mode="w+b") as out_f, tempfile.TemporaryFile(mode="w+b") as err_f:
        proc = subprocess.Popen(lean_cmd, cwd=str(repo_root), env=env, stdout=out_f, stderr=err_f)
        _, status, rusage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.monotonic() - t0
        peak_rss_kb = int(rusage.ru_maxrss)
        if proc.returncode != 0:
            out_f.seek(0)
            err_f.seek(0)
            sys.stderr.write(out_f.read().decode("utf-8", errors="replace"))
            sys.stderr.write(err_f.read().decode("utf-8", errors="replace"))
            raise RuntimeError(f"Isolated compilation failed for {'/'.join(rel_mod_parts)} (exit {proc.returncode})")

    return (round(elapsed, 4), peak_rss_kb)


def main() -> int:
    parser = argparse.ArgumentParser(description="Process-isolated hot-chunk compiler & MMR verifier")
    parser.add_argument("--verify-only", action="store_true", help="Fail fast if any chunk .olean is missing or hash-mismatched")
    parser.add_argument("--force", action="store_true", help="Force recompilation of all 128 chunks even if cached")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    olean_root = repo_root / ".lake" / "build" / "lib" / "lean"
    ir_root = repo_root / ".lake" / "build" / "ir"
    manifest_path = repo_root / "hot_chunks_manifest.json"
    lean_bin = find_lean_bin(repo_root)

    toolchain_str = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    dep_olean_paths = [
        olean_root / "DiophantineParanoid" / "Cert" / "IntervalTrans.olean",
        olean_root / "DiophantineParanoid" / "Transcendental" / "SiegelLemma.olean",
    ]
    for dp in dep_olean_paths:
        if not dp.exists():
            sys.stderr.write(f"FATAL: Required base dependency olean missing: {dp}\n")
            return 2
    deps_digest = sha256_bytes(
        (toolchain_str + "|" + "|".join(sha256_file(dp) for dp in dep_olean_paths)).encode("utf-8")
    )

    prev_entries: dict[str, dict] = {}
    if manifest_path.exists():
        try:
            loaded = json.loads(manifest_path.read_text(encoding="utf-8"))
            for row in loaded.get("chunks", []):
                prev_entries[row["chunk_id"]] = row
        except Exception:
            prev_entries = {}

    if args.verify_only:
        missing_or_bad: list[str] = []
        leaf_commits: list[str] = []
        for cid in CHUNK_IDS:
            src_p = repo_root / "DiophantineParanoid" / "Chunks" / f"{cid}.lean"
            ol_p = olean_root / "DiophantineParanoid" / "Chunks" / f"{cid}.olean"
            if not src_p.exists() or not ol_p.exists():
                missing_or_bad.append(f"{cid} (missing_olean)")
                continue
            src_hash = sha256_file(src_p)
            ol_hash = sha256_file(ol_p)
            rec = prev_entries.get(cid)
            if rec is None:
                missing_or_bad.append(f"{cid} (unrecorded_in_manifest)")
                continue
            if rec.get("source_sha256") != src_hash or rec.get("deps_digest") != deps_digest:
                missing_or_bad.append(f"{cid} (stale_source_leaf)")
                continue
            if rec.get("olean_sha256") != ol_hash:
                missing_or_bad.append(f"{cid} (olean_hash_mismatch)")
                continue
            leaf_commits.append(sha256_bytes(f"{cid}|{deps_digest}|{src_hash}|{ol_hash}".encode("utf-8")))

        if missing_or_bad:
            sys.stderr.write(
                "HOT_CHUNK_PREFLIGHT_FAILED: Missing or invalid chunk artifacts: "
                + ", ".join(missing_or_bad)
                + "\n"
            )
            return 2

        peaks, mmr_root = compute_mmr(leaf_commits)
        saved_root = json.loads(manifest_path.read_text(encoding="utf-8")).get("mmr_root")
        if saved_root != mmr_root:
            sys.stderr.write(f"HOT_CHUNK_MMR_MISMATCH: expected {saved_root}, computed {mmr_root}\n")
            return 2
        print(json.dumps({"status": "VERIFY_ONLY_OK", "verified_chunks": NUM_CHUNKS, "mmr_root": mmr_root}))
        return 0

    out_rows: list[dict] = []
    leaf_commits = []
    compiled_count = 0
    skipped_count = 0

    for cid in CHUNK_IDS:
        rel_parts = ["DiophantineParanoid", "Chunks", cid]
        src_p = repo_root.joinpath(*rel_parts).with_suffix(".lean")
        ol_p = olean_root.joinpath(*rel_parts).with_suffix(".olean")
        if not src_p.exists():
            sys.stderr.write(f"FATAL: Missing chunk source {src_p}\n")
            return 2
        src_hash = sha256_file(src_p)
        rec = prev_entries.get(cid)

        can_skip = (
            not args.force
            and rec is not None
            and ol_p.exists()
            and rec.get("deps_digest") == deps_digest
            and rec.get("source_sha256") == src_hash
            and rec.get("olean_sha256") == sha256_file(ol_p)
        )

        if can_skip:
            ol_hash = rec["olean_sha256"]
            elapsed = 0.0
            peak_rss = rec.get("peak_rss_kb", 0)
            action = "SKIPPED_VERIFIED"
            skipped_count += 1
        else:
            elapsed, peak_rss = compile_single_lean_isolated(lean_bin, repo_root, olean_root, ir_root, rel_parts)
            ol_hash = sha256_file(ol_p)
            action = "COMPILED_ISOLATED"
            compiled_count += 1

        leaf_commit = sha256_bytes(f"{cid}|{deps_digest}|{src_hash}|{ol_hash}".encode("utf-8"))
        leaf_commits.append(leaf_commit)
        out_rows.append(
            {
                "chunk_id": cid,
                "action": action,
                "deps_digest": deps_digest,
                "source_sha256": src_hash,
                "olean_sha256": ol_hash,
                "leaf_commit": leaf_commit,
                "elapsed_sec": elapsed,
                "peak_rss_kb": peak_rss,
            }
        )

    peaks, mmr_root = compute_mmr(leaf_commits)

    asm_elapsed, asm_rss = compile_single_lean_isolated(
        lean_bin, repo_root, olean_root, ir_root, ["DiophantineParanoid", "Chunks", "Assembly"]
    )
    asm_olean = olean_root / "DiophantineParanoid" / "Chunks" / "Assembly.olean"
    asm_hash = sha256_file(asm_olean)

    manifest = {
        "toolchain": toolchain_str,
        "num_chunks": NUM_CHUNKS,
        "compiled_isolated": compiled_count,
        "skipped_hot_verified": skipped_count,
        "mmr_peaks": peaks,
        "mmr_root": mmr_root,
        "assembly_olean_sha256": asm_hash,
        "assembly_elapsed_sec": asm_elapsed,
        "assembly_peak_rss_kb": asm_rss,
        "chunks": out_rows,
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": "HOT_CHUNKS_READY",
                "compiled_isolated": compiled_count,
                "skipped_hot_verified": skipped_count,
                "max_chunk_rss_kb": max((r["peak_rss_kb"] for r in out_rows), default=0),
                "assembly_rss_kb": asm_rss,
                "mmr_root": mmr_root,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
