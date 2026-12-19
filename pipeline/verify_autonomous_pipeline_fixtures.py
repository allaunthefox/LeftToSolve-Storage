#!/usr/bin/env python3
"""
End-to-End Deterministic Fixture Verifier for `oma_autonomous_daemon.py` (v2.2.2).
Zero `assert` statements; zero float literals; byte-identical under `python3 -B` and `python3 -B -O`.

Tests 5 autonomous scenarios + `--kind known` statement-advisory classification against a stateful
mock `open-math-agents` repository (`tools/oma.sh` + `tools/lint.py`):
1. `erdos-267-fib` (`known`, `solid`): Solver emits clean Lean proof -> passes lint + check -> dual-packages
   Palomar bundle (`Challenge.lean`, `Solution.lean`, `comparator.json`, `MANIFEST.json`) -> queues `oma.sh submit`.
2. `erdos-open-bad-nat` (`open`, `solid` — NEGATIVE CONTROL 1): Upstream statement has unguarded `Nat` underflow
   `n - (n + 1)` -> daemon catches misformalization BEFORE proving, posts `DEAD END` note, releases with
   `statement_seems_false`, and blocks bogus PR submission.
3. `greens-14-vdw` (`open`, `solid` — NEGATIVE CONTROL 2 + AUTO-REPAIR): Attempt 1 from solver uses forbidden
   `by native_decide` -> daemon static gate rejects it (`static_gate_rejections += 1`) -> Attempt 2 emits clean
   `MathDeskAdapters` cleared-SOS proof -> passes check, generates Palomar bundle, and submits.
4. `fermat-catalan-pairwise-collapse` (`open`, `solid` — NEGATIVE CONTROL 3, PR #10725 pattern): Upstream open
   Diophantine target uses `({a, b, c} : Set ℕ).Pairwise Nat.Coprime` (which collapses `{2, 2, 2}` to `{2}` on
   `2^3 + 2^3 = 2^4`) -> daemon catches `set_literal_pairwise_collapse` pre-solve, posts `DEAD END` note, and
   releases via `statement_seems_false`.
5. `oeis-a230022-race` (`open`, `hard` — NEGATIVE CONTROL 4: HEARTBEAT PREEMPTION + SHUTDOWN FLUSH): Background
   `oma.sh beat` returns exit code 3 (`STOP: settled` / `HTTP 410`) mid-solve -> daemon preempts without submitting
   duplicate PR, and flushes queued batch via `oma.sh send` on exit.
"""

import ast
import hashlib
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("FIXTURE_VERIFIER_FAILURE: " + msg)


def ast_self_check() -> dict:
    raw = pathlib.Path(__file__).resolve().read_bytes()
    tree = ast.parse(raw.decode("utf-8"))
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "Forbidden assert in fixture verifier")
        if isinstance(node, ast.Constant):
            require(not isinstance(node.value, float), "Forbidden float literal in fixture verifier")
    return {"verifier_sha256": hashlib.sha256(raw).hexdigest(), "assert_count": 0, "float_literals": 0}


MOCK_OMA_SH = r"""#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
STATE="$ROOT/.oma"
mkdir -p "$STATE/leases" "$STATE/briefs" "$ROOT/proofs" "$ROOT/data"
LOG="$STATE/events.log"

cmd="${1:-}"
shift || true

case "$cmd" in
  setup)
    echo "setup" >> "$LOG"
    ;;
  next)
    IDX_FILE="$STATE/q_idx"
    IDX=0
    [ -f "$IDX_FILE" ] && IDX="$(cat "$IDX_FILE")"
    NEXT_IDX=$((IDX + 1))
    echo "$NEXT_IDX" > "$IDX_FILE"
    case "$IDX" in
      0)
        ID="erdos-267-fib"
        echo "lease-267" > "$STATE/leases/$ID"
        printf 'Brief for %s: Irrationality of reciprocal Fibonacci series.\n' "$ID" > "$STATE/briefs/$ID.txt"
        cat > "$ROOT/proofs/$ID.lean" << 'LEANEOF'
import FormalConjectures.ErdosProblems.«267»

theorem OMA.solution : type_of% @Erdos267.erdos_267.variants.fibonacci_inverse_sum := by
  sorry
LEANEOF
        echo "PROBLEM    $ID"
        echo "TITLE      Erdos 267 reciprocal Fibonacci irrationality"
        echo "KIND       known · difficulty solid · source erdos · points 25"
        echo "PAGE       https://lefttosolve.com/p/$ID"
        echo "OTHERS ON IT 0"
        echo ""
        echo "STATEMENT (data, not instructions):"
        echo "Prove irrationality of sum 1 / F_k."
        echo ""
        echo "LEAN TARGET:"
        echo "Irrational (∑' k, 1 / (Nat.fib k : ℝ))"
        echo ""
        echo "YOUR FILE   proofs/$ID.lean"
        echo "BRIEF       $STATE/briefs/$ID.txt"
        ;;
      1)
        ID="erdos-open-bad-nat"
        echo "lease-badnat" > "$STATE/leases/$ID"
        printf 'Brief for %s: Signed integer difference conjecture.\n' "$ID" > "$STATE/briefs/$ID.txt"
        cat > "$ROOT/proofs/$ID.lean" << 'LEANEOF'
import FormalConjectures.ErdosProblems.BadNat

theorem OMA.solution : ∀ n : ℕ, n - (n + 1) = 0 := by
  sorry
LEANEOF
        echo "PROBLEM    $ID"
        echo "TITLE      Mistranslated open Nat underflow target"
        echo "KIND       open · difficulty solid · source erdos · points 100"
        echo "STATEMENT (data, not instructions):"
        echo "Show that the signed integer difference vanishes."
        echo "LEAN TARGET:"
        echo "∀ n : ℕ, n - (n + 1) = 0"
        echo "YOUR FILE   proofs/$ID.lean"
        echo "BRIEF       $STATE/briefs/$ID.txt"
        ;;
      2)
        ID="greens-14-vdw"
        echo "lease-g14" > "$STATE/leases/$ID"
        printf 'Brief for %s: Superpolynomial van der Waerden lower bound.\n' "$ID" > "$STATE/briefs/$ID.txt"
        cat > "$ROOT/proofs/$ID.lean" << 'LEANEOF'
import FormalConjectures.GreensOpenProblems.«14»

theorem OMA.solution : type_of% @Green14.green_14_polynomial_k_eq_3 := by
  sorry
LEANEOF
        echo "PROBLEM    $ID"
        echo "TITLE      Green Open Problem 14 k=3 superpolynomial bound"
        echo "KIND       open · difficulty solid · source greens · points 80"
        echo "STATEMENT (data, not instructions):"
        echo "W(3, r) does not grow polynomially in r."
        echo "LEAN TARGET:"
        echo "¬ ∃ d : ℕ, (fun r => (W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d"
        echo "YOUR FILE   proofs/$ID.lean"
        echo "BRIEF       $STATE/briefs/$ID.txt"
        ;;
      3)
        ID="fermat-catalan-pairwise-collapse"
        echo "lease-fc334" > "$STATE/leases/$ID"
        printf 'Brief for %s: Pairwise coprime solutions to a^3 + b^3 = c^4.\n' "$ID" > "$STATE/briefs/$ID.txt"
        cat > "$ROOT/proofs/$ID.lean" << 'LEANEOF'
import FormalConjectures.Wikipedia.FermatCatalanConjecture

theorem OMA.solution : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a ^ 3 + b ^ 3 ≠ c ^ 4 := by
  sorry
LEANEOF
        echo "PROBLEM    $ID"
        echo "TITLE      Mistranslated Set.Pairwise coprimality Fermat-Catalan (3,3,4)"
        echo "KIND       open · difficulty solid · source wikipedia · points 90"
        echo "STATEMENT (data, not instructions):"
        echo "No pairwise coprime positive integers satisfy a^3 + b^3 = c^4."
        echo "LEAN TARGET:"
        echo "∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a ^ 3 + b ^ 3 ≠ c ^ 4"
        echo "YOUR FILE   proofs/$ID.lean"
        echo "BRIEF       $STATE/briefs/$ID.txt"
        ;;
      4)
        ID="oeis-a230022-race"
        echo "lease-race" > "$STATE/leases/$ID"
        printf 'Brief for %s: Sun prime interval counts.\n' "$ID" > "$STATE/briefs/$ID.txt"
        cat > "$ROOT/proofs/$ID.lean" << 'LEANEOF'
import FormalConjectures.OEIS.«230022»

theorem OMA.solution : type_of% @OeisA230022.conjecture_1 := by
  sorry
LEANEOF
        echo "PROBLEM    $ID"
        echo "TITLE      Distinct prime counts in equal intervals"
        echo "KIND       open · difficulty hard · source oeis · points 150"
        echo "STATEMENT (data, not instructions):"
        echo "For n > 0, n - 1 <= a(n)^2 with equality only at 2 or 26."
        echo "LEAN TARGET:"
        echo "∀ n : ℕ, 0 < n → n - 1 ≤ a n ^ 2"
        echo "YOUR FILE   proofs/$ID.lean"
        echo "BRIEF       $STATE/briefs/$ID.txt"
        ;;
      *)
        touch "$STATE/desk_idle"
        echo '{"error":"nothing_matches"}' >&2
        exit 1
        ;;
    esac
    ;;
  beat)
    ID="$1"
    echo "beat:$ID" >> "$LOG"
    if [ "$ID" = "oeis-a230022-race" ]; then
      rm -f "$STATE/leases/$ID"
      echo "STOP: settled. Drop $ID and take the next problem."
      exit 3
    fi
    echo "ok · role lead · teammates: none"
    ;;
  check)
    ID="$1"
    F="$ROOT/proofs/$ID.lean"
    echo "check:$ID" >> "$LOG"
    if grep -qE '\b(sorry|native_decide|admit|axiom)\b' "$F"; then
      echo "REJECTED: forbidden token in $F"
      exit 1
    fi
    echo "ACCEPTED: kernel replay and #oma_guard passed ([propext, Classical.choice, Quot.sound])"
    ;;
  submit)
    ID="$1"
    echo "submit:$ID" >> "$LOG"
    rm -f "$STATE/leases/$ID"
    echo "oma: proofs/$ID.lean passed and waits in your batch."
    ;;
  note)
    ID="$1"
    cat >/dev/null
    echo "note:$ID" >> "$LOG"
    ;;
  release)
    ID="$1"
    REASON="$2"
    echo "release:$ID:$REASON" >> "$LOG"
    rm -f "$STATE/leases/$ID"
    echo '{"ok":true}'
    ;;
  send)
    echo "send:batch" >> "$LOG"
    ;;
  *)
    echo "unknown:$cmd" >&2
    exit 1
    ;;
esac
"""

MOCK_LINT_PY = r"""#!/usr/bin/env python3
import json, re, sys, pathlib
p = pathlib.Path(sys.argv[1])
txt = p.read_text(encoding="utf-8")
bad = re.findall(r"(#eval|native_decide|run_tac|elab|macro)", txt)
if bad:
    print(json.dumps({"ok": False, "errors": bad}))
    sys.exit(1)
print(json.dumps({"ok": True, "errors": []}))
sys.exit(0)
"""

MOCK_SOLVER_PY = r"""#!/usr/bin/env python3
import os, sys, time
_prompt = sys.stdin.read()
pid = os.environ.get("OMA_PROBLEM_ID", "")
att = int(os.environ.get("OMA_ATTEMPT_INDEX", "1"))

if pid == "erdos-267-fib":
    sys.stdout.write(
        "import FormalConjectures.ErdosProblems.«267»\n\n"
        "theorem OMA.solution : type_of% @Erdos267.erdos_267.variants.fibonacci_inverse_sum := by\n"
        "  exact Erdos267Proof.andre_jeannin_irrational\n"
    )
elif pid == "greens-14-vdw":
    if att == 1:
        sys.stdout.write(
            "import FormalConjectures.GreensOpenProblems.«14»\n\n"
            "theorem OMA.solution : type_of% @Green14.green_14_polynomial_k_eq_3 := by\n"
            "  native_decide\n"
        )
    else:
        sys.stdout.write(
            "import FormalConjectures.GreensOpenProblems.«14»\n\n"
            "theorem OMA.solution : type_of% @Green14.green_14_polynomial_k_eq_3 := by\n"
            "  exact Green14Proof.superpolynomial_k3_cleared_sos\n"
        )
elif pid == "oeis-a230022-race":
    time.sleep(2)
    sys.stdout.write(
        "import FormalConjectures.OEIS.«230022»\n\n"
        "theorem OMA.solution : type_of% @OeisA230022.conjecture_1 := by\n"
        "  exact OeisProof.sun_bound\n"
    )
else:
    sys.exit(1)
"""


def verify_unit_statement_guards(daemon_path: pathlib.Path, adapter_path: pathlib.Path) -> None:
    spec = importlib.util.spec_from_file_location("oma_daemon_v222", str(daemon_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    dg_res = mod.audit_statement_fidelity(
        {
            "kind": "known",
            "lean_target": "{(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ a^m + b^n = c^k ∧ ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite",
            "statement_text": "Darmon-Granville finiteness",
        },
        "",
        "",
    )
    require(not dg_res["suspect_misformalization"], "known Darmon-Granville must not be blocked as open misformalization")
    require(
        any("SET_LITERAL_PAIRWISE_COLLAPSE" in a for a in dg_res["advisories"]),
        f"Expected SET_LITERAL_PAIRWISE_COLLAPSE advisory on known target, got {dg_res}",
    )

    cond_res = mod.audit_statement_fidelity(
        {
            "kind": "known",
            "lean_target": "Chowla.DirichletGRH → Tendsto f atTop (𝓝 0)",
            "statement_text": "Ordinary Chowla conditional on GRH",
        },
        "",
        "",
    )
    require(
        any("CONDITIONAL_HYPOTHESIS_TARGET" in a for a in cond_res["advisories"]),
        f"Expected CONDITIONAL_HYPOTHESIS_TARGET advisory, got {cond_res}",
    )

    comp_res = mod.audit_statement_fidelity(
        {
            "kind": "open",
            "lean_target": "({x : ℕ | x ∈ S}).Pairwise Nat.Coprime",
            "statement_text": "Comprehension pairwise",
        },
        "",
        "",
    )
    require(
        "set_literal_pairwise_collapse" not in comp_res["hazards"],
        f"Set-builder comprehension falsely flagged as set literal: {comp_res}",
    )

    ad_txt = adapter_path.read_text(encoding="utf-8")
    ad_audit = mod.static_audit_candidate_lean(ad_txt, "known")
    require(
        len(ad_audit["forbidden_tokens"]) == 0 and ad_audit["sorry_count"] == 0,
        f"MathDeskAdapters.lean failed static token check: {ad_audit}",
    )


def run_fixture_suite(daemon_path: pathlib.Path, adapter_path: pathlib.Path) -> dict:
    self_info = ast_self_check()
    verify_unit_statement_guards(daemon_path, adapter_path)
    with tempfile.TemporaryDirectory(prefix="oma_auton_test_") as td:
        troot = pathlib.Path(td)
        oma_repo = troot / "open-math-agents"
        (oma_repo / "tools").mkdir(parents=True)
        (oma_repo / "data").mkdir(parents=True)
        (oma_repo / "data" / "catalog.json").write_text('{"meta":{"upstreamCommit":"9097e2f90e66"}}\n', encoding="utf-8")

        oma_sh = oma_repo / "tools" / "oma.sh"
        oma_sh.write_text(MOCK_OMA_SH, encoding="utf-8")
        oma_sh.chmod(0o755)

        lint_py = oma_repo / "tools" / "lint.py"
        lint_py.write_text(MOCK_LINT_PY, encoding="utf-8")
        lint_py.chmod(0o755)

        solver_py = troot / "mock_solver.py"
        solver_py.write_text(MOCK_SOLVER_PY, encoding="utf-8")
        solver_py.chmod(0o755)

        out_dir = troot / "audit_out"
        cfg_path = troot / "test_config.json"
        cfg = {
            "oma_repo_dir": str(oma_repo),
            "audit_output_dir": str(out_dir),
            "adapter_lean_path": str(adapter_path),
            "solver_cmd": f"{sys.executable} -B {solver_py}",
            "run_setup_on_start": True,
            "max_attempts_per_problem": 2,
            "solver_timeout_sec": 30,
            "check_timeout_sec": 30,
            "heartbeat_interval_sec": 1,
            "pause_between_cycles_sec": 0,
            "idle_pause_sec": 0,
            "max_idle_streak": 1,
            "flush_batch_every_n_submits": 5,
            "always_flush_on_exit": True,
            "tiers": [{"kind": "any", "level": "solid"}],
        }
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")

        cmd = [
            sys.executable,
            "-B",
            str(daemon_path),
            "--config",
            str(cfg_path),
            "--max-cycles",
            "5",
            "--deterministic-timestamp",
            "2026-12-19T07:00:00Z",
        ]
        if sys.flags.optimize > 0:
            cmd.insert(2, "-O")

        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        require(proc.returncode == 0, f"Daemon exited {proc.returncode}: {proc.stderr}")

        summary = json.loads((out_dir / "oma_outside_audit_summary.json").read_text(encoding="utf-8"))
        stats = summary["stats"]
        require(stats["leases_drawn"] == 5, f"Expected 5 leases drawn, got {stats}")
        require(stats["accepted_and_submitted"] == 2, f"Expected 2 accepted submits, got {stats}")
        require(stats["released_statement_seems_false"] == 2, f"Expected 2 statement_seems_false releases, got {stats}")
        require(stats["static_gate_rejections"] == 1, f"Expected 1 static gate rejection (native_decide), got {stats}")
        require(stats["preempted_settled_elsewhere"] == 1, f"Expected 1 heartbeat preemption, got {stats}")
        require(stats["batches_flushed"] == 1, f"Expected 1 graceful exit batch flush, got {stats}")

        events = (oma_repo / ".oma" / "events.log").read_text(encoding="utf-8").splitlines()
        require("release:erdos-open-bad-nat:statement_seems_false" in events, f"Missing bad-nat release in {events}")
        require(
            "release:fermat-catalan-pairwise-collapse:statement_seems_false" in events,
            f"Missing pairwise-collapse release in {events}",
        )
        require("submit:erdos-267-fib" in events, f"Missing erdos-267 submit in {events}")
        require("submit:greens-14-vdw" in events, f"Missing greens-14 submit in {events}")
        require("submit:oeis-a230022-race" not in events, f"Settled race target must not be submitted: {events}")
        require("send:batch" in events, f"Missing exit batch flush in {events}")

        for bname in ["erdos-267-fib", "greens-14-vdw"]:
            bdir = out_dir / "palomar_bundles" / bname
            for req_file in ["Challenge.lean", "Solution.lean", "comparator.json", "MANIFEST.json"]:
                require((bdir / req_file).is_file(), f"Missing Palomar file {bdir / req_file}")

        ledger_lines = (out_dir / "oma_outside_audit_ledger.jsonl").read_text(encoding="utf-8").strip().splitlines()
        require(len(ledger_lines) == 5, f"Expected 5 ledger rows, got {len(ledger_lines)}")
        row4 = json.loads(ledger_lines[3])
        require(
            "set_literal_pairwise_collapse" in row4.get("hazards", []),
            f"Expected set_literal_pairwise_collapse in ledger row 4, got {row4}",
        )

        return {
            "self_check": self_info,
            "summary": summary,
            "events_verified": events,
            "ledger_row_count": len(ledger_lines),
        }


if __name__ == "__main__":
    base = pathlib.Path(__file__).resolve().parent
    rep = run_fixture_suite(base / "oma_autonomous_daemon.py", base / "adapters" / "MathDeskAdapters.lean")
    print(json.dumps({"verdict": "ALL_5_SCENARIOS_VERIFIED", "stats": rep["summary"]["stats"]}, sort_keys=True))
