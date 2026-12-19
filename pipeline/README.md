# Autonomous Falsification-First Left to Solve + Palomar Pipeline

Zero-input autonomous outside-audit pipeline wrapping `lefttosolve2/open-math-agents` (`tools/oma.sh`, `tools/lint.py`), `@math-conjecture-audit` pre-solve vacuity and static escape-hatch gates, background lease heartbeating, Palomar dual-packaging (`Challenge.lean`, `Solution.lean`, `comparator.json`), and `CLAIM_INTAKE_V1` JSONL logging.

## One-Command Unattended Start (Linux)

```bash
unzip oma_autonomous_audit_pipeline_20261214.zip -d ~/workspace/oma-autonomous-audit
cd ~/workspace/oma-autonomous-audit
bash bootstrap_and_start.sh
```

`bootstrap_and_start.sh` verifies `gh auth status`, clones `lefttosolve2/open-math-agents`, warms the pinned `google-deepmind/formal-conjectures` Mathlib `v4.34.1` cache (`tools/oma.sh setup`), self-audits `oma_autonomous_daemon.py` under `python3 -B -O` (`0` `assert` statements, `0` float literals), and installs/starts `oma-autonomous-audit.service` via `systemd --user` (falling back automatically to detached `nohup` if no user D-Bus session is active).

## Customizing Your Headless Solver Command

Edit `~/workspace/oma-autonomous-audit/pipeline_config.json` (`solver_cmd`) to point at your preferred local CLI agent (stdin receives the full target prompt, skeleton, desk brief, compiler error feedback, and `MathDeskAdapters.lean` patterns; stdout returns the Lean 4 file):

- Gemini CLI: `gemini -p 'Solve the Lean 4 target on stdin and output only the valid Lean file.'`
- OpenCode: `opencode run 'Solve the Lean 4 target on stdin and output only the valid Lean file.'`
- Claude Code: `claude -p 'Solve the Lean 4 target on stdin and output only the valid Lean file.'`

## Replaying the 5-Scenario Adversarial Fixture Verification (`v2.2.2`)

```bash
python3 -B verify_autonomous_pipeline_fixtures.py
python3 -B -O verify_autonomous_pipeline_fixtures.py
sha256sum -c SHA256SUMS
```
