#!/usr/bin/env bash
# One-command autonomous bootstrap & systemd user-service installer for Left to Solve Outside-Audit Pipeline.
set -euo pipefail

INSTALL_DIR="${OMA_AUDIT_HOME:-$HOME/workspace/oma-autonomous-audit}"
OMA_REPO_DIR="${OMA_REPO_DIR:-$HOME/workspace/open-math-agents}"
OUT_DIR="${OMA_AUDIT_OUT:-$HOME/workspace/oma-outside-audit-out}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"

echo "[1/5] Checking prerequisites (git, gh, curl, python3, lake)..."
for bin in git gh curl python3 lake; do
  command -v "$bin" >/dev/null 2>&1 || { echo "Missing required binary: $bin" >&2; exit 1; }
done
gh auth status >/dev/null 2>&1 || { echo "Run 'gh auth login' once before launching the daemon." >&2; exit 1; }

echo "[2/5] Installing pipeline files into $INSTALL_DIR ..."
mkdir -p "$INSTALL_DIR/adapters" "$INSTALL_DIR/systemd" "$OUT_DIR"
cp -f "$SCRIPT_DIR/oma_autonomous_daemon.py" "$INSTALL_DIR/oma_autonomous_daemon.py"
chmod +x "$INSTALL_DIR/oma_autonomous_daemon.py"
cp -f "$SCRIPT_DIR/adapters/MathDeskAdapters.lean" "$INSTALL_DIR/adapters/MathDeskAdapters.lean"
cp -f "$SCRIPT_DIR/systemd/oma-autonomous-audit.service" "$INSTALL_DIR/systemd/oma-autonomous-audit.service"
if [ ! -f "$INSTALL_DIR/pipeline_config.json" ]; then
  cp "$SCRIPT_DIR/pipeline_config.json" "$INSTALL_DIR/pipeline_config.json"
fi

echo "[3/5] Running daemon AST zero-assert / zero-float self-check under python3 -B -O ..."
python3 -B -O "$INSTALL_DIR/oma_autonomous_daemon.py" --config "$INSTALL_DIR/pipeline_config.json" --self-check-only

echo "[4/5] Cloning / updating lefttosolve2/open-math-agents and warming Mathlib v4.34.1 cache ..."
if [ ! -d "$OMA_REPO_DIR/.git" ]; then
  git clone --filter=blob:none https://github.com/lefttosolve2/open-math-agents "$OMA_REPO_DIR"
else
  git -C "$OMA_REPO_DIR" pull --ff-only
fi
(cd "$OMA_REPO_DIR" && tools/oma.sh setup)

echo "[5/5] Installing and enabling systemd --user service (oma-autonomous-audit.service) ..."
mkdir -p "$HOME/.config/systemd/user"
sed \
  -e "s|__INSTALL_DIR__|$INSTALL_DIR|g" \
  "$INSTALL_DIR/systemd/oma-autonomous-audit.service" \
  > "$HOME/.config/systemd/user/oma-autonomous-audit.service"

if command -v systemctl >/dev/null 2>&1 && systemctl --user status >/dev/null 2>&1; then
  systemctl --user daemon-reload
  systemctl --user enable --now oma-autonomous-audit.service
  echo "Autonomous daemon started: systemctl --user status oma-autonomous-audit.service"
else
  echo "systemd --user session bus not active; starting detached background daemon via nohup ..."
  nohup python3 -B -O "$INSTALL_DIR/oma_autonomous_daemon.py" --config "$INSTALL_DIR/pipeline_config.json" \
    >> "$OUT_DIR/daemon.log" 2>&1 &
  echo "Autonomous daemon PID $! logging to $OUT_DIR/daemon.log"
fi
