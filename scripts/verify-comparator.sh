#!/usr/bin/env bash
set -euo pipefail

# Adapted from the Apache-2.0 verifier script in bjoernkjoshanssen/klr at
# df2df6c088fbc29abf5ff1ea40f8fa123ca55d7b, with updated verification scope.
# Local statement/axiom comparison and Lean-kernel replay. This deliberately
# keeps Comparator's bubblewrap sandbox. The separately pinned full Palomar
# preflight also checks canonical imports, metadata, licensing, source limits,
# and the registry's current independent-kernel policy; this script is not a
# substitute for that workflow.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for command_name in lake lean bwrap python3; do
  if ! command -v "$command_name" >/dev/null 2>&1; then
    echo "Required command is missing: $command_name" >&2
    exit 1
  fi
done

lean_prefix=$(lean --print-prefix)
for checker_name in leanexport leanchecker; do
  if [ ! -x "$lean_prefix/bin/$checker_name" ]; then
    echo "The pinned Lean toolchain does not supply $checker_name" >&2
    exit 1
  fi
done

python3 - <<'PY'
import json
from pathlib import Path

config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
if "external_kernels" in config:
    raise SystemExit("Submitted comparator.json must not supply external_kernels")
if "enable_nanoda" in config:
    raise SystemExit("Omit legacy enable_nanoda; full Palomar preflight controls kernel replay")
PY

exec lake comparator --config comparator.json
