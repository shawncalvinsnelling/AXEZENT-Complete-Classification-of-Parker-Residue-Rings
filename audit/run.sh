#!/bin/sh
# Invoke with sh audit/run.sh. Install the pinned Lean toolchain via elan.
set -eu
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.24.0,'
tmp=$(mktemp -d)
trap 'rm -f "$tmp/results" "$tmp/lean.log"; rmdir "$tmp"' EXIT
python3 check.py > "$tmp/results"
diff -u results.txt "$tmp/results"
cat "$tmp/results"
python3 -B mutations.py
if ! lean Proof.lean > "$tmp/lean.log" 2>&1; then
  cat "$tmp/lean.log"
  exit 1
fi
cat "$tmp/lean.log"
if grep -E 'sorryAx|declaration uses .*sorry|error:' "$tmp/lean.log"; then exit 1; fi
