#!/bin/sh
# From formal/, after fetching the pinned Mathlib dependencies.
set -eu
cd "$(dirname "$0")"
if [ "${1:-}" != inside ]; then
  exec lake env sh build.sh inside
fi
lean --version | grep -F 'version 4.24.0,'
out=$(mktemp -d)
trap 'find "$out" -type f -delete; rmdir "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
check () {
  echo "Checking $1"
  cp "$1" "$out/$2.lean"
  if ! lean --root="$out" -o "$out/$2.olean" "$out/$2.lean" >"$out/log" 2>&1; then
    cat "$out/log"
    exit 1
  fi
  cat "$out/log"
  if grep -E 'sorryAx|declaration uses .*sorry|error:' "$out/log"; then exit 1; fi
}
check ../audit/Proof.lean Proof
for unit in Base Data Cover Seeds Finite Positive Negative Main; do check "$unit.lean" "$unit"; done
