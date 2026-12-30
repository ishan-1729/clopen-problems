#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet --check sources.sha256
export LEAN_NUM_THREADS=1
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean -j1 MatrixFourth.lean | tee "$report"
diff -u axioms.txt "$report"
echo 'Verified the lower bound, the five-term construction and the exact minima over the integers, residue rings and 2-adic integers.'
