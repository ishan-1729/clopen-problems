#!/usr/bin/env bash
# Local replay with the parent file and the extension in a clean temporary module path.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
base="$(cd "$src/.." && pwd)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
cd "$base"
sha256sum --quiet --check sources.sha256
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
export LEAN_NUM_THREADS=1
export LEAN_PATH="$temp:$(lake env printenv LEAN_PATH)"
lean -j1 --root="$base" "$base/Asymptotic.lean" -o "$temp/Asymptotic.olean" > "$temp/base.txt"
diff -u "$src/../axioms.txt" "$temp/base.txt"
lean -j1 --root="$src" "$src/Gaussian.lean" > "$temp/proof.txt"
diff -u "$src/axioms.txt" "$temp/proof.txt"
cat "$temp/proof.txt"
