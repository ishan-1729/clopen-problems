#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
sha256sum --quiet --check sources.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ./*.lean "$tmp/"
cd "$here/.."
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$lake_path"
for name in Gen Mean GenBound SelmerHeight HeightBridge Absolute Collision Rigidity Primitive \
    Generator Roots Ramified Symmetry Integral Divergence Audit; do
  echo "Compiling $name"
  lean -j1 --root="$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
done
diff -u "$here/axioms.txt" "$tmp/Audit.log"
echo 'Verified the integral counterexamples and failure of height divergence for symmetric groups.'
