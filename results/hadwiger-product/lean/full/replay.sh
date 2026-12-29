#!/usr/bin/env bash
# The optional argument supplies a local copy of the pinned arXiv source.
set -euo pipefail
export LEAN_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# == 1 ]]; then set -- "$(realpath "$1")"; fi
cd "$here"
sha256sum -c --quiet sources.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../HadwigerProduct.lean ./*.lean "$tmp/"
python3 -B prepare_wood.py "$tmp" "$@"
cd "$here/.."
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$lake_path"
mapfile -t upstream < "$tmp/wood-order"
for name in HadwigerProduct HBase Numeric Forest Cut Twigs Four Small Sharp Dense Estimates Multi \
    "${upstream[@]}" WoodLarge WoodBig WoodSmall WoodBridge Wood Product Equality2 EqualityMany TwoSix PathsFour Equality Audit; do
  echo "Compiling $name"
  lean -j1 --root="$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
done
diff -u "$here/../axioms.txt" "$tmp/HadwigerProduct.log"
diff -u "$here/axioms.txt" "$tmp/Audit.log"
echo 'Verified Hogben–Lin–Young Conjecture 1.7.'
