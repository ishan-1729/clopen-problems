#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
sha256sum --quiet --check sources.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../Rectangle.lean ./*.lean "$tmp/"
cd "$here/.."
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$lake_path"
for name in Basic Ball Anchors StopEnergy Packing Group Scale ScaleKeep Leverage Discard \
    Trim Negative Propagate Flow KernelBound Witness Dirichlet Lower Oscillation LocalMerge \
    Glue Rescale FinalMatrix Rectangle ChooseGraph Thin Form Prune Principal Layout Wrap McCarty \
    Edges Result Audit; do
  echo "Compiling $name"
  lean -j1 --root="$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
done
diff -u "$here/../axioms.txt" "$tmp/Rectangle.log"
diff -u "$here/axioms.txt" "$tmp/Audit.log"
echo 'Verified the sublinear complement sum and the failure of the universal edge bound.'
