#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
(cd "$here" && sha256sum --check sources.sha256)
cd "$here/.."
export LEAN_NUM_THREADS=1
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then lake exe cache get; fi
cd bridge
if [[ ! -d oai-vojta ]]; then bash fetch_oai_vojta.sh; fi
[[ $(git -C oai-vojta rev-parse HEAD) == 0a7d702ba75db81ba09de7600adeefcd637588c1 ]]
git -C oai-vojta diff --exit-code HEAD -- lean
if [[ ! -f lake-manifest.json ]]; then MATHLIB_NO_CACHE_ON_UPDATE=1 lake update; fi
lake build Bridge.SegreVojta Bridge.SiegelRationalParam Erdos931.Geom.FibreTrace Erdos931.Geom.RiemannHurwitz
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/../Consecutive.lean "$here"/*.lean "$tmp/"
lake_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$lake_path"
for name in Consecutive Surface PairReduction PairGeometry PairCover CurveBounds NormalForms Marks Degrees Classify23 Classify34 Classify Final Audit; do
  echo "Checking $name"
  lean -j1 --root="$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
done
diff -u "$here/../axioms.txt" "$tmp/Consecutive.log"
cat "$tmp"/{Surface,PairReduction,PairGeometry,PairCover,CurveBounds,NormalForms,Marks,Degrees,Classify23,Classify34,Classify,Final}.log > "$tmp/report.txt"
diff -u "$here/steps.txt" "$tmp/report.txt"
diff -u "$here/axioms.txt" "$tmp/Audit.log"
echo "Verified both main terms and the remainder for the radical count."
