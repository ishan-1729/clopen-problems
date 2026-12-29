#!/usr/bin/env bash
# Fresh elaboration, including every finite certificate and the endpoint.
set -euo pipefail
export LEAN_NUM_THREADS=1
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum --check --quiet sources.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../Matchings.lean ./*.lean "$tmp/"
python3 -B cases.py "$tmp/Cases" > "$tmp/cases.sha256"
diff -u cases.sha256 "$tmp/cases.sha256"
(cd "$tmp" && sha256sum -c --quiet cases.sha256)
cd "$here/.."
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$lake_path"
compile() {
  local name="$1"
  printf 'Compiling %s\n' "$name"
  lean -j1 --root="$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
}
compile Matchings
diff -u "$here/../axioms.txt" "$tmp/Matchings.log"
for name in BPoly Witness Kernel CycleCount Graph Core Bound Degree Counts Slope \
    Interpolation Conclusion Pencil Encode Encoding Stream Packed Transfer Convolution \
    Recurrence BandKernel Band DualTrace Resolvent Digits Count; do
  compile "$name"
done
while read -r digest source; do
  compile "${source%.lean}"
done < "$here/cases.sha256"
for name in Values VerifyTable Result Audit; do
  compile "$name"
done
diff -u "$here/axioms.txt" "$tmp/Audit.log"
echo 'Verified all 521 counts and the counterexample to Li–Shao Conjecture 8.3.'
