#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
sha256sum --quiet --check sources.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../Thirty.lean ./*.lean "$tmp/"
cd "$here/.."
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$lake_path"
modules=(
  Core30 Walk Move30 Root30 StepWords Words30 Polynomial30 PackedDef CertT CertSpan PackedProof
  Krylov EvalMatrix CertE Correction CertF OriginData CertOrigin CertBasis CertSlope OriginBridge
  RankLow Uniq OriginLow Weight Origin DData DUnit Numerical Reduced30 ReduceStep Frechet Trace30
  Force30 Connection30 Criterion30 Krylov30 TopRow TopDiff Shift30 TopAction Symbol30 Thirty Roots30
  Transfer Degree30 Tables30 Orbit IBPPat IBP CTScale CTBase Assemble30 IBPFast Tape Pkt PktBridge
  PktBlocks OrbitFast OrbitSound OrbitRun OrbitAll IBPData PktRow33 PktRow34 PktRow35 PktRow36
  PktRow37 Pkt38Part0 Pkt38Part1 Pkt38Part2 PktShort Pkt38Part3 Pkt38Part4 PktRow38 Pkt39Part0
  Pkt39Part1 Pkt39Part2 PktSlices Pkt39Join0 Pkt39Part6 Pkt39Part7 Pkt39Join2 Pkt39Part3 Pkt39Part4
  Pkt39Part5 PktRow39 IBPCheck0 IBPCheck14 IBPCheck26 CT30 Result Audit
)
for name in "${modules[@]}"; do
  echo "Compiling $name"
  lean -j1 --root="$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
done
diff -u "$here/../axioms.txt" "$tmp/Thirty.log"
diff -u "$here/axioms.txt" "$tmp/Audit.log"
echo 'Verified 36 forced singularities and the negative answer to the real singularities question.'
