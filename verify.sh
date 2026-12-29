#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
projects=(
  matrix-fourth-powers graph-complements hadwiger-product mahler-asymptotics
  matrix-three-cubes conductor-thirty matching-polytopes two-color-partitions
)
usage() {
  printf 'Usage: bash verify.sh [all|records|--list|matrix|<directory>]\n' >&2
}
if (( $# > 1 )); then usage; exit 2; fi
mode=${1:-all}
if [[ $mode == --list ]]; then printf '%s\n' "${projects[@]}"; exit 0; fi
if [[ $mode == matrix ]]; then mode=matrix-fourth-powers; fi
if [[ $mode != all && $mode != records ]]; then
  selected=false
  for project in "${projects[@]}"; do
    if [[ $project == "$mode" ]]; then selected=true; fi
  done
  if [[ $selected != true ]]; then usage; exit 2; fi
fi

sha256sum --quiet --check SHA256SUMS
python3 -B scripts/catalogue.py
for project in "${projects[@]}"; do
  folder="results/$project/lean"
  if [[ -d $folder/full ]]; then folder="$folder/full"; fi
  (cd "$folder" && sha256sum --quiet --check sources.sha256 && bash -n replay.sh)
done
if [[ $mode == records ]]; then
  echo 'File hashes, proof manifests and saved records passed. Lean was not run.'
  exit 0
fi

if [[ -z "${TMPDIR:-}" ]]; then
  mkdir -p .lake/tmp
  export TMPDIR="$PWD/.lake/tmp"
fi
for project in "${projects[@]}"; do
  if [[ $mode == all || $mode == "$project" ]]; then
    folder="results/$project/lean"
    if [[ -d $folder/full ]]; then folder="$folder/full"; fi
    printf 'Replaying %s\n' "$project"
    bash "$folder/replay.sh"
  fi
done
