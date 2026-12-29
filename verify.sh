#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-all}" in
  all|symmetric|matrix) ;;
  *) echo "Usage: bash verify.sh [symmetric|matrix]" >&2; exit 2 ;;
esac
sha256sum --quiet --check SHA256SUMS
# Place scratch files beside the checkout when no temporary location was supplied.
if [[ -z "${TMPDIR:-}" ]]; then
  mkdir -p .lake/tmp
  export TMPDIR="$PWD/.lake/tmp"
fi
if [[ "${1:-all}" != symmetric ]]; then
  bash results/matrix-fourth-powers/lean/replay.sh
fi
if [[ "${1:-all}" != matrix ]]; then
  bash results/small-galois-generators/lean/full/replay.sh
fi
