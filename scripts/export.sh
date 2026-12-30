#!/usr/bin/env bash
# Export a verified tree without Git history, untracked files or build caches.
set -euo pipefail
if [[ $# != 1 || $1 != *.zip ]]; then
  echo 'Usage: bash scripts/export.sh OUTPUT.zip' >&2
  exit 2
fi
dest=$(realpath -m -- "$1")
cd "$(dirname "$0")/.."
root=$(pwd -P)
if [[ $dest == "$root/"* || -e $dest || -L $dest ]]; then
  echo 'Choose a new ZIP file outside this checkout.' >&2
  exit 2
fi
if [[ -n $(git status --porcelain) ]]; then
  echo 'The checkout must match the intended commit.' >&2
  exit 1
fi
tree=$(git rev-parse 'HEAD^{tree}')
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git archive --format=tar "$tree" | tar -xf - -C "$tmp"
(
  cd "$tmp"
  bash verify.sh records
  python3 -B scripts/validate.py --pdf
)
TZ=UTC git archive --format=zip --mtime=1980-01-01T00:00:00Z --prefix=clopen-problems/ --output="$tmp/edition.zip" "$tree"
(set -C; cat "$tmp/edition.zip" > "$dest")
sha256sum "$dest"
