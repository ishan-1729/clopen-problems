#!/usr/bin/env bash
set -euo pipefail

# Fetch the public Lean imports for the arithmetic reduction.
unset PYTHONOPTIMIZE

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OAI_DIR="$SCRIPT_DIR/oai-vojta"
MODULES_FILE="$SCRIPT_DIR/oai_modules.txt"
COMMIT="0a7d702ba75db81ba09de7600adeefcd637588c1"
REPO_URL="https://github.com/openai/math.git"

if [[ ! -f "$MODULES_FILE" ]]; then
  echo "ERROR: Missing $MODULES_FILE" >&2
  exit 1
fi

MATHLIB_DIR="$(cd "$SCRIPT_DIR/.." && pwd)/.lake/packages/mathlib"
if [[ ! -d "$MATHLIB_DIR" ]]; then
  echo "WARNING: Expected cached Mathlib at $MATHLIB_DIR (run 'lake build' in parent lean/ first)." >&2
fi

if [[ -e "$OAI_DIR" ]]; then
  echo "A checkout already exists at $OAI_DIR. Move it aside before fetching again." >&2
  exit 1
fi
mkdir "$OAI_DIR"
cd "$OAI_DIR"
git init -q
git remote add origin "$REPO_URL"
git config core.sparseCheckout true
git sparse-checkout init --no-cone

python3 - "$MODULES_FILE" <<'EOF' > .git/info/sparse-checkout
import sys
from pathlib import Path
for line in Path(sys.argv[1]).read_text().splitlines():
    m = line.strip()
    if m and not m.startswith("#"):
        print("lean/" + m.replace(".", "/") + ".lean")
EOF

git fetch --filter=blob:none --depth=1 origin "$COMMIT"
git checkout -q --detach "$COMMIT"
git sparse-checkout reapply

cat > "$OAI_DIR/lean-toolchain" <<'EOF'
leanprover/lean4:v4.34.1
EOF

cat > "$OAI_DIR/lakefile.toml" <<'EOF'
name = "oai-vojta"
version = "0.1.0"
packagesDir = "../../.lake/packages"
defaultTargets = ["OAI"]

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
path = "../../.lake/packages/mathlib"

[[lean_lib]]
name = "OAI"
srcDir = "lean"
roots = ["OAI"]
globs = ["OAI.+"]
EOF

# Verify commit pin, exact module count, full OAI.* import closure, zero external non-Mathlib deps, and safety scan.
python3 - "$OAI_DIR" "$MODULES_FILE" "$COMMIT" <<'EOF'
import re, subprocess, sys
from pathlib import Path
from collections import Counter

oai_dir = Path(sys.argv[1])
modules_file = Path(sys.argv[2])
expected_commit = sys.argv[3]
lean_root = oai_dir / "lean"

head = subprocess.check_output(["git", "-C", str(oai_dir), "rev-parse", "HEAD"], text=True).strip()
assert head == expected_commit, f"HEAD mismatch: {head} != {expected_commit}"

expected_mods = {
    line.strip()
    for line in modules_file.read_text().splitlines()
    if line.strip() and not line.strip().startswith("#")
}
actual_files = sorted(lean_root.rglob("*.lean"))
actual_mods = {
    ".".join(p.relative_to(lean_root).with_suffix("").parts)
    for p in actual_files
}

missing_files = sorted(expected_mods - actual_mods)
extra_files = sorted(actual_mods - expected_mods)
assert not missing_files, f"Missing checked-out modules ({len(missing_files)}): {missing_files[:10]}"
assert not extra_files, f"Unexpected extra modules ({len(extra_files)}): {extra_files[:10]}"

IMPORT_RE = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.\u00ab\u00bb]+)')
ALLOWED_EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq"}

missing_imports = []
bad_externals = []
safety_hits = Counter()
total_bytes = 0
total_lines = 0

for p in actual_files:
    raw = p.read_bytes()
    total_bytes += len(raw)
    txt = raw.decode("utf-8", errors="replace")
    total_lines += txt.count("\n")
    no_block = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    code_lines = []
    for line in no_block.splitlines():
        line_clean = re.sub(r'--.*$', '', line)
        code_lines.append(line_clean)
        mt = IMPORT_RE.match(line_clean)
        if mt:
            imp = mt.group(1)
            if imp.startswith("OAI."):
                if imp not in actual_mods:
                    missing_imports.append((p.name, imp))
            else:
                top = imp.split(".")[0]
                if top not in ALLOWED_EXTERNAL:
                    bad_externals.append((p.name, imp))
    code_only = "\n".join(code_lines)
    if re.search(r'^\s*(?:private\s+|protected\s+)?axiom\s', code_only, re.M):
        safety_hits["axiom"] += 1
    if re.search(r'\bsorry\b', code_only):
        safety_hits["sorry"] += 1
    if re.search(r'\bnative_decide\b', code_only):
        safety_hits["native_decide"] += 1
    if re.search(r'ofReduceBool', code_only):
        safety_hits["ofReduceBool"] += 1

assert not missing_imports, f"Unclosed OAI imports: {missing_imports[:10]}"
assert not bad_externals, f"Disallowed external imports: {bad_externals[:10]}"
assert not safety_hits, f"Safety scan hits: {dict(safety_hits)}"

print(
    f"OK: openai/math@{head[:12]} | {len(actual_mods)} modules | "
    f"{total_bytes / (1024 * 1024):.2f} MiB | {total_lines:,} lines | "
    f"import closure 100% closed | only allowlisted imports | 0 sorry/axiom/native_decide"
)
EOF
