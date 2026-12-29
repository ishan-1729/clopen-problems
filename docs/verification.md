# Verification

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Proof ledger](../LEDGER.md) · [History](../HISTORY.md)

A **verified** entry has a Lean proof of its stated conclusion. The ledger counts each result once, even when its proof checks several intermediate declarations. Formal verification does not establish priority or peer review.

## Run Lean

Use a complete checkout on Linux with Bash, Git, GNU coreutils, diffutils and [elan](https://github.com/leanprover/elan). Run these commands from the repository root.

| Scope | Command | Conclusion |
|---|---|---|
| Both papers | `bash verify.sh` | Reproduce both axiom reports |
| [CP-001](../LEDGER.md#cp-001) | `bash verify.sh symmetric` | [Amoroso.no_divergence](../results/small-galois-generators/lean/full/Divergence.lean#L25) |
| [CP-002](../LEDGER.md#cp-002) | `bash verify.sh matrix` | [MatrixFourth.waring_number](../results/matrix-fourth-powers/lean/MatrixFourth.lean#L803) |

The first run needs network access for Lean 4.34.1 and the dependencies pinned in each Lake manifest. Both papers use [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). The [runner](../verify.sh) checks the file hashes before invoking Lean and stops if a new report differs from the recorded output.

## What the reports cover

### CP-001 · Integral generators

The [sixteen Lean modules](../results/small-galois-generators/lean/full/) construct a generator, identify its absolute logarithmic height and disprove a divergent lower bound. The [audit](../results/small-galois-generators/lean/full/Audit.lean) requests [ten axiom reports](../results/small-galois-generators/lean/full/axioms.txt).

### CP-002 · Fourth powers

The [matrix proof](../results/matrix-fourth-powers/lean/MatrixFourth.lean) checks the obstruction, the construction and the least possible number of summands. The [three axiom reports](../results/matrix-fourth-powers/lean/axioms.txt) cover all three steps.

The recorded dependencies for both proofs are `propext`, `Classical.choice` and `Quot.sound`. The [symmetric-field guide](../results/small-galois-generators/) and [matrix guide](../results/matrix-fourth-powers/) give instructions for rebuilding the PDFs separately.

## Check the catalogue without running Lean

- `sha256sum -c SHA256SUMS` checks file contents against the [manifest](../SHA256SUMS).
- `python3 scripts/catalogue.py` checks that the ranked table and ledger agree with the [search index](../LEDGER.csv), the available manuscripts and the recorded theorem names. This check uses only the Python standard library.

## Updating a record

Keep the ID stable when the ranking changes. The row order in [LEDGER.csv](../LEDGER.csv) determines the display rank. Record a new replay date only after the proof succeeds. Public deposit and priority are separate fields.

After editing the index, run `python3 scripts/catalogue.py --write` to regenerate the [homepage table](../README.md#results) and [proof ledger](../LEDGER.md). Update the subject catalogue and dated history for any change of scope. Refresh the checksums after reviewing the changed files.
