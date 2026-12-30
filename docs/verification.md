# Verification

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Proof ledger](../LEDGER.md) · [History](../HISTORY.md)

## Read the ledger

- **Replayed** means a full local Lean check matched the saved report on the date shown.
- **Saved report** means that the complete proof and its axiom report are available. The date of the last full replay is undocumented.
- **Written preprint** identifies a proposed proof whose main conclusion has no accompanying full Lean proof. A formal result cited as an input covers only that input.

A Lean check establishes the linked declaration under its stated hypotheses and axioms. The surrounding exposition, originality, priority and peer review are separate questions.

## Check the files

Run `bash verify.sh records` with Python 3.10 or newer, Bash and GNU coreutils. This checks file digests, the agreement of the ledger and indexes, and the listed endpoints in the saved reports. It works offline and does not start Lean.

## Replay a proof

From a complete Linux checkout with Git, [elan](https://github.com/leanprover/elan), Python 3.10 or newer, GNU patch, diffutils and GNU coreutils, run one of the following commands. Each project pins Lean 4.34.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). The first run downloads the toolchain and packages as needed. Replaying all nine can require considerable time and disk space.

| Paper | Command | What to check |
|---|---|---|
| [CP-002](../LEDGER.md#cp-002) | `bash verify.sh matrix` | Sharp minimum of five fourth powers |
| [CP-003](../LEDGER.md#cp-003) | `bash verify.sh graph-complements` | Complement sum and edge bound |
| [CP-004](../LEDGER.md#cp-004) | `bash verify.sh hadwiger-product` | Minimum product and equality cases |
| [CP-005](../LEDGER.md#cp-005) | `bash verify.sh mahler-asymptotics` | Parity constants and Gaussian comparison |
| [CP-006](../LEDGER.md#cp-006) | `bash verify.sh matrix-three-cubes` | Sharp minimum over orders with discriminant prime to three |
| [CP-007](../LEDGER.md#cp-007) | `bash verify.sh conductor-thirty` | Algebraic proof of the 36 required zeros |
| [CP-008](../LEDGER.md#cp-008) | `bash verify.sh matching-polytopes` | Graph, lattice counts and negative coefficient |
| [CP-009](../LEDGER.md#cp-009) | `bash verify.sh two-color-partitions` | Negative coefficients for every integer parameter greater than four |
| [CP-011](../LEDGER.md#cp-011) | `bash verify.sh erdos-1980-consecutive-pairs` | Two main terms and the error bound for equal prime support |

`bash verify.sh` runs all nine sequentially. Each replay compares Lean’s output with the corresponding recorded axiom report. The endpoint reports list `propext`, `Classical.choice` and `Quot.sound`. Use `bash verify.sh --list` to print the selectors without running Lean.

The [Hadwiger proof](../results/hadwiger-product/lean/full/) retrieves the pinned Wood source from arXiv and checks the adapted modules. Its replay script also accepts the local source archive as an argument. The [matching-polytope proof](../results/matching-polytopes/lean/full/) regenerates and checks the batch files. The [conductor-30 paper](../results/conductor-thirty/) includes a second, analytic argument outside the formal statement.

The [consecutive-products proof](../results/erdos-1980-consecutive-pairs/lean/full/) uses pinned external Lean modules. Its guide identifies the inputs and the comparison with the two main terms.

## Rebuild a paper

Each [source archive](../archives/) contains just `main.tex`. From the collection root, `python3 -B scripts/rebuild.py --jobs 2` compiles each archive in a fresh directory, checks its metadata and compares the PDF byte for byte. Add one or more paper IDs to select a subset. These checks require TeX Live and Poppler. Use `python3 -B scripts/validate.py --pdf` to inspect the source files, archive contents, PDF text, metadata and external annotations.

Each guide links the PDF and its LaTeX source. Run pdfLaTeX twice with shell escape disabled in the paper’s directory. Use a temporary output directory to preserve the distributed PDF. For example, from the repository root run

~~~sh
cd preprints/loeser-mellin
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -halt-on-error -output-directory="$out" paper/loeser-mellin.tex
done
cmp "$out/loeser-mellin.pdf" loeser-mellin.pdf
~~~

Exact PDF bytes can depend on the TeX distribution and font versions.

## Update the indexes

Edit [LEDGER.csv](../LEDGER.csv), then run `python3 -B scripts/catalogue.py --write`. Use `python3 -B scripts/catalogue.py` to check the generated views. The [root manifest](../SHA256SUMS) covers the tracked release files except itself and the Git ignore file.

The [edition guide](RELEASING.md) covers manuscript layout and snapshot export.
