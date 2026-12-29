# Sublinear complement sums for the Colin de Verdière parameter

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-003) · [CP-003 ledger](../../LEDGER.md#cp-003) · [Verification](../../docs/verification.md)

**CP-003** · Lean proof · v1 · 29 December 2026

[Manuscript](graph-complements.pdf) · [LaTeX](paper/graph-complements.tex) · [End-to-end Lean proof](lean/)

[McCarty](https://arxiv.org/abs/1706.07451) asks about linear bounds for the Colin de Verdière parameter. For every positive ε, every sufficiently large order n admits a graph G such that both G and its complement are connected and their Colin de Verdière parameters sum to less than εn. In particular, for any fixed positive C there are connected graphs with more than Cμ(G)n edges, also with connected complements.

The [formal statements](lean/full/Result.lean) quantify over all sufficiently large orders. The proof first bounds a larger parameter obtained by dropping the Strong Arnold condition and permitting negative index zero. It then passes to μ and uses the sum of the two edge counts. The paper gives the matrix argument, construction and references. No assertion on the proportion of graphs with these properties is needed here.

The [finite checks](checks/) test the construction and matrix arguments separately.

## Manuscript and proof files

[Final theorem](lean/full/Result.lean#L27) · [Axiom report](lean/full/axioms.txt) · [Replay instructions](lean/)

From the repository root, run `bash verify.sh graph-complements`. The [replay script](lean/full/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/graph-complements.tex
pdflatex -no-shell-escape -halt-on-error paper/graph-complements.tex
~~~
