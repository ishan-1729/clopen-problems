# The minimum product of Hadwiger numbers

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-004) · [CP-004 ledger](../../LEDGER.md#cp-004) · [Verification](../../docs/verification.md)

**CP-004** · Lean proof · v1 · 29 December 2026

[Manuscript](hadwiger-product.pdf) · [LaTeX](paper/hadwiger-product.tex) · [End-to-end Lean proof](lean/)

The Hadwiger number of a graph is the largest order of a complete minor. For every partition of the edges of a complete graph on $n$ vertices into $r\ge 2$ spanning graphs, the product of their Hadwiger numbers is at least $n$. This answers [Hogben, Lin and Young, Conjecture 1.7](https://arxiv.org/pdf/1604.08817#page=4).

The [lower bound](lean/full/Product.lean) also holds when an edge belongs to several parts. The minimum equals $n$ because one part may contain all the edges. Requiring an edge in every part gives a separate extremal problem.

## Reproduction

Follow the [full build instructions](lean/full/README.md) to check the proof, including the density estimates. The two tests below use only Python 3.10 or later. Run them from this directory.

```sh
python3 -B checks/verify.py
python3 -B checks/audit.py
```

The [first test](checks/verify.py) checks the scalar inequalities and stresses the dominating-star construction. The [second test](checks/audit.py) enumerates small labelled partitions and overlapping covers and compares two independent algorithms for finding clique minors. Neither test is a premise of the Lean proof.

## Equality

The [Lean classification](lean/full/Equality.lean) proves that for $n\ge 2$ equality holds precisely when one part contains every edge or when $n=4$ and two parts are complementary paths of length three, with every other part empty.

## Manuscript and proof files

[Final theorem](lean/full/Product.lean#L18) · [Axiom report](lean/full/axioms.txt) · [Replay instructions](lean/)

From the repository root, run `bash verify.sh hadwiger-product`. The [replay script](lean/full/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/hadwiger-product.tex
pdflatex -no-shell-escape -halt-on-error paper/hadwiger-product.tex
~~~
