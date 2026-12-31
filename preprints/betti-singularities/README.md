# Finitely many formal singularity types on Betti schemes

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-022) · [Ledger](../../LEDGER.md#pp-022)

**PP-022** · Proposed proof · v2

[Read the PDF](betti-singularities.pdf) · [LaTeX source](paper/betti-singularities.tex) · [Langer and Simpson, p. 37](https://arxiv.org/pdf/1604.03252v3#page=37)

Fix a connected smooth complex quasi-projective variety and a positive rank r. At semisimple representations, only finitely many pairs of completed local algebra types occur on the framed GLᵣ scheme and its character quotient, retaining the scheme structures.

The proof uses constructibility of the equivalence relation and a countability argument for residual tuples. The appendices supply density on products and preservation of local algebras. We consider the unmarked completed local algebras.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/betti-singularities.tex
done
cmp "$out/betti-singularities.pdf" betti-singularities.pdf
~~~
