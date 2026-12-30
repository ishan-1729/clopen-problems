# Equilateral sets on the flat Euclidean torus

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-027) · [Ledger](../../LEDGER.md#pp-027)

**PP-027** · Proposed proof · v1 · 30 December 2026

[Read the PDF](euclidean-torus.pdf) · [LaTeX source](paper/euclidean-torus.tex) · [Alon’s question](https://web.math.princeton.edu/~nalon/PDFS/equitor.pdf)

On the flat Euclidean torus of dimension d, the maximum equilateral cardinality divided by d tends to infinity as d grows. The construction works for all sufficiently large dimensions.

The argument builds a table of phases with a sparse Fourier correction and controls collisions in its lift. A spectral calculation gives equal distances and padding handles intermediate dimensions.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/euclidean-torus.tex
done
cmp "$out/euclidean-torus.pdf" euclidean-torus.pdf
~~~
