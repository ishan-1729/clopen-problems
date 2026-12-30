# Strict separation at every finite complex Grothendieck order

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-009) · [Ledger](../../LEDGER.md#pp-009)

**PP-009** · Proposed proof · v1 · 30 December 2026

[Read the PDF](complex-grothendieck.pdf) · [LaTeX source](paper/complex-grothendieck.tex) · [Complex Grothendieck inequality](https://doi.org/10.1007/BF02790792)

For each positive integer d the complex Grothendieck constant with vectors in complex dimension d is strictly below the unrestricted complex constant, even with both matrix sizes free.

A compactness argument produces a limiting rounding pair. Rotation equivariance and Fourier incidence constrain its response on finite sets of coordinates. The argument treats the exceptional charts separately.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/complex-grothendieck.tex
done
cmp "$out/complex-grothendieck.pdf" complex-grothendieck.pdf
~~~
