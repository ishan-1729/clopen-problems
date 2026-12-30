# Products of sumsets with polynomially many multipliers

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-016) · [Ledger](../../LEDGER.md#pp-016)

**PP-016** · Proposed proof · v2

[Read the PDF](products-of-sumsets.pdf) · [LaTeX source](paper/products-of-sumsets.tex) · [Balog’s question](https://arxiv.org/pdf/1312.6438#page=2)

Let two complex sets A and B each have size n and let T consist of at least one and at most n^C nonzero complex multipliers. For every fixed C and ε positive, the size of T(A+B) is bounded below by a positive constant depending only on C and ε times n^(1−ε) times the size of T.

The proof passes through multiplicative classes, ratio grids and height estimates. Taking the nonzero elements of A as multipliers gives near-quadratic growth of A(A+A) over the reals. Iterating with the nonzero elements of a sumset gives near-cubic growth for the product of three sumsets.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/products-of-sumsets.tex
done
cmp "$out/products-of-sumsets.pdf" products-of-sumsets.pdf
~~~
