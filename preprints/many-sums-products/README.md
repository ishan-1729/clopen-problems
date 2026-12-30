# Leading constants for simple and iterated sums and products

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-021) · [Ledger](../../LEDGER.md#pp-021)

**PP-021** · Proposed proof · v2

[Read the PDF](many-sums-products.pdf) · [LaTeX source](paper/many-sums-products.tex) · [Entropic input, Theorem 1.8](https://arxiv.org/pdf/2311.05762#page=4)

Over characteristic-zero fields the logarithm of the minimum combined count of subset sums and subset products is asymptotic to (log n)²/log log n. With repetition allowed, the large-fold exponent over the reals and complexes is asymptotic to log k/log log k.

A moment bound tracks the additive and multiplicative ranks separately. Part II combines extraction with an entropic estimate. For the repeated-choice exponent, the set size tends to infinity first at fixed k. The lower estimate is uniform in the set size and the characteristic-zero field.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/many-sums-products.tex
done
cmp "$out/many-sums-products.pdf" many-sums-products.pdf
~~~
