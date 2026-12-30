# Sublinear sums and products on an integer matching

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-015) · [Ledger](../../LEDGER.md#pp-015)

**PP-015** · Proposed proof · v1 · 30 December 2026

[Read the PDF](matching-sums-products.pdf) · [LaTeX source](paper/matching-sums-products.tex) · [The matching question](https://arxiv.org/pdf/0905.0135#page=24)

For a matching of n disjoint edges there are 2n distinct positive integer labels with both the number of edge sums and the number of edge products bounded by O((n log n)^(6/7)).

A congruence acts as a permutation and lets one recover the parameters from each endpoint. Counting possible sums and products separately then gives a sublinear bound for both.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/matching-sums-products.tex
done
cmp "$out/matching-sums-products.pdf" matching-sums-products.pdf
~~~
