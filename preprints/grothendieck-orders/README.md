# No finite real order attains the Grothendieck constant

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-008) · [Ledger](../../LEDGER.md#pp-008)

**PP-008** · Proposed proof · v1 · 30 December 2026

[Read the PDF](grothendieck-orders.pdf) · [LaTeX source](paper/grothendieck-orders.tex) · [Finite-order comparison](https://hexagonmath.org/pdf/2612.09267v1#page=2)

For each fixed positive integer d, the real Grothendieck constant of order d is strictly smaller than the unrestricted real constant. Both dimensions of the rectangular matrix may vary.

Assuming equality produces an invariant operator on the sphere and an optimal Gaussian rounding pair. The proof uses the response at one point and restrictions on finite Fourier sections to contradict optimality. It leaves consecutive orders unclassified.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/grothendieck-orders.tex
done
cmp "$out/grothendieck-orders.pdf" grothendieck-orders.pdf
~~~
