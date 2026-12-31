# Asymptotic Ramanujan on the split special orthogonal group in five variables

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-023) · [Ledger](../../LEDGER.md#pp-023)

**PP-023** · Proposed proof · v2

[Read the PDF](spherical-ramanujan.pdf) · [LaTeX source](paper/spherical-ramanujan.tex) · [Gaitsgory, Lafforgue and Raskin, Appendix D.3.3](https://arxiv.org/abs/2612.29494v1)

For split SO₅ over the function field of a smooth projective geometrically connected curve over a finite field of odd order, the nontempered share of the everywhere spherical cuspidal dimension tends to zero as the genus grows, globally and on each spinor class.

A spherical polynomial tests many places. A trace bound, subbundle estimates and mass computations control the exceptional dimension with multiplicities. The denominator counts dimension on the specified class. No estimate for distinct Hecke characters or for growing field size at fixed genus is claimed.

For a different approach under the full unramified comparison see [How often are unramified cusp forms tempered?](https://github.com/arhancanli/langlands-research/blob/e9a4922cd516641bbdeffd71ac933eba2437c802/claims/exchange.tex)

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/spherical-ramanujan.tex
done
cmp "$out/spherical-ramanujan.pdf" spherical-ramanujan.pdf
~~~
