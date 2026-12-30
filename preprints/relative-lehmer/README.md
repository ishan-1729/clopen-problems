# Relative elliptic heights over geometric function fields

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-010) · [Ledger](../../LEDGER.md#pp-010)

**PP-010** · Proposed proof · v2 · 30 December 2026

[Read the PDF](relative-lehmer.pdf) · [LaTeX source](paper/relative-lehmer.tex) · [Silverman, Conjecture 1](https://arxiv.org/pdf/2402.14771#page=2)

For a nonisotrivial elliptic curve over a one-variable function field with algebraically closed constants, the proposed characteristic-zero bound is $\widehat h(P)\ge 1/(655360D)$, where $D$ is the degree of a nontorsion point over the full torsion field. In characteristic $p>0$ the bound is $1/(8192pD)$ over the maximal separable part of the torsion field. Passing to full torsion for arbitrary points requires an inseparability correction.

The proof combines ramification at supersingular fibres with a differential on the point curve and specialization. Section 1 explains how the positive-characteristic bound over prime-to-$p$ torsion follows by spreading from [the proof credited to Jit Wu Yap’s project](https://hexagonmath.org/abs/2611.00887v1). The source identifies the adapted steps and license.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/relative-lehmer.tex
done
cmp "$out/relative-lehmer.pdf" relative-lehmer.pdf
~~~
