# Arithmetic non-density on the core

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-002) · [Ledger](../../LEDGER.md#pp-002)

**PP-002** · Proposed proof · v2 · 29 December 2026

[Read the PDF](campana-iv-a.pdf) · [LaTeX source](paper/campana-iv-a.tex)

For a nonspecial complex projective manifold with core defined over a field finitely generated over $\mathbb Q$, [Campana, Conjecture 9.21, IV-A](https://www.numdam.org/item/10.5802/aif.2027.pdf#page=122) asks whether the images of the rational points over each finite extension lie in a proper algebraic subset of the core.

The paper deduces this from the [bounded-degree truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L278). The exceptional subset may depend on the field extension. The [formal verification report](https://math.mit.edu/~drew/vojta/#TruncatedVojta) concerns the Vojta input only.

[Campana, Remark 12.22(2)](https://arxiv.org/pdf/0705.0737v8#page=146) already relates orbifold Bombieri–Lang to finiteness of core images on an open set. The argument here modifies the base to control contact at contracted divisors and uses bounded-degree specialization and interpolation to pass to finitely generated fields.

## Rebuild the paper

From this directory, run the following commands with pdfLaTeX installed.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/campana-iv-a.tex
pdflatex -no-shell-escape -halt-on-error paper/campana-iv-a.tex
~~~
