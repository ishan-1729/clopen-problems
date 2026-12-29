# Arithmetic density and Kashiwara’s conjectures in positive characteristic

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-001) · [Ledger](../../LEDGER.md#pp-001)

**PP-001** · Proposed proof · v1 · 29 December 2026

[Read the PDF](density-and-monodromy.pdf) · [LaTeX source](paper/density-and-monodromy.tex)

This paper gives three linked arguments over fields of positive characteristic. The coefficient prime $\ell$ differs from the base characteristic. The paper includes the finite-image argument needed when $\ell=2$.

| Start | Question | Proposed result |
|---|---|---|
| [Chapter I · p. 2](density-and-monodromy.pdf#page=2) | [de Jong, Conjecture 2.3](https://www.math.columbia.edu/~dejong/papers/ARITHFUN.dvi) | Finite geometric image for arithmetic representations with Laurent series coefficients. |
| [Chapter II · p. 17](density-and-monodromy.pdf#page=17) | [Esnault–Kerz, Conjecture 3.3](https://epiga.episciences.org/9177/pdf#page=4) | With fixed semisimple residual class, periodic points are dense in every closed subset stable under a positive Frobenius power preserving that class. |
| [Chapter III · p. 26](density-and-monodromy.pdf#page=26) | [Geometric Kashiwara assertions in Drinfeld, §1.7](https://arxiv.org/pdf/math/0108050#page=3) | Proper decomposition, relative hard Lefschetz for projective maps, and semisimplicity of the centered monodromy grades for nearby and vanishing cycles. |

Chapter I uses a compact Fourier calculation. [Rogerhu12, Volume III, Theorem 82.2](https://github.com/Rogerhu12/Langlands/blob/7e29f9088bc712c148a2b9c7c6b8619a7ac14b37/function-field-langlands/source/Arthur-III/82-modular-finiteness.tex#L82) proposes a separate proof of the projective curve input. Chapter II uses the argument in Chapter I. Chapter III then applies density to the specialization of perverse sheaves.

The assertions of Chapter III concern the geometric setting over a separably closed field of positive characteristic. Compatibility under proper maps of families requires a proper map of total spaces.

## Rebuild the paper

From this directory, run the following commands with pdfLaTeX installed.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/density-and-monodromy.tex
pdflatex -no-shell-escape -halt-on-error paper/density-and-monodromy.tex
~~~
