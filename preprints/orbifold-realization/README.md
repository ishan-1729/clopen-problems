# Projective realization of compact Kähler orbifold groups

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-004) · [Ledger](../../LEDGER.md#pp-004)

**PP-004** · Proposed proof · v3 · 29 December 2026

[Read the PDF](orbifold-realization.pdf) · [LaTeX source](paper/orbifold-realization.tex)

The proposed construction realizes the fundamental group of every connected compact complex Kähler orbifold as the fundamental group of a smooth connected complex projective surface. It permits arbitrary finite isotropy. It makes no assertion that the orbifold admits a finite manifold cover.

The construction uses the core, a finite gerbe and meridian relations. Its inputs include [Liu, Theorem 1.2](https://jihaoliu.org/pdf/2610.0006.pdf#page=4) on abelianity for special orbifolds and [Jiang and Li, Theorem A](https://arxiv.org/pdf/2611.39577v2) on relative projective realization.

## Rebuild the paper

From this directory, run the following commands with pdfLaTeX installed.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/orbifold-realization.tex
pdflatex -no-shell-escape -halt-on-error paper/orbifold-realization.tex
~~~
