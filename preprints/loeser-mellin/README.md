# Freeness of Mellin transforms on the full comparison locus

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-003) · [Ledger](../../LEDGER.md#pp-003)

**PP-003** · Proposed proof · v2 · 29 December 2026

[Read the PDF](loeser-mellin.pdf) · [LaTeX source](paper/loeser-mellin.tex)

Loeser’s 1996 question concerns a perverse sheaf on a torus over an algebraically closed field with the coefficient prime invertible in the field. The paper constructs a global basis on the locus where the compact and ordinary Mellin transforms agree. For a constructible complex the argument works on the individual cohomology modules.

[Gabber and Loeser, Theorem 3.4.3](https://webusers.imj-prg.fr/~francois.loeser/gabber_loeser.pdf) establish local freeness. [Ji, Lemma 2.13](https://arxiv.org/pdf/2408.08482#page=9) gives the mixed extension with field coefficients. The proposed argument performs the extension on the universal integral twist, chooses a basis over a local coefficient ring and restricts it to the entire comparison open.

## Rebuild the paper

From this directory, run the following commands with pdfLaTeX installed.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/loeser-mellin.tex
pdflatex -no-shell-escape -halt-on-error paper/loeser-mellin.tex
~~~
