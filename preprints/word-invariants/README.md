# Word invariants for the complex group of type G2

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-024) · [Ledger](../../LEDGER.md#pp-024)

**PP-024** · Proposed proof · v2

[Read the PDF](word-invariants.pdf) · [LaTeX source](paper/word-invariants.tex) · [Yu, Question 4.1](https://arxiv.org/pdf/1806.06316v6#page=18)

For simultaneous conjugation on n copies of complex G₂ with n at least two, regular class functions evaluated on words fail to generate the invariant ring. The words may include inverses.

Restriction to the centralizer of an involution gives a test in two variables. Specializing remaining entries to the identity extends the obstruction to larger n. The paper also describes the implication for the character morphism in Lawton and Sikora’s Question 11.

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/word-invariants.tex
done
cmp "$out/word-invariants.pdf" word-invariants.pdf
~~~
