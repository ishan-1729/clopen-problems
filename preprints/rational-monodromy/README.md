# Rational models of connected monodromy groups and the parity of multiplicity

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#pp-035) · [Ledger](../../LEDGER.md#pp-035)

**PP-035** · Proposed proof · v1

[Read the PDF](rational-monodromy.pdf) · [LaTeX source](paper/rational-monodromy.tex) · [Hui and Yu, Question 3(ii)](https://arxiv.org/pdf/2612.07125v1#page=7)

A rank-16 compatible system over the eighth cyclotomic field has connected algebraic monodromy groups with one common rational form. Their embeddings on m copies admit a common rational model up to conjugation over every finite completion exactly when m is even. This holds after every finite extension of the base number field.

The construction uses local summands of a tensor representation from a genus-four Jacobian. The system has two distinct absolute constituents. The proof recovers a real obstruction from the local derived Lie algebras without prescribing the identifications of the groups.

## Check the example

The [point count](checks/frobenius.py) uses the Python standard library to compute the traces in §5 at 41 and 73 and check the reciprocal identities for both degree-16 Frobenius polynomials. This computation illustrates the trace formula. The written proof of the theorem is independent of the numerical checks.

~~~sh
python3 -B checks/frobenius.py
~~~

## Rebuild the paper

Run from the paper directory containing this README with TeX Live installed.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/rational-monodromy.tex
done
cmp "$out/rational-monodromy.pdf" rational-monodromy.pdf
~~~
