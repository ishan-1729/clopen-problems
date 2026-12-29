# Three cubes over number-field orders

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-006) · [CP-006 ledger](../../LEDGER.md#cp-006) · [Verification](../../docs/verification.md)

**CP-006** · Lean proof · v1 · 29 December 2026

[Manuscript](matrix-three-cubes.pdf) · [LaTeX](paper/matrix-three-cubes.tex) · [End-to-end Lean proof](lean/) · [Construction checks](checks/verify_cubes.py) · [Quadratic-order tests](checks/audit_cubes.py)

Let $R$ be an order in a number field with $3$ prime to its discriminant. Every two-by-two matrix over $R$ is a sum of three cubes. The matrix $\operatorname{diag}(3,0)$ cannot be written as a sum of two. This gives the sharp uniform number requested in [Gadre and Katre, Remark 5.6](https://arxiv.org/pdf/math/0702445#page=5), including nonmaximal orders.

The proof uses the trace pairing modulo three and separates two matrix entries by congruences with coprime moduli. The Lean file starts with an integral basis and the discriminant hypothesis. It proves the necessary Frobenius property, all congruences, the explicit construction and the obstruction to two cubes.

The supplementary Python tests check the identities and examine all matrix residues modulo three in three nonmaximal quadratic orders. Two have discriminant prime to three. The third shows where the trace obstruction can fail to distinguish lifts. Run these checks with assertions enabled from this directory.

```sh
python3 -B checks/verify_cubes.py
python3 -B checks/audit_cubes.py
```

## Manuscript and proof files

[Final theorem](lean/MatrixCubes.lean#L961) · [Axiom report](lean/axioms.txt) · [Replay instructions](lean/)

From the repository root, run `bash verify.sh matrix-three-cubes`. The [replay script](lean/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/matrix-three-cubes.tex
pdflatex -no-shell-escape -halt-on-error paper/matrix-three-cubes.tex
~~~
