# Nonreal singularities of the conductor-thirty period

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-007) · [CP-007 ledger](../../LEDGER.md#cp-007) · [Verification](../../docs/verification.md)

**CP-007** · Lean proof · v1 · 29 December 2026

[Manuscript](conductor-thirty.pdf) · [LaTeX](paper/conductor-thirty.tex) · [End-to-end Lean proof](lean/) · [Arithmetic checks](checks/)

[Cornelissen, Hokken and Ringeling, §10(vii)](https://arxiv.org/abs/2507.09303v3) ask whether the scalar period at even conductor admits a differential annihilator with only real singularities. **Conductor 30 is a counterexample.**

Fix a primitive thirtieth root of unity. The coefficient of degree n counts ordered lists of n thirtieth roots whose sum is zero, with repetitions allowed. For every complex polynomial differential operator of order r annihilating the resulting ordinary series, its leading polynomial vanishes at 36 specified points. They include the reciprocals of all four roots of

$$v^4-12v^3-180v^2+2147v+2705$$

and both roots of $v^2-v+7$ taken reciprocally. Each polynomial contributes a nonreal conjugate pair. The leading polynomial has degree at least 36. This is a lower bound on degree, with no restriction on the order of the operator.

[Section 5](conductor-thirty.pdf#page=5) gives an algebraic proof from the coefficients of the series. The [Lean theorems](lean/full/Result.lean) establish this answer directly, including both the identification of the series and the finite calculations. Sections 1–4 give a separate argument for nontrivial local monodromy at the four reciprocal quartic roots. The monodromy claim remains a written proof.

## Manuscript and proof files

[Final theorem](lean/full/Result.lean#L39) · [Axiom report](lean/full/axioms.txt) · [Replay instructions](lean/)

[Theorem on the 36 roots](lean/full/Result.lean#L14) · [Degree lower bound](lean/full/Result.lean#L24)

The adapted Lean sources carry the [Apache License 2.0](../cyclotomic-license.txt).

From the repository root, run `bash verify.sh conductor-thirty`. The [replay script](lean/full/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/conductor-thirty.tex
pdflatex -no-shell-escape -halt-on-error paper/conductor-thirty.tex
~~~
