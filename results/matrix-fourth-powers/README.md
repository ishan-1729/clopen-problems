# Five fourth powers of integral matrices in size two

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-002) · [CP-002 ledger](../../LEDGER.md#cp-002) · [Verification](../../docs/verification.md)

**CP-002** · ✅ Full Lean proof · v1 · 29 December 2026

[Manuscript](matrix-fourth-powers.pdf) · [LaTeX](paper/matrix-fourth-powers.tex) · [Lean source](lean/MatrixFourth.lean) · [Axiom report](lean/axioms.txt)

The fourth Waring number of $M_2(\mathbb{Z})$ is **five**. This is the smallest integer $s$ such that every two-by-two integer matrix $A$ admits a representation

$$
A = X_1^4 + \cdots + X_s^4, \qquad X_i \in M_2(\mathbb{Z}).
$$

Powers use matrix multiplication. Zero matrices allow padding a shorter sum. [Gadre and Katre, §7](https://arxiv.org/pdf/math/0702445) give background on representability over orders.

## Read the proof

The obstruction uses traces modulo 8 and entries modulo 4. For the construction, two matrices share a characteristic polynomial so that a free difference enters linearly. Integral changes of basis then give the necessary divisibility.

| Step | Declaration in [MatrixFourth.lean](lean/MatrixFourth.lean) |
|---|---|
| Exclude a four-term representation of $\operatorname{diag}(1,5)$ | [MatrixFourth.diag_not_four](lean/MatrixFourth.lean#L136) |
| Construct five terms for every integer matrix of size two | [MatrixFourth.five_suffice](lean/MatrixFourth.lean#L777) |
| Establish the minimum over all possible lengths | [MatrixFourth.waring_number](lean/MatrixFourth.lean#L803) |

## Reproduction

From the repository root, run `bash verify.sh matrix`. The [replay script](lean/replay.sh) checks the proof and compares the three axiom reports. See the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json).

To rebuild the manuscript, run the following commands from this directory with TeX Live.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/matrix-fourth-powers.tex
done
cmp "$out/matrix-fourth-powers.pdf" matrix-fourth-powers.pdf
~~~
