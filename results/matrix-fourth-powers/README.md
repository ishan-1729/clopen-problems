# The fourth Waring number of two-by-two integer matrices

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-002) · [CP-002 ledger](../../LEDGER.md#cp-002) · [Verification](../../docs/verification.md)

**CP-002** · ✅ Full Lean proof · v3

[Manuscript](matrix-fourth-powers.pdf) · [LaTeX](paper/matrix-fourth-powers.tex) · [Lean source](lean/MatrixFourth.lean) · [Axiom report](lean/axioms.txt)

The fourth Waring number of $M_2(\mathbb{Z})$ is **five**. This is the smallest integer $s$ such that every two-by-two integer matrix $A$ admits a representation

$$
A = X_1^4 + \cdots + X_s^4, \qquad X_i \in M_2(\mathbb{Z}).
$$

Powers use matrix multiplication. Zero matrices allow padding a shorter sum. In the notation of [Katre and Garge, Question 4, p. 103](https://doi.org/10.1090/S0002-9939-2012-11297-3), this gives $g(2,4,\mathbb{Z})=5$. [Gadre and Katre, Theorem 7.5](https://arxiv.org/pdf/math/0702445#page=7) give the representability criterion over orders.

The [two corollaries](matrix-fourth-powers.pdf#page=5) give the same minimum for matrices over $\mathbb{Z}/m\mathbb{Z}$ for every positive multiple $m$ of eight and over the $2$-adic integers $\mathbb{Z}_2$. Reduction modulo eight gives the lower bound in both cases. For the upper bound, lift entries to integers in the finite case and use compactness and density in the $2$-adic case.

## Read the proof

The obstruction uses traces modulo 8 and entries modulo 4. For the construction, two matrices share a characteristic polynomial so that a free difference enters linearly. Integral changes of basis then give the necessary divisibility.

| Step | Declaration in [MatrixFourth.lean](lean/MatrixFourth.lean) |
|---|---|
| Exclude a four-term representation of $\operatorname{diag}(1,5)$ | [MatrixFourth.diag_not_four](lean/MatrixFourth.lean#L142) |
| Construct five terms for every integer matrix of size two | [MatrixFourth.five_suffice](lean/MatrixFourth.lean#L783) |
| Establish the minimum over all possible lengths | [MatrixFourth.waring_number](lean/MatrixFourth.lean#L809) |
| Prove the minimum for every positive modulus divisible by eight | [MatrixFourth.waring_number_zmod](lean/MatrixFourth.lean#L889) |
| Prove the minimum over the $2$-adic integers | [MatrixFourth.waring_number_padic](lean/MatrixFourth.lean#L897) |

## Reproduction

From the repository root, run `bash verify.sh matrix`. The [replay script](lean/replay.sh) checks the proof and compares the five axiom reports. See the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json).

The [independent enumeration](checks/check_mod8.py) reproduces the table on [page 2](matrix-fourth-powers.pdf#page=2). Run `python3 checks/check_mod8.py` from this directory. Four summands reach 4,088 of the 4,096 matrices modulo eight. The script checks the eight missing matrices individually and verifies that five summands reach all 4,096.

To rebuild the manuscript, run the following commands from this directory with TeX Live.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/matrix-fourth-powers.tex
done
cmp "$out/matrix-fourth-powers.pdf" matrix-fourth-powers.pdf
~~~
