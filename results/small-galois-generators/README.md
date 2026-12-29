# Integral generators of bounded height in symmetric Galois extensions

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#algebraic-number-theory) · [CP-001 ledger](../../LEDGER.md#cp-001) · [Verification](../../docs/verification.md)

**CP-001** · ✅ Full Lean proof · v1 · 29 December 2026

[Manuscript](small-galois-generators.pdf) · [LaTeX](paper/small-galois-generators.tex) · [Lean sources](lean/full/) · [Axiom report](lean/full/axioms.txt)

[Amoroso’s Conjecture 1.3](https://doi.org/10.1142/S1793042118500963), stated as [Conjecture 1.2 by Jenvrin](https://arxiv.org/pdf/2403.00500#page=3), asks whether the height of a generator of a symmetric Galois extension must grow without bound with the degree.

For every prime $n \ge 17$, the splitting field $K$ of $X^n-X-1$ over $\mathbb{Q}$ has Galois group $S_n$ and degree $n!$. There is an algebraic integer $\alpha$ with

$$
\mathbb{Q}(\alpha)=K, \qquad h(\alpha)\le 500,
$$

where $h$ is the absolute logarithmic Weil height. Taking arbitrarily large primes disproves the proposed divergence.

## Read the proof

Four monomials encode the roots. Reduction above 2 recovers the four columns of exponents in succession, forcing the stabilizer of the generator to be trivial. Averaging a second moment over permutations bounds the height independently of the degree.

| Step | Formal statement |
|---|---|
| Construct a generator in the splitting field | [Amoroso.selmer_generator](lean/full/Integral.lean#L10) |
| Identify its height with Mathlib’s absolute logarithmic height | [Amoroso.absolute_intHeight](lean/full/Absolute.lean#L30) |
| Obtain bounded-height examples of unbounded degree | [Amoroso.bounded_height](lean/full/Divergence.lean#L15) |
| Negate the proposed divergent lower bound | [Amoroso.no_divergence](lean/full/Divergence.lean#L25) |

## Reproduction

From the repository root, run `bash verify.sh symmetric`. The [replay script](lean/full/replay.sh) compiles the sixteen modules in dependency order and checks the ten declarations listed in [Audit.lean](lean/full/Audit.lean). See the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json).

To rebuild the manuscript, run the following commands from this directory with TeX Live.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/small-galois-generators.tex
pdflatex -no-shell-escape -halt-on-error paper/small-galois-generators.tex
~~~

See the [attribution notice](NOTICE.txt) and [Apache License 2.0](LICENSE-APACHE-2.0.txt) for the adapted materials.
