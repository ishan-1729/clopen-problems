# Mahler asymptotics for all conductors

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-005) · [CP-005 ledger](../../LEDGER.md#cp-005) · [Verification](../../docs/verification.md)

**CP-005** · Lean proof · v1 · 29 December 2026

[Manuscript (PDF)](mahler-asymptotics.pdf) · [LaTeX](paper/mahler-asymptotics.tex) · [Lean proofs and scope](lean/)

We obtain the parity-dependent constant term for all conductors in §10(vi) of [Cornelissen, Hokken and Ringeling](https://arxiv.org/abs/2507.09303v3). The argument gives a uniform Gaussian approximation on the character torus. The weaker logarithmic bound in Conjecture 9.2.1 was proved by [Vaseghi](https://doi.org/10.5281/zenodo.23138518).

The difference $m(C_k)-\tfrac12\log k$ tends to $-\gamma/2$ along odd conductors and $-(\gamma+\log 2)/2$ along even conductors. Here $\gamma$ denotes Euler’s constant. Only the first-order expansion is treated.

## Verification

**Complete for Conjecture 9.2.1.** The Lean proof gives $\log k/6\le m(C_k)\le\log(1+k)/2$ for $k\ge2$, including the least prime multiplier in [CHR](https://arxiv.org/abs/2507.09303v3). The attribution to Vaseghi concerns the logarithmic comparison.

**Complete for §10(iii).** The same source also proves that every cyclovariety meets the unit torus at a point whose first coordinate equals $-1$.

**Complete for the Mahler asymptotic in §10(vi).** The Lean proof gives an explicit error of at most $40\log k/\sqrt{\varphi(k)}+9/\sqrt k$ for every positive conductor. It proves a uniform radial estimate directly by integration on the torus and the gamma Stein equation. This establishes (2.3). The [Gaussian extension](lean/gaussian/) also proves (2.2), with the stronger bound $10620/\sqrt{\varphi(k)}$ for all Borel sets. See the [proof and replay instructions](lean/) and [axiom output](lean/axioms.txt).

## Manuscript and proof files

[Final theorem](lean/Asymptotic.lean#L3763) · [Axiom report](lean/axioms.txt) · [Replay instructions](lean/)

The adapted Lean sources carry the [Apache License 2.0](../cyclotomic-license.txt).

From the repository root, run `bash verify.sh mahler-asymptotics`. The [replay script](lean/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/mahler-asymptotics.tex
pdflatex -no-shell-escape -halt-on-error paper/mahler-asymptotics.tex
~~~
