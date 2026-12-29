# Catalogue of results

[Home](README.md) · [Search index](LEDGER.csv) · [Proof ledger](LEDGER.md) · [Verification](docs/verification.md) · [History](HISTORY.md)

| Field | Problem | Answer |
|---|---|---|
| [Algebraic number theory](#algebraic-number-theory) | Amoroso’s height-divergence conjecture | Counterexample |
| [Additive number theory](#additive-number-theory) | Fourth powers of integer matrices | Exact minimum of five |

## Algebraic number theory

### CP-001 · Amoroso’s height-divergence conjecture

**Question.** Must the absolute logarithmic Weil height of a generator of a Galois extension of $\mathbb{Q}$ with group $S_n$ tend to infinity with the degree $n!$? See [Amoroso, Conjecture 1.3](https://doi.org/10.1142/S1793042118500963) and [Jenvrin, Conjecture 1.2](https://arxiv.org/pdf/2403.00500#page=3).

**Answer.** No. For every prime $n \ge 17$, the splitting field $K$ of $X^n-X-1$ over $\mathbb{Q}$ has Galois group $S_n$ and an algebraic integer $\alpha$ satisfying

$$
\mathbb{Q}(\alpha)=K, \qquad h(\alpha)\le 500.
$$

The key point is that one element of bounded height generates the **entire splitting field**. Reduction at a prime above 2 distinguishes four monomials in the roots. Averaging over permutations bounds the height of their weighted sum.

*Integral generators of bounded height in symmetric Galois extensions* · v1 · 29 December 2026

[Paper](results/small-galois-generators/small-galois-generators.pdf) · [LaTeX](results/small-galois-generators/paper/small-galois-generators.tex) · [Proof guide](results/small-galois-generators/) · [Lean](results/small-galois-generators/lean/full/Divergence.lean) · [Ledger](LEDGER.md#cp-001)

## Additive number theory

### CP-002 · Fourth Waring number of two-by-two integer matrices

**Question.** What is the smallest $s$ for which every $A \in M_2(\mathbb{Z})$ can be written as $A=X_1^4+\cdots+X_s^4$ with each $X_i \in M_2(\mathbb{Z})$? Powers use ordinary matrix multiplication.

**Answer.** Exactly five. A construction using matrices with a common characteristic polynomial gives the upper bound. Congruences on traces and entries rule out a four-term representation of $\operatorname{diag}(1,5)$. Zero matrices would pad any shorter representation to four terms.

[Gadre and Katre, §7](https://arxiv.org/pdf/math/0702445#page=6) give background on representability by fourth powers over orders. This paper determines the optimal uniform number of summands over the integers in size two.

*Five fourth powers of integral matrices in size two* · v1 · 29 December 2026

[Paper](results/matrix-fourth-powers/matrix-fourth-powers.pdf) · [LaTeX](results/matrix-fourth-powers/paper/matrix-fourth-powers.tex) · [Proof guide](results/matrix-fourth-powers/) · [Lean](results/matrix-fourth-powers/lean/MatrixFourth.lean) · [Ledger](LEDGER.md#cp-002)
