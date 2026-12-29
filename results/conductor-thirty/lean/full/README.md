# The conductor-thirty period

[Paper](../../conductor-thirty.pdf) · [Scope](../) · [Theorems](Result.lean) · [Audit](Audit.lean) · [Axiom report](axioms.txt) · [Manifest](sources.sha256) · [Replay](replay.sh)

Run the following command from the root of the repository. It uses the pinned Lean and Mathlib and compiles the local files into a fresh temporary directory. The finite identities take substantially longer than the final deduction.

```sh
bash results/conductor-thirty/lean/full/replay.sh
```

## Reading the proof

1. [Words30](Words30.lean) identifies the series with the count of ordered vanishing sums of thirtieth roots of unity, for any primitive root. [Walk](Walk.lean) gives the exponential walk series.
2. [CT30](CT30.lean) proves the connection for the specified forty series. The [moment proof guide](moments.md) explains the encodings. The finite symmetry and integration-by-parts computations are part of the proof.
3. [Numerical](Numerical.lean) collects the exact matrix identities, including the truncated rank test, the right inverse for the Krylov matrix and the correction to the residue. [DUnit](DUnit.lean) uses a polynomial Bézout identity to invert the derivative.
4. [Reduced30](Reduced30.lean) chooses relations by increasing weighted degree. [ReduceStep](ReduceStep.lean) proves that both the leading rows and the evaluations at zero are independent. [Trace30](Trace30.lean) and [Force30](Force30.lean) exclude every positive rank. [Criterion30](Criterion30.lean) applies this to the differential system.
5. [Transfer](Transfer.lean) computes the top coefficient for arbitrary operator order and polynomial degrees, then passes from rational to complex coefficients using [linear projections](../Thirty.lean). [Degree30](Degree30.lean) counts the distinct forced points and proves the degree bound.
6. [Result](Result.lean) gives the unconditional statements. The operator acts by ordinary iterated formal derivatives. The conclusions apply to every complex polynomial tuple, including operators with zero constant term. The degree bound assumes a nonzero polynomial at the top order.

[Separate arithmetic checks](../../checks/) reproduce the paper's calculations. No external table, program output or estimate is assumed by the Lean theorems.
