# Replaying the counterexample to Li–Shao Conjecture 8.3

[Statements](Result.lean) · [Axiom audit](Audit.lean) · [Expected output](axioms.txt) · [Source hashes](sources.sha256)

From the repository root with the pinned [Lean environment](../), Bash, GNU coreutils and Python 3.10 or later, run

```sh
bash results/matching-polytopes/lean/full/replay.sh
```

The [driver](replay.sh) builds the modules in a temporary directory, including 405 batches covering the 521 dilations. The run is computationally expensive. The build uses one Lean thread and processes the batches sequentially to limit peak memory. The program [cases.py](cases.py) writes the Lean statements, each proved by kernel reduction. The driver compares the generated sources against [the recorded hashes](cases.sha256) and the final axiom report against the expected output.

## From the graph to the sign

1. [BPoly](BPoly.lean) proves the vertex-capacity description for bipartite matchings. [Witness](Witness.lean) defines the graph. [Graph](Graph.lean) constructs the bijection giving the trace of the 104th power of the transfer matrix.
2. [Band](Band.lean) and [Resolvent](Resolvent.lean) connect the banded determinant and its derivative to power traces. [Recurrence](Recurrence.lean) proves correctness of the recurrence. [Bound](Bound.lean) and [Digits](Digits.lean) justify extracting a whole count from a base-$2^{5000}$ digit.
3. [Counts](Counts.lean) lists the candidate integers. [Values](Values.lean) collects the kernel checks for each one. [VerifyTable](VerifyTable.lean) combines them with the general determinant proof to obtain the exact count at every required argument.
4. [Interpolation](Interpolation.lean) and [Slope](Slope.lean) recover the sign by exact arithmetic. [Degree](Degree.lean) uses growth of the lattice counts to eliminate any higher-degree polynomial with nonnegative coefficients. [Conclusion](Conclusion.lean) and [Result](Result.lean) give the contradiction with all inputs discharged.
