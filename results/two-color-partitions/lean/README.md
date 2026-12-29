# Andrews–El Bachraoui Open Problem 1

[Lean source](TwoColor.lean) · [Axiom report](axioms.txt) · [Manuscript](../two-color-partitions.pdf)

The coefficient `Andrews.cCoeff 2 m n` uses the defining products truncated at degree $n$. The proofs of `one`, `two` and `recur` connect the products to the series used in the estimates. The file then proves the exact coefficient for $m=5$ in `negative_five` and proves `infinitely_many_negative` for every $m\ge 6$. The last two theorems, `Andrews.negative` and `Andrews.open_problem_one`, give the conclusion for all $m>4$ and the negative answer to the existence question.

The definitions and parts of the product identities adapt [trureturing at revision 4b2290b](https://github.com/the-omega-institute/trureturing/tree/4b2290b0087afb4fab2d64a39a920e84e56eafc7/D5/S3/Combinatorics/TwoColorPartition) under the [Apache License 2.0](LICENSE). The modified sections are identified in the source. The proof specializes the two-color products to $k=2$ and treats varying $m$. All adapted proofs are included and rechecked locally.

From the repository root run

```sh
bash results/two-color-partitions/lean/replay.sh
```

All seven declarations use only `propext`, `Classical.choice` and `Quot.sound`.
