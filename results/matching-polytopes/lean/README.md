# Matching polytopes in Lean

[Manuscript](../matching-polytopes.pdf) · [Graph and lattice counts](Matchings.lean) · [Base report](axioms.txt) · [Full project](full/) · [Theorems](full/Result.lean) · [Final report](full/axioms.txt)

The standalone file proves the simple-graph condition, the exact characterization of the matching polytope by vertex capacities and the transfer-matrix formula for every dilation. These same proofs are split into modules in the [full project](full/README.md).

The final declarations in [Result](full/Result.lean) answer two questions.

* `LS.negative_linear_coefficient` bounds the linear coefficient of every real polynomial of degree at most 520 that fits the first 521 lattice counts.
* `LS.li_shao` rules out a polynomial of any degree with nonnegative coefficients giving the full count function of the simple bipartite graph.
