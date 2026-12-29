# A negative Ehrhart coefficient for a matching polytope

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-008) · [CP-008 ledger](../../LEDGER.md#cp-008) · [Verification](../../docs/verification.md)

**CP-008** · Lean proof · v1 · 29 December 2026

[Manuscript](matching-polytopes.pdf) · [LaTeX](paper/matching-polytopes.tex) · [End-to-end Lean proof](lean/) · [Independent computations](checks/)

[Li and Shao, Conjecture 8.3](https://arxiv.org/html/2610.03122v1#S8) asks whether every matching polytope of a simple graph is Ehrhart positive. A bipartite graph on 416 vertices and 520 edges gives a counterexample. Take 104 disjoint squares and connect the second vertex of each to the first vertex of the next, cyclically. The two vertices in each square are adjacent. The linear Ehrhart coefficient lies strictly between $-89$ and $-88$.

[The graph](lean/full/Witness.lean) is given by its left and right endpoint maps. [The polytope](lean/full/BPoly.lean) is the convex hull of the indicators of all matchings, including the empty matching. Lean counts integer points in its dilates and [rules out any polynomial with nonnegative coefficients](lean/full/Result.lean) giving those counts at every nonnegative integer. The theorem has no degree assumption.

The [full build](lean/full/README.md) replays all 521 counts. A [separate verifier](checks/verify.py) recomputes the table by a signed permutation expansion. An [adversarial test](checks/audit.py) includes direct enumeration on small graphs and deliberate changes to the graph, recurrence and interpolation.

## Manuscript and proof files

[Final theorem](lean/full/Result.lean#L18) · [Axiom report](lean/full/axioms.txt) · [Replay instructions](lean/)

The [linear coefficient estimate](lean/full/Result.lean#L8) gives the interval independently of the final contradiction.

From the repository root, run `bash verify.sh matching-polytopes`. The [replay script](lean/full/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/matching-polytopes.tex
pdflatex -no-shell-escape -halt-on-error paper/matching-polytopes.tex
~~~
