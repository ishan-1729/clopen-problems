# Complement sums and the edge inequality

[Manuscript](../../graph-complements.pdf) · [Lean overview](../) · [Final statements](Result.lean) · [Audit](Audit.lean) · [Axiom report](axioms.txt) · [Source hashes](sources.sha256) · [Replay](replay.sh)

From the repository root run

```bash
bash results/graph-complements/lean/full/replay.sh
```

The script checks source hashes and compiles the proof into an empty temporary directory with the repository's pinned Lean and Mathlib. It compares both reports. The final declarations are `CDV.mccarty` and `CDV.edge_failure`. The stronger `CDV.strong_complement` bounds the relaxed parameter.

[FinalMatrix](FinalMatrix.lean) concludes the matrix theorem. [ChooseGraph](ChooseGraph.lean) applies the [finite probability estimate](../Rectangle.lean). [Prune](Prune.lean) and [Principal](Principal.lean) treat exceptional labels and principal forms. [McCarty](McCarty.lean) assembles the connected pair and [Edges](Edges.lean) gives the edge consequence.
