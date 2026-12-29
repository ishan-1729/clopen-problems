# Proof ledger

[Home](README.md) · [Catalogue](CONTENTS.md) · [Search or download](LEDGER.csv) · [Verification](docs/verification.md) · [History](HISTORY.md)

Each ID follows one result across revisions. A replay date records a successful local Lean check. The public deposit and priority fields are tracked separately from proof verification.

| ID | Problem | Last Lean replay | Public deposit | Priority |
|---|---|---|---|---|
| [CP-001](#cp-001) | [Amoroso’s height-divergence conjecture](results/small-galois-generators/) | 2026-12-29 | Unpublished | Unclaimed |
| [CP-002](#cp-002) | [Fourth Waring number of M₂(ℤ)](results/matrix-fourth-powers/) | 2026-12-29 | Unpublished | Unclaimed |

## CP-001

**Amoroso’s height-divergence conjecture** · Algebraic number theory · Disproved

✅ **Full Lean proof** · [Amoroso.no_divergence](results/small-galois-generators/lean/full/Divergence.lean#L25)

[Manuscript](results/small-galois-generators/small-galois-generators.pdf) · [LaTeX](results/small-galois-generators/paper/small-galois-generators.tex) · [Proof guide](results/small-galois-generators/) · [Replay script](results/small-galois-generators/lean/full/replay.sh) · [Axiom report for 10 declarations](results/small-galois-generators/lean/full/axioms.txt)

## CP-002

**Fourth Waring number of M₂(ℤ)** · Additive number theory · Exact value 5

✅ **Full Lean proof** · [MatrixFourth.waring_number](results/matrix-fourth-powers/lean/MatrixFourth.lean#L803)

[Manuscript](results/matrix-fourth-powers/matrix-fourth-powers.pdf) · [LaTeX](results/matrix-fourth-powers/paper/matrix-fourth-powers.tex) · [Proof guide](results/matrix-fourth-powers/) · [Replay script](results/matrix-fourth-powers/lean/replay.sh) · [Axiom report for 3 declarations](results/matrix-fourth-powers/lean/axioms.txt)
