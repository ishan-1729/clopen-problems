# Matching-polytope computational checks

Run these commands with Python 3.10 or later. Both scripts use only the standard library.

```sh
python3 -B -W error checks/verify.py
python3 -B -W error checks/audit.py
```

Both scripts first look for `../lean/full/Counts.lean` relative to this
directory. They also accept a standalone `Counts.lean` beside this directory. Pass
`--counts-file PATH` to select a particular copy. No precompiled Lean files
or generated cache are needed.

## Independent reconstruction

The verifier checks the 416-vertex graph against the labelled cycle and 104
chords. It then recomputes all 521 counts using the quartic expression for
the local kernel. Third differences give the banded determinant. The verifier
uses a signed permutation expansion over a seven-column window to compute its
coefficients through degree 104. Newton's identities recover each power trace.
This differs from the six-term recurrence in the Lean computation.

For each dilation, let \(D(X)=\det(I-XK)\), \(b=2^{5000}\), and
\(T=\sum_{j=1}^{104}\operatorname{tr}(K^j)b^j\). The verifier checks every
digit bound, the top digit against the stored count, and the congruence

\[
D(b)T+b D'(b)\equiv0\pmod{b^{105}}.
\]

Since \(D(b)\equiv1\pmod b\), this congruence determines \(T\) modulo
\(b^{105}\). The linear coefficient is computed independently by Lagrange
interpolation and forward differences over the rationals. The verifier checks
that it lies strictly between −89 and −88 and that the four reciprocity
values at −1 through −4 are \(0,0,0,2^{104}\).

## Adversarial checks

The audit compares raw edge-capacity enumeration on small cycles with direct
matrix powers. It enumerates the local four-edge assignments through dilation
7 and checks selected direct powers for the 104-cell graph. At dilations
0, 1, 2, 3, 12, 104 and 520 it recomputes the two packed residues from the
six-term recurrence, forms the 3 by 3 determinant by all six permutations,
checks the seven-step Newton inverse, and extracts the highest digit.
It checks the factorial-scaled sign test against the exact rational slope.

The audit deliberately introduces duplicate or missing edges, a wrong chord,
a loop, a wrong determinant diagonal, an omitted derivative term, a reversed
derivative sign, a one-bit shift, an insufficiently precise inverse, corrupted
trace digits, a carry, altered counts and a truncated count list. It fails if
any mutation is accepted. These tests complement the general proofs in Lean.
