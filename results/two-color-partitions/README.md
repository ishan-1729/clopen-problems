# Negative coefficients in the two-color series of Andrews and El Bachraoui

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-009) · [CP-009 ledger](../../LEDGER.md#cp-009) · [Verification](../../docs/verification.md)

**CP-009** · Lean proof · v1 · 29 December 2026

[Manuscript](two-color-partitions.pdf) · [LaTeX](paper/two-color-partitions.tex) · [End-to-end Lean proof](lean/) · [Product checks](checks/verify_andrews.py) · [Independent tests](checks/audit_andrews.py)

[Andrews and El Bachraoui, Open Problem 1](https://arxiv.org/pdf/2507.09276#page=10) asks whether some integer $m>4$ gives only nonnegative coefficients in the two-color series with $k=2$. The answer is no. For $m=5$ the coefficient at $688$ is $-8$, as observed by the authors. For each $m\ge6$ there are infinitely many negative coefficients.

The proof derives a recurrence from the defining products. It compares the growth of the series at complex points near the unit circle with a bound on the positive real radius. The gap persists after changing any finite number of coefficients.

The scripts check finite coefficient identities independently of the formal proof. Run them from this directory with assertions enabled.

```sh
python3 -B checks/verify_andrews.py
python3 -B checks/audit_andrews.py
```

## Manuscript and proof files

[Final theorem](lean/TwoColor.lean#L1923) · [Axiom report](lean/axioms.txt) · [Replay instructions](lean/)

[Infinitely many negative coefficients](lean/TwoColor.lean#L1888) · [Source attribution](lean/README.md) · [Apache License 2.0](lean/LICENSE)

From the repository root, run `bash verify.sh two-color-partitions`. The [replay script](lean/replay.sh) uses the [pinned dependencies](lean/lake-manifest.json) and compares the axiom output with the recorded report.

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper/two-color-partitions.tex
pdflatex -no-shell-escape -halt-on-error paper/two-color-partitions.tex
~~~
