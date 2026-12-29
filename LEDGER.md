# Proof ledger

[Home](README.md) · [Catalogue](CONTENTS.md) · [Search the CSV](LEDGER.csv) · [Verification](docs/verification.md) · [History](HISTORY.md)

A replay date records a complete local Lean run. A saved report records the expected axioms without a documented date for a full replay. Formal checks concern the linked declarations. Priority and publication are separate fields.

## Written preprints

| ID | Problem | Proof record | Public deposit | Priority |
|---|---|---|---|---|
| [PP-001](#pp-001) | [de Jong, Esnault–Kerz and Kashiwara](preprints/density-and-monodromy/) | Written preprint | Unpublished | Unclaimed |
| [PP-002](#pp-002) | [Campana’s arithmetic core, IV-A](preprints/campana-iv-a/) | Written preprint | Unpublished | Unclaimed |
| [PP-003](#pp-003) | [Loeser’s Mellin-transform freeness conjecture](preprints/loeser-mellin/) | Written preprint | Unpublished | Unclaimed |
| [PP-004](#pp-004) | [Compact Kähler orbifold groups](preprints/orbifold-realization/) | Written preprint | Unpublished | Unclaimed |
| [PP-005](#pp-005) | [Simpson integrality with prescribed boundary](preprints/simpson-integrality/) | Written preprint | Unpublished | Unclaimed |

## Papers with Lean proofs

| ID | Problem | Proof record | Public deposit | Priority |
|---|---|---|---|---|
| [CP-002](#cp-002) | [Fourth Waring number of M₂(ℤ)](results/matrix-fourth-powers/) | Replayed 2026-12-29 | Unpublished | Unclaimed |
| [CP-003](#cp-003) | [McCarty’s complement and edge questions](results/graph-complements/) | Replayed 2026-12-29 | Unpublished | Unclaimed |
| [CP-004](#cp-004) | [Hogben–Lin–Young, Conjecture 1.7](results/hadwiger-product/) | Saved axiom report | Unpublished | Unclaimed |
| [CP-005](#cp-005) | [Mahler measures at all conductors](results/mahler-asymptotics/) | Replayed 2026-12-29 | Unpublished | Unclaimed |
| [CP-006](#cp-006) | [Gadre–Katre, Remark 5.6](results/matrix-three-cubes/) | Replayed 2026-12-29 | Unpublished | Unclaimed |
| [CP-007](#cp-007) | [Scalar periods at conductor 30](results/conductor-thirty/) | Saved axiom report | Unpublished | Unclaimed |
| [CP-008](#cp-008) | [Li–Shao, Conjecture 8.3](results/matching-polytopes/) | Saved axiom report | Unpublished | Unclaimed |
| [CP-009](#cp-009) | [Andrews–El Bachraoui, Open Problem 1](results/two-color-partitions/) | Replayed 2026-12-29 | Unpublished | Unclaimed |

## PP-001

**de Jong, Esnault–Kerz and Kashiwara** · Arithmetic geometry

Finite image, strong density and geometric semisimplicity.

[PDF](preprints/density-and-monodromy/density-and-monodromy.pdf) · [LaTeX](preprints/density-and-monodromy/paper/density-and-monodromy.tex) · [Guide](preprints/density-and-monodromy/) · [Catalogue](CONTENTS.md#pp-001)

## PP-002

**Campana’s arithmetic core, IV-A** · Diophantine geometry

Non-density of core images from truncated Vojta.

[PDF](preprints/campana-iv-a/campana-iv-a.pdf) · [LaTeX](preprints/campana-iv-a/paper/campana-iv-a.tex) · [Guide](preprints/campana-iv-a/) · [Catalogue](CONTENTS.md#pp-002)

## PP-003

**Loeser’s Mellin-transform freeness conjecture** · Algebraic geometry

A global basis on the comparison locus.

[PDF](preprints/loeser-mellin/loeser-mellin.pdf) · [LaTeX](preprints/loeser-mellin/paper/loeser-mellin.tex) · [Guide](preprints/loeser-mellin/) · [Catalogue](CONTENTS.md#pp-003)

## PP-004

**Compact Kähler orbifold groups** · Complex geometry

Realization by a smooth projective surface.

[PDF](preprints/orbifold-realization/orbifold-realization.pdf) · [LaTeX](preprints/orbifold-realization/paper/orbifold-realization.tex) · [Guide](preprints/orbifold-realization/) · [Catalogue](CONTENTS.md#pp-004)

## PP-005

**Simpson integrality with prescribed boundary** · Complex geometry

Integral lattices for isolated local systems.

[PDF](preprints/simpson-integrality/simpson-integrality.pdf) · [LaTeX](preprints/simpson-integrality/paper/simpson-integrality.tex) · [Guide](preprints/simpson-integrality/) · [Catalogue](CONTENTS.md#pp-005)

## CP-002

**Fourth Waring number of M₂(ℤ)** · Additive number theory

Exactly five fourth powers.

[PDF](results/matrix-fourth-powers/matrix-fourth-powers.pdf) · [LaTeX](results/matrix-fourth-powers/paper/matrix-fourth-powers.tex) · [Guide](results/matrix-fourth-powers/) · [Catalogue](CONTENTS.md#cp-002)

[`MatrixFourth.waring_number`](results/matrix-fourth-powers/lean/MatrixFourth.lean#L803) · [Replay script](results/matrix-fourth-powers/lean/replay.sh) · [Axiom report](results/matrix-fourth-powers/lean/axioms.txt)

## CP-003

**McCarty’s complement and edge questions** · Spectral graph theory

Both linear bounds fail.

[PDF](results/graph-complements/graph-complements.pdf) · [LaTeX](results/graph-complements/paper/graph-complements.tex) · [Guide](results/graph-complements/) · [Catalogue](CONTENTS.md#cp-003)

[`CDV.mccarty`](results/graph-complements/lean/full/Result.lean#L27) · [Replay script](results/graph-complements/lean/full/replay.sh) · [Axiom report](results/graph-complements/lean/full/axioms.txt)

## CP-004

**Hogben–Lin–Young, Conjecture 1.7** · Graph minors

Minimum product equals the order.

[PDF](results/hadwiger-product/hadwiger-product.pdf) · [LaTeX](results/hadwiger-product/paper/hadwiger-product.tex) · [Guide](results/hadwiger-product/) · [Catalogue](CONTENTS.md#cp-004)

[`Hadwiger.minimum_product`](results/hadwiger-product/lean/full/Product.lean#L18) · [Replay script](results/hadwiger-product/lean/full/replay.sh) · [Axiom report](results/hadwiger-product/lean/full/axioms.txt)

## CP-005

**Mahler measures at all conductors** · Number theory

Two parity-dependent constants.

[PDF](results/mahler-asymptotics/mahler-asymptotics.pdf) · [LaTeX](results/mahler-asymptotics/paper/mahler-asymptotics.tex) · [Guide](results/mahler-asymptotics/) · [Catalogue](CONTENTS.md#cp-005)

[`Cyclovariety.Stein.asymptotic`](results/mahler-asymptotics/lean/Asymptotic.lean#L3763) · [Replay script](results/mahler-asymptotics/lean/replay.sh) · [Axiom report](results/mahler-asymptotics/lean/axioms.txt)

## CP-006

**Gadre–Katre, Remark 5.6** · Additive number theory

Exactly three cubes.

[PDF](results/matrix-three-cubes/matrix-three-cubes.pdf) · [LaTeX](results/matrix-three-cubes/paper/matrix-three-cubes.tex) · [Guide](results/matrix-three-cubes/) · [Catalogue](CONTENTS.md#cp-006)

[`OrderCubes.waring_number`](results/matrix-three-cubes/lean/MatrixCubes.lean#L961) · [Replay script](results/matrix-three-cubes/lean/replay.sh) · [Axiom report](results/matrix-three-cubes/lean/axioms.txt)

## CP-007

**Scalar periods at conductor 30** · Differential equations

36 forced singularities, including nonreal ones.

[PDF](results/conductor-thirty/conductor-thirty.pdf) · [LaTeX](results/conductor-thirty/paper/conductor-thirty.tex) · [Guide](results/conductor-thirty/) · [Catalogue](CONTENTS.md#cp-007)

[`C30.conductor_thirty`](results/conductor-thirty/lean/full/Result.lean#L39) · [Replay script](results/conductor-thirty/lean/full/replay.sh) · [Axiom report](results/conductor-thirty/lean/full/axioms.txt)

## CP-008

**Li–Shao, Conjecture 8.3** · Discrete geometry

Counterexample on 416 vertices.

[PDF](results/matching-polytopes/matching-polytopes.pdf) · [LaTeX](results/matching-polytopes/paper/matching-polytopes.tex) · [Guide](results/matching-polytopes/) · [Catalogue](CONTENTS.md#cp-008)

[`LS.li_shao`](results/matching-polytopes/lean/full/Result.lean#L18) · [Replay script](results/matching-polytopes/lean/full/replay.sh) · [Axiom report](results/matching-polytopes/lean/full/axioms.txt)

## CP-009

**Andrews–El Bachraoui, Open Problem 1** · Partition theory

Negative coefficients for every m > 4.

[PDF](results/two-color-partitions/two-color-partitions.pdf) · [LaTeX](results/two-color-partitions/paper/two-color-partitions.tex) · [Guide](results/two-color-partitions/) · [Catalogue](CONTENTS.md#cp-009)

[`Andrews.open_problem_one`](results/two-color-partitions/lean/TwoColor.lean#L1923) · [Replay script](results/two-color-partitions/lean/replay.sh) · [Axiom report](results/two-color-partitions/lean/axioms.txt)
