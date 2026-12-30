# Proof ledger

[Home](README.md) · [Catalogue](CONTENTS.md) · [Search the CSV](LEDGER.csv) · [Verification](docs/verification.md) · [History](HISTORY.md)

A replay date records a complete local Lean run. A saved report records the expected axioms without a documented date for a full replay. Formal checks concern the linked declarations. Priority and publication are separate fields.

| ID | Problem | Lean | Public deposit | Priority |
|---|---|---|---|---|
| [PP-001](#pp-001) | [Esnault–Kerz, Conjecture 3.3 on strong arithmetic density](preprints/density-and-monodromy/)<br>Let X be a smooth geometrically connected variety over a finite field of characteristic p. Fix a continuous semisimple representation of its geometric étale fundamental group over a finite field of characteristic ℓ ≠ p. Among continuous semisimple $\overline{\mathbf Q}_\ell$-representations of this group with that semisimplified reduction, the arithmetic points (Frobenius-periodic classes) are Zariski dense in every closed subset invariant under a positive power of Frobenius that preserves the residual class.<br><br>[Kashiwara’s geometric conjectures in positive characteristic](preprints/density-and-monodromy/)<br>Consider separated schemes of finite type over a separably closed field of characteristic p > 0, with $\overline{\mathbf Q}_\ell$ coefficients for ℓ ≠ p. The proper direct image of any semisimple perverse sheaf splits as a direct sum of shifted semisimple perverse sheaves. For a projective morphism, relative hard Lefschetz holds for each relatively ample line bundle. Cup product with the a-th power of its first Chern class identifies perverse cohomology in degree −a with that in degree a twisted by (a), for every integer a ≥ 0. For a map to a smooth curve and a geometric closed point, the graded pieces of the centered monodromy filtration are semisimple after forgetting inertia. This holds for shifted nearby cycles of a semisimple perverse sheaf on the punctured family and shifted vanishing cycles of one on the total space.<br><br>[de Jong’s finite geometric image conjecture (2.3)](preprints/density-and-monodromy/)<br>For a normal integral separated scheme of finite type over a finite field of characteristic p, every continuous finite-dimensional representation of its arithmetic étale fundamental group over $k((t))$ has finite geometric image when k is a finite field of characteristic ℓ ≠ p. | ⬜ Written proof | GitHub 2026-12-29 | Unclaimed |
| [PP-005](#pp-005) | [Simpson’s integrality conjecture with fixed boundary classes](preprints/simpson-integrality/) | ⬜ Written proof | GitHub 2026-12-29 | Unclaimed |
| [PP-002](#pp-002) | [Campana’s arithmetic core conjecture IV-A](preprints/campana-iv-a/) | ⬜ Written proof | GitHub 2026-12-29 | Unclaimed |
| [PP-004](#pp-004) | [Compact Kähler orbifold groups](preprints/orbifold-realization/) | ⬜ Written proof | GitHub 2026-12-29 | Unclaimed |
| [PP-003](#pp-003) | [Loeser’s Mellin-transform freeness conjecture](preprints/loeser-mellin/) | ⬜ Written proof | GitHub 2026-12-29 | Unclaimed |
| [CP-002](#cp-002) | [Fourth Waring number of M₂(ℤ)](results/matrix-fourth-powers/) | ✅ Replayed 2026-12-29 | GitHub 2026-12-29 | Unclaimed |
| [CP-004](#cp-004) | [Hogben–Lin–Young on Hadwiger products](results/hadwiger-product/) | 🟡 Saved axiom report | GitHub 2026-12-29 | Unclaimed |
| [CP-003](#cp-003) | [McCarty’s complement and edge questions](results/graph-complements/) | ✅ Replayed 2026-12-29 | GitHub 2026-12-29 | Unclaimed |
| [CP-008](#cp-008) | [Li–Shao on matching polytopes](results/matching-polytopes/) | 🟡 Saved axiom report | GitHub 2026-12-29 | Unclaimed |
| [CP-005](#cp-005) | [Mahler measures at all conductors](results/mahler-asymptotics/) | ✅ Replayed 2026-12-29 | GitHub 2026-12-29 | Unclaimed |
| [CP-009](#cp-009) | [Andrews–El Bachraoui on two-color partitions](results/two-color-partitions/) | ✅ Replayed 2026-12-29 | GitHub 2026-12-29 | Unclaimed |
| [CP-006](#cp-006) | [Gadre–Katre on two-by-two matrix cubes](results/matrix-three-cubes/) | ✅ Replayed 2026-12-29 | GitHub 2026-12-29 | Unclaimed |
| [CP-007](#cp-007) | [Scalar periods at conductor 30](results/conductor-thirty/) | 🟡 Saved axiom report | GitHub 2026-12-29 | Unclaimed |
| [PP-008](#pp-008) | [Real Grothendieck constants](preprints/grothendieck-orders/) | ⬜ Written proof | GitHub 2026-12-30 | Unclaimed |
| [PP-009](#pp-009) | [Complex Grothendieck constants](preprints/complex-grothendieck/) | ⬜ Written proof | GitHub 2026-12-30 | Unclaimed |
| [PP-015](#pp-015) | [Sums and products on a matching](preprints/matching-sums-products/) | ⬜ Written proof | GitHub 2026-12-30 | Unclaimed |
| [PP-027](#pp-027) | [Alon’s flat-torus question](preprints/euclidean-torus/) | ⬜ Written proof | GitHub 2026-12-30 | Unclaimed |
| [CP-011](#cp-011) | [Erdős on consecutive products with equal prime support](results/erdos-1980-consecutive-pairs/) | ✅ Replayed 2026-12-30 | GitHub 2026-12-30 | Unclaimed |
| [PP-010](#pp-010) | [Silverman’s elliptic Lehmer question](preprints/relative-lehmer/) | ⬜ Written proof | GitHub 2026-12-30 | Unclaimed |

## PP-001

Arithmetic geometry

Proposed proofs in all ranks, including coefficient prime two when the base characteristic is odd.

**Esnault–Kerz, Conjecture 3.3 on strong arithmetic density**

Let X be a smooth geometrically connected variety over a finite field of characteristic p. Fix a continuous semisimple representation of its geometric étale fundamental group over a finite field of characteristic ℓ ≠ p. Among continuous semisimple $\overline{\mathbf Q}_\ell$-representations of this group with that semisimplified reduction, the arithmetic points (Frobenius-periodic classes) are Zariski dense in every closed subset invariant under a positive power of Frobenius that preserves the residual class.

**Kashiwara’s geometric conjectures in positive characteristic**

Consider separated schemes of finite type over a separably closed field of characteristic p > 0, with $\overline{\mathbf Q}_\ell$ coefficients for ℓ ≠ p. The proper direct image of any semisimple perverse sheaf splits as a direct sum of shifted semisimple perverse sheaves. For a projective morphism, relative hard Lefschetz holds for each relatively ample line bundle. Cup product with the a-th power of its first Chern class identifies perverse cohomology in degree −a with that in degree a twisted by (a), for every integer a ≥ 0. For a map to a smooth curve and a geometric closed point, the graded pieces of the centered monodromy filtration are semisimple after forgetting inertia. This holds for shifted nearby cycles of a semisimple perverse sheaf on the punctured family and shifted vanishing cycles of one on the total space.

**de Jong’s finite geometric image conjecture (2.3)**

For a normal integral separated scheme of finite type over a finite field of characteristic p, every continuous finite-dimensional representation of its arithmetic étale fundamental group over $k((t))$ has finite geometric image when k is a finite field of characteristic ℓ ≠ p.

[PDF](preprints/density-and-monodromy/density-and-monodromy.pdf) · [LaTeX](preprints/density-and-monodromy/paper/density-and-monodromy.tex) · [Guide](preprints/density-and-monodromy/) · [Catalogue](CONTENTS.md#pp-001)

Proposed written proof.

## PP-005

**Simpson’s integrality conjecture with fixed boundary classes** · Complex geometry

Integral lattices for isolated local systems with fixed torsion determinant.

[PDF](preprints/simpson-integrality/simpson-integrality.pdf) · [LaTeX](preprints/simpson-integrality/paper/simpson-integrality.tex) · [Guide](preprints/simpson-integrality/) · [Catalogue](CONTENTS.md#pp-005)

Proposed written proof.

## PP-002

**Campana’s arithmetic core conjecture IV-A** · Diophantine geometry

Non-density of core images via truncated Vojta.

[PDF](preprints/campana-iv-a/campana-iv-a.pdf) · [LaTeX](preprints/campana-iv-a/paper/campana-iv-a.tex) · [Guide](preprints/campana-iv-a/) · [Catalogue](CONTENTS.md#pp-002)

Proposed written proof.

## PP-004

**Compact Kähler orbifold groups** · Complex geometry

Realization by a smooth projective surface.

[PDF](preprints/orbifold-realization/orbifold-realization.pdf) · [LaTeX](preprints/orbifold-realization/paper/orbifold-realization.tex) · [Guide](preprints/orbifold-realization/) · [Catalogue](CONTENTS.md#pp-004)

Proposed written proof.

## PP-003

**Loeser’s Mellin-transform freeness conjecture** · Algebraic geometry

A global basis on the comparison locus.

[PDF](preprints/loeser-mellin/loeser-mellin.pdf) · [LaTeX](preprints/loeser-mellin/paper/loeser-mellin.tex) · [Guide](preprints/loeser-mellin/) · [Catalogue](CONTENTS.md#pp-003)

Proposed written proof.

## CP-002

**Fourth Waring number of M₂(ℤ)** · Additive number theory

Exactly five fourth powers.

[PDF](results/matrix-fourth-powers/matrix-fourth-powers.pdf) · [LaTeX](results/matrix-fourth-powers/paper/matrix-fourth-powers.tex) · [Guide](results/matrix-fourth-powers/) · [Catalogue](CONTENTS.md#cp-002)

[`MatrixFourth.waring_number`](results/matrix-fourth-powers/lean/MatrixFourth.lean#L803) · [Replay script](results/matrix-fourth-powers/lean/replay.sh) · [Axiom report](results/matrix-fourth-powers/lean/axioms.txt)

## CP-004

**Hogben–Lin–Young on Hadwiger products** · Graph minors

Minimum product is n for edge decompositions of Kₙ.

[PDF](results/hadwiger-product/hadwiger-product.pdf) · [LaTeX](results/hadwiger-product/paper/hadwiger-product.tex) · [Guide](results/hadwiger-product/) · [Catalogue](CONTENTS.md#cp-004)

[`Hadwiger.minimum_product`](results/hadwiger-product/lean/full/Product.lean#L18) · [Replay script](results/hadwiger-product/lean/full/replay.sh) · [Axiom report](results/hadwiger-product/lean/full/axioms.txt)

## CP-003

**McCarty’s complement and edge questions** · Spectral graph theory

Both linear bounds for the Colin de Verdière parameter fail.

[PDF](results/graph-complements/graph-complements.pdf) · [LaTeX](results/graph-complements/paper/graph-complements.tex) · [Guide](results/graph-complements/) · [Catalogue](CONTENTS.md#cp-003)

[`CDV.mccarty`](results/graph-complements/lean/full/Result.lean#L27) · [Replay script](results/graph-complements/lean/full/replay.sh) · [Axiom report](results/graph-complements/lean/full/axioms.txt)

## CP-008

**Li–Shao on matching polytopes** · Discrete geometry

Negative linear Ehrhart coefficient on 416 vertices.

[PDF](results/matching-polytopes/matching-polytopes.pdf) · [LaTeX](results/matching-polytopes/paper/matching-polytopes.tex) · [Guide](results/matching-polytopes/) · [Catalogue](CONTENTS.md#cp-008)

[`LS.li_shao`](results/matching-polytopes/lean/full/Result.lean#L18) · [Replay script](results/matching-polytopes/lean/full/replay.sh) · [Axiom report](results/matching-polytopes/lean/full/axioms.txt)

## CP-005

**Mahler measures at all conductors** · Number theory

Distinct constant terms for odd and even conductors.

[PDF](results/mahler-asymptotics/mahler-asymptotics.pdf) · [LaTeX](results/mahler-asymptotics/paper/mahler-asymptotics.tex) · [Guide](results/mahler-asymptotics/) · [Catalogue](CONTENTS.md#cp-005)

[`Cyclovariety.Stein.asymptotic`](results/mahler-asymptotics/lean/Asymptotic.lean#L3763) · [Replay script](results/mahler-asymptotics/lean/replay.sh) · [Axiom report](results/mahler-asymptotics/lean/axioms.txt)

## CP-009

**Andrews–El Bachraoui on two-color partitions** · Partition theory

Negative coefficients for every m > 4.

[PDF](results/two-color-partitions/two-color-partitions.pdf) · [LaTeX](results/two-color-partitions/paper/two-color-partitions.tex) · [Guide](results/two-color-partitions/) · [Catalogue](CONTENTS.md#cp-009)

[`Andrews.open_problem_one`](results/two-color-partitions/lean/TwoColor.lean#L1923) · [Replay script](results/two-color-partitions/lean/replay.sh) · [Axiom report](results/two-color-partitions/lean/axioms.txt)

## CP-006

**Gadre–Katre on two-by-two matrix cubes** · Additive number theory

Exactly three over number-field orders of discriminant prime to 3.

[PDF](results/matrix-three-cubes/matrix-three-cubes.pdf) · [LaTeX](results/matrix-three-cubes/paper/matrix-three-cubes.tex) · [Guide](results/matrix-three-cubes/) · [Catalogue](CONTENTS.md#cp-006)

[`OrderCubes.waring_number`](results/matrix-three-cubes/lean/MatrixCubes.lean#L961) · [Replay script](results/matrix-three-cubes/lean/replay.sh) · [Axiom report](results/matrix-three-cubes/lean/axioms.txt)

## CP-007

**Scalar periods at conductor 30** · Differential equations

36 forced singularities, including nonreal ones.

[PDF](results/conductor-thirty/conductor-thirty.pdf) · [LaTeX](results/conductor-thirty/paper/conductor-thirty.tex) · [Guide](results/conductor-thirty/) · [Catalogue](CONTENTS.md#cp-007)

[`C30.conductor_thirty`](results/conductor-thirty/lean/full/Result.lean#L39) · [Replay script](results/conductor-thirty/lean/full/replay.sh) · [Axiom report](results/conductor-thirty/lean/full/axioms.txt)

## PP-008

**Real Grothendieck constants** · Functional analysis

A strict gap at each fixed vector dimension over the reals.

[PDF](preprints/grothendieck-orders/grothendieck-orders.pdf) · [LaTeX](preprints/grothendieck-orders/paper/grothendieck-orders.tex) · [Guide](preprints/grothendieck-orders/) · [Catalogue](CONTENTS.md#pp-008)

Proposed written proof.

## PP-009

**Complex Grothendieck constants** · Functional analysis

A strict gap at each fixed complex vector dimension.

[PDF](preprints/complex-grothendieck/complex-grothendieck.pdf) · [LaTeX](preprints/complex-grothendieck/paper/complex-grothendieck.tex) · [Guide](preprints/complex-grothendieck/) · [Catalogue](CONTENTS.md#pp-009)

Proposed written proof.

## PP-015

**Sums and products on a matching** · Additive combinatorics

Distinct integer labels with both counts of order at most (n log n)^(6/7).

[PDF](preprints/matching-sums-products/matching-sums-products.pdf) · [LaTeX](preprints/matching-sums-products/paper/matching-sums-products.tex) · [Guide](preprints/matching-sums-products/) · [Catalogue](CONTENTS.md#pp-015)

Proposed written proof.

## PP-027

**Alon’s flat-torus question** · Discrete geometry

Superlinear size in all sufficiently large dimensions.

[PDF](preprints/euclidean-torus/euclidean-torus.pdf) · [LaTeX](preprints/euclidean-torus/paper/euclidean-torus.tex) · [Guide](preprints/euclidean-torus/) · [Catalogue](CONTENTS.md#pp-027)

Proposed written proof.

## CP-011

**Erdős on consecutive products with equal prime support** · Number theory

Two main terms of orders X^(1/3) and X^(1/4) with error O(X^(1/5)).

[PDF](results/erdos-1980-consecutive-pairs/erdos-1980-consecutive-pairs.pdf) · [LaTeX](results/erdos-1980-consecutive-pairs/paper/erdos-1980-consecutive-pairs.tex) · [Guide](results/erdos-1980-consecutive-pairs/) · [Catalogue](CONTENTS.md#cp-011)

[`ConsecutiveProducts.erdos_1980`](results/erdos-1980-consecutive-pairs/lean/full/Audit.lean#L46) · [Replay script](results/erdos-1980-consecutive-pairs/lean/full/replay.sh) · [Axiom report](results/erdos-1980-consecutive-pairs/lean/full/axioms.txt)

## PP-010

**Silverman’s elliptic Lehmer question** · Arithmetic geometry

An inverse-degree bound relative to torsion, with an inseparability correction.

[PDF](preprints/relative-lehmer/relative-lehmer.pdf) · [LaTeX](preprints/relative-lehmer/paper/relative-lehmer.tex) · [Guide](preprints/relative-lehmer/) · [Catalogue](CONTENTS.md#pp-010)

Proposed written proof.
