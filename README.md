# Clopen Problems

[Catalogue](CONTENTS.md) · [Proof ledger](LEDGER.md) · [Search the CSV](LEDGER.csv) · [Verification](docs/verification.md) · [History](HISTORY.md)

Mathematical preprints, proofs and counterexamples. Open a title for the exact question, references and proof files.

<!-- results:start -->
**13 papers** · 8 with Lean proofs · 5 written preprints

## Written preprints

These papers present proposed proofs. Each guide identifies the scope and external inputs.

| Problem | Proposed result | Paper |
|---|---|:---:|
| [de Jong, Esnault–Kerz and Kashiwara](preprints/density-and-monodromy/) | Finite image, strong density and geometric semisimplicity | [PDF](preprints/density-and-monodromy/density-and-monodromy.pdf) |
| [Campana’s arithmetic core, IV-A](preprints/campana-iv-a/) | Non-density of core images from truncated Vojta | [PDF](preprints/campana-iv-a/campana-iv-a.pdf) |
| [Loeser’s Mellin-transform freeness conjecture](preprints/loeser-mellin/) | A global basis on the comparison locus | [PDF](preprints/loeser-mellin/loeser-mellin.pdf) |
| [Compact Kähler orbifold groups](preprints/orbifold-realization/) | Realization by a smooth projective surface | [PDF](preprints/orbifold-realization/orbifold-realization.pdf) |
| [Simpson integrality with prescribed boundary](preprints/simpson-integrality/) | Integral lattices for isolated local systems | [PDF](preprints/simpson-integrality/simpson-integrality.pdf) |

## Papers with Lean proofs

Full replays are dated for 5 papers. The other 3 include proof sources and saved axiom reports.

| Problem | Result | Lean | Paper |
|---|---|---|:---:|
| [Fourth Waring number of M₂(ℤ)](results/matrix-fourth-powers/) | Exactly five fourth powers | [Replayed](LEDGER.md#cp-002) | [PDF](results/matrix-fourth-powers/matrix-fourth-powers.pdf) |
| [McCarty’s complement and edge questions](results/graph-complements/) | Both linear bounds fail | [Replayed](LEDGER.md#cp-003) | [PDF](results/graph-complements/graph-complements.pdf) |
| [Hogben–Lin–Young, Conjecture 1.7](results/hadwiger-product/) | Minimum product equals the order | [Saved report](LEDGER.md#cp-004) | [PDF](results/hadwiger-product/hadwiger-product.pdf) |
| [Mahler measures at all conductors](results/mahler-asymptotics/) | Two parity-dependent constants | [Replayed](LEDGER.md#cp-005) | [PDF](results/mahler-asymptotics/mahler-asymptotics.pdf) |
| [Gadre–Katre, Remark 5.6](results/matrix-three-cubes/) | Exactly three cubes | [Replayed](LEDGER.md#cp-006) | [PDF](results/matrix-three-cubes/matrix-three-cubes.pdf) |
| [Scalar periods at conductor 30](results/conductor-thirty/) | 36 forced singularities, including nonreal ones | [Saved report](LEDGER.md#cp-007) | [PDF](results/conductor-thirty/conductor-thirty.pdf) |
| [Li–Shao, Conjecture 8.3](results/matching-polytopes/) | Counterexample on 416 vertices | [Saved report](LEDGER.md#cp-008) | [PDF](results/matching-polytopes/matching-polytopes.pdf) |
| [Andrews–El Bachraoui, Open Problem 1](results/two-color-partitions/) | Negative coefficients for every m > 4 | [Replayed](LEDGER.md#cp-009) | [PDF](results/two-color-partitions/two-color-partitions.pdf) |
<!-- results:end -->

## Reproduce the results

Run `bash verify.sh records` to check the catalogue, file hashes and saved axiom reports. Run `bash verify.sh matrix` to replay the fourth-power proof in Lean. The [verification guide](docs/verification.md) lists the other commands and requirements.
