# The minimum over all edge decompositions

[Main statements](Product.lean) · [Axiom audit](Audit.lean) · [Expected output](axioms.txt) · [Source hashes](sources.sha256)

Run the following from the repository root with the pinned toolchain in [lean](../), Python 3.10 or newer, GNU patch and GNU coreutils.

```sh
bash results/hadwiger-product/lean/full/replay.sh
```

The [replay script](replay.sh) builds the proof in a temporary directory. Pass a path to a local copy of the arXiv source archive as its only argument to avoid downloading that archive. The build checks the source hashes, compiles the dependencies in order and compares the final output of Lean with the recorded report.

## Proof map

[Equality](Equality.lean) also classifies all minimizing partitions on at least two vertices. Either just one color contains edges or there are four vertices with two complementary three-edge paths and no other active color. The proof uses [strictness for larger products](EqualityMany.lean) and the [four-vertex case](PathsFour.lean).

* [Two colors](../HadwigerProduct.lean) provides the definitions and the base case. [Sharp](Sharp.lean) constructs an exact partition attaining the bound.
* [Four](Four.lean) proves that minimum degree at least three forces a complete minor of order four. [Small](Small.lean) obtains a large independent set when the Hadwiger number is at most three.
* [Dense](Dense.lean) constructs clique minors in a graph with sparse complement. [Estimates](Estimates.lean) supplies the numerical dichotomy that determines when to use this construction.
* [Multi](Multi.lean) carries out the induction on the color set. [Product](Product.lean) supplies the density bounds and independent sets and proves the exact minimum.

## The explicit density bound in the Lean proof

Write $h$ for the largest order of a complete minor in the graph induced by a nonempty finite set $S$. The quantity `mass G S` is the sum of degrees in this induced graph. [WoodBridge](WoodBridge.lean) proves the handshake identity and converts Wood's indexed branch sets into the disjoint finite sets used here.

[Wood](Wood.lean) proves `Hadwiger.mass_lt_bound` for $h\ge3$. In Wood's notation density is $e/|S|$, half the average degree. The integer function `bound` from [Numeric](Numeric.lean) gives

$$
\operatorname{mass}(G,S)<\operatorname{bound}(h)|S|.
$$

For $3\le h\le49$ the bound equals twice the certified integer density threshold for a $K_{h+1}$ minor. [WoodSmall](WoodSmall.lean) connects every entry to a kernel-checked certificate. The proof uses the integer thresholds directly, so it needs no conversion to the logarithmic bound in Wood's main theorem.

For $h\ge50$ the bound equals $h^2$. Put $c=h^2/2$ and $R=\lfloor h^2/6\rfloor$. The [two graph reductions](WoodBig.lean) turn any graph of density at least $c$ into a nonempty graph of order $n<c$ and minimum degree $\delta$ satisfying $2\delta-n\ge R-1$. Each reduction restores one more branch set on lifting a minor. The second reduction is available because the logarithm in its condition is at most $19/10$. For the remaining $h-1$ branch sets, [WoodLarge](WoodLarge.lean) checks a constant choice $k=\lfloor h/11\rfloor$ with charged cost $L=k+1+\lfloor k/2\rfloor$. Wood's core lemma now gives the minor, contradicting maximality of $h$ after the two lifts.

The [preparation script](prepare_wood.py) checks the SHA-256 of the [arXiv source archive](https://arxiv.org/src/2610.41060v1) for [D. R. Wood's explicit complete minor bound](https://arxiv.org/abs/2610.41060v1), extracts 20 selected Lean modules and applies the [source patch](wood.patch). The changes narrow imports, adapt Lean syntax to this repository's toolchain and use the integer density hypothesis in the small-case theorem. The script verifies the [exact resulting files](wood.sha256). The proof uses no middle-range or large-range numerical data from that archive.
