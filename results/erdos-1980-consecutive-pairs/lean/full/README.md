# The exceptional curves in the consecutive-product count

[Arithmetic proof](../Consecutive.lean) · [Radical formulation](Audit.lean) · [Final reports](axioms.txt) · [Module reports](steps.txt) · [Replay](replay.sh)

The arithmetic proof counts the two main families and controls all pairs with a sufficiently large common divisor. The following files connect that calculation to the rational-point inequality in the [pinned OpenAI proof](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta). No height estimate is an axiom of these files.

* [Surface.lean](Surface.lean) specializes the truncated inequality on $\mathbb P^1\times\mathbb P^1$ to the two length-two blocks. With $R=\operatorname{rad}(m(m+1))$ and $1\le m,n\le X$, it gives $mn\le C X^{1/500}R$ outside a fixed proper closed subset $Z$ for equal prime supports.
* [PairReduction.lean](PairReduction.lean) proves that $R$ divides both products and converts the real-valued estimate to the integer threshold. The theorem `proper_closed_iff` shows that the full asymptotic is equivalent to counting at most $O(X^{1/5})$ exceptions on this one $Z$. The two main families have already been removed from that count.
* [PairGeometry.lean](PairGeometry.lean) adapts the [curve extraction argument](../bridge/Bridge/SiegelRationalParam.lean). Supplying the proper closed subset directly avoids an inequality on the block lengths that fails at $(2,2)$. Every infinite subset of the disjoint solutions there admits a sequence on a birationally parametrized curve over $\mathbb Q$. The union of the poles and the symmetric difference of the two marked inverse images has at most two points. The coordinates are the endpoints $m+1,n+1$, so the marked values are $0,1$.
* [PairCover.lean](PairCover.lean) proves a uniform finite cover. The possible pairs of rational functions are countable. If no finite list covered all but finitely many points, one could choose points with increasing codes outside the first $n$ images. Each image would then contain only finitely many points of this infinite sequence, contradicting the extraction theorem. The only possible pair with $n=m+1$ is $(2,3)$. The theorem `finite_curve_criterion` combines the cover, the overlap calculation and the counting estimates. It reduces the full asymptotic to bounding each member of one finite list by $O(X^{1/5})$ after removal of the two main families. The list and the finite remainder are independent of $X$.

## Counts on individual curves

[CurveBounds.lean](CurveBounds.lean) proves two estimates for actual rational images. Each applies after subtraction of the two main families.

* `sparse_large` handles curves covered by rational polynomial parametrizations with second degree at least five. The rational-root argument bounds the denominator, and polynomial growth bounds the numerator by $O(X^{1/5})$. No injectivity of the polynomial map is needed.
* `sparse_quadratic` handles either coordinate with exactly two distinct finite complex poles. Passing to a squarefree divisor and completing the square gives a parameter $u$ with $1/(u^2-D)=P(u)+(n+1)Q(u)$ for rational polynomials $P,Q$ and a fixed nonzero integer $D$. For the first coordinate the identical argument uses $m+1$ in place of $n+1$. For $u=a/b$ in lowest terms, the integer $a^2-Db^2$ divides a fixed nonzero integer, and $b=O(X)$. Within a dyadic denominator interval, the sign of $a$ and two residues modulo a fixed integer determine $u$. This gives a logarithmic count even when the discriminant is a square. The theorem `reduced_criterion` removes both classes from the finite list.

[NormalForms.lean](NormalForms.lean) proves that the two preceding estimates leave only polynomial parametrizations of second degree between one and four. If a coordinate has a pole at infinity, integrality bounds the denominator of the rational parameter. A Bézout identity then implies that any nonconstant denominator polynomial takes only finitely many values. The unbounded sequence forces both coordinates to be polynomial. Otherwise, after the two-pole case is removed, each coordinate has one finite pole. These poles are rational and coincide by unboundedness of both coordinates. Taking the reciprocal about this common pole makes both coordinates polynomial.

[Marks.lean](Marks.lean) treats an unmatched point in the inverse images of $\{0,1\}$ under these polynomials $p,q$. Its minimal polynomial divides one boundary product and is coprime to the other. Clearing fixed denominators gives a nonzero integer value $k$ of absolute value $O(X^2)$. Equal prime supports and a Bézout identity confine the primes of $k$ to a fixed finite set. Writing $k=d n^{10}$ leaves boundedly many possible signed factors $d$ and $O(X^{1/5})$ possible $n$. Each value has boundedly many preimages. This argument works for nonrational unmatched points too.

## The two possible degree pairs

[Degrees.lean](Degrees.lean) handles the remaining case of identical marked inverse images. Write $d=\deg p$ and $e=\deg q$. The ordered, unbounded sequence gives $1\le d\le e$, and the ramification estimate gives $e+1\le2d$. In equal degree the means on the two fibres, counted with multiplicity, are affine with reciprocal slopes. Both send $[0,1]$ into itself. They must preserve or interchange the endpoints, forcing $q=p$ or $q=1-p$ on more than $d$ points, hence identically. Both contradict the sequence. Thus $(d,e)$ is $(2,3)$ or $(3,4)$.

With $P=2p-1$ and $Q=2q-1$, equality of the inverse images also implies

$$
 Q^2-1\mid(P^2-1)Q',\qquad P^2-1\mid(Q^2-1)P'.
$$

[Classify23.lean](Classify23.lean) and [Classify34.lean](Classify34.lean) classify these two possibilities over $\mathbb Q$. The first quotient is constant for degrees $(2,3)$ and linear for $(3,4)$. In the latter case its zero is a zero of $P'Q'$ by the reverse divisibility. After a rational affine substitution, coefficient comparison forces one of the two families from the arithmetic proof. [Final.lean](Final.lean) combines these classifications with the estimates above. The result is `ConsecutiveProducts.asymptotic` with no hypotheses.

[Audit.lean](Audit.lean) defines $F(X)$ directly using radicals. It proves equality with the prime-support count, including the strict inequality at integer cutoffs, then states both main terms and the error explicitly. A kernel dependency check rejects any axiom outside propositional extensionality, classical choice and quotient soundness.

Run `bash results/erdos-1980-consecutive-pairs/lean/full/replay.sh` from the repository root. It checks the pinned dependency, builds the required geometry, compiles the local files in a temporary directory and compares the axiom reports. The first build may take considerable time.
