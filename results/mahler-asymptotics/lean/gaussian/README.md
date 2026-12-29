# Gaussian approximation on the character torus

[Source](Gaussian.lean) · [Axiom record](axioms.txt) · [Parent certificate](../Asymptotic.lean) · [Manuscript](../../mahler-asymptotics.pdf)

[`Cyclovariety.Stein.Normal.total_variation`](Gaussian.lean#L1203) compares $W_k=F_k/\sqrt k$ to $G_k$ for every positive $k$. If $k$ is even, $G_k$ is a standard normal embedded on the real axis. For odd $k$ it is $(N_1+iN_2)/\sqrt 2$ with independent standard normals $N_1,N_2$. For every Borel set $S\subseteq\mathbb C$,

$$
\left|\Pr(W_k\in S)-\Pr(G_k\in S)\right|\le\frac{10620}{\sqrt{\varphi(k)}}.
$$

In particular, [`gaussian_approximation`](Gaussian.lean#L1219) gives the rate in equation (2.2) on all measurable convex sets. The [parent certificate](../) proves the logarithmic consequence (2.3) separately, with a smaller constant for radial sets.

## Argument

Scale the real coordinates to unit variance. Write $X$ for the first coordinate and $Z$ for the second. In the even case put $Z=0$. Divide each embedding derivative from the parent proof by $\sqrt{\varphi(k)}$. Both coordinates then satisfy the eigenfunction identity $\sum_r D_r^2X=-X$, and likewise for $Z$. For the gradients $U=DX$, $V=DZ$ put $M=|U|^2-1$, $Q=U\cdot V$ and $P=|V|^2-1$ for odd conductors, with $P=0$ in the even case.

The vector $H=(1+P)U-QV$ has $H\cdot V=0$ and $H\cdot U=(1+P)(1+M)-Q^2$. Consequently, summing the integrals of the derivatives $D_r(H_r g(X)w(Z))$ eliminates the term containing $w'$. Choose $g$ by the one-dimensional Gaussian Stein equation for a bounded continuous test $h$,

$$
g'(x)-xg(x)=h(x)-\mathbb E h(N_1).
$$

For $|h|\le1$ the [solution](Gaussian.lean#L139) satisfies $|g|\le18$ and $|g'|\le4$. Write

$$
\Delta=(1+P)(1+M)-Q^2,\qquad
B=-PX+QZ+U\cdot DP-V\cdot DQ.
$$

The sum of the derivatives of the components of $H$ is $-X+B$. Integration on the torus now gives the [weighted estimate](Gaussian.lean#L312) for any smooth $w\ge0$,

$$
\left|\mathbb E\left[(h(X)-\mathbb E h(N_1))w(Z)\right]\right|
\le \mathbb E\left[\big(4|\Delta-1|+18|B|\big)w(Z)\right].
$$

A [finite smooth partition of unity](Gaussian.lean#L422) on the compact range of $Z$ extends this to continuous two-variable tests of absolute value at most one. Apply the weighted estimate at the center of each partition element. The weights sum to one, so the right side becomes $\mathbb E[4|\Delta-1|+18|B|]$. Uniform continuity on the compact range and continuity of the Gaussian average let the mesh tend to zero.

### Constants

Set $s=\sqrt{\varphi(k)}$. The [diagonal](Gaussian.lean#L662) and [mixed](Gaussian.lean#L679) terms are linear combinations of centered Fourier sums over signed pairs of roots. Each nonzero frequency has at most two representations for a fixed sign. Parseval gives [second moments](Gaussian.lean#L842) at most $8/s^2$ for each of $M,P,Q$. A directional derivative multiplies a frequency by a number of modulus at most $2/s$. The [squared gradient bounds](Gaussian.lean#L874) are $64/s^2$ for each of $P,Q$.

The [pointwise error bound](Gaussian.lean#L948) is

$$
4|\Delta-1|+18|B|
\le 30\left(
s(M^2+P^2+Q^2+|DP|^2+|DQ|^2)+
\frac{1+X^2+Z^2+|U|^2+|V|^2}{s}
\right).
$$

The mean of $M^2+P^2+Q^2+|DP|^2+|DQ|^2$ is at most $152/s^2$. The numerator in the second term has mean at most $25$ by the [coordinate](Gaussian.lean#L774) and [gradient](Gaussian.lean#L893) bounds. This yields the [one-coordinate comparison](Gaussian.lean#L1060) with error $30(152+25)/s=5310/s$. Treating both coordinates gives the stated constant. Regularity of the two probability measures and Urysohn’s lemma [extend the comparison](Gaussian.lean#L1124) to every Borel set.

## Replay

From this directory run `bash replay.sh`. The script retrieves the Mathlib cache for the [pinned Lean environment](../lakefile.toml) if needed. It builds the parent into a temporary module directory, checks the extension, and compares both axiom transcripts with the committed records.
