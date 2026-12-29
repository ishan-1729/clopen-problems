# Lean verification for Mahler asymptotics for all conductors

[Source](Asymptotic.lean) · [Recorded axiom output](axioms.txt) · [Manuscript](../mahler-asymptotics.pdf) · [Apache 2.0 license](../../cyclotomic-license.txt)

## Unconditional results

* `Cyclovariety.Elementary.torus_intersection` proves §10(iii) for every positive conductor with $x_0=-1$. The proof selects an integral direction along which the Laurent sum is real, averages over roots of unity and applies the intermediate value theorem.
* `Cyclovariety.HaarMoments.conjecture_9_2_1_pointwise` proves the two-sided logarithmic estimate for every odd $n>1$ and $k$ the least positive integer with $kn+1$ prime. This proves the weaker Conjecture 9.2.1 in full. `conductor_lower` and `conductor_upper_sharp` give the general bound $\log k/6\le m(C_k)\le\log(1+k)/2$ for $k\ge2$.
* The polynomial uses the integral power basis for $\mathbb Z[\zeta_k]$. `logMahler` integrates its logarithm in the extra variable and the character variables. `logMahler_eq_haar` applies Jensen’s formula including the case of a root on the circle. `mixed_moment`, `second_moment` and `fourth_moment` evaluate Haar integrals using the actual roots of unity. `mean_zero`, `second_harmonic` and `covariance` identify the full real covariance matrix, including the vanishing off-diagonal entry.
* In `Cyclovariety.LogTransfer`, `signed_covariance_bound` gives the $32kM$ mean-square bound for any expansion of at most $4kM$ signed-pair terms satisfying the stated frequency and coefficient conditions. It uses the two-circle argument, multiplicity at most eight and orthogonality. The identification of the conditional covariance with such an expansion is part of the written argument.
* `log_gamma_half` and `log_gamma_one` follow from the derivative of the Euler gamma integral. `radius_mean` gives the two constants and `clip_limit` proves convergence under logarithmic truncation. The stronger `truncation_bound` gives an explicit loss of at most $9/\sqrt k$ for $k\ge1$.

## All-conductor Mahler asymptotics, §10(vi)

[`Cyclovariety.Stein.effective`](Asymptotic.lean#L3740) proves, for every $k\ge1$,

$$
\left|m(C_k)-\tfrac12\log k-c_k^*\right|
\le \frac{40\log k}{\sqrt{\varphi(k)}} + \frac9{\sqrt{k}},
\qquad
c_k^*=
\begin{cases}
-\gamma/2 & (k\text{ odd}),\\
-(\gamma+\log 2)/2 & (k\text{ even}).
\end{cases}
$$

Here $\gamma$ is Euler’s constant. The theorem [`quantitative`](Asymptotic.lean#L3756) gives the manuscript’s error term in (2.3), with an explicit constant. The theorem [`asymptotic`](Asymptotic.lean#L3763) proves convergence to zero of the signed error through **all** conductors. These three theorems require no distribution hypothesis.

### Proof of the radial estimate

The formal proof uses the gamma Stein equation directly. Write $d=\varphi(k)$, set $c=1$ for odd $k$ and $c=2$ for even $k$, and let $Y=|F_k|^2/(ck)$. Its reference distribution is gamma with shape $a=1/c$ and rate one. The theorem [`radial_discrepancy`](Asymptotic.lean#L3728) bounds the discrepancy of every positive radial tail by $40/\sqrt d$.

1. Each embedding of the cyclotomic lattice gives two real directions, its real and imaginary parts. Write $w_{rj}$ for the resulting weights on the roots, $z_j$ for their characters, and $A_r=\sum_j w_{rj}z_j$. Along the corresponding torus translation the derivative of $F_k$ is $iA_r$. The squared entries of the Gram matrix of the weight columns sum to at most $k^2d$ by finite Fourier orthogonality.
2. The centered forms $R=\sum_r |A_r|^2-kd$ and $S=\sum_r A_r^2+(c-1)kd$ each have mean absolute value at most $2k\sqrt d$. Indeed each nonzero sum or difference of two roots has at most two ordered representations for each fixed sign. The bound follows by Parseval and the Gram estimate.
3. Center a continuous one-sided approximation to a tail indicator under the reference law, obtaining $f$ with $|f|\le1$. Integrating $yg'(y)+(a-y)g(y)=f(y)$ gives a continuous solution with $|g|\le6$ and $|V|\le7$, where $V=yg'$. The ramps are flat near zero, and $V$ extends continuously by $V(0)=0$.
4. Differentiate $A_r\overline{F_k}g(Y)$, integrate using Haar invariance and sum over the directions. Combining [`stein_eq`](Asymptotic.lean#L3610) with [`total_zero`](Asymptotic.lean#L3573) gives

$$
ckd\,\mathbb E f(Y)
= \mathbb E\left[-R\big(g(Y)+V(Y)\big)+S\frac{\overline{F_k}}{F_k}V(Y)\right],
$$

where the final product is zero at $F_k=0$. The even case uses $F_k=\overline{F_k}$. The [two mean bounds](Asymptotic.lean#L3238) now give $|\mathbb E f(Y)|\le40/\sqrt d$. Dominated convergence recovers radial tails with their endpoints included.

The theorem [`gap_integral`](Asymptotic.lean#L2102) integrates the discrepancy over the finite logarithmic window. The remaining error comes from `truncation_bound`. Finally $k\le\varphi(k)3^{2\omega(k)}$ transfers the radial estimate to the error term of (2.3).

### Scope of the distribution comparison

The main proof establishes the radial estimate required for (2.3). The [Gaussian extension](gaussian/) proves (2.2) for all Borel sets. Its bound is $10620/\sqrt{\varphi(k)}$. It has a [separate replay script](gaussian/replay.sh) and [axiom transcript](gaussian/axioms.txt). The auxiliary theorem `quantitative_of_fibers` gives a second route from the conditional phase and covariance assumptions in `FiberEstimate`. The unconditional theorems above use neither that hypothesis nor a Berry–Esseen theorem.

## Replay

Use the [pinned environment](lakefile.toml) with Lean 4.34.1. The script retrieves the Mathlib cache if needed. From the repository root run

```sh
bash results/mahler-asymptotics/lean/replay.sh
```

The `#print axioms` output for the listed declarations uses only `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of a theorem remain hypotheses. The [replay program](replay.sh) compares the output to the record.
