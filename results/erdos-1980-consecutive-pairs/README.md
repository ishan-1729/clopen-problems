# Consecutive products with the same prime factors

[Clopen Problems](../../README.md) · [Catalogue](../../CONTENTS.md#cp-011) · [Ledger](../../LEDGER.md#cp-011)

**CP-011** · Lean proof · v1 · 30 December 2026

[Manuscript (PDF)](erdos-1980-consecutive-pairs.pdf) · [LaTeX](paper/erdos-1980-consecutive-pairs.tex) · [Lean proofs and scope](lean/) · [Finite checks](checks/)

[Zhang](https://ryzfsu.github.io/html/equal-radicals-consecutive-products/) obtained the cubic family and [an upper bound](https://rz.edu.pl/html/equal-radicals-power-saving-two-thirds/). In [Theorem 1.1](https://doi.org/10.5281/zenodo.25436083), Jingzhi Chen obtained $F(X)=(4X)^{1/3}/3+O(X^{1/4})$ under the truncated Vojta inequality. This paper determines the coefficient of $X^{1/4}$ and reduces the error to $O(X^{1/5})$.

**Lean coverage.** Lean proves the unconditional lower bound given by the two displayed main terms minus $34$ for every real $X\ge0$. It counts both rationally parametrized families with bounded error and proves an $O_C(X^{1/5})$ upper bound for pairs with a common divisor $R$ of the two products satisfying $mn\le (\lfloor CX^{1/500}\rfloor+1)R$, for each fixed $C\ge0$. The [geometric Lean proof](lean/full/) applies Vojta’s inequality and reduces the remaining count to a fixed finite collection of genus-zero parametrizations. The proof then bounds all remaining curves and classifies the two main families. The [final Lean theorem](lean/full/Final.lean) proves the two-sided asymptotic with no outstanding hypotheses.

[Erdős asked in 1980, p. 392](https://users.renyi.hu/~p_erdos/1980-11.pdf#page=2) for an estimate of

$$
F(X)=\#\{(m,n)\in\mathbb Z^2:1<m<n<X,\quad
\operatorname{rad}(m(m+1))=\operatorname{rad}(n(n+1))\},
$$

where $\operatorname{rad}(a)$ is the product of the distinct prime divisors of $a$.

**Theorem.** Using Theorem A of [OpenAI, *Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), we obtain

$$
\boxed{\displaystyle F(X)=\frac{4^{1/3}}{3}X^{1/3}
+\frac{(3/4)^{1/4}}{3}X^{1/4}+O(X^{1/5}).}
$$

The two main terms come from the following families, with $t$ a sufficiently large positive integer. The first family is due to [Ruiyi Zhang, §3](https://ryzfsu.github.io/html/equal-radicals-consecutive-products/).

| $m$ | $n$ | Conditions on $t$ |
|---|---|---|
| $(t^2-4)/3$ | $(t^3-3t-2)/4$ | $4\nmid t$ and $t\equiv\pm1,\pm2\pmod 9$ |
| $(2t^3-3t-1)/2$ | $4(t^2-1)^2/3-1$ | $t\equiv\pm1\pmod 6$ |

We first bound the contribution away from a finite union of curves. On those curves, the equality of prime supports forces a restriction on the fibres over two values. Only two polynomial degree pairs survive at the scale of the main terms.

## 1. A surface estimate and a norm equation

Here is the special case of Theorem A used throughout. Let $Y/\mathbb Q$ be smooth, integral and projective, with a reduced geometric normal crossings divisor $D$ such that $K_Y+D$ is ample. Take this same bundle for the error term. For rational $0<\delta<1$ and a fixed finite set of primes $S$, outside a proper closed set containing $D$ the rational points satisfy

$$
(1-\delta)h_{K_Y+D}(P)\le N^{(1)}_S(D,P)+O(1).
$$

The height is logarithmic. With a fixed projective model and the bad primes included in $S$, each $p\notin S$ at which $P$ reduces into $D$ contributes $\log p$ **once**, even if several components meet there.

Take $Y=\mathbb P^1\times\mathbb P^1$ and mark $0,-1,\infty$ on each factor. The six fibres form a simple normal crossings divisor with $K_Y+D=\mathcal O(1,1)$. For a pair counted by $F(X)$ the truncated count is at most $\log R+O(1)$, where $R$ is the common radical. Thus outside the exceptional set,

$$
(1-\delta)\log(mn)\le\log R+O_\delta(1).
$$

Write $m(m+1)=aR$ and $n(n+1)=bR$, with $1\le a<b$. Since $R\le 2m^2$, we get

$$
\frac{n}{m}\ll_\delta(mn)^\delta,\qquad
b\ll_\delta\frac{n}{m}(mn)^\delta\ll_\delta X^{4\delta}.
$$

Fix $a,b$. Eliminating $R$ gives

$$
U^2-abV^2=M,\qquad U=b(2m+1),\quad V=2n+1,\quad M=b(b-a)>0.
$$

If $ab$ is a square, factoring the left side gives at most $M$ positive solutions. Otherwise split the solutions into at most $M^2$ residue classes of $(U,V)$ modulo $M$. In one class put $\alpha_i=U_i+V_i\sqrt{ab}$. Then

$$
\frac{\alpha_1}{\alpha_2}=\frac{\alpha_1\overline{\alpha_2}}{M}
\in\mathbb Z[\sqrt{ab}],
$$

since the numerator is congruent to $\alpha_2\overline{\alpha_2}=M$ modulo $M$. This quotient has norm one. If it exceeds one, its half-trace is an integer at least two, so it is at least $2+\sqrt3$. The range $1<\alpha_i\ll bX$ therefore allows $O(\log(2bX))$ solutions per class.

Summing over $a<b\le B$ costs $O(B^6\log(2BX))$ since $M<b^2$. With $\delta=1/1000$ and $B\ll X^{4\delta}$, the contribution off the exceptional set is $O(X^{24\delta}\log(2X))=o(X^{1/5})$.

## 2. Which curves can contribute?

Discard finitely many isolated points, singularities and intersections of distinct geometric components. A rational point on a component not defined over $\mathbb Q$ also lies on a distinct conjugate, so these components are covered by the intersections. If one coordinate is constant, the other consecutive product is supported on a fixed finite set of primes. Apply §1 on $\mathbb P^1$ with $0,-1,\infty$ marked and those primes excluded. The height is bounded outside a finite set, giving finitely many pairs.

On the smooth projective normalization $C$ of a remaining component put $f=2m+1$ and $g=2n+1$. Both are nonconstant. Following the marked point argument of [Sunay Venkat, §§3.1 and 6.4](https://hexagonmath.org/pdf/2611.00599v1#page=5), let $D_C$ consist of all poles of either function and the symmetric difference

$$
f^{-1}(\{-1,1\})\ \triangle\ g^{-1}(\{-1,1\}).
$$

This reduced divisor is defined over $\mathbb Q$. Outside finitely many primes, reduction commutes with both maps to $\mathbb P^1$ and the distinct points in the two inverse sets and pole sets stay distinct. Indeed one can split the points over a finite extension, extend the two maps and the marked sections by clearing denominators, and exclude primes where sections meet. Exclude 2 as well. Integrality rules out reduction to a pole. Reduction to an unmatched point would make exactly one of $f^2-1=4m(m+1)$ and $g^2-1=4n(n+1)$ vanish modulo the prime.

Thus the truncated count for $D_C$ vanishes outside a fixed set of primes. If $2\,\mathrm{genus}(C)-2+\deg D_C>0$, then $K_C+D_C$ is ample. The curve inequality of §1 with $\delta=1/2$ bounds the height outside a finite set, so Northcott’s theorem gives only finitely many points. There is at least one pole. Hence an infinite contribution requires genus zero with at most two geometric points marked. Since we need a rational point, we may identify $C$ with $\mathbb P^1$ over $\mathbb Q$.

**Two poles.** Over $\mathbb Q$ or a quadratic field $L$ splitting the poles, send them to $0,\infty$. Both functions are Laurent polynomials in the resulting parameter $t$. At any finite place of $L$, if the valuation of $t$ is sufficiently negative, the highest term of a function with a pole at infinity dominates and has negative valuation. The lowest term of a function with a pole at zero gives the opposite bound. Outside the primes of the nonzero coefficients, the two bounds force valuation zero. Thus the fractional ideal of $t$ lies in a fixed finite list. Also $h(f(t))=(\deg f)h(t)+O(1)$ gives $h(t)=O(\log(2X))$. For each ideal, its generators differ by units. By Dirichlet’s unit theorem the rank is at most one, so the height bound gives $O(\log(2X))$ possibilities.

**One pole.** Put this rational pole at infinity. Now $f,g\in\mathbb Q[t]$, and the rational-root theorem applied to $f(t)=2m+1$ after clearing fixed denominators bounds the denominator of $t$. If there is an unmatched finite point, it is unique and rational. Translate it to zero. Avoidance on reduction forces the numerator of $t$ to be supported on finitely many fixed primes. The height bound then gives $O((\log(2X))^c)$ possibilities for a fixed $c$.

It remains to treat polynomials with identical inverse sets. Write $d=\deg f$, $e=\deg g$. Since $1<f(t)<g(t)$, the case $d>e$ permits only bounded parameters. For $d\le e$, growth of $g$ and the denominator bound give $O(X^{1/e})$ parameters per curve. We need only $e\le4$.

## 3. Classifying the small degrees

Over $\mathbb C$ let $E=f^{-1}(\{-1,1\})=g^{-1}(\{-1,1\})$ and $N=\#E$. The two fibres of $g$ have total multiplicity $2e$, and their excess multiplicity is at most $\deg g'=e-1$. Consequently

$$
e+1\le N\le 2d.
$$

Consider the mean of $f(t)$ over the roots of $g(t)=y$, counted with multiplicity, as in [Venkat, §4.8](https://hexagonmath.org/pdf/2611.00599v1#page=13). For $d<e$ this mean is constant by Newton’s identities, since only the constant coefficient of $g(t)-y$ varies. For $d=e$, subtract the leading coefficient ratio times $g$ from $f$ to see that the mean is affine with that ratio as slope.

When $d=e$ the reverse mean has reciprocal slope. Both means map $[-1,1]$ into itself because at each endpoint they average signs. Thus both slopes have absolute value one and the endpoints map to endpoints. Each average at an endpoint consists of a single sign, so $f=\pm g$ with a fixed sign on $E$. Since $N>e$ this holds identically, contradicting $1<f<g$.

Hence $(d,e)$ is $(2,3)$ or $(3,4)$. In either case constancy of the mean says that each $f$-sign has the same total multiplicity in the two $g$-fibres.

### A quadratic and a cubic

Here $N=4$. The four points are symmetric about the critical point of $f$, which is outside $E$. All finite critical points of $g$ lie in $E$. A triple root in one fibre would be the centroid of $E$, since the three roots of the opposite fibre would average to that triple root. This is impossible. Thus $g$ has two simple critical points with opposite critical values. Placing the critical points at $\pm1$ and integrating the derivative gives, after orienting $t$,

$$
g=(t^3-3t)/2,\qquad E=\{-2,-1,1,2\},\qquad f=\pm(2t^2-5)/3.
$$

Indeed $f$ is even and takes opposite signs at 1 and 2. The new parameter is rational over the original line. The original cubic has rational centre, given by the zero of its second derivative, and its linear coefficient after centring is $-3/2$ times the scale of the change of variable. Positivity for large parameters selects the plus sign for $f$ and positive $t$.

### A cubic and a quartic with five points

Here all finite critical points of $g$ lie in $E$. One $f$-fibre has two distinct points, forming a set $A$, and the other has three. By the mean identity, $A$ has one point over each $g$-sign with equal local degree $r$. The remaining three points have total multiplicity $8-2r\ge3$, so $r=1$ or $2$. The sums of the roots in the two $f$-fibres, counted with multiplicity, must coincide by the quadratic coefficient of $f$.

If $r=2$, the remaining multiplicities over the two $g$-signs are $2$ and $1+1$. Place the two double roots of the first fibre at $\pm1$. The third critical point is then 0, so up to sign $g=2(t^2-1)^2-1$. Reflecting $t$ if necessary gives $A=\{0,1\}$. The three other points $-1,\pm\sqrt2$ sum to $-1$, whereas the weighted sum on $A$ is positive.

If $r=1$, the remaining multiplicities are $3$ and $2+1$. Place the triple point at 0 and its simple companion at 1. The other critical point is $3/4$, so up to sign $g=1+(512/27)t^3(t-1)$. The other two simple points are the nonreal conjugate roots of $t^2+t/2+3/16$. One belongs to $A$ with 1, the other to the complement with $0,3/4$. The two weighted sums have opposite imaginary parts. This excludes $N=5$.

### A cubic and a quartic with six points

Now $f^2-1$ is squarefree, so $g^2-1=h(f^2-1)$ for a quadratic $h$ with both roots in $E$. If $h=L^2$ with $L$ linear, then $(g-Lf)(g+Lf)=1-h$, impossible since one factor has degree four and the product has degree two. Place the distinct roots of $h$ at $\pm1$. Both are double points of the $g$-fibres.

If the values of $g$ there are opposite, interpolation of $g,g'$ gives, up to sign,

$$
g=(3t-t^3)/2+A(t^2-1)^2,\qquad A\ne0.
$$

Since $h$ is proportional to $t^2-1$, some constant translate of $H=(g^2-1)/(t^2-1)$ must be a square. Matching degrees six through three forces the square root with leading coefficient $A$ to be $U=At^3-t^2/2-3At/2+5/4$. But

$$
16(H-U^2)=12A^2t^2-16A^2+12At-9
$$

is nonconstant.

If the values agree, up to sign $g=1+A(t^2-1)^2$. Then $f^2$ is even and the cubic $f$ is odd. Writing $s=t^2$ gives

$$
f^2=1+B(s-1)(2+A(s-1)^2),\qquad AB\ne0.
$$

As a polynomial in $s$ the right side has roots $0,b,b$ counted with multiplicity. Their sum is 3, so $b=3/2$. The value at 1 fixes the scale, giving $f^2=s(2s-3)^2$ and $A=-8/3$. Orient $t$ so that $f=2t^3-3t$. The centre and linear coefficient of this cubic again show that the change of variable is rational. For large parameters positivity requires $t>0$ and $g=8(t^2-1)^2/3-1$.

## 4. Counting the two families

**Cubic family.** Since $t^2=3m+4$ and $t$ is rational, $t$ is integral. The formulas for $m,n$ give integrality exactly when $3\nmid t$ and $4\nmid t$. We have

$$
m(m+1)=\frac{(t^2-4)(t^2-1)}9,\qquad
n(n+1)=\frac{(t^2-4)(t^2-1)^2}{16}.
$$

Both products are even. At 3 both factors $t^2-4,t^2-1$ vanish modulo 3, so the second product is divisible by 3. The first is divisible by 3 precisely when one factor vanishes modulo 9, equivalently $t\equiv\pm1,\pm2\pmod 9$. All other primes agree directly. This leaves 12 classes modulo 36.

**Quartic family.** The equation $2t^3-3t=2m+1$ bounds the denominator of $t$ by 2. An odd numerator over 2 would leave $2t^3-3t$ nonintegral. For integral $t$ the conditions are exactly that $t$ be odd and prime to 3. Put $u=t^2-1$. Then

$$
m(m+1)=\frac{u(4u^2-3)}4,\qquad
n(n+1)=\frac{4u^2(4u^2-3)}9.
$$

Both are even. Since $3\mid u$ we have $v_3(4u^2-3)=1$, so both products are multiples of 3. Again the other primes agree directly. This leaves two classes modulo 6.

In both families all sufficiently large admissible positive parameters give $1<m<n$, and $n$ is eventually strictly increasing. The condition $n<X$ cuts off the two parameter ranges at $(4X)^{1/3}+O(1)$ and $(3X/4)^{1/4}+O(1)$, respectively. Each set of parameters has density $1/3$ with bounded counting error. The images overlap only finitely often because $m\asymp n^{2/3}$ in the first and $m\asymp n^{3/4}$ in the second. Sections 1–3 bound the number of remaining pairs by $O(X^{1/5})$, proving the theorem.

## Manuscript and proof files

[Final theorem](lean/full/Audit.lean#L46) · [Axiom report](lean/full/axioms.txt) · [Replay instructions](lean/)

To reproduce the PDF with TeX Live, run these commands from this directory.

~~~sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/erdos-1980-consecutive-pairs.tex
done
cmp "$out/erdos-1980-consecutive-pairs.pdf" erdos-1980-consecutive-pairs.pdf
~~~
