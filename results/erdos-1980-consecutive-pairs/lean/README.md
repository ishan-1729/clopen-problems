# How often do two consecutive products have the same prime factors?

[Lean source](Consecutive.lean) · [Recorded axiom output](axioms.txt) · [Manuscript](../erdos-1980-consecutive-pairs.pdf)

[Radical statement](full/Audit.lean) · [Full proof](full/Final.lean) · [Geometry and classification](full/) · [Axiom reports](full/axioms.txt)

The theorem `ConsecutiveProducts.asymptotic` proves $F(X)-T(X)=O(X^{1/5})$ as $X\to+\infty$. It uses the pinned OpenAI formalization of Vojta’s inequality and the geometric libraries from the proof of Erdős problem 931. The arithmetic module `Consecutive.lean` can also be checked independently using Mathlib alone.

## An exact count up to an absolute constant

Let $F(X)$ be the cardinality of `solutions X`. Its membership theorem imposes $1<m<n<X$ for integers $m,n$ and equality of the two sets of prime divisors. Put

$$
T(X)=\frac{4^{1/3}}3 X^{1/3}+\frac{(3/4)^{1/4}}3 X^{1/4}.
$$

* `cubic_family` and `quartic_family` construct both families. The converse congruence tests and `mem_families` identify their union among the solutions by the polynomial equations for integral $t\ge5$. `rational_iff` shows that allowing arbitrary rational parameters, including negative ones, yields exactly the same pairs when $1<m<n$.
* `count_blocks` checks that each family has twelve good parameter classes modulo $36$. The two cutoff estimates and injectivity give separate counting errors at most $17$. `distinct_families` rules out every overlap in this range.
* `families_estimate` gives $|\#\mathrm{families}(X)-T(X)|\le34$. Thus `two_term_lower` proves $F(X)\ge T(X)-34$ for every real $X\ge0$.
* `two_term_reduction` bounds $|F(X)-T(X)-\#\mathrm{exceptions}(X)|$ by $34$. The equivalence in `asymptotic_iff` uses Mathlib’s asymptotic notation at $+\infty$.

## Large common divisors

For a natural number $L$, `controlled L X` consists of solutions admitting a positive common divisor $R$ of both products such that $mn\le LR$. Writing the products as $aR,bR$ gives $0<a<b\le4L^2$. For the associated norm equation, `norm_gap` proves that in a fixed residue class modulo $b(b-a)$, distinct positive values of $2n+1$ grow by a factor greater than two. This covers square and nonsquare $ab$. The proof of `controlled_count` combines the residue class with the binary logarithm to give the explicit bound

$$
\#\mathrm{controlled}(L,X)\le (4L^2+1)^6\bigl(1+\lfloor\log_2(2\lfloor X\rfloor+1)\rfloor\bigr)\qquad(X\ge0).
$$

For any fixed $C\ge0$, let $L=\lfloor CX^{1/500}\rfloor+1$. The theorem `controlled_error` proves that all solutions passing the large-divisor test above contribute $O_C(X^{1/5})$. The set `residual C X` consists of solutions outside the two families that fail this test. The final reduction `residual_iff` is

$$
F(X)-T(X)=O(X^{1/5})\quad\Longleftrightarrow\quad
\#\mathrm{residual}(C,X)=O(X^{1/5}).
$$

The [geometric extension](full/) applies the proved truncated Vojta inequality, confines this residual count to one fixed proper closed subset and covers the remaining pairs, up to a finite set, by a fixed finite collection of genus-zero parametrizations. The subsequent proofs bound each curve outside the two main families and classify the two possible small-degree parametrizations. The [last step](full/Final.lean) applies both classifications, discharging every premise in the reduction.

## Replay

From the repository root with the [pinned Lean 4.34.1 environment](lakefile.toml), run

```sh
bash results/erdos-1980-consecutive-pairs/lean/full/replay.sh
```

The script checks the pinned dependency, compiles the modules and compares the recorded reports for both the arithmetic and the full proof. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

## Independent finite checks

From this entry’s directory, run the two scripts with Python 3. They use only the standard library.

```sh
python3 -B checks/verify_count.py
python3 -B checks/audit_count.py
```

The [count check](../checks/verify_count.py) enumerates all 508 pairs with $n\le100000$ by a radical sieve. It verifies both families and the lower bound at 1,224 rational cutoffs including values on either side of every change in the counting function. The [adversarial check](../checks/audit_count.py) tests rational parameters, both signs, nonprimitive norm solutions, square discriminants and the smallest admissible height multiplier in a finite range. These tests supplement the general Lean proofs.
