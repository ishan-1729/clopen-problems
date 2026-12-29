# The moment identity in Lean

## Model and symmetries

For a primitive thirtieth root $\zeta$, use the indexing
$$
 (b,i,j)\longmapsto \zeta^{15b+10i+6j},\qquad
 b=0,1,\quad 0\le i<3,\quad 0\le j<5 .
$$
The associated integer step is
$$
 (-1)^b (3e_i-\mathbf 1)\otimes (5 e_j-\mathbf 1).
$$
A word sums to zero in the cyclotomic lattice exactly when the sum of these steps is zero. In one direction, weighting the matrix entries by $\zeta^{10r+6c}$ gives fifteen times the cyclotomic sum. In the other, powers of $\zeta$ reduce uniquely in the basis of degrees zero through seven. The centered integer matrices obey the same reduction. The equivalence with the word count is formalized in `Words30.lean` as `C30.period_roots`.

For an exponent matrix $u$, let $W_n(u)$ be the number of words of length $n$ taking $u$ to zero. Write
$$
 Y_u(z)=\sum_n W_n(u)z^n/n!.
$$
The derivative formula follows by exposing the first step. To prove integration by parts for an additive form $h$, define
$$
 R_u=h(u)Y_u+z\sum_v h(v)Y_{u+v}.
$$
Then $R'_u=\sum_v R_{u+v}$, while $R_u(0)=0$. All coefficients vanish by simultaneous induction on degree. This avoids convergence assumptions and negative formal powers. See `Walk.lean`, in particular `expWalk_deriv`, `expWalk_act` and `residue_zero`.

A row permutation, column permutation or global sign change permutes the steps and preserves zero. The orbit tables use these three transformations. `OrbitRun.lean` checks all 33,930 transitions, each in all 15 coordinates. `OrbitSound.lean` and `OrbitAll.lean` convert these Boolean equalities into exact power series identities.

## Verification of the forty rows

For a row with denominator $640d$, the formal sum checked is
$$
 640d\,z^9 Y'_i-d\sum_{j,k} n_{kij} z^{9-k}Y_j
    -\sum_{(u,k,h)} z^{8-k}R_u.
$$
Here $n_{kij}=640(N_k)_{ij}$ and the final sum runs through that row of `connection.json`. In `IBPData.lean` the stored coefficients are already negated to account for the subtraction. Only the first two rows in the first four columns carry coefficients of $h$. The actual encoded data specify witnesses. Regardless of their source, the verified identities imply that the final sum is zero.

Every remaining term has the form $c z^pY_u$ with $c\in\mathbb Z$. The files `IBPCheck0.lean`, `IBPCheck14.lean` and `IBPCheck26.lean` check rows 0–32. They add integers after confirming the same pair of indices. `IBPFast.lean` shortens the dot product with a move using row and column sums. Its equivalence is proved before use.

Some blocks in rows 33–39 use an additional exact integer calculation. For fixed $p$, encode contributions as $\sum_u c_u B^u$, with $B=2^w$ and indices numbered by nonnegative integers. The test checks both that the encoding vanishes and that the sum of absolute values before collection is strictly smaller than $B$. The first coefficient is divisible by $B$ and has absolute value below $B$, so it is zero. Dividing by $B$ repeats the argument. This is proved for every finite input in `Tape.lean`. Thus no condition on carries, integer precision or signs is assumed.

To limit memory, each block stores the negative of its collected remainder. The sum of a block and this witness is tested for exact zero. Every initial block is a sum of logarithmic derivatives and therefore represents zero. Consequently every accepted remainder also represents zero. Applying the same test to groups of remainders is justified inductively by `PktBlocks.lean`. The largest blocks can also use direct integer accumulation by matching both indices. The file `PktShort.lean` proves that these two procedures assign the same power series to each block. For the last row, `PktSlices.lean` proves that splitting the remainder into three contiguous sections counts every term once. Each section can then be checked independently. This makes the final comparison with the derivative and the matrix row sufficient.

After cancelling $640d$, `CT30.lean` obtains `C30.raw`. The change $U_i=z^{w_i}Y_i$ uses the proved bound $N_{kij}=0$ when $w_j+k>1+w_i$. See `Weight.lean`, `CTScale.lean` and `CTBase.lean`. The resulting statements are `C30.scaled_system`, `C30.initial` and `C30.egf`.

## Independent data check

The standard-library script `audit_data.py` reads `Core30.lean`, `Tables30.lean` and `IBPData.lean` and compares them with `connection.json`. It checks every slot of each permutation witness and reconstructs all forty equations directly with Python integers. It uses no intermediate remainder tables. It also flips one bit at a time in a transition, the initial state, the basis, the differential matrix and the final row, checking that all five corruptions are rejected. Run `python3 -B audit_data.py PATH_TO_LEAN_DIRECTORY`. No Python calculation is needed to establish the Lean theorems.
