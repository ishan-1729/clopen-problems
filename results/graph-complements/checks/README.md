# Finite verification of the graph and matrix arguments

Run both programs with Python 3.10 or later. They require only the standard library and use integer and rational arithmetic.

~~~sh
python3 -B verify.py
python3 -B audit.py
~~~

## Author checks

[verify.py](verify.py) tests both connected graphs in 6,588 instances of the four-vertex path construction. It enumerates every symmetric binary label table on up to four labels, including its diagonal, at six tail sizes. It checks complements edge by edge and computes reachability independently for each color. It also checks all label-removal sets for up to nine labels at a range of unbalanced sizes.

The rectangle tests enumerate colorings of disjoint cells including empty cells. A separate seeded search finds a graph on fifteen labels in which every two disjoint four-sets have both edge colors between them. The program checks the thinning and spare-neighbor conclusions in that singleton case.

The matrix tests cover principal cuts of graph Laplacians, exact Strong Arnold linear systems with and without nonzero solutions, and two doubled hypercubes. Each hypercube root has a strongly tied leaf. The root form is the identity minus the adjacency matrix divided by the dimension minus two. The parity characters verify its spectrum. The checks cover actual nullity, normalization, row and block identities, oscillation, a kernel witness with a coordinate constraint, and positive diagonal scaling.

## Independent audit

[audit.py](audit.py) uses principal determinants instead of the author's elimination routine. It enumerates all 16,384 symmetric four-by-four matrices with off-diagonal entries in {-1,0} and diagonal entries in {-1,0,1,2}. The coefficients of det(tI+M) are sums of principal minors. Its roots are all real, so the number of sign changes after zeros are removed equals the number of negative eigenvalues. For the 9,200 matrices of index at most one, the program tests rank loss for every principal cut, adjacency between disjoint negative supports and strict positivity after adding an outside neighbor. For the last check, a positive semidefinite matrix is a Gram matrix. Removing a column lowers its rank precisely when that coordinate vanishes in every kernel vector.

A separate rational enumeration generates adverse edges on three vertices and checks that dyadic truncation followed by a one-coordinate perturbation produces a short negative vector. Negative controls illustrate why repeated cells, a missing extra neighbor, mixed signs, two negative directions or a lone universal connector can invalidate individual arguments.

These finite experiments exercise the hypotheses and calculations. The general dimension bounds and eventual existence statements require the mathematical proof.
