"""Search for counterexamples to the disjointness and norm-coding arguments."""

from fractions import Fraction
from math import gcd, isqrt


def rational_branches():
    found = set()
    for den in range(1, 17):
        for num in range(-500, 501):
            t = Fraction(num, den)
            images = (
                ((t*t - 4)/3, (t**3 - 3*t - 2)/4),
                ((2*t**3 - 3*t - 1)/2, 4*(t*t - 1)**2/3 - 1),
            )
            for m, n in images:
                if m.denominator == n.denominator == 1 and 1 < m < n:
                    assert t.denominator == 1 and t >= 5
                    found.add((t, m, n))
    assert len(found) == len({(m, n) for _, m, n in found})
    return len(found)


def norm_gaps():
    # Include square discriminants, positive nonprimitive solutions and M=1.
    seen_square = seen_nonprimitive = False
    hits = 0
    for d in range(1, 65):
        for modulus in range(1, 70):
            last = {}
            for v in range(1, 600):
                s = d*v*v + modulus
                u = isqrt(s)
                if u*u == s:
                    seen_square |= isqrt(d)**2 == d
                    seen_nonprimitive |= gcd(u, v) > 1
                    key = u % modulus, v % modulus
                    if key in last:
                        hits += 1
                        assert 2 * last[key] < v
                    last[key] = v
    assert seen_square and seen_nonprimitive and hits
    return hits


def height_bound():
    # Check the smallest possible integer L with R the gcd of the products.
    # No common-support hypothesis is needed for this implication.
    for n in range(3, 800):
        for m in range(2, n):
            r = gcd(m * (m+1), n * (n+1))
            ell = (m*n + r-1) // r
            assert n * (n+1) // r <= 4 * ell**2


if __name__ == "__main__":
    pairs, gaps = rational_branches(), norm_gaps()
    height_bound()
    print(f"PASS: {pairs} integral images, {gaps} same-class norm gaps, height test through n=799")
