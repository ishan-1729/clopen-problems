"""Finite regression checks for the exact counts. No floating-point computations."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def root_floor(x, degree):
    """Floor of a nonnegative rational number raised to 1/degree."""
    lo, hi = 0, 1
    while hi**degree <= x:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree <= x:
            lo = mid
        else:
            hi = mid
    return lo


def family_pairs(nmax):
    cubic, quartic = [], []
    for t in range(5, root_floor(4 * nmax, 3) + 4):
        if t % 4 and t * t % 9 in (1, 4):
            a, b = t * t - 4, t**3 - 3 * t - 2
            assert a % 3 == b % 4 == 0
            cubic.append((a // 3, b // 4))
        if t % 6 in (1, 5):
            a, b = 2 * t**3 - 3 * t - 1, 4 * (t * t - 1) ** 2
            assert a % 2 == b % 3 == 0
            quartic.append((a // 2, b // 3 - 1))
    for pairs in (cubic, quartic):
        assert all(1 < m < n for m, n in pairs)
        assert all(x[1] < y[1] for x, y in zip(pairs, pairs[1:]))
    assert set(cubic).isdisjoint(quartic)
    return [[pair for pair in family if pair[1] <= nmax] for family in (cubic, quartic)]


def solutions(nmax):
    radicals = [1] * (nmax + 2)
    for p in range(2, nmax + 2):
        if radicals[p] == 1:
            for j in range(p, nmax + 2, p):
                radicals[j] *= p
    groups = defaultdict(list)
    for j in range(2, nmax + 1):
        groups[radicals[j] * radicals[j + 1]].append(j)
    return {z for g in groups.values() for z in combinations(g, 2)}


def run():
    limit = 100_000
    cubic, quartic = family_pairs(limit)
    all_pairs = solutions(limit)
    assert set(cubic + quartic) <= all_pairs
    c, q = ([n for _, n in family] for family in (cubic, quartic))
    full = sorted(n for _, n in all_pairs)
    cutoffs = {Fraction(x) for x in (0, 1, 2, 10, 1000, limit)}
    for _, n in all_pairs:
        for sign in (-1, 0, 1):
            cutoffs.add(Fraction(n) + Fraction(sign, 10**6))
    for x in cutoffs:
        count3, count4 = bisect_left(c, x), bisect_left(q, x)
        nc = root_floor(4 * x, 3)
        nq = root_floor(3 * x / 4, 4)
        # The exact real roots belong to [floor, floor+1).
        for count, floor in [(count3, nc), (count4, nq)]:
            assert floor + 1 - 51 <= 3 * count <= floor + 51
        assert 3 * bisect_left(full, x) >= nc + nq + 2 - 102
    print(f"PASS: {len(all_pairs)} solutions through n={limit}, "
          f"{len(cubic)} cubic, {len(quartic)} quartic, {len(cutoffs)} strict real cutoffs")


if __name__ == "__main__":
    run()
