"""Verify the scalar bounds and stress-test red dominating stars.

Run python3 -B checks/verify.py from the result directory.
Requires Python 3.10 or later and only the standard library.
"""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import re

# The entry for h is the edge-density threshold for forcing a K_(h+1)
# minor, so twice the entry bounds average degree. The certificates
# themselves are checked in Lean.
FLOORS = (0, 0, 0, 2, 4, 6, 12, 19, 30, 38, 48, 56, 66, 75, 85, 95,
          103, 114, 123, 133, 145, 153, 164, 174, 186, 195, 206, 217,
          228, 238, 248, 259, 270, 280, 290, 299, 312, 321, 332, 342,
          353, 364, 374, 384, 395, 401, 412, 423, 432, 442)


def require(p, detail):
    if not p:
        raise ArithmeticError(detail)


def bound(h):
    return 2*FLOORS[h] if h < 50 else h*h


def test_degrees():
    require(len(FLOORS) == 50, "certificate list length")
    for h in range(3, 50):
        require(2*FLOORS[h] <= h*h, h)
    # The exact exponential lower bound used for the second contraction.
    require((1+F(19, 320))**32 > F(61, 10), "exponential")
    for h in range(50, 5051):
        c = F(h*h, 2)
        r = F(h*h//6) + F(1, 2)
        require((2*c+1)/r <= F(61, 10), h)
        require(c-1 >= r*F(29, 10), h)
        k = h//11
        cost = k + 1 + k//2
        require((h-2)*cost <= h*h//6, h)
        require(h*(k+1) < 11*(k+1)**2 < 8**k, h)
    print("PASS  47 finite thresholds and 5001 quadratic-threshold samples")


def test_split():
    # For a+b below 20 the remaining product b is a single factor.
    count = alternate = 0
    for a in range(4, 16):
        for b in range(4, min(16, a+1)):
            if a+b >= 20:
                continue
            D = bound(a)+bound(b)
            d = 31 if D == 16 else D
            ell = d.bit_length()
            require(D <= 2*d and d < 2**ell, (a, b))
            for H in range(3*a+1, 51):
                count += 1
                q = H*a*b
                if H < 50 and bound(H)+D < q:
                    continue
                alternate += d != D
                require((2*d-D)*q >= 2*d*(3*d+(H+1)*(ell+1)), (a, b, H))
                if H == 50:
                    # Check the slope for the entire unbounded tail.
                    require((2*d-D)*a*b >= 2*d*(ell+1), (a, b))
    require(alternate > 0, "exceptional degree cutoff never reached")
    print(f"PASS  {count} finite comparisons including {alternate} adjusted cutoffs")


def test_wide():
    for a in range(4, 170):
        for b in range(4, 170):
            s = a+b
            if s < 20:
                continue
            d = a*s
            ell = s//2
            require(d < 2**ell, (a, b))
            for H in (3*a+1, 10**100+a):
                require(2*(3*d+(H+1)*(ell+1)) <= H*a*b, (a, b, H))
    print("PASS  wide-product tests at the transition and at very large H")



def test_table():
    here = Path(__file__).resolve().parent
    candidates = [here.parent / "lean" / "full", here.parent, here, Path.cwd()]
    root = next((p for p in candidates if (p/"Numeric.lean").is_file()), None)
    if root is None:
        raise FileNotFoundError("Numeric.lean not found next to checks or in lean/full")
    text = (root/"Numeric.lean").read_text(encoding="utf-8")
    values = re.search(r"def threshold .*?\[([0-9,\s]+)\]", text, flags=re.S)
    require(values is not None, "cannot locate the degree table")
    require(tuple(map(int, values.group(1).split(","))) == FLOORS, "degree table mismatch")
    print("PASS  the 47 nonzero entries in Numeric.lean match the expected thresholds")
    # If the pinned ancillary files have been extracted, compare with
    # the parameters in Wood's smallOK declarations as a second check.
    upstream = root/"KtMinor45"/"SmallData"
    if upstream.is_dir():
        obtained = {}
        for path in upstream.glob("S*.lean"):
            pattern = r"theorem small(\d+) : smallOK (\d+) (\d+) "
            for index, t, density in re.findall(pattern, path.read_text(encoding="utf-8")):
                require(index == t, path)
                obtained[int(t)-1] = int(density)
        if all(h in obtained for h in range(3, 50)):
            require(tuple(obtained[h] for h in range(3, 50)) == FLOORS[3:], "source mismatch")
            print("PASS  source certificate parameters agree for h from 3 through 49")

def stars(missing, D, d, H):
    n = len(missing)
    ell = d.bit_length()
    mass = sum(map(len, missing))
    require(mass < D*n and (2*d-D)*n >= 2*d*(3*d+(H+1)*(ell+1)), "hypotheses")
    free = set(range(n))
    while True:
        x = max(free, key=lambda v: len(missing[v] & free))
        if len(missing[x] & free) <= d:
            break
        free.remove(x)
    require(2*d*(n-len(free)) <= mass, "trim cost")
    removed = n-len(free)
    groups = []
    for _ in range(H+1):
        require(len(free) > 3*d+ell+1, "branch budget")
        x = max(free, key=lambda v: len(missing[v] & free))
        free.remove(x)
        pending = free & missing[x]
        candidates = free-pending
        require(len(candidates) > 2*d and len(pending) <= d, "neighbor count")
        group = {x}
        while pending:
            # Each still undominated vertex is adjacent to at least half the
            # candidate neighbors of x. Averaging gives a neighbor that
            # dominates at least half the pending vertices. Test the
            # eligible choice leaving as many as possible undominated.
            eligible = [(len(pending & missing[z]), len(missing[z]), z)
                        for z in candidates if 2*len(pending & missing[z]) <= len(pending)]
            require(eligible, "no neighbor dominates half the remaining vertices")
            z = max(eligible)[-1]
            require(z not in missing[x] and z not in group, "the vertex must be a new neighbor of the center")
            group.add(z)
            pending.intersection_update(missing[z])
        require(len(group) <= ell+1, "star size")
        free.difference_update(group)
        for v in free:
            require(any(z not in missing[v] for z in group), "not dominating")
        groups.append(group)
    for A, B in combinations(groups, 2):
        require(A.isdisjoint(B) and any(b not in missing[a] for a in A for b in B),
                "not a clique minor")
    return removed


def missing_graph(n, D, mode, rng):
    cap = (D*n-1)//2
    edges = list(combinations(range(n), 2))
    rng.shuffle(edges)
    if mode == "concentrated":
        edges.sort(key=lambda e: e[0])
    elif mode == "cliques":
        edges.sort(key=lambda e: e[0]//(D+1) != e[1]//(D+1))
    elif mode == "split":
        edges.sort(key=lambda e: (e[0] < D) == (e[1] < D))
    out = [set() for _ in range(n)]
    for x, y in edges[:cap]:
        out[x].add(y)
        out[y].add(x)
    return out


if __name__ == "__main__":
    test_table()
    test_degrees()
    test_split()
    test_wide()
    rng = Random(27601)
    tests = cuts = 0
    for H, D, d in ((24,16,31), (25,16,31), (27,16,16), (31,20,20), (33,24,24)):
        # Smallest n satisfying the numerical star budget at this cutoff.
        top = 2*d*(3*d+(H+1)*(1+d.bit_length()))
        n = (top+2*d-D-1)//(2*d-D)
        for mode in ("random", "concentrated", "cliques", "split"):
            graph = missing_graph(n, D, mode, rng)
            cuts += stars(graph, D, d, H)
            tests += 1
    require(cuts > 0, "trim step not exercised")
    # The unadjusted degree cutoff fails the scalar inequalities here.
    q = 24*4*4
    require(2*(3*16+25*6) > q, "failed to catch the incorrect cutoff")
    require(2*31*(3*31+25*6) <= q*(2*31-16), "adjusted cutoff")
    print(f"PASS  {tests} adversarial graphs, {cuts} vertex deletions and one cutoff mutation")
