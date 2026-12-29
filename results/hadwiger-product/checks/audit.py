"""Exhaust the small labelled partitions and covers using exact clique minors."""
from functools import cache
from itertools import combinations, product
from math import prod


def require(condition, label):
    if not condition:
        raise ValueError(label)


@cache
def edges(n):
    return tuple(combinations(range(n), 2))


@cache
def minor(n, mask):
    """On a missing edge, omit either end or contract an edge incident to one.

    In a clique model containing both ends, at least one end belongs to a
    nonsingleton branch set. Connectivity supplies a contraction there.
    """
    pairs = edges(n)
    if mask == (1 << len(pairs))-1:
        return n
    graph = {e for k, e in enumerate(pairs) if mask >> k & 1}
    x, y = next(e for e in pairs if e not in graph)
    answer = 0
    for v in (x, y):
        rest = [z for z in range(n) if z != v]
        adj = {z for z in rest if tuple(sorted((v, z))) in graph}
        for z in [None, *sorted(adj)]:
            new = 0
            for k, (i, j) in enumerate(edges(n-1)):
                a, b = rest[i], rest[j]
                if (a, b) in graph or a == z and b in adj or b == z and a in adj:
                    new |= 1 << k
            answer = max(answer, minor(n-1, new))
            if answer == n-1:
                return answer
    return answer


def branch_search(n, mask):
    """Separate implementation by enumerating disjoint connected subsets."""
    adj = [0]*n
    for k, (x, y) in enumerate(edges(n)):
        if mask >> k & 1:
            adj[x] |= 1 << y
            adj[y] |= 1 << x

    def expand(A):
        B = 0
        for i in range(n):
            if A >> i & 1:
                B |= adj[i]
        return B

    blocks = []
    for A in range(1, 1 << n):
        R = A & -A
        while R != (R | expand(R) & A):
            R |= expand(R) & A
        if R == A:
            blocks.append((A, expand(A)))

    def best(options):
        highest = 0
        for pos, (A, neighbors) in enumerate(options):
            remaining = [(B, reach) for B, reach in options[pos+1:]
                         if not (B & A) and B & neighbors]
            highest = max(highest, 1+best(remaining))
        return highest
    return best(blocks)


def verify_case(n, masks, disjoint=True):
    union = 0
    for mask in masks:
        require(not disjoint or not union & mask, "Repeated edge")
        union |= mask
    require(union == (1 << len(edges(n)))-1, "Omitted edge")
    factors = [minor(n, mask) for mask in masks]
    value = prod(factors)
    require(value >= n, (n, masks, factors))
    if value == n and n >= 2:
        active = [mask for mask in masks if mask]
        if len(active) > 1:
            require(n == 4 and len(active) == 2, "Unexpected equality")
            for mask in active:
                deg = [0]*n
                for k, (x, y) in enumerate(edges(n)):
                    if mask >> k & 1:
                        deg[x] += 1
                        deg[y] += 1
                require(sorted(deg) == [1, 1, 2, 2], "Equality without two paths")
    return value


def run():
    checked = 0
    for n in range(1, 7):
        full = (1 << len(edges(n)))-1
        for mask in range(full+1):
            if n <= 5 or mask % 127 == 0:
                require(minor(n, mask) == branch_search(n, mask), "Minor mismatch")
            verify_case(n, [mask, full ^ mask])
            checked += 1
    for n, r, overlap in [(5, 3, False), (4, 4, False), (4, 3, True)]:
        choices = range(1, 1 << r) if overlap else [1 << j for j in range(r)]
        for labels in product(choices, repeat=len(edges(n))):
            masks = [sum(1 << i for i, v in enumerate(labels) if v >> j & 1)
                     for j in range(r)]
            verify_case(n, masks, not overlap)
            checked += 1
    for masks in ([0, 0], [1, 1], [1, 62 | 1]):
        try:
            verify_case(4, masks)
        except ValueError:
            continue
        raise ValueError("Corrupted partition accepted")
    # Both colors of the 5-cycle decomposition have clique number two.
    # Confusing clique and minor would make the claimed bound false.
    cycle = sum(1 << i for i, (a, b) in enumerate(edges(5)) if b-a in (1, 4))
    complement = (1 << 10)-1-cycle
    require(verify_case(5, [cycle, complement]) == 9, "Cycle contraction failed")
    for mask in [cycle, complement]:
        es = {e for i, e in enumerate(edges(5)) if mask >> i & 1}
        require(all(not set(combinations(T, 2)) <= es for T in combinations(range(5), 3)),
                "Cycle unexpectedly contains a triangle")
    print(f"PASS {checked} labelled partitions and covers, two minor algorithms and mutations")


if __name__ == "__main__":
    run()
