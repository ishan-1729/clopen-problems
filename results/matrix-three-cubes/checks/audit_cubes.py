"""Test the two-cube obstruction over nonmaximal quadratic orders.

Enumerate all matrix residues modulo three. For a fixed residue, changing
the lift alters the trace of its cube by a multiple of nine. Compute that
trace by direct multiplication modulo nine, without the trace formula.
"""

from itertools import product


def test(d):
    def add(a, b):
        return (a[0]+b[0], a[1]+b[1])

    def mul(a, b):
        return (a[0]*b[0]+d*a[1]*b[1], a[0]*b[1]+a[1]*b[0])

    def matmul(a, b):
        return tuple(add(mul(a[2*i], b[j]), mul(a[2*i+1], b[2+j]))
                     for i, j in product(range(2), repeat=2))

    def reduce(a, n):
        return tuple(x % n for x in a)

    def record(a):
        c = matmul(matmul(a, a), a)
        return tuple(reduce(x, 3) for x in c), reduce(add(c[0], c[3]), 9)

    records = set()
    for a in product(product(range(3), repeat=2), repeat=4):
        v = record(a)
        records.add(v)
        # Perturbing each coordinate by three probes sensitivity to carries.
        for i in range(8):
            perturbed = list(a)
            perturbed[i//2] = add(a[i//2], (0, 3) if i % 2 else (3, 0))
            assert record(perturbed) == v

    # The target diag(3,0) is a difference of cubes iff it is a sum of two.
    found = any((x, ((tr[0]-3) % 9, tr[1])) in records for x, tr in records)
    # In the ramified control case, some residue classes have ambiguous
    # traces in the radical direction. No conclusion is drawn there.
    if d % 3:
        assert len(records) == len({x for x, _ in records})
        assert not found
    else:
        assert len(records) > len({x for x, _ in records})
    print(f"Z[sqrt({d})], disc={4*d}: {len(records)} matrix and trace records.")


if __name__ == "__main__":
    for radicand in (8, 28, 12):
        test(radicand)
