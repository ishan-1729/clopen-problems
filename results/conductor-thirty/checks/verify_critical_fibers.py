#!/usr/bin/env python3
"""Exact polynomial certificates for the ordinary double points at conductor 30."""
if not __debug__:
    raise SystemExit("Replay requires assertions. Disable Python optimization.")

import hashlib
import json
from pathlib import Path


def trim(a: list[int]) -> list[int]:
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def bareiss_det(M: list[list[int]]) -> int:
    M = [row[:] for row in M]
    n, sign, prev = len(M), 1, 1
    for i in range(n-1):
        if M[i][i] == 0:
            for r in range(i+1, n):
                if M[r][i]:
                    M[i], M[r] = M[r], M[i]
                    sign = -sign
                    break
            else:
                return 0
        for r in range(i+1, n):
            for c in range(i+1, n):
                M[r][c] = (M[r][c]*M[i][i]-M[r][i]*M[i][c])//prev
        prev = M[i][i]
    return sign*M[n-1][n-1]


def add(*polynomials):
    size = max(map(len, polynomials))
    return trim([sum(p[j] for p in polynomials if j < len(p)) for j in range(size)])


def scale(poly, c):
    return trim([c*x for x in poly])


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return trim(result)


def remainder(poly, monic):
    result = list(poly)
    assert monic[-1] == 1
    while len(result) >= len(monic):
        shift = len(result) - len(monic)
        result = add(result, [0]*shift + scale(monic, -result[-1]))
    return result


def differentiate(poly):
    return [j*c for j, c in enumerate(poly) if j]


def evaluate(poly, x):
    result = 0
    for c in reversed(poly):
        result = result*x + c
    return result


def norm(poly, monic):
    # Multiplication by poly on Z[x]/(monic), using the power basis.
    degree = len(monic) - 1
    rows = []
    for j in range(degree):
        row = remainder([0]*j + poly, monic)
        rows.append(row + [0]*(degree-len(row)))
    return bareiss_det(rows)


def verify():
    d = [[2], [0, 1]]
    while len(d) <= 8:
        d.append(add([0] + d[-1], scale(d[-2], -1)))
    poly = add(scale(d[1], 8), scale(d[4], 2), scale(d[2], 4), d[8])
    quartic = [-1, 5, -2, -2, 1]
    critical = [2705, 2147, -180, -12, 1]
    derivative = scale(multiply(multiply([1, 1], [-1, 1, 1]), quartic), 8)
    assert differentiate(poly) == derivative
    assert remainder(poly, quartic) == [-3, 8, 1]
    # Both sides are polynomials of degree four in the fiber parameter.
    for v in range(5):
        assert norm(add([v], scale(poly, -1)), quartic) == evaluate(critical, v)
    discriminant = norm(differentiate(critical), critical)  # (-1)^(4*3/2) = +1
    assert discriminant == -78257788855051
    assert all(evaluate(critical, a)*evaluate(critical, b) < 0 for a, b in [(-14, -13), (-2, -1)])
    factors = [d[1], add(scale(d[1], 4), scale(d[4], 16)),
               add(scale(d[1], 2), scale(d[2], 4)),
               add(scale(d[1], 8), scale(d[4], 32), scale(d[2], 16), scale(d[8], 64))]
    residues = [remainder(factor, quartic) for factor in factors]
    assert residues == [[0, 1], [48, -76, -32, 32], [-8, 2, 4], [0, 488, 16, -192]]
    assert all(norm(factor, quartic) != 0 for factor in factors)
    return {"source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "restricted_polynomial_low_first": poly, "critical_point_quartic": quartic,
            "critical_value_quartic": critical, "discriminant": discriminant,
            "hessian_factor_remainders": residues}


if __name__ == "__main__":
    report = json.dumps(verify(), indent=2) + "\n"
    print(report, end="")
