"""Adversarial checks of the integer data and the reciprocal leading power.

Run with Python 3.10 or later. The optional argument is the Lean source folder.
"""
from copy import deepcopy
from fractions import Fraction
from functools import cache
from math import factorial
import sys

from verify_words import (
    check_basis, check_polynomials, moves, phi_digits, require, source_dir, tables,
)


def monic_division(x, y):
    require(y and y[-1] == 1, "monic divisor")
    r = list(x)
    q = [0] * max(0, len(x) - len(y) + 1)
    for i in reversed(range(len(q))):
        q[i] = r.pop()
        for j, b in enumerate(y[:-1]):
            r[i+j] -= b*q[i]
    return tuple(q), tuple(r)


@cache
def cyclotomic(n):
    # Rebuild Φ_n from all proper divisors, without the reduction rule.
    p = (-1,) + (0,)*(n-1) + (1,)
    for d in range(1, n):
        if n % d == 0:
            p, r = monic_division(p, cyclotomic(d))
            require(not any(r), "cyclotomic division")
    return p


def independent_basis(digits):
    phi = cyclotomic(30)
    require(len(phi) == 9, "cyclotomic degree")
    for k, row in enumerate(digits):
        _, r = monic_division((0,)*k + (1,), phi)
        require(row == r + (0,)*(8-len(r)), f"power remainder {k}")


def expected_failure(test, *args):
    try:
        test(*args)
    except ArithmeticError:
        return 1
    raise ArithmeticError(f"undetected mutation in {test.__name__}")


def mutations(data):
    failures = 0
    for key in ("f", "cofactor", "u", "v"):
        for i in range(len(data[key])):
            edited = deepcopy(data)
            edited[key][i] += 1
            failures += expected_failure(check_polynomials, edited)
    for d in (0, -data["d"], data["d"]+1):
        failures += expected_failure(check_polynomials, dict(data, d=d))

    back, digits, steps = data["back"], phi_digits(), list(moves())
    independent_basis(digits)
    check_basis(back, digits, steps)
    for row in range(8):
        for col in range(8):
            edited = deepcopy(back)
            edited[row][col] -= 1
            failures += expected_failure(check_basis, edited, digits, steps)
    for a, row in enumerate(digits):
        for i in range(8):
            edited = digits.copy()
            edited[a] = row[:i] + (row[i]+1,) + row[i+1:]
            failures += expected_failure(independent_basis, edited)
            failures += expected_failure(check_basis, back, edited, steps)
    for index, (a, step) in enumerate(steps):
        edited = steps.copy()
        edited[index] = (a, tuple(-x for x in step))
        failures += expected_failure(check_basis, back, digits, edited)
        edited[index] = ((a+1) % 30, step)
        failures += expected_failure(check_basis, back, digits, edited)
    return failures


def difference(row):
    return [y-x for x, y in zip(row, row[1:])]


def leading_power():
    # Y = exp(lambda*z). After dividing the transformed moments by lambda^m,
    # the r-th forward difference is constant. Returning to a coefficient of
    # z^r exp(lambda*z) contributes the extra factor lambda^r / r!.
    tested = rejected = 0
    for lam in (-4, -2, 2, 3):
        for b in range(7):
            for coeffs in ([(-1)**i*(2*i+1) for i in range(b+1)],
                           [1] + [0]*b, [0]*b + [1], [0]*(b+1)):
                for r in range(7):
                    series = [lam**m for m in range(2*r+b+6)]
                    for _ in range(r):
                        series = [i*c for i, c in enumerate(series) if i]
                    values = [Fraction(sum(c*series[m+b-j] for j, c in enumerate(coeffs)),
                                       lam**m) for m in range(r+6)]
                    for _ in range(r):
                        values = difference(values)
                    require(len(set(values)) == 1, "degree bound")
                    actual = values[0] * lam**r / factorial(r)
                    reciprocal = sum(Fraction(c, lam**j) for j, c in enumerate(coeffs))
                    require(actual == lam**(b+2*r) * reciprocal, "leading coefficient")
                    if r and reciprocal:
                        require(actual != lam**(b+r) * reciprocal, "missing Euler factor")
                        rejected += 1
                    tested += 1
    require(rejected > 0, "mutation coverage")
    return tested, rejected


if __name__ == "__main__":
    bad = mutations(tables(source_dir(*sys.argv[1:])))
    print(f"Detected {bad} invalid perturbations of the polynomials, coordinates and moves.")
    total, failed = leading_power()
    print(f"Confirmed {total} reciprocal identities and rejected {failed} wrong exponents.")
