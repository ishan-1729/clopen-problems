"""Exact small point counts and a rational trace check. Python standard library only."""
from fractions import Fraction
from math import isqrt


def character(value, prime):
    if value % prime == 0:
        return 0
    return 1 if pow(value, (prime - 1) // 2, prime) == 1 else -1


def count_points(prime):
    """For x in F_p², compute its quadratic character via Norm to F_p."""
    assert all(prime % q for q in range(2, isqrt(prime) + 1))
    d = next(i for i in range(2, prime) if character(i, prime) == -1)
    f1 = prime + 1 + sum(
        character(x * (x**4 - 1) * (x**4 + x**2 + 1), prime)
        for x in range(prime)
    )
    f2 = prime * prime + 1
    for a in range(prime):
        for b in range(prime):
            # x = a + b sqrt(d), x² = u + v sqrt(d), x⁴ = w + z sqrt(d)
            u, v = a*a + d*b*b, 2*a*b
            w, z = u*u + d*v*v, 2*u*v
            norm = ((a*a - d*b*b) * ((w - 1)**2 - d*z*z)
                    * ((w + u + 1)**2 - d*(z + v)**2))
            f2 += character(norm, prime)
    return f1, f2


def polynomial(traces):
    """Coefficients (descending) by Newton identities."""
    coeff = [Fraction(1)]
    for j in range(1, len(traces) + 1):
        coeff.append(-sum(coeff[j-i] * traces[i-1] for i in range(1, j+1)) / j)
    return coeff


def check(p, expected):
    n1, n2 = count_points(p)
    assert p % 8 == 1
    t = Fraction(p + 1 - n1, 2)
    u = Fraction(p*p + 1 - n2, 2)
    c = (t*t-u)/2
    assert (t, c) == expected
    assert c and t.denominator == c.denominator == 1
    g = [1, -t, c, -p*t, p*p]
    s = [Fraction(4)]
    for j in range(1, 33):
        s.append(-sum(g[i]*s[j-i] for i in range(1, min(j, 5)))
                 - (j*g[j] if j <= 4 else 0))
    assert s[1:3] == [t, u] and polynomial(s[1:5]) == g
    traces = [s[j]*((s[j]*s[j]-s[2*j])/(2*p**j)-2) for j in range(1, 17)]
    h = polynomial(traces)
    assert all(h[16-j] == p**(8-j)*h[j] for j in range(9))
    assert all((v*p**j).denominator == 1 for j, v in enumerate(h))
    d = t*t - 4*(c-2*p)
    norm = (c-2*p)**2 - 4*p*(t*t-2*(c-2*p)) + 16*p*p
    assert norm == 2048 and d in (452, 656)
    print(f"p={p} counts={n1},{n2} t={t} c={c} quartic subfield radicand={d}")
    print(f"rank 16 trace={traces[0]}")
    print("rank 16 polynomial (descending):", *h)


if __name__ == "__main__":
    check(41, (2, -30))
    check(73, (-8, -2))
