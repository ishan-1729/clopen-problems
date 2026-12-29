"""Direct checks of the integral identities, with no CAS dependencies."""

from itertools import product


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def cube(x):
    return mul(mul(x, x), x)


def total(*mats):
    return tuple(map(sum, zip(*mats)))


def main():
    checked = 0
    for x, y, alpha, z, t, v in product(range(-3, 4), repeat=6):
        u = x*x + x*y + y*y
        g = z*(1-z) - (1-alpha)
        roots = (x, t, 0, y), (1, 0, v, 0), (z, g, 1, 1-z)
        a = x**3 + alpha*(z+1)
        b = u*t + alpha*g
        c = v + alpha
        tr = x**3 + y**3 + 3*alpha - 1
        assert total(*map(cube, roots)) == (a, b, c, tr-a)
        checked += 1
    for k, c in product(range(-10, 11), repeat=2):
        a = 1 + 3*k + c**3
        roots = (1, k, 1, 0), (0, -k, -1, 1), (c, 0, 0, c)
        assert total(*map(cube, roots)) == (a, 0, 0, a)
    for m in range(2, 200):
        for s in range(1, m):
            try:
                t = pow(s, -1, m)
            except ValueError:
                continue
            k, l = s*t - 1, 2*t - s*t*t
            p, q = (s, k, -k, l), (l, -k, k, s)
            assert mul(p, q) == mul(q, p) == (1, 0, 0, 1)
            for a in ((1, 3, 7, 9), (4, -8, 3, 0), (-7, -1, -3, 1)):
                b = mul(mul(p, a), q)
                assert (b[0]-a[0]) % m == (b[1]-s*s*a[1]) % m == 0
    print(f"Checked {checked} triples, 441 scalar identities and all units modulo 2 through 199.")


if __name__ == "__main__":
    main()
