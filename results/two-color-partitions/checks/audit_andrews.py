"""Adversarial checks from the odd-factor sum and the three-term recurrence."""
from math import isqrt
from verify_andrews import products


def odd_lambert(N):
    # Fold the odd factor pairs by their smaller element. Do not count the
    # diagonal twice, even at a perfect square having many other divisors.
    a = [0] * (N + 1)
    for d in range(1, isqrt(2 * N + 1) + 1, 2):
        k = (d*d - 1) // 2
        a[k] += 1
        for i in range(k + d, N + 1, d):
            a[i] += 2
    return a


def forward(N, last):
    # Multiplication by q^(-1) costs one coefficient at each step.
    n = N + last
    a = list(range(n + 1))
    b = [i + 1 - v for i, v in enumerate(odd_lambert(n))]
    yield a[:N + 1]
    yield b[:N + 1]
    for m in range(1, last - 1):
        # (1-q^(2m)) (F_m + F_(m+2)) = (q + q^(-1) - 2q^(2m)) F_(m+1)
        c = []
        for i in range(len(b) - 1):
            value = b[i + 1] + (b[i - 1] if i else 0)
            if i >= 2*m:
                value += c[i - 2*m] - 2*b[i - 2*m]
            c.append(value)
        a, b = b, [v - a[i] for i, v in enumerate(c)]
        yield b[:N + 1]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    N = 1200
    folded = odd_lambert(N)
    # Test both very composite and prime odd arguments without factoring.
    for i in range(N + 1):
        t = 2*i + 1
        assert folded[i] == sum(t % d == 0 for d in range(1, t + 1, 2))
    targets = {1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 31, 40, 64, 101, 143}
    direct = products(N, targets)
    for m, row in enumerate(forward(N, max(targets)), 1):
        if m in targets:
            assert direct[m] == row, m
            if m >= 5:
                assert any(y < 0 for y in row)
    # Probe repeated factors of the odd period. The resonant indices are
    # precisely h (mod p), and all projected diagonal exponents coincide.
    for p in range(3, 200, 2):
        h = p // 2
        for i in range(3*p):
            assert ((2*i + 1) % p == 0) == (i % p == h)
            if i % p == h:
                assert (2*i*(i+1) - 2*h*(h+1)) % p == 0
    print("Odd-factor, recurrence and direct-product checks agree through degree 1200.")


if __name__ == "__main__":
    main()
