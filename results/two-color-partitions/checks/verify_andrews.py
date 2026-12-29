"""Exact integer checks using the products in Andrews–El Bachraoui (1.2).

The Lean theorem covers every m > 4. These independent finite computations
check the indexing, first counterexample at m=5, and sample later signs.
"""

def multiply(a, d):
    """In place multiplication by 1 - q^d modulo q^len(a)."""
    for i in range(len(a) - 1, d - 1, -1):
        a[i] -= a[i - d]


def divide(a, d):
    """In place division by 1 - q^d modulo q^len(a)."""
    for i in range(d, len(a)):
        a[i] += a[i - d]


def products(N, ms):
    """All C'(2,m,k) for the indicated m and k=0,...,N."""
    assert ms and min(ms) > 0 and N >= 0
    out = {m: [0] * (N + 1) for m in ms}
    # A_j has two even numerator factors and a squared odd denominator
    # at each index i >= j. Moving j forward removes just the first triple.
    a = [1] + [0] * N
    for odd in range(1, N + 1, 2):
        multiply(a, odd + 1)
        multiply(a, odd + 3)
        divide(a, odd)
        divide(a, odd)
    for odd in range(1, N // min(ms) + 1, 2):
        for m, b in out.items():
            offset = m * odd
            for k in range(offset, N + 1):
                b[k] += a[k - offset]
        multiply(a, odd)
        multiply(a, odd)
        divide(a, odd + 1)
        divide(a, odd + 3)
    return out


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    tables = products(1024, range(1, 65))
    assert tables[1] == list(range(1025))
    assert min(tables[5][:688]) == 0 and tables[5][688] == -8
    assert tables[6][121] == -8 and tables[7][87] == -4
    for m, coefficients in tables.items():
        assert coefficients[:m] == [0] * m and coefficients[m] == 1
        if m >= 5:
            assert min(coefficients) < 0, m
    print("Checked (1.2) through degree 1024 for m=1,...,64.")
    print("First negative for m=5 is C'(2,5,688) = -8.")


if __name__ == "__main__":
    main()
