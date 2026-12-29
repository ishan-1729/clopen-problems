"""Exact auxiliary checks for the power basis, Bézout and scalar transfer.

Run with Python 3.10 or later. An optional argument gives the directory
containing Move30.lean and the other Lean sources. No external packages.
"""
from ast import literal_eval
from collections import Counter
from itertools import product
from math import factorial, prod
from pathlib import Path
import re
import sys


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def source_dir(argument=None):
    if argument is not None:
        folder = Path(argument).resolve()
        require((folder / "Move30.lean").is_file(), "Lean source folder")
        return folder
    base = Path(__file__).resolve().parents[2]
    for folder in (base, base / "lean", base / "lean" / "full", base / "full"):
        if (folder / "Move30.lean").is_file():
            return folder
    raise FileNotFoundError("Pass the directory containing Move30.lean as the argument.")


def extract(pattern, text):
    match = re.search(pattern, text, re.MULTILINE)
    require(match is not None, f"missing literal for {pattern}")
    return match.group(1)


def tables(folder):
    def read(stem):
        return (folder / (stem + ".lean")).read_text(encoding="utf8")

    bez = read("DData")

    def vector(key, text):
        return literal_eval(extract(rf"^def {key} .*? := (\[.*\])\[i\]!", text))

    factor = [(int(i), int(c)) for c, i in
              re.findall(r"\((-?\d+)\) \* X\^(\d+)", read("Roots30"))]
    require([i for i, _ in factor] == list(range(31)), "cofactor exponents")
    back = extract(r"^def back .*? :=\s*(!\[![\s\S]*?\]\])", read("Move30"))
    return {
        "f": vector("coeffs", read("Polynomial30")),
        "cofactor": [c for _, c in factor],
        "u": vector("u", bez),
        "v": vector("v", bez),
        "d": int(extract(r"^def d : ℤ := (\d+)", bez)),
        "back": literal_eval(back.replace("!", "")),
    }


def multiply(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i + j] += a * b
    return out


def check_polynomials(data):
    f, u, v, d = (data[key] for key in ("f", "u", "v", "d"))
    require((len(f), len(u), len(v)) == (37, 35, 36), "Bézout degrees")
    require(f[0] and f[-1] == 8 and d, "nonzero scalar factors")
    first = multiply(u, f)
    second = multiply(v, [i * f[i] for i in range(1, 37)])
    require([a + b for a, b in zip(first, second, strict=True)] == [d] + [0]*70,
            "Bézout identity")
    forced = multiply([2705, 2147, -180, -12, 1], [7, -1, 1])
    require(multiply(forced, data["cofactor"]) == f, "two forced factors")


def phi_digits():
    # X^8 = -X^7 + X^5 + X^4 + X^3 - X - 1.
    rows = [(1,) + (0,)*7]
    for _ in range(30):
        a, b, c, d, e, f, g, h = rows[-1]
        rows.append((-h, a-h, b, c+h, d+h, e+h, f, g-h))
    require(rows[30] == rows[0] and len(set(rows[:30])) == 30, "exact order 30")
    return rows[:30]


def moves():
    for b, i, j in product(range(2), range(3), range(5)):
        code = (15*b + 10*i + 6*j) % 30
        step = tuple((-1)**b * (3*(r == i)-1) * (5*(s == j)-1)
                     for r in range(3) for s in range(5))
        yield code, step


def check_basis(back, digits, steps):
    require(len(back) == 8 and all(len(row) == 8 for row in back), "decoder shape")
    require(len(steps) == 30 and set(a for a, _ in steps) == set(range(30)), "bijection")
    by_code = dict(steps)
    for a, s in steps:
        for k, decoder in enumerate(back):
            total = sum(decoder[4*i+j] * s[5*i+j] for i in range(2) for j in range(4))
            require(total == 15 * digits[a][k], f"decode at {a}, {k}")
        for j in range(15):
            total = sum(x * by_code[k][j] for k, x in enumerate(digits[a]))
            require(total == s[j], f"reconstruct at {a}, {j}")


def counts(steps):
    # Join ordered prefixes and suffixes of length at most four.
    layers = [Counter({(0,) * len(steps[0]): 1})]
    for _ in range(4):
        nxt = Counter()
        for state, multiplicity in layers[-1].items():
            for move in steps:
                nxt[tuple(x+y for x, y in zip(state, move, strict=True))] += multiplicity
        layers.append(nxt)
    return tuple(sum(c * layers[n-n//2][tuple(-k for k in u)]
                     for u, c in layers[n//2].items()) for n in range(9))


def operator_coeff(r, coeffs, seq, m):
    # Extract [t^(m+b)] p(t) D^r of an ordinary series.
    b = len(coeffs)-1
    return sum(c * prod(range(m+b-j+1, m+b-j+r+1)) * seq(m+b-j+r)
               for j, c in enumerate(coeffs))


def transformed_coeff(r, coeffs, seq, m):
    # In the exponential basis, ordinary D shifts the moments and
    # (zD + offset) multiplies moment m by (m + offset).
    b = len(coeffs)-1
    total = 0
    for j, c in enumerate(coeffs):
        term = seq(m+b-j+r)
        for ell in range(1, r+1):
            term *= m + b-j + ell
        total += c * term
    return total


def check_transfer():
    tested = 0
    for b in range(7):
        coeffs = [(-1)**k*(k+1) for k in range(b+1)]
        for r in range(7):
            for m in range(12):
                for seq in (factorial, lambda t: 3**t-2**t, lambda t: int(t % 3 == 1)):
                    require(operator_coeff(r, coeffs, seq, m) ==
                            transformed_coeff(r, coeffs, seq, m), "Euler transfer")
                    tested += 1
    return tested


def verify(folder):
    data = tables(folder)
    check_polynomials(data)
    digits = phi_digits()
    steps = list(moves())
    check_basis(data["back"], digits, steps)
    first = counts(digits)
    require(first[:4] == (1, 0, 30, 60), "initial root sums")
    require(first == counts([s for _, s in steps]), "ordered-word counts")
    print("Ordered zero sums in degrees 0 through 8:", first)
    print("All 30 coordinate conversions, factorization and Bézout identity verified.")
    print(f"Verified {check_transfer()} Euler transfer coefficients.")


if __name__ == "__main__":
    verify(source_dir(*sys.argv[1:]))
