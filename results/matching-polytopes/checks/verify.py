"""Independent integer replay of the 104-cell matching-polytope certificate.

The full replay computes the characteristic determinant by signed permutation
expansion, with a moving seven-column window. It checks the log derivative
digit in the same packed ring as the Lean proof. Only the Python standard
library and the candidate list from Counts.lean are used.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb
from pathlib import Path
import re

M = 104
DIM = 5 * M
BITS = 5000
MOD = 1 << (BITS * (M + 1))
MASK = MOD - 1
BASE = 1 << BITS


def require(condition, description):
    if not condition:
        raise ValueError(description)


def read_counts(path=None):
    if path is None:
        root = Path(__file__).resolve().parent.parent
        candidates = [root / folder / "Counts.lean" for folder in
                      ("lean/full", ".", "lean", "build/lean", "lean/LS", "lean/build/lean")]
        path = next((p for p in candidates if p.is_file()), None)
        if path is None:
            paths = list(root.rglob("Counts.lean"))
            if not paths:
                paths = [p for p in root.rglob("*.lean")
                         if p.stat().st_size > 100_000 and
                         "def counts : List Nat :=" in p.read_text(encoding="utf-8")]
            require(len(paths) == 1, "Specify the count source with --counts-file")
            path = paths[0]
    source = Path(path).read_text(encoding="utf-8")
    pairs = re.findall(r"^def n([0-9]+) : Nat := ([0-9]+)\s*$", source, re.M)
    expected = list(range(DIM + 1))
    require([int(j) for j, _ in pairs] == expected, "Missing or repeated count")
    names = re.findall(r"def counts : List Nat := \[([^\]]*)\]", source)
    require(len(names) == 1 and re.sub(r"\s+", "", names[0]).split(",") ==
            [f"n{i}" for i in expected], "Incorrect count ordering")
    return [int(value) for _, value in pairs]


def graph(m):
    """Return left-right pairs, with four vertices a,c,d,b in cyclic order."""
    edges = []
    for j in range(0, 4*m, 4):
        edges.extend([(j, j+3), (j, j+1), (j+2, j+3), (j+2, j+1),
                      (j, (j-1) % (4*m))])
    return edges


def check_graph(edges, m=M):
    n = 4*m
    require(len(edges) == len(set(edges)) == 5*m, "Graph is not simple")
    require(all(0 <= a < n and 0 <= b < n and a % 2 == 0 and b % 2 == 1
                for a, b in edges), "Invalid bipartition")
    unordered = {tuple(sorted(e)) for e in edges}
    cycle = {tuple(sorted((j, (j+1) % n))) for j in range(n)}
    chords = {(j, j+3) for j in range(0, n, 4)}
    require(unordered == cycle | chords, "Cycle or chord mismatch")


def kernel(t, a, b):
    u, v = sorted((a, b))
    p = -(u+1)*(u+2)*(2*t*u - 6*t*v - 6*t + u*u - 2*u*v
                      + 3*u + 3*v*v - 3*v - 6)
    require(p % 12 == 0, "Nonintegral kernel entry")
    return p // 12


def pencil(t, i, j):
    """Use the third differences of the explicit kernel on both axes."""
    constant = slope = 0
    weights = (1, -3, 3, -1)
    for r in range(min(3, i) + 1):
        for s in range(min(3, j) + 1):
            factor = weights[r] * weights[s]
            if i-r == j-s:
                constant += factor
            slope -= factor * kernel(t, i-r, j-s)
    return constant, slope


def determinant(t, cutoff):
    """Coefficients through cutoff in det(I - X K_t), with constant 1.

    At row i the slots are i-3,...,i+3. A set bit marks an already used
    column. A term survives only if the slot about to expire has been filled.
    Every already filled column to the right contributes one inversion.
    """
    states = {7: [1]}
    for i in range(t+1):
        row = [(j+3-i, *pencil(t, i, j))
               for j in range(max(0, i-3), min(t, i+3)+1)]
        after = {}
        length = min(cutoff+1, i+2)
        for used, poly in states.items():
            for pos, a, b in row:
                bit = 1 << pos
                if used & bit or not (used | bit) & 1:
                    continue
                key = (used | bit) >> 1
                if (used >> (pos+1)).bit_count() & 1:
                    a, b = -a, -b
                if key not in after:
                    after[key] = [0]*length
                out = after[key]
                for k, c in enumerate(poly):
                    out[k] += a*c
                if b:
                    for k, c in enumerate(poly[:cutoff]):
                        out[k+1] += b*c
        states = after
    require(set(states) == {7}, "Incomplete permutation")
    poly = states[7]
    require(poly[0] == 1, "Non-unit determinant")
    return poly + [0]*(cutoff+1-len(poly))


def traces(det):
    """Recover power traces from -X D'(X) = D(X) sum_{k>=1} trace(K^k) X^k."""
    out = [0]
    for k in range(1, len(det)):
        out.append(-k*det[k] - sum(det[i]*out[k-i] for i in range(1, k)))
    return out


def pack(coefficients, bits=BITS):
    v = 0
    for c in reversed(coefficients):
        v = (v << bits) + c
    return v


def check_packing(det, tr, count, t):
    require(len(det) == len(tr) == M+1 and det[0] == 1 and tr[0] == 0,
            "Wrong truncation")
    require(all(0 <= c <= (t+1)**(5*i) < BASE for i, c in enumerate(tr)),
            "Packing bound failed")
    primal = pack(det) & MASK
    tangent = pack([i*c for i, c in enumerate(det)]) & MASK
    digits = pack(tr)
    require(primal % BASE == 1, "Non-unit primal")
    require((primal * digits + tangent) & MASK == 0, "Log derivative mismatch")
    require(digits >> (BITS*M) == tr[M] == count, f"Incorrect count at {t}")
    return primal, tangent


def slope(values):
    require(len(values) == DIM+1 and values[0] == 1, "Incorrect count domain")
    d = DIM
    lagrange = sum(Fraction((-1)**(j-1)*comb(d, j)*(values[j]-values[0]), j)
                   for j in range(1, d+1))
    layer, diffs = values[:], []
    while layer:
        diffs.append(layer[0])
        layer = [b-a for a, b in zip(layer, layer[1:])]
    newton = sum(Fraction((-1)**(j-1)*diffs[j], j) for j in range(1, d+1))
    require(newton == lagrange and -89 < newton < -88, "Linear coefficient mismatch")
    for s, target in [(1, 0), (2, 0), (3, 0), (4, 2**M)]:
        evaluation = sum((-1)**j*comb(s+j-1, j)*diffs[j] for j in range(d+1))
        require(evaluation == target, f"Reciprocity failed at {-s}")
    return newton


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--counts-file", type=Path)
    args = parser.parse_args()
    check_graph(graph(M))
    values = read_counts(args.counts_file)
    coefficient = slope(values)
    for t, value in enumerate(values):
        det = determinant(t, M)
        check_packing(det, traces(det), value, t)
        if t % 50 == 0 or t == DIM:
            print(f"Checked t={t}/{DIM}", flush=True)
    print("PASS 521 integer counts, dual-number packing and reciprocity")
    print(f"Linear coefficient = {coefficient}")


if __name__ == "__main__":
    main()
