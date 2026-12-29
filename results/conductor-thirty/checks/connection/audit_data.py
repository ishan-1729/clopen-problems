"""Read the Lean tables directly, compare against connection.json and
reconstruct every row of the integer differential system. Standard library.
Usage: python3 -B audit_data.py [directory containing Core30.lean].
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import re
import sys

from verify_connection import validate, check

HERE = Path(__file__).resolve().parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[1] / "lean" / "full"
steps = list(product((1, -1), range(3), range(5)))


def digits(x, width, count):
    mask = (1 << width) - 1
    for _ in range(count):
        yield x & mask
        x >>= width
    check(x == 0)


def bank(s, name, width, count):
    text = s.split("def " + name + " :", 1)[1].split("| _ => 0", 1)[0]
    out = []
    for i, x in re.findall(r"\| (\d+) => (0x[\da-f]+)", text):
        check(int(i) * count == len(out))
        out.extend(digits(int(x, 16), width, count))
    return out


def literal(s, marker):
    return int(re.search("0x[0-9a-f]+", s.split(marker, 1)[1]).group(), 16)


def scalar(s, name):
    return int(re.search("def " + name + r" : ℕ := (\d+)", s).group(1))


def verify_table(data, s):
    raw = bank(s, "rawStateChunks", 120, 64)
    states = [tuple(t - 64 for t in digits(x, 8, 15)) for x in raw]
    for i, u in enumerate(data["states"]):
        check(states[i] == tuple(t for r in zip(*[(a, b, -a-b) for a, b in u]) for t in r))
    check(list(digits(literal(s, "def basisIndex "), 11, 40)) == data["basis"])
    rr = list(digits(literal(s, "def permData3 "), 3, 18))
    cc = list(digits(literal(s, "def permData5 "), 3, 600))
    edges = bank(s, "rawEdgeChunks", 24, 480)
    for t, code in enumerate(edges[:30 * len(data["states"])]):
        k, m = divmod(t, 30)
        sig, a, b = steps[m]
        dest = code & 8191
        r = ((code >> 13) & 7) % 6
        c = ((code >> 16) & 127) % 120
        sign = -1 if code >> 23 else 1
        row = rr[3*r:3*r+3]
        col = cc[5*c:5*c+5]
        check(sorted(row) == [0,1,2] and sorted(col) == [0,1,2,3,4])
        for i in range(3):
            for j in range(5):
                u = states[k][5*i+j] + sig*(3*(a == i)-1)*(5*(b == j)-1)
                check(u == sign * states[dest][5*row[i] + col[j]])
    return states, [v & 8191 for v in edges]


def verify_rows(data, states, edges, text, core, matrices):
    table = bank(core, "packed", 25, 1600)
    check(list(digits(literal(core, "def w "), 4, 40)) == data["weights"])
    for i, (den, terms) in enumerate(data["rows"]):
        d = scalar(text, "d"+str(i))
        w = scalar(text, "wid"+str(i))
        n = scalar(text, "n"+str(i))
        check(d * 640 == den and len(terms) == n)
        words = bank(text, "certbank"+str(i), 14+8*w, 8)
        check(len(words) >= n and not any(words[n:]))
        balance = Counter((0, edges[30*data["basis"][i]+m]) for m in range(30))
        balance = Counter({k: den * z for k, z in balance.items()})
        for t, (u, k, *v) in zip(words, terms, strict=False):
            j = (t & 2047) % 1131
            p = (t >> 11) % 8
            h = [x - (1 << (w-1)) for x in digits(t >> 14, w, 8)]
            check([j, p, *h] == [u, k, *[-x for x in v]])
            balance[p+1, j] += sum(x * states[j][5*(a%2)+a//2] for a,x in enumerate(h))
            for m, (sign, r, c) in enumerate(steps):
                balance[p, edges[30*j+m]] += sign * sum(
                    x*(3*((a%2) == r)-1)*(5*((a//2) == c)-1) for a,x in enumerate(h))
        for k in range(10):
            for j, u in enumerate(data["basis"]):
                z = table[1600*k+40*i+j] - (1 << 24) if k < 7 else 0
                check(z == matrices[k][i][j])
                balance[k, u] -= z * d
        check(not any(balance.values()))


def flip(text, marker, bit):
    x = literal(text, marker)
    return text.replace(hex(x), hex(x ^ (1 << bit)), 1)


def reject(name, f):
    try:
        f()
    except (ArithmeticError, IndexError, ValueError):
        return
    raise ArithmeticError("undetected corruption of " + name)


if __name__ == "__main__":
    data = json.loads((HERE / "connection.json").read_text())
    matrices = validate(data)
    tab = (DIR/"Tables30.lean").read_text()
    text = (DIR/"IBPData.lean").read_text()
    core = (DIR/"Core30.lean").read_text()
    states, edges = verify_table(data, tab)
    verify_rows(data, states, edges, text, core, matrices)
    print("Checked all orbit witnesses and integer row identities from the Lean literals.")
    reject("first edge", lambda: verify_table(data, flip(tab, "def rawEdgeChunks", 23)))
    reject("start", lambda: verify_table(data, flip(tab, "def rawStateChunks", 0)))
    reject("basis", lambda: verify_table(data, flip(tab, "def basisIndex", 0)))
    reject("matrix", lambda: verify_rows(
        data, states, edges, text, flip(core, "def packed", 4), matrices))
    reject("final row", lambda: verify_rows(
        data, states, edges, flip(text, "def certbank39 :", 1200), core, matrices))
    print("Rejected deliberate corruption of an edge, the start, basis, matrix and final row.")
