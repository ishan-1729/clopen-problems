"""Adversarial tests for the graph, transfer matrix, packed trace and slope."""
from argparse import ArgumentParser
from itertools import permutations
from math import factorial
from pathlib import Path

from verify import (BASE, BITS, DIM, M, MASK, MOD, check_graph, check_packing,
                    determinant, graph, kernel, pencil, read_counts, require,
                    slope, traces)


def reject(label, test, *args):
    try:
        test(*args)
    except ValueError:
        return
    raise ValueError(f"Mutation escaped detection ({label})")


def brute(m, t):
    """Enumerate all feasible edge multiplicities by endpoint capacities."""
    room = [t]*(4*m)
    edges = graph(m)

    def walk(j):
        if j == len(edges):
            return 1
        a, b = edges[j]
        subtotal = 0
        for w in range(min(room[a], room[b])+1):
            room[a] -= w
            room[b] -= w
            subtotal += walk(j+1)
            room[a] += w
            room[b] += w
        return subtotal
    return walk(0)


def local(t, u, v):
    return sum(1 for p in range(t+1) for x in range(t+1) for y in range(t+1)
               for z in range(t+1)
               if p+x <= u and p+z <= v and x+y <= t and y+z <= t)


def direct_power(t, m):
    n = t+1
    matrix = [[kernel(t, i, j) for j in range(n)] for i in range(n)]
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(m):
        power = [[sum(x*y for x, y in zip(row, column)) for column in matrix]
                 for row in power]  # The kernel is symmetric.
    return sum(power[i][i] for i in range(n))


def recurrence(t, mutation=None):
    """Reproduce the six-slot modular recurrence, with dual pairs throughout.

    Form the 3 by 3 determinant by summing all six signed permutations.
    """
    def nxt(i):
        return (3, 12, 15)[min(2, i)]

    def col(k):
        buffer = [(0, 0)]*3 + [(int(k == j), 0) for j in range(3)]
        for i in range(t+1):
            diag = (1, 10, 19, 20)[min(i, 3)]
            left = max(0, i-1)
            if mutation == "diagonal" and i == 0:
                diag += 1
            parts = []
            for a, b, c, d, e, f in zip(*buffer):
                const = 31*MOD + (3 if i <= 2 else 6)*b + diag*d
                const += (3 if i == 0 else 6)*f
                const -= a + nxt(left)*c + nxt(i)*e
                require(const >= 0, "Natural subtraction truncated")
                rm = t+1 if i == 0 else 2*i + 2*t + 3
                linear = ((i+t+1)*c + (i+t+2)*e + rm*(MOD-d)) << BITS
                parts.append((const + linear) & MASK)
                if len(parts) == 1:
                    correction = linear
            if mutation != "omit tangent":
                parts[1] = (parts[1] + correction) & MASK
            buffer = buffer[1:] + [tuple(parts)]
        return buffer[-3:]

    cols = [col(j) for j in range(3)]
    p = q = 0
    for order in permutations(range(3)):
        inv = sum(order[i] > order[j] for i in range(3) for j in range(i+1, 3))
        a, b = (-1)**inv, 0
        for j, i in enumerate(order):
            c, d = cols[j][i]
            a, b = (a*c) & MASK, (a*d+b*c) & MASK
        p += a
        q += b
    return p & MASK, q & MASK


def extract(pair, expected, rounds=7, shift=BITS*M, sign=-1):
    p, q = pair
    require(p % BASE == 1, "Constant term is wrong")
    u = 1
    for _ in range(rounds):
        u = (u*(2 - ((p*u) & MASK))) & MASK
    require((p*u) & MASK == 1, "Inverse check failed")
    count = ((sign*q*u) & MASK) >> shift
    require(count == expected, "Packed count differs")


def run_tests(values):
    edges = graph(M)
    reject("duplicate edge", check_graph, edges[:-1] + [edges[0]])
    reject("missing connector", check_graph, edges[:-1])
    reject("extra chord", check_graph, edges[:-1] + [(0, 7)])
    reject("self-loop", check_graph, [(0, 0)] + edges[1:])
    for m, t in [(2, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]:
        require(brute(m, t) == direct_power(t, m), "Edge count mismatch")
    for t in range(8):
        for i in range(t+1):
            for j in range(t+1):
                require(local(t, i, j) == kernel(t, i, j), "Block formula failed")
                if abs(i-j) > 3:
                    require(pencil(t, i, j) == (0, 0), "Outside band")
    for t in (0, 1, 2, 3, 5, 10, 16):
        require(direct_power(t, M) == values[t], "Direct matrix power failed")

    for t in (0, 1, 2, 3, 12, 104, DIM):
        det = determinant(t, M)
        tr = traces(det)
        pair = check_packing(det, tr, values[t], t)
        require(recurrence(t) == pair, "Dual determinant mismatch")
        extract(pair, values[t])
        reject("altered count", extract, pair, values[t]+1)
        if t == 3:
            reject("reversed derivative", extract, pair, values[t], 7, BITS*M, 1)
            reject("shift one bit", extract, pair, values[t], 7, BITS*M+1)
            reject("insufficient inverse", extract, pair, values[t], 6)
            reject("missing tangent", extract, recurrence(t, "omit tangent"), values[t])
            reject("wrong diagonal", extract, recurrence(t, "diagonal"), values[t])
            tr[2] += 1
            reject("lower digit", check_packing, det, tr, values[t], t)
            tr[2] = BASE
            reject("carry", check_packing, det, tr, values[t], t)

    value = slope(values)
    # Independent factorial-scaled recurrence used by the finite sign test.
    b, fac, total = 1, 1, 0
    for i in range(1, DIM+1):
        b, rem = divmod(b*(DIM-i+1), i)
        require(rem == 0, "Binomial division truncated")
        total = i*total + (-1)**(DIM-i)*b*fac*(values[i]-values[0])
        fac *= i
    require(fac == factorial(DIM) and value*fac == -total, "Scaled slope mismatch")
    require(88*fac < total < 89*fac, "Scaled sign bound failed")
    for index in (0, 1, 104, 260, 519, 520):
        altered = values[:]
        altered[index] += 1
        reject(f"E({index})+1", slope, altered)
    reject("short list", slope, values[:-1])
    print("PASS graph, raw capacities, local kernel, direct powers, recurrence, slope and mutations")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--counts-file", type=Path)
    run_tests(read_counts(parser.parse_args().counts_file))
