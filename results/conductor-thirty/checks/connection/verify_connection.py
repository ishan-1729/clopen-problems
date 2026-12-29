"""Exact conductor 30 differential certificate. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path
import json


def check(ok):
    if not ok:
        raise ArithmeticError("certificate mismatch")


def canonical(u):
    # Each of the five columns has sum zero. Sorting quotients column permutations.
    return min(tuple(sorted((s*c[i], s*c[j]) for c in u))
               for i, j, _ in permutations(range(3)) for s in [-1, 1])


def step(s, i, j):
    return tuple(tuple(s*(3*(r == i)-1)*(5*(c == j)-1) for r in range(3))
                 for c in range(5))


def pairing(v, h):
    return sum(v[c][r] * h[2*c+r] for c in range(4) for r in range(2))


S, N, P = 640, 40, 83
check(all(P % d for d in range(2, P)) and S % P)


def recover(data):
    """Derive N[k]=S times the z^(-k) coefficient of the unscaled connection."""
    states = [tuple((a, b, -a-b) for a, b in u) for u in data["states"]]
    basis, w = data["basis"], data["weights"]
    check(len(w) == len(basis) == len(data["rows"]) == N)
    check(Counter(w) == dict(enumerate([1, 1, 5, 7, 12, 7, 5, 1, 1])))
    check(states[basis[0]] == ((0, 0, 0),)*5 and w[0] == 0)
    check(all(len(u) == 5 for u in states))
    check(all(0 <= j < len(states) for j in basis))
    keys = [canonical(u) for u in states]
    lookup = {keys[j]: i for i, j in enumerate(basis)}
    check(len(lookup) == N)
    V = [step(s, i, j) for s, i, j in product([-1, 1], range(3), range(5))]
    neighbors = []
    for u in states:
        neighbors.append([canonical(tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(u,v)))
                          for v in V])
    out = [zero() for _ in range(10)]
    for i, (den, terms) in enumerate(data["rows"]):
        check(den > 0)
        row = defaultdict(int)
        for dest in neighbors[basis[i]]:
            row[0, dest] += den
        for j, k, *h in terms:
            check(0 <= j < len(states) and k >= 0 and len(h) == 8)
            row[k+1, keys[j]] -= pairing(states[j], h)
            for v, dest in zip(V, neighbors[j]):
                row[k, dest] -= pairing(v, h)
        for (k, dest), c in row.items():
            if c:
                j = lookup[dest]
                check(0 <= k <= 1+w[i]-w[j] and (S*c) % den == 0)
                out[k][i][j] = S*c // den
    return out


def zero():
    return [[0]*N for _ in range(N)]


def ident():
    return [[int(i == j) for j in range(N)] for i in range(N)]


def add(a, b):
    return [[x+y for x, y in zip(r, t)] for r, t in zip(a, b)]


def scale(c, a):
    return [[c*x for x in r] for r in a]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in a]


def rank(a):
    pivots = {}
    for row in a:
        row = [x % P for x in row]
        for j in range(len(row)):
            if row[j] == 0:
                continue
            if j not in pivots:
                inv = pow(row[j], -1, P)
                pivots[j] = [(v*inv) % P for v in row]
                break
            row = [(x - row[j]*y) % P for x,y in zip(row,pivots[j])]
    return len(pivots)


def scalar_polynomial():
    factors = [[-a, 1] for a in [16,-6,-4,-12,14,30,12,-15,6,-10,-9,3,-2,-1,-13]]
    factors += [[97,8], [7,-1,1], [25,15,1], [-100,-10,1], [11,13,1],
                [-124,-2,1], [101,102,19,1], [-571,-152,4,1],
                [2705,2147,-180,-12,1]]
    f = [1]
    for factor in factors:
        g = [0]*(len(f)+len(factor)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(factor):
                g[i+j] += x*y
        f = g
    check(len(f) == 37 and f[-1] == 8)
    return f


def infinity(data, connections):
    # H = S A, J = S (B + 4I), and g(X) = S^36 f(X/S).
    H, J = connections[0], add(connections[1], scale(4*S, ident()))
    value, prime, diff = zero(), zero(), zero()
    for k,c in enumerate(reversed(scalar_polynomial())):
        # Horner evaluation, both ordinary and noncommutative derivatives.
        diff = add(mul(diff, H), mul(value, J))
        prime = add(mul(prime, H), value)
        value = add(mul(value, H), scale(c*S**k, ident()))
    check(value == zero() and rank(prime) == N)
    den, E = data["E_denom"], data["E"]
    check(len(E) == N and all(len(r) == N for r in E) and den > 0)
    check(mul(mul(E,E),E) == scale(den**2,E))
    check(scale(S, mul(E,prime)) == scale(6*den, diff))
    K = [ident()[0]]
    for _ in range(35):
        K += mul([K[-1]], H)
    check(rank(K) == 36)
    print("Verified degree 36, invertible derivative, Krylov rank 36 and trace correction.")


def origin(w, connections):
    # M[k] = S times the z^k coefficient of the scaled Euler connection.
    M = [zero() for _ in range(10)]
    for i in range(N):
        M[0][i][i] += S*w[i]
        for j in range(N):
            for k, block in enumerate(connections):
                if block[i][j]:
                    M[1+w[i]-w[j]-k][i][j] += block[i][j]
    tmp = ident()
    for _ in range(9):
        tmp = mul(tmp,M[0])
    check(tmp == zero())

    def mv(block,x):
        return [sum(a*b for a,b in zip(r,x)) % P for r in block]

    coefficients = [ident()[0]]
    for n in range(1,66):
        rhs = [0]*N
        for k in range(1,min(n,9)+1):
            term = mv(M[k],coefficients[n-k])
            rhs = [x+y for x,y in zip(rhs,term)]
        inv = pow(n*S,-1,P)
        sol = [0]*N
        for _ in range(9):
            sol = [((x+y)*inv) % P for x,y in zip(rhs,mv(M[0],sol))]
        check(all((n*S*x-y-z) % P == 0 for x,y,z in zip(sol,rhs,mv(M[0],sol))))
        coefficients.append(sol)
    rows = [[0]*d + [x[j] for x in coefficients[:66-d]]
            for j in range(N) for d in range(5-w[j])]
    check(len(rows) == 50)
    print("M(0)^9 = 0, ranks at truncation lengths 50 and 66:",
          rank([r[:50] for r in rows]), rank(rows))
    check(rank([r[:50] for r in rows]) == 50 and rank(rows) == 50)


def validate(data):
    def integral(x):
        if isinstance(x, (list,dict)):
            return all(integral(y) for y in (x.values() if isinstance(x,dict) else x))
        return type(x) is int
    check(integral(data))
    matrices = recover(data)
    print("Verified",len(data["states"]),"indices and",
          sum(len(row) for _,row in data["rows"]),"integration-by-parts terms.")
    origin(data["weights"],matrices)
    infinity(data,matrices)
    return matrices


if __name__ == "__main__":
    validate(json.loads(Path(__file__).with_name("connection.json").read_text()))
