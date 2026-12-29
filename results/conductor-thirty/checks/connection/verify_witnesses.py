"""Independent direct checks of the integer matrix witnesses embedded in Lean.

Run with Python 3.10+ and the standard library only. Pass the directory
containing the Lean modules as the optional first argument. This supplementary
test uses ordinary dot products in place of the radix method used in Lean.
"""
import math
import re
import sys
from pathlib import Path


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def unpack(z, b, n):
    mask = (1 << b) - 1
    require(0 <= z < 1 << (b*n), "overflow in a packed row")
    return [((z >> (b*i)) & mask) - (1 << (b-1)) for i in range(n)]


def read_data(directory):
    result = {}
    for module in ["CertE", "CertF", "CertSpan", "CertT"]:
        text = (directory / (module + ".lean")).read_text()
        for key, digits in re.findall(r"def (\w+) : ℤ := ([0-9]+)", text):
            result[key] = int(digits)
        for key, n, m, data, b in re.findall(
            r"def (\w+) : ZM (\d+) (\d+) := decode (\w+) (\d+)", text
        ):
            block = text.split(f"private def {data} :", 1)[1].split("| _ =>", 1)[0]
            rows = re.findall(r"\| (\d+) => 0x([0-9a-f]+)", block)
            require([int(i) for i, _ in rows] == list(range(int(n))), key)
            result[key] = [unpack(int(row, 16), int(b), int(m)) for _, row in rows]
    text = (directory / "Core30.lean").read_text()
    packed = re.findall(r"=> 0x([0-9a-f]+)", text)
    weights = int(re.search(r"def w .*?0x([0-9a-f]+)", text, re.S)[1], 16)
    w = [(weights >> (4*i)) & 15 for i in range(40)]
    N = []
    for packed_matrix in packed:
        entries = unpack(int(packed_matrix, 16), 25, 1600)
        N.append([entries[40*i:40*i+40] for i in range(40)])
    coeffs = (directory / "Polynomial30.lean").read_text().split(":= [", 1)[1].split("]", 1)[0]
    return result, N, w, [int(c) for c in coeffs.split(",")]


def mul(a, b):
    require(all(len(r) == len(b) for r in a), "product dimensions")
    cols = list(zip(*b, strict=True))
    return [[sum(x*y for x,y in zip(r,c,strict=True)) for c in cols] for r in a]


def scaled(x, a):
    return [[x*y for y in r] for r in a]


def diagonal(n, d):
    return [[d if i == j else 0 for j in range(n)] for i in range(n)]


def verify(directory):
    D, N, w, f = read_data(directory)
    H, B = N[:2]
    require(len(f) == 37 and f[-1] == 8, "degree 36")
    E, C = D["EE"], D["CC"]
    ed, cd = D["ed"], D["cd"]
    require(ed > 0 and cd > 0, "correction denominators")
    require(mul(E,E) == D["E2"] and mul(D["E2"],E) == scaled(ed*ed,E), "tripotence")
    require(mul(H,E) == D["HE"] == mul(E,H), "commutation")
    HC, CH = mul(H,C), mul(C,H)
    require(HC == D["HC"] and CH == D["CH"], "commutator products")
    for i in range(40):
        for j in range(40):
            require(ed*(HC[i][j]-CH[i][j]) == 6*cd*ed*(B[i][j]+2560*(i==j))
                    -640*cd*E[i][j], "commutator")
    print("Tripotence and commutator verified.")
    K, Y = D["TK"], D["Extra"]
    g = [[c * 640**(36-k) for k,c in enumerate(f)]]
    require(K[0] == diagonal(40,1)[0] and mul(K[:36],H) == K[1:], "Krylov recurrence")
    require(mul(g,K) == [[0]*40], "first row annihilator")
    require(D["vd"] > 0 and mul(K[:36],D["VK"]) == diagonal(36,D["vd"]), "rank 36")
    for y,lam in zip(Y,[3,-2,-1,-13],strict=True):
        require(mul([y],H) == scaled(640*lam,[y]), "left eigenvector")
        require(sum(c*lam**k for k,c in enumerate(f)) == 0, "extra root")
    require(D["sd"] > 0 and mul(D["SInv"],K[:36]+Y) == diagonal(40,D["sd"]), "basis")
    print("Annihilator and full left basis verified.")
    F = D["F"]
    require([r[0] for r in F] == diagonal(40,1)[0], "initial data")
    c = [[[0]*40 for _ in range(40)] for _ in range(10)]
    for i in range(40):
        c[0][i][i] = 640*w[i]
        for j in range(40):
            for k,matrix in enumerate(N):
                z = matrix[i][j]
                if z:
                    d = 1+w[i]-w[j]-k
                    require(0 <= d <= 9,"weight bound")
                    c[d][i][j] += z
    power = diagonal(40,1)
    for _ in range(9):
        power = mul(power,c[0])
    require(power == diagonal(40,0), "nilpotence")
    def shift(i,d):
        return [math.perm(n,d)*F[i][n-d] if n>=d else 0 for n in range(50)]
    flat = [[x for m in c for x in m[i]] for i in range(40)]
    shifts = [shift(j,d) for d in range(10) for j in range(40)]
    require(mul(flat,shifts) == [[640*n*z for n,z in enumerate(row)] for row in F],
            "coefficient recurrence")
    W = [shift(j,d) for j in range(40) for d in range(5-w[j])]
    require(D["pd"] > 0 and mul(W,D["Pinv"]) == diagonal(50,D["pd"]), "rank 50")
    print("Nilpotence, recurrence through degree 49 and rank 50 verified.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2] / "lean" / "full")
