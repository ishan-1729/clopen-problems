"""Independent low-order power-series audit using triangular-lattice walks."""
from collections import Counter
from itertools import product
from functools import cache
from pathlib import Path
import json

from verify_connection import validate, check, S, rank

p, n = 83, 65
moves = ((1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1))


def norm(x,y):
    return max(abs(x),abs(y),abs(x-y))


def representative(x,y):
    a,b,c = sorted((0,x,y))
    return (c-a,min(b-a,c-b))


@cache
def walk(x,y,t):
    if norm(x,y) > t:
        return 0
    if not t:
        return 1
    return sum(walk(*representative(x+u,y+v), t-1) for u,v in moves) % p


fact = [1]
for j in range(1,n+1):
    fact.append(fact[-1]*j % p)


@cache
def term(block):
    if len(block)==1:
        return tuple(walk(*block[0],j)*pow(fact[j],-1,p)%p for j in range(n+1))
    a,b = term(block[:1]),term(block[1:])
    out=[0]*(n+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:n+1-i]):
                out[i+j]+=x*y
    return tuple(x%p for x in out)


def moments(cols):
    # Pass to coordinates in the first two row directions and kill column five.
    x0,y0=cols[-1]
    shifts=[]
    for x,y in cols:
        a,b=2*(x-x0)+(y-y0), (x-x0)+2*(y-y0)
        check(a%15==0 and b%15==0)
        shifts.append((a//15,b//15))
    # Column five has shift zero, so all relevant common coordinates are in [-n,n].
    hist=Counter()
    for x,y in product(range(-n,n+1),repeat=2):
        if sum(norm(x+i,y+j) for i,j in shifts)<=n:
            hist[tuple(sorted(representative(x+i,y+j) for i,j in shifts))]+=1
    out=[0]*(n+1)
    for u,m in hist.items():
        for j,c in enumerate(term(u)): out[j]+=c*m
    return [x%p for x in out]


def audit(data):
    mats=validate(data)
    ys=[moments(data["states"][j]) for j in data["basis"]]
    check([ys[0][i]*fact[i]%p for i in range(4)] == [1,0,30,60])
    w=data["weights"]
    for i in range(40):
        for d in range(-9,n-9+1):
            left=S*(d+1)*ys[i][d+1] if d>=0 else 0
            right=sum(block[i][j]*ys[j][d+k]
                      for k,block in enumerate(mats) if 0<=d+k<=n for j in range(40))
            check((left-right)%p==0)
    rows=[[0]*d + ys[i][:n+1-d] for i in range(40) for d in range(w[i],5)]
    check(len(rows)==50 and rank([r[:50] for r in rows])==50)
    print("Independent walk enumeration confirmed all 40 rows through degree 56 and rank 50.")


if __name__=="__main__":
    audit(json.loads(Path(__file__).with_name("connection.json").read_text()))
