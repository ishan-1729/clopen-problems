"""Exact finite checks for the graph construction and the kernel estimates."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from random import Random


def check(test, *context):
    if not test:
        raise AssertionError(context)


def painting(m, mask):
    return {pair: (mask >> i) & 1
            for i, pair in enumerate(combinations_with_replacement(range(m), 2))}


def edges(c, m, n, shade):
    ans = [set() for _ in range(n + 4)]
    for i,j in combinations(range(n + 4), 2):
        if j < 4:
            bit = int(j == i+1)
        elif i < 4:
            bit = int(i == 0)
        else:
            bit = c[tuple(sorted(((i-4)%m,(j-4)%m)))]
        if bit == shade:
            ans[i].add(j)
            ans[j].add(i)
    return ans


def flood(g, i=0):
    seen={i}
    q=[i]
    while q:
        i=q.pop()
        for j in g[i]-seen:
            seen.add(j)
            q.append(j)
    return seen


def graph_checks():
    trials = 0
    for m in range(1,5):
        for mask in range(1 << (m*(m+1)//2)):
            c=painting(m,mask)
            for n in (0,m,m+1,2*m-1,2*m,3*m+1):
                g,h=edges(c,m,n,0),edges(c,m,n,1)
                allv=set(range(n+4))
                check(flood(g)==flood(h)==allv,m,mask,n)
                for i in allv:
                    check(not g[i] & h[i] and g[i] | h[i] == allv-{i})
                trials+=1
    print("Connected complementary pairs:",trials)
    cuts=0
    for m in range(1,10):
        for n in range(m,3*m+2):
            for T in range(1<<m):
                removed=[i for i in range(n) if (T >> (i % m)) & 1]
                check(len(removed)*m <= 2*n*T.bit_count())
                check(len({(i%m,i//m) for i in removed})==len(removed))
                cuts+=1
    print("Cyclic label cuts:",cuts)


def rectangle_checks():
    # Exhaustively count arbitrary colorings of small disjoint collections.
    for sizes in product(range(4),repeat=3):
        h=max(sizes)
        cells=[]
        off=0
        for size in sizes:
            cells.append(((1<<size)-1)<<off)
            off+=size
        for bit in (0,1):
            bad=sum(all((p&cell)!=bit*cell for cell in cells) for p in range(1<<off))
            check(Q(bad,1<<off) <= (1-Q(1,1<<h))**len(cells),sizes,bit)
    # Check a full singleton rectangle property by direct enumeration.
    # For each left k-set, fewer than k outside points can avoid all edges of a color.
    m,k=15,4
    rng=Random(20261220)
    labels=set(range(m))
    for _ in range(5000):
        c=painting(m,rng.getrandbits(m*(m+1)//2))
        neighbors=[{i for i in labels if c[min(i,j),max(i,j)]} for j in range(m)]
        if all(len(set.intersection(*(neighbors[x] if bit else labels-neighbors[x]
                                       for x in L))-set(L))<k
               for L in combinations(range(m),k) for bit in (0,1)):
            break
    else:
        raise AssertionError("No singleton rectangle example")
    for bit in (0,1):
        adj=[n if bit else labels-n for n in neighbors]
        for drop in range(m):
            D={drop}
            T=D|{i for i in labels if len(adj[i]-D)<=1}
            check(len(T)<=len(D)+k)
            check(all(adj[i]-D-{j} for i in labels-T for j in labels))
        # Singletons with the pairwise-touch property form a clique.
        check(not any(all(j in adj[i] for i,j in combinations(S,2))
                      for S in combinations(range(m),2*k)))
    print("Disjoint-cell counting and singleton rectangle, thinning and neighbor tests passed.")


def rank(a):
    piv={}
    for r in a:
        row=list(map(Q,r))
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in piv:
                piv[j]=[x/row[j] for x in row]
                break
            row=[x-row[j]*v for x,v in zip(row,piv[j])]
    return len(piv)


def quad(m,x):
    return sum(x[i]*sum(c*y for c,y in zip(r,x)) for i,r in enumerate(m))


def principal(m,T):
    return [[m[i][j] for j in T] for i in T]


def cube_check(d):
    # A d-cube has eigenvalues d-2k on parity characters of weight k.
    # B = adjacency/(d-2). Double every vertex with a strongly tied leaf.
    # The internal edge contributes lambda*(root-leaf)^2 to the quadratic form.
    n=2**d
    lam=128
    b=[[Q(int((i^j).bit_count()==1), d-2) for j in range(n)] for i in range(n)]
    a=[[int(i==j)-b[i][j] for j in range(n)] for i in range(n)]
    m=[[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        m[i][:n]=a[i]
        m[i][i]+=lam
        m[n+i][n+i]=lam
        m[n+i][i]=m[i][n+i]=-lam
    check(rank(m)==2*n-d)
    for mask in range(n):
        v=[(-1)**((i&mask).bit_count()) for i in range(n)]
        eigen=1-Q(d-2*mask.bit_count(),d-2)
        check(quad(m,v+v)==n*eigen)
        check(all(sum(c*x for c,x in zip(row,v))==eigen*y for row,y in zip(a,v)))
    for i in range(2*n):
        check(m[i][i%n]+m[i][i%n+n]==int(i<n))
    for i,j in combinations(range(n),2):
        check(-sum(m[u][v] for u in (i,i+n) for v in (j,j+n))==b[i][j])
    # The kernel restricted to characters avoiding a coordinate constraint.
    def f(i):
        return (-1)**(i&1) - (-1)**((i>>1)&1)
    x=[f(i) for i in range(n)]*2
    check(all(sum(c*y for c,y in zip(r,x))==0 for r in m))
    check(x[0]==0 and max(t*t for t in x)*2*n > sum(t*t for t in x))
    for i in range(n):
        check(abs(x[i])<=sum(b[i][j]*abs(x[j]) for j in range(n)))
    rng=Random(999+d)
    for _ in range(10):
        y=[rng.randint(-4,4) for _ in range(2*n)]
        check(quad(m,y)==quad(a,y[:n])+lam*sum((y[i]-y[i+n])**2 for i in range(n)))
        for i in range(n):
            lap=-2*m[i][i+n]*(y[i]-y[i+n])**2
            check((y[i]-y[i+n])**2<=Q(1,16)**2*lap)
        s=[Q(rng.randrange(1,5),2) for _ in range(2*n)]
        ms=[[m[i][j]*s[i]*s[j] for j in range(2*n)] for i in range(2*n)]
        check(quad(ms,y)==quad(m,[u*v for u,v in zip(s,y)]))
    print("Doubled cube:",2*n,"vertices, nullity",d,"and one negative direction.")


def sap(m):
    # One unknown per nonedge of the graph determined by the sign pattern.
    n=len(m)
    blanks=[(u,v) for u,v in combinations(range(n),2) if not m[u][v]]
    equations=[[(m[i][u] if j==v else 0)+(m[i][v] if j==u else 0) for u,v in blanks]
               for i,j in product(range(n),repeat=2)]
    return rank(equations)==len(blanks)


def arnold_checks():
    # Complete graphs admit the all-negative rank-one witness.
    # A negative diagonal with at least two isolated null coordinates violates SAP.
    for n in range(3,8):
        complete=[[-1]*n for _ in range(n)]
        isolated=[[0]*n for _ in range(n)]
        isolated[0][0]=-1
        check(rank(complete)==rank(isolated)==1)
        check(sap(complete) and not sap(isolated))
    print("Strong Arnold tests on equal-rank witnesses of both types passed.")


def cut_checks():
    # The tail of a well-signed connected Laplacian stays of index at most one.
    # A nonempty proper principal cut of the Laplacian is positive definite.
    for shade in (0,1):
        g=edges(painting(4,393),4,11,shade)
        n=len(g)
        m=[[len(g[i]) if i==j else -int(j in g[i]) for j in range(n)] for i in range(n)]
        check(rank(m)==n-1)
        tail=principal(m,range(4,n))
        check(rank(tail)==n-4)
        for T in range(16):
            S=[i for i in range(n-4) if not ((T>>(i%4))&1)]
            check(rank(principal(tail,S))==len(S))
    print("Graph matrix and principal tail checks passed.")


if __name__=="__main__":
    graph_checks()
    rectangle_checks()
    cut_checks()
    arnold_checks()
    for dimension in (4,5):
        cube_check(dimension)
