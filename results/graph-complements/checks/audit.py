"""Independent adversarial audit. No imports from verify.py or floating-point tests."""
from fractions import Fraction as Rational
from itertools import combinations, product


def demand(c,*context):
    if not c:
        raise ArithmeticError(context)


def indices(bits):
    while bits:
        bit=bits&-bits
        yield bit.bit_length()-1
        bits-=bit


def determinants(A):
    """One expansion by minors, memoized by both row and column sets."""
    n=len(A)
    cache={(0,0):1}

    def det(r,c):
        key=(r,c)
        if key not in cache:
            i=next(indices(r))
            cache[key]=sum((-1)**k*A[i][j]*det(r^(1<<i),c^(1<<j))
                           for k,j in enumerate(indices(c)) if A[i][j])
        return cache[key]
    return [det(s,s) for s in range(1<<n)]


def exhaustive():
    # All four-vertex graphs and all diagonal choices from {-1,0,1,2}.
    # det(t I + M) has only real roots. Hence its sign changes count
    # negative eigenvalues, and trailing zeros count zero eigenvalues.
    V=range(4)
    supports=range(16)
    subs=[[u for u in supports if u&s==u] for s in supports]
    tested=touch=strong=detcuts=0
    for adj in product((0,-1),repeat=6):
        M=[[0]*4 for _ in V]
        for (i,j),a in zip(combinations(V,2),adj):
            M[i][j]=M[j][i]=a
        for diag in product((-1,0,1,2),repeat=4):
            for i in V:
                M[i][i]=diag[i]
            minors=determinants(M)
            coeff=[sum(x for s,x in enumerate(minors) if s.bit_count()==j) for j in range(5)]
            nz=[x for x in coeff if x]
            index=sum(a*b<0 for a,b in zip(nz,nz[1:]))
            if index>1:
                continue
            tested+=1
            bad={s for s in supports if any(minors[t]<0 for t in subs[s])}
            demand(bool(bad)==(index==1),M,index)
            for s,t in combinations(bad,2):
                if not s&t:
                    touch+=1
                    demand(any(M[i][j]<0 for i in indices(s) for j in indices(t)),M,s,t)
            # A real symmetric principal matrix has rank equal to the largest
            # order of a nonsingular principal minor. Check every principal cut.
            ranks=[max(t.bit_count() for t in subs[s] if minors[t]) for s in supports]
            demand(ranks[-1]==max(j for j,x in enumerate(coeff) if x))
            for s in supports:
                detcuts+=1
                gap=4-s.bit_count()
                demand(0<=ranks[-1]-ranks[s]<=2*gap,M,s)
                # For a positive semidefinite set containing j, any null
                # vector on the other vertices must vanish at neighbors of j.
                if s in bad:
                    continue
                for j in indices(s):
                    t=s^(1<<j)
                    if minors[t]!=0:
                        continue
                    for i in indices(t):
                        if M[j][i]<0:
                            strong+=1
                            demand(ranks[t^(1<<i)]==ranks[t]-1,M,s,i,j)
    demand(tested>0 and touch>0 and strong>0)
    print("Index at most one:",tested,"matrices,",detcuts,"principal cuts,",
          touch,"disjoint negative pairs,",strong,"singular extension checks.")


def q(b,x):
    return sum(x[i]*(x[i]-sum(t*v for t,v in zip(row,x))) for i,row in enumerate(b))


def propagation():
    # Kernel witnesses in units of 1/5. The cut level is selected on 100 dyadic scales.
    # Use integer arithmetic first, then exact fractions for any adverse edge.
    violations=0
    k=Rational(1,2)
    D=2
    levels=[k/D/2**j for j in range(1,101)]
    for weights in product(range(5),repeat=3):
        B=[[0]*3 for _ in range(3)]
        for (i,j),w in zip(combinations(range(3),2),weights):
            B[i][j]=B[j][i]=w
        if max(map(sum,B))>4:
            continue
        for f in product(range(6),repeat=3):
            if sum(x*x for x in f)>25:
                continue
            if any(2*x>sum(a*y for a,y in zip(row,f)) for x,row in zip(f,B)):
                continue
            for i,j in product(range(3),repeat=2):
                if B[i][j]*f[j]<=2*f[i]+5:
                    continue
                violations+=1
                b=[[Rational(x,2) for x in row] for row in B]
                # Also include a tiny positive coordinate below the largest cut levels.
                v=[Rational(x,5) if x else Rational(1,2**35) for x in f]
                if (sum(x*x for x in v)>1 or b[i][j]*v[j]<=v[i]+k or
                        any(x>sum(a*y for a,y in zip(row,v))+levels[-1]
                            for x,row in zip(v,b))):
                    v=list(map(lambda x:Rational(x,5),f))
                demand(all(x<=sum(a*y for a,y in zip(row,v))+levels[-1]
                           for x,row in zip(v,b)))
                costs=[(1+D)*t*sum(x for x in v if x>=t) for t in levels]
                demand(sum(costs)<=2*(1+D))
                t=next(t for t,c in zip(levels,costs) if c<=k*k/4)
                w=[x if x>=t else 0 for x in v]
                demand(w[j]==v[j] and q(b,w)<=k*k/4)
                w[i]+=k
                demand(q(b,w)<-k*k/2)
    demand(violations>0)
    print("Adverse propagation edges producing a short negative vector:",violations)


def guardrails():
    # Two identical cells cannot be treated as independent events.
    demand(Rational(1,2)>Rational(1,2)**2)
    # Removing the extra neighbor in pruning leaves a singular singleton.
    M=[[0,-1],[-1,2]]
    demand(determinants(M)==[1,0,2,-1])
    # Allowing positive off-diagonal entries invalidates strict extension.
    u=(1,-1,-1)
    M=[[a*b for a in u] for b in u]
    x=(1,1,0)
    demand(min(determinants(M))>=0 and M[2][0]<0 and x[0] and not x[2])
    demand(all(sum(a*y for a,y in zip(row,x))==0 for row in M))
    # Two negative directions can be supported on disjoint nonadjacent sets.
    demand(determinants([[-1,0],[0,-1]])==[1,-1,-1,1])
    # Merely adjoining a universal vertex disconnects the complement.
    # For each tail on three vertices its universal vertex becomes isolated.
    for e in product([0,1],repeat=3):
        edges={(0,i) for i in range(1,4)}
        edges.update(pair for pair,b in zip(combinations(range(1,4),2),e) if b)
        comp=set(combinations(range(4),2))-edges
        demand(all(0 not in pair for pair in comp))
    print("Negative controls confirmed the need for separation, signs, index and the connector.")


if __name__=="__main__":
    guardrails()
    propagation()
    exhaustive()
