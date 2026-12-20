"""Exact finite checks for Prescribed-Graph-Transport. Standard library only."""
from fractions import Fraction as F
from itertools import product, combinations

def neighborhood(n, edges):
    N = [{i} for i in range(n)]
    for i, j in edges:
        N[i].add(j)
        N[j].add(i)
    return N

def certificates(N, z, prices, p):
    # All maximal cliques are enumerated by a recursive search.
    # A feasible z gives an upper bound. Nonnegative tight prices with
    # incidence sums z_i^(-p) give a matching allocation certificate.
    def check(prefix, allowed):
        if not allowed:
            assert sum(z[i] for i in prefix) <= 1
        while allowed:
            v = allowed.pop()
            check(prefix+[v], allowed.intersection(N[v]))
    check([], set(range(len(N))))
    loads = [F(0)]*len(N)
    for C, u in prices:
        assert u > 0 and len(set(C)) == len(C)
        assert all(j in N[i] for i in C for j in C)
        assert sum(z[i] for i in C) == 1
        for i in C:
            loads[i] += u*z[i]**p
    assert all(v == 1 for v in loads)
    P = sum(u for C, u in prices)
    assert P == sum(v**(1-p) for v in z)
    return P

def examples():
    # A non-transitive star and C5 at p=3.
    star = neighborhood(9, [(0,j) for j in range(1,9)])
    cycle = neighborhood(5, [(i,(i+1)%5) for i in range(5)])
    zs = [F(1,3)]+[F(2,3)]*8
    zc = [F(1,2)]*5
    ps = [((0,j),F(27,8)) for j in range(1,9)]
    pc = [((i,(i+1)%5),F(4)) for i in range(5)]
    assert certificates(star,zs,ps,3) == 27
    assert certificates(cycle,zc,pc,3) == 20
    N = [{5*k+l for k in star[i] for l in cycle[j]}
         for i in range(9) for j in range(5)]
    z = [a*b for a in zs for b in zc]
    prices = [(tuple(5*i+j for i in C for j in H),u*v)
              for C,u in ps for H,v in pc]
    assert certificates(N,z,prices,3) == 540
    print('Exact primal and dual values at p=3: star 27, five-cycle 20, strong product 540')
    count = 0
    for m in range(2,8):
        D = 2*m
        full = neighborhood(D, combinations(range(D),2))
        deleted = [row-{i^1} for i,row in enumerate(full)]
        for p in (3,4,5,8):
            P = certificates(full,[F(1,D)]*D,[(tuple(range(D)),F(D**p))],p)
            prices = [(tuple(2*i+bit for i,bit in enumerate(bits)),
                       F(m**p,2**(m-1))) for bits in product(range(2),repeat=m)]
            P1 = certificates(deleted,[F(1,m)]*D,prices,p)
            assert P1/P == F(1,2**(p-1))
            count += 1
    print(count,'exact missing-matching ratios certified')

def signs():
    n=0
    for x in product((-1,1), repeat=5):
        b1=sum(x[i]*x[(i+1)%5] for i in range(5))
        b2=sum(x[i]*x[(i+2)%5] for i in range(5))
        assert 2*b1 <= 5+b2
        n+=1
    print(n,'sign configurations passed')
    for p in range(3,10):
        for j in range(101):
            x=F(j,20)
            gap=x**p-1-F(p,2)*(x*x-1)-(F(p,2)-1)*(x-1)**2
            assert gap==x*(x**(p-1)-(p-1)*x+p-2) and gap>=0
    print('707 rational tangent identities passed')

def selection():
    # All labelled five-vertex graphs. r=1,2,3 with p=3,5.
    edges=list(combinations(range(5),2))
    masses=[]
    for x in product((0,1,4),repeat=5):
        B=sum(x)
        if not B:
            continue
        tests=[r for p in (3,5) for r in (1,2,3)
               if B**p > 2**p*r**(p-1)*sum(y**p for y in x)]
        masses.append((x,B,tests))
    checked=0
    conflicts=0
    for mask in range(1<<len(edges)):
        N=neighborhood(5,[e for j,e in enumerate(edges) if (mask>>j)&1])
        D=max(map(len,N))
        overlaps=[[len(A&B) for B in N] for A in N]
        for i,row in enumerate(overlaps):
            assert sum(row)==sum(len(N[k]) for k in N[i])<=D*D
        for x,B,tests in masses:
            high=[i for i in range(5) if x[i] and
                  4*sum(x[j] for j in N[i])>=3*B]
            for r in tests:
                assert all(overlaps[i][j]>r for i,j in combinations(high,2))
                live=[i for i in high if not any(x[j] and j not in N[i]
                      and overlaps[i][j]>r for j in range(5))]
                conflicts+=len(live)<len(high)
                assert all(j in N[i] for i,j in combinations(live,2))
                checked+=1
    assert conflicts>0
    print('1024 labelled graphs,',checked,'active overlap tests,',conflicts,'with conflict deletions')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    examples()
    signs()
    selection()
    print('Finite checks passed. No stochastic limit or analytic expansion is certified by this script.')
