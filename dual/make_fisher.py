"""Optional generation of untrusted witnesses with PARI/GP via cypari."""
from fisher_verify import *
from itertools import combinations
from math import comb, isqrt
from time import monotonic
import sys
from cypari import pari as gp
gp.allocatemem(128000000, silent=True)


def shift(g, t):
    # g(x,z+t*x)
    return tuple(sum(g[j]*comb(j, i)*t**(j-i) for j in range(i, 5)) for i in range(5))


def generators(n, t):
    E = gp(f"ellinit([0,{-6*n*t},0,{(4-3*t*t)*n*n},0])")
    I, J = model(n, t)
    for item in gp.ell2cover(E):
        f = item[0]
        g = tuple(int(f.polcoef(i)) for i in range(4,-1,-1))
        i, j = invariants(g)
        scale = isqrt(I//i)
        require(isqrt(scale)**2 == scale)
        g = tuple(a*scale for a in g)
        require(invariants(g) == (I,J))
        for a in (0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6):
            h = shift(g, a)
            if h[0] and unit(cubic(h),I,J):
                yield h
                break
        else:
            raise ValueError("No invertible shift")


def conic(g1, g2, I, J):
    z = times(cubic(g1), cubic(g2), I, J)
    # Work in the rescaled basis 1, phi/M, phi^2/M^2 to aid reduction.
    M = isqrt(abs(I))//4 or 1
    B = [(M*M,0,0),(0,M,0),(0,0,1)]
    def val(a,b):
        return times(z, times(a,b,I,J),I,J)[2]
    H = primitive([val(a,b) for a in B for b in B])
    matrix = gp.matrix(3,3,list(H))
    r = gp.qfsolve(matrix)
    if len(r) != 3:
        raise ValueError("Missing conic solution")
    return primitive(tuple(int(r[i])*B[i][i] for i in range(3)))


def translated(g, x, scale):
    # coefficients for f(x + scale*t) in descending order
    a,b,c,d,e=g
    return (a*scale**4, (4*a*x+b)*scale**3, (6*a*x*x+3*b*x+c)*scale**2,
            (4*a*x**3+3*b*x*x+2*c*x+d)*scale, value(g,x,1))


def findpoint(g, p, G=(0, 0, 1)):
    def good(x,z):
        return value(G,x,z)!=0 and square(value(g,x,z),p)
    for i in range(1,40):
        for x,z in ((i,1),(-i,1),(1,i),(-1,i),(0,1),(1,0)):
            if good(x,z):
                return x,z
    if p==0:
        for z in range(2,200):
            for x in range(-3*z,3*z+1):
                if good(x,z):
                    return x,z
        raise ValueError(f"real point missing {g}")
    def rec(h, X, scale, rev, depth):
        if depth > 12:
            return None
        v = min(valuation(a,p)[0] for a in h if a)
        hh = [a//p**v for a in h]
        roots=[]
        for y in range(p):
            val = value(hh,y,1)
            if val % p == 0:
                roots.append(y)
            if square(val*(p if v%2 else 1),p):
                for j in range(3):
                    q = X+scale*(y+j*p*(4 if p==2 else 1))
                    x,z=(1,q) if rev else (q,1)
                    if good(x,z):
                        return x,z
        for y in roots:
            r=rec(translated(h,y,p), X+scale*y, scale*p, rev,depth+1)
            if r:
                return r
        return None
    if p==2:
        for i in range(40,5000):
            for x,z in ((i,1),(1,i)):
                if good(x,z):
                    return x,z
    for rev,h in [(False,g),(True,g[::-1])]:
        r=rec(h,0,1,rev,0)
        if r:
            return r
    raise ValueError(f"no point at {p}, {g}")


def certificate(n,t):
    I,J=model(n,t)
    gs=list(generators(n,t))
    require(len(gs)==5)
    gs.sort(key=lambda g:abs(g[0]))
    for g2,g1 in combinations(gs,2):
        try:
            R=conic(g1,g2,I,J)
            G=gamma(g1,g2,R,I,J)
            a=g2[0]
            pts=[]
            parity=0
            for p in places(n,a):
                x,z=findpoint(g1,p,G)
                u,v=findpoint(g2,p)
                pts.append((x,z,u,v))
                parity^=hilbert(a,value(G,x,z),p)
            if parity:
                cert=[n,t,g1,g2,R,pts]
                verify(cert)
                return cert
        except Exception as ex:
            print('pair failure',n,t,str(ex)[:180],flush=True)
    raise ValueError(f"no nonzero pair n={n}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: make_fisher.py dual_models.json output.jsonl")
    data = json.loads(Path(sys.argv[1]).read_text())
    certs = []
    for ns, t in data.items():
        st = monotonic()
        certs.append(certificate(int(ns), t))
        print("done", ns, t, round(monotonic() - st, 3), flush=True)
    with Path(sys.argv[2]).open("w", encoding="ascii") as f:
        for cert in certs:
            print(json.dumps(cert, separators=(",", ":")), file=f)
    verify_all(sys.argv[2], data)
