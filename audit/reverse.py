"""Alternative exact checks for points.py and split.py in the A062694 certificate."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
from monsky_check import BOUND, dimension, squarefree, symbol
ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
sys.path.insert(0, str(ROOT))
import descent
import points
import split


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def square(x):
    return x >= 0 and isqrt(x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator


def qdsquare(a, b, d):
    # (r+s sqrt(d))^2=a+b sqrt(d). When b != 0 we have
    # r^2=(a +/- sqrt(a^2-db^2))/2, and s=b/(2r).
    if not b:
        return square(a) or square(a / Q(d))
    t = a*a - d*b*b
    if not square(t):
        return False
    rt = Q(isqrt(t.numerator), isqrt(t.denominator))
    return square((a + rt)/2) or square((a - rt)/2)


def check_points():
    d3, d4, blocks = [json.loads((DATA / f).read_bytes()) for f in
                      ("rank_three.json", "rank_four.json", "blocks.json")]
    supplied = {str(n): v for n, v in points.verify(d3, d4).items()}
    check(supplied == blocks, "point blocks")
    count = 0
    for row in d3:
        n, e = row["n"], row["e"]
        d = -1 if e == 0 else 2
        check(e in (0, n, -n), (n, e))
        cs = [(Q(-3*e), Q(-2*n))]
        for x, y in row["points"]:
            x, y = Q(x), Q(y)
            check(y and y*y == x*((x-3*e)**2-4*n*n*d), (n, x, y))
            cs.append((x-3*e, Q(-2*n)))
        for k in range(1, 5):
            for subset in combinations(cs, k):
                a, b = Q(1), Q(0)
                for x, y in subset:
                    a, b = a*x+b*y*d, a*y+b*x
                check(not qdsquare(a, b, d), (n, "split field", subset))
                count += 1
    for key, row in d4.items():
        n = int(key)
        cs = [(Q(-1), Q(-n)), (Q(n), Q(2))]
        for x, y in row:
            x, y = Q(x), Q(y)
            check(y and y*y == x**3 - n**2*x, (n, x, y))
            cs.append((x, x-n))
        for k in range(1, 7):
            for subset in combinations(cs, k):
                check(not all(square(prod(col)) for col in zip(*subset)), (n, subset))
                count += 1
    print("Point blocks:", len(d3), len(d4), "nonempty products checked:", count)


def vp(a, p):
    if not a:
        raise ArithmeticError("zero valuation")
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e, a


@lru_cache(None)
def h2(a, b):
    # Nonsplitting iff z^2 = a x^2 + b y^2 has no primitive solution
    # modulo 32. A primitive solution lifts since 5 > 2*2.
    odd = {i*i % 32 for i in range(1, 32, 2)}
    all_sq = {i*i % 32 for i in range(32)}
    for x, y in product(all_sq, repeat=2):
        z = (a*x + b*y) % 32
        if z in all_sq and any(j in odd for j in (x, y, z)):
            return 0
    return 1


def hs(a, b, p):
    i, x = vp(a, p)
    j, y = vp(b, p)
    i, j = i % 2, j % 2
    if p == 2:
        return h2((x%8) << i, (y%8) << j)
    if not (i or j):
        return 0
    return symbol(-x*y if i and j else y if i else x, p)


@lru_cache(None)
def root_table(p):
    return {i*i%p: i for i in range(1, p)}


def root(a, b, p, h):
    va, a = vp(a, p)
    vb, b = vp(b, p)
    if va < vb or (va-vb) % 2:
        return None
    if p == 2:
        if (a-b) % 8:
            return None
        roots = list(range(1, 8, 2))
        for j in range(3, h+1):
            mod = 1 << j
            roots = [x for r in roots for x in (r, r + mod)
                     if (b*x*x-a) % (2*mod) == 0]
        x = max(roots)
    else:
        x = root_table(p).get((a*pow(b, -1, p)) % p)
        if x is None:
            return None
        mod = p
        while mod < p**h:
            mod *= mod
            x = (x - (b*x*x-a) * pow(2*b*x, -1, mod)) % mod
    check((b*x*x-a) % p**(h + int(p == 2)) == 0, (a, b, p, h))
    return x*p**((va-vb)//2)

def choices(e, d, p):
    if p == 2:
        for t in (1, 2, 4, 8):
            for x in range(1, 257):
                yield -x, t
                yield x, t
    elif all(z % p for z in d):
        for i in range(1, 6):
            yield 4 + p*i, 1
    else:
        j, = [i for i in range(3) if d[i] % p]
        for i in range(1, 6):
            yield e[j] + d[j]*p*p*(4+p*i), 1


def different_local(e, d, pts, p):
    h = 16
    for x, t in choices(e, d, p):
        terms = [x-r*t*t for r in e]
        if not all(terms):
            continue
        ys = [root(a,b,p,h) for a,b in zip(terms,d)]
        if None in ys:
            continue
        for signs in product((-1, 1), repeat=3):
            vals = []
            for i, (a,b,c) in enumerate(pts):
                j,k = (i+1)%3, (i+2)%3
                y,z = ys[j]*signs[j],ys[k]*signs[k]
                # Evaluate the polar form via q(P+Q)-q(P)-q(Q), divided by 2.
                def quad(u,v,w):
                    return d[j]*u*u - d[k]*v*v + (e[j]-e[k])*w*w
                check(not quad(a,b,c) and gcd(a,b,c)==1, (e,d,i,a,b,c))
                raw = quad(y,z,t)
                check(raw % p**h == 0, (e,d,p,"local point"))
                vals.append((quad(a+y,b+z,c+t)-raw)//2)
            if all(v % p**(h-2*int(p==2)) for v in vals):
                return vals
    raise ArithmeticError((e,d,pts,p))


def count_span(rows):
    a = {0}
    for r in rows:
        a |= {r ^ z for z in a}
    return len(a)


def run():
    check_points()
    ids = list(map(int,(DATA/"split_ids.txt").read_text().split()))
    data = [json.loads(x) for x in (DATA/"conics.jsonl").read_bytes().splitlines()]
    check([n for n, pts in data] == ids == sorted(set(ids)), "keys")
    fac = {n:p for n,p in squarefree(BOUND)}
    result = Counter()
    cases, npts = 0, 0
    for n, conics in data:
        pp = fac[n]
        factors = ([2] if n % 2 == 0 else []) + pp
        size = dimension(n % 2 == 0, pp)
        basis = list(descent.classes(n, factors))
        check(len(basis)==size, (n,"dimension"))
        for d in basis:
            check(all(v>0 and (2*n)%v==0 for v in d) and square(Q(prod(d))), (n,d))
        cols = [(a,b) for a,b,_ in basis] + [(-1,-n),(n,2)]
        def mask(x):
            return int(x<0) | sum((x % p == 0) << i for i,p in enumerate([2]+pp,1))
        check(count_span([mask(a) | (mask(b) << (2+len(pp))) for a,b in cols])
              == 2**(size+2), (n,"dependent classes"))
        mat, rank = split.pairing(n, factors, conics)
        check(count_span(mat)==2**rank, (n,"rank"))
        result[size, rank] += 1
        e = (0,n,-n)
        for d, pts, row in zip(basis, conics, mat):
            newrow = 0
            cases += 1
            for p in [2]+pp:
                v = different_local(e, d, pts, p)
                u = split.local_values(e,d,split.tangents(e,d,pts),p)
                npts += 1
                for i, other in enumerate(basis):
                    x = sum(hs(a,b,p) for a,b in zip(v,other))%2
                    y = sum(hs(a,b,p) for a,b in zip(u,other))%2
                    check(x==y, (n,p,d,other,u,v))
                    newrow ^= x << i
            check(row == newrow, (n,d,row,newrow))
    print("Split IDs:",len(ids),"basis classes:",cases,"local rows:",npts)
    print("Counts by (dimension, pairing rank):",sorted(result.items()))


if __name__ == "__main__":
    run()
