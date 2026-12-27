"""Check rational points, then find a square evaluation block invertible mod 2.

A rank-three entry needs four columns on a model with one rational
2-torsion generator. A rank-four exclusion needs six on the split model.
"""
from fractions import Fraction as Q
from math import isqrt
from descent import echelon, leg, require

ENTRIES = (
     42486,  68839,  80189,  82205,  83845,  88502,  92045, 112326, 116645, 125749,
    142222, 182005, 199805, 202742, 270805, 275286, 282613, 287246, 295222,
    342205, 372742, 392502, 440453, 450079, 473263, 477581, 487302, 488047,
)


def primes():
    for p in range(3, 2000, 2):
        if all(p % k for k in range(3, isqrt(p) + 1, 2)):
            yield p


def choose(rows, size):
    """Retain enough characters to make the square block have odd determinant."""
    cert = []
    matrix = []
    for p, coordinate, values in rows:
        if not all(x.numerator % p and x.denominator % p for x in values):
            continue
        require(len(values) == size)
        bits = sum(leg(x.numerator * x.denominator, p) << i for i, x in enumerate(values))
        if len(echelon(matrix + [bits])) == len(matrix) + 1:
            matrix.append(bits)
            cert.append([p, coordinate, bits])
        if len(matrix) == size:
            require(len(echelon(matrix)) == size)
            return cert
    raise ValueError("insufficient independent square-class characters")


def dual_rows(n, e, pts):
    """In Q(sqrt(d)) use X - (3e+2n sqrt(d)) at two split embeddings."""
    require(e in (0, n, -n) and len(pts) == 3)
    d = -1 if e == 0 else 2
    xs = [Q(0)]  # the point (0,0) of order 2
    for x, y in pts:
        x, y = Q(x), Q(y)
        require(y != 0 and y*y == x*(x*x - 6*e*x + 4*n*n - 3*e*e))
        xs.append(x)
    for p in primes():
        if n % p:
            for r in range(1, p):
                if (r*r - d) % p == 0:
                    yield p, r, [x - 3*e - 2*n*r for x in xs]


def split_rows(n, pts):
    """Two ordinary Kummer coordinates, including the torsion columns."""
    require(len(pts) == 4)
    pairs = [(Q(-1), Q(-n)), (Q(n), Q(2))]
    for x, y in pts:
        x, y = Q(x), Q(y)
        require(y != 0 and y*y == x*(x-n)*(x+n))
        pairs.append((x, x - n))
    for p in primes():
        if n % p:
            for j in range(2):
                yield p, j, [t[j] for t in pairs]


def verify(data3, data4):
    require(tuple(row["n"] for row in data3) == ENTRIES)
    require(len(data4) == 7)
    blocks = {}
    for row in data3:
        n = row["n"]
        blocks[n] = choose(dual_rows(n, row["e"], row["points"]), 4)
    for text, points in data4.items():
        n = int(text)
        require(n not in blocks)
        blocks[n] = choose(split_rows(n, points), 6)
    return blocks
