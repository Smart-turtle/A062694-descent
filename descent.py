"""Local Kummer conditions for E_n: y^2 = x(x-n)(x+n).

Coordinates are two square classes. Rows, vectors and basis elements over
F_2 use Python integers as bit sets. All functions use exact arithmetic.
"""
from functools import lru_cache
from math import prod


def require(ok, msg="certificate check failed"):
    if not ok:
        raise ValueError(msg)


def echelon(vectors):
    pivots = {}
    for row in vectors:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return pivots


def reduce_by(v, pivots):
    for j in sorted(pivots, reverse=True):
        if (v >> j) & 1:
            v ^= pivots[j]
    return v


def nullspace(rows, size):
    """Column solutions of the binary row equations."""
    pivots = echelon(rows)
    for k in range(size):
        if k not in pivots:
            v = 1 << k
            for j in sorted(pivots):
                if (v & pivots[j]).bit_count() & 1:
                    v ^= 1 << j
            yield v


def q2(z):
    """v_2 parity followed by the two bits for the odd part modulo 8."""
    require(z != 0)
    v = (z & -z).bit_length() - 1
    return 4 * (v & 1) + ((z >> v) % 8) // 2


@lru_cache(maxsize=8)
def bad2(t):
    # T_0, T_n, and an auxiliary local point. See docs/algebra.md, §4.
    x = -4 if t % 2 else -3
    require(q2(x * (x - t) * (x + t)) == 0)
    basis = echelon(q2(a) | (q2(b) << 3)
                    for a, b in [(-1, -t), (t, 2), (x, x - t)])
    require(len(basis) == 3)
    return tuple(reduce_by(1 << i, basis) for i in range(6))


@lru_cache(maxsize=250000)
def leg(a, p):
    """Additive quadratic character of a nonzero residue modulo an odd prime."""
    require(a % p != 0)
    return int(pow(a, (p - 1) // 2, p) != 1)


def local_tests(n, factors):
    gens = [-1, 2] + [p for p in factors if p != 2]
    m = len(gens)
    rows = [1 | (1 << m)]  # same sign at infinity

    # Map the two global classes into Q_2*/squares, then quotient
    # by the image of the three local points. Require zero in the quotient.
    proj = bad2(n % (8 if n % 2 else 16))
    columns = []
    for shift in (0, 3):
        for g in gens:
            u = q2(g)
            col = 0
            for k in range(3):
                if (u >> k) & 1:
                    col ^= proj[k + shift]
            columns.append(col)
    for j in range(6):
        row = sum(((v >> j) & 1) << i for i, v in enumerate(columns))
        if row:
            rows.append(row)

    # At p | n odd, remove the two torsion classes using valuation
    # parities, then test the two remaining units for squareness.
    for j, p in enumerate(gens[2:], 2):
        msk = sum(leg(g, p) << i for i, g in enumerate(gens) if g != p)
        rows.append(msk ^ (leg(n // p, p) << j) ^ (leg(-1, p) << (m + j)))
        rows.append((msk << m) ^ (leg(2, p) << j) ^ (leg(-n // p, p) << (m + j)))
    return gens, rows


def image_rank(n, factors):
    """Dimension of Sel_2 modulo the images of the rational 2-torsion."""
    gens, rows = local_tests(n, factors)
    return 2 * len(gens) - len(echelon(rows)) - 2


def classes(n, factors):
    """A basis of the pure Selmer space, represented by positive triples."""
    gens, rows = local_tests(n, factors)
    m = len(gens)
    # T_0 switches both signs. T_n preserves both signs and toggles
    # the 2-bit of the second class. This gives unique representatives.
    basis = nullspace(rows + [1, 1 << (m + 1)], 2 * m)

    def representative(mask):
        return prod(g for i, g in enumerate(gens) if (mask >> i) & 1)

    for v in basis:
        yield tuple(representative(u) for u in (v, v >> m, v ^ (v >> m)))


def sqfree(limit):
    factors = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if factors[p] != []:
            continue
        for i in range(p, limit + 1, p):
            if factors[i] is not None:
                factors[i].append(p)
        for i in range(p * p, limit + 1, p * p):
            factors[i] = None
    for n in range(1, limit + 1):
        if factors[n] is not None:
            yield n, factors[n]
