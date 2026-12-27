"""Cassels pairings on the split congruent-number models, using only integers.

The only auxiliary input is a list of small integer points on ternary
quadrics. Their equations and primitivity are checked before every use.
See docs/pairing.md for the theorem, local choices, and precision proof.
"""
from functools import lru_cache
from itertools import product
from math import gcd

from descent import classes, echelon, leg, q2, require


def strip(a, p):
    require(a != 0)
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v, a


def hilbert(a, b, p):
    """Return 0 for symbol +1 and 1 for -1."""
    u, x = strip(a, p)
    v, y = strip(b, p)
    if p == 2:
        return (((x - 1) // 2) * ((y - 1) // 2)
                + u * ((y*y - 1) // 8) + v * ((x*x - 1) // 8)) % 2
    return (u*v*((p - 1)//2) + u*leg(y, p) + v*leg(x, p)) % 2


@lru_cache(maxsize=64)
def roots(p):
    return {j*j % p: j for j in range(1, (p+1)//2)}


def sqrt_ratio(a, b, p, digits):
    """Approximate an integral p-adic square root of a/b mod p^digits."""
    u, a = strip(a, p)
    v, b = strip(b, p)
    require(u >= v and (u - v) % 2 == 0)
    h = digits + int(p == 2)
    modulus = p**h
    z = a * pow(b, -1, modulus) % modulus
    if p == 2:
        require(z % 8 == 1)
        r = 1
        for i in range(3, h):
            if ((r*r - z) >> i) & 1:
                r += 1 << (i - 1)
    else:
        r = roots(p)[z % p]
        inv = pow(2*r, -1, p)
        length = p
        for _ in range(1, h):
            r += length * (((z - r*r) // length * inv) % p)
            length *= p
    require((r*r - z) % modulus == 0)
    return r * p**((u-v)//2)


def coordinates(e, d, p):
    """Yield the common numerator X and the homogeneous coordinate t."""
    if p == 2:
        for t in (1, 2, 4):
            for x in range(1, 257):
                z = [x - r*t*t for r in e]
                if all(a and q2(a) == q2(b) for a, b in zip(z, d)):
                    yield x, t
    elif all(b % p for b in d):
        for shift in range(5):
            yield 1 + shift*p, 1
    else:
        i, = [j for j, b in enumerate(d) if b % p]
        for shift in range(5):
            yield e[i] + p*p*d[i]*(1 + shift*p), 1


def tangents(e, d, points):
    """Coefficients of L_i in coordinates Gamma_j, Gamma_k, t."""
    require(len(points) == 3)
    L = []
    for i, pt in enumerate(points):
        j, k = (i + 1) % 3, (i + 2) % 3
        a, b, c = pt
        require(gcd(a, b, c) == 1)
        row = (d[j]*a, -d[k]*b, (e[j] - e[k])*c)
        require(sum(x*y for x, y in zip(row, pt)) == 0)
        L.append(row)
    return L

def local_values(e, d, L, p):
    """Only return values with enough guaranteed digits for Hilbert symbols."""
    for x, t in coordinates(e, d, p):
        for digits in (9, 18, 36):
            y = [sqrt_ratio(x - r*t*t, b, p, digits) for r, b in zip(e, d)]
            # An error divisible by p^digits in every coordinate gives
            # at least the same absolute accuracy in the integral forms.
            threshold = p**(digits - (2 if p == 2 else 0))
            for signs in product((1, -1), repeat=3):
                z = [a*s for a, s in zip(y, signs)]
                values = [u*z[(i+1)%3] + v*z[(i+2)%3] + w*t
                          for i, (u, v, w) in enumerate(L)]
                if all(a % threshold for a in values):
                    return values
    raise ValueError(f"No certified choice of local point at p={p}, roots={e}, class={d}")


def pairing(n, factors, conics):
    """Return the bit rows and rank of the pairing in the chosen basis."""
    e = (0, n, -n)
    basis = list(classes(n, factors))
    require(len(conics) == len(basis))
    matrix = []
    for d, pts in zip(basis, conics):
        L = tangents(e, d, pts)
        row = 0
        for p in sorted({2, *factors}):
            vals = local_values(e, d, L, p)
            for j, other in enumerate(basis):
                entry = sum(hilbert(a, b, p) for a, b in zip(vals, other))
                row ^= (entry % 2) << j
        matrix.append(row)
    for i, row in enumerate(matrix):
        require((row >> i) & 1 == 0, f"nonzero diagonal at {n}, {i}")
        for j in range(i):
            require(((row >> j) ^ (matrix[j] >> i)) & 1 == 0,
                    f"asymmetry at {n}, {i}, {j}")
    return matrix, len(echelon(matrix))
