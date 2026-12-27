"""Exact prefix certificate for the two rank-one exclusions in A062694.

Run with Python 3.9 or later. Only the standard library is used.
The coefficient formula and the analytic argument are in docs/analytic.md.
"""

from math import isqrt, prod

R = 8_000_000
SCALE = 100_000_000
FACTORS = {390133: (17, 53, 433), 410822: (17, 43, 281)}


def require(condition):
    if not condition:
        raise AssertionError("Invalid prefix certificate")


def untwisted(odd):
    # Position j holds the coefficient of E_1 or E_2 at m = 4*j + 1.
    coeff = [0] * ((R + 3) // 4)
    for x in range(1, isqrt(R) + 1, 2):
        offset = (x * x - 1) // 4
        term = x if x % 4 == 1 else -x
        coeff[offset] += term
        for v in range(1, isqrt(R - x * x) // 2 + 1):
            # y = 2*v and y = -2*v make equal contributions.
            coeff[offset + v * v] += -2 * term if odd and v % 2 else 2 * term
    return coeff


def legendre_table(p):
    require(p > 2 and all(p % j for j in range(2, isqrt(p) + 1)))
    chi = [-1] * p
    chi[0] = 0
    for j in range(1, p):
        chi[j * j % p] = 1
    return chi


def check(n, primes):
    d = n if n % 2 else n // 2
    require(prod(primes) == d and len(set(primes)) == len(primes))
    require(n % 8 in (5, 6))
    conductor = (32 if n % 2 else 64) * d**2
    require(100**2 < conductor < 2_400_000**2)
    tables = [legendre_table(p) for p in primes]
    coeff = untwisted(n % 2 == 1)
    total = 0
    minimum = None
    for j, a in enumerate(coeff):
        m = 4 * j + 1
        for chi in tables:
            a *= chi[m % len(chi)]
        require(abs(a) <= 2 * m)
        # Python integer division rounds toward minus infinity for both signs.
        total += (SCALE * a) // m
        minimum = total if minimum is None else min(minimum, total)
    require(coeff[0] == 1 and len(coeff) == 2_000_000)
    require(minimum == SCALE)
    print(n, conductor, len(coeff), minimum, total)


if __name__ == "__main__":
    print("n conductor prefixes minimum final")
    for n, factors in FACTORS.items():
        check(n, factors)
