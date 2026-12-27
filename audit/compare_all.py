"""Optional comparison with the separate full local descent implementation.

Run from any location. Supply the directory containing descent.py as
an optional argument. No files are written by this script.
"""
import sys
from collections import Counter
from itertools import zip_longest
from pathlib import Path

from monsky_check import BOUND, squarefree, dimension

sys.dont_write_bytecode = True
base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
sys.path.insert(0, str(base.resolve()))
import descent as descend


def local_check():
    # Three bits represent a 2-adic class. The lower two are the odd
    # residue divided by two and rounded down, the upper is valuation parity.
    def bits(a):
        v = 0
        while a % 2 == 0:
            a //= 2
            v ^= 1
        return v * 4 + (a % 8) // 2

    def pair(a, b):
        return bits(a) | (bits(b) << 3)

    for n in (1, 3, 5, 7, 2, 6, 10, 14):
        w = pair(1, 5) if n % 2 else pair(5, 5 - n)
        span = {0}
        for g in (pair(-1, -n), pair(n, 2), w):
            span |= {x ^ g for x in span}
        images = descend.bad2(n)
        observed = set()
        for x in range(64):
            rem = 0
            for i, v in enumerate(images):
                if (x >> i) & 1:
                    rem ^= v
            if rem == 0:
                observed.add(x)
        if len(span) != 8 or observed != span:
            raise RuntimeError(("2-adic image", n, span, observed))
    print("All 64 pairs in each of eight 2-adic square classes agree.")


def compare():
    k2 = Counter()
    nchecked = 0
    scans = zip_longest(squarefree(BOUND), descend.sqfree(BOUND))
    for (n, pp), (m, ps) in scans:
        if n != m or pp != [p for p in ps if p > 2]:
            raise RuntimeError((n, pp, m, ps))
        s = dimension(n % 2 == 0, pp)
        other = descend.image_rank(n, ps)
        if s != other or s % 2 != (n % 8 in (5, 6, 7)):
            raise RuntimeError((n, s, other))
        if len(pp) == 2:
            k2[n % 2, s] += 1
            p, q = pp
            z = p % 8 == q % 8 == 1 and pow(q, (p - 1) // 2, p) == 1
            if (s == 4) != z:
                raise RuntimeError((n, pp, s, z))
        if not pp or s >= 6 or n == BOUND:
            print(n, pp, s)
        nchecked += 1
    print("k=2 by (n%2, dimension):", sorted(k2.items()))
    print("Full local comparison succeeded:", nchecked)


if __name__ == "__main__":
    local_check()
    compare()
