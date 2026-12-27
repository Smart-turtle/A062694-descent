"""Independent Monsky matrix check for E_n: y^2 = x^3 - n^2*x, 1 <= n <= 488047.

Run with Python 3.10+ and no external packages. The optional argument
is a two-column TSV of all rows with pure 2-Selmer dimension >= 4.
"""
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

BOUND = 488047


def squarefree(bound):
    # An odd smallest-prime-divisor sieve. Handle v_2 separately.
    factor = list(range(bound + 1))
    for p in range(3, isqrt(bound) + 1, 2):
        if factor[p] == p:
            for m in range(p * p, bound + 1, 2 * p):
                if factor[m] == m:
                    factor[m] = p
    for n in range(1, bound + 1):
        if n % 4 == 0:
            continue
        m = n if n % 2 else n // 2
        primes = []
        while m != 1:
            p = factor[m]
            m //= p
            if m % p == 0:
                break
            primes.append(p)
        else:
            yield n, primes


@lru_cache(maxsize=100000)
def symbol(a, p):
    """Additive Legendre symbol by binary Jacobi reciprocity."""
    a %= p
    s = 0
    while a:
        while not a % 2:
            a //= 2
            s ^= int(p % 8 in (3, 5))
        s ^= int(a % 4 == p % 4 == 3)
        a, p = p % a, a
    if p != 1:
        raise ValueError("Non-coprime Legendre symbol")
    return s


def monsky(even, primes):
    """Produce column masks, using A[i,j] = [p_j / p_i] off the diagonal."""
    k = len(primes)
    rows = []
    for i, p in enumerate(primes):
        r = sum(symbol(q, p) << j for j, q in enumerate(primes) if i != j)
        rows.append(r | ((r.bit_count() % 2) << i))
    left, right = [], []
    for j, p in enumerate(primes):
        col = sum(((r >> j) & 1) << i for i, r in enumerate(rows))
        d2 = int(p % 8 in (3, 5)) << j
        dm = int(p % 4 == 3) << j
        top_left = rows[j] ^ d2 if even else col ^ d2 ^ dm
        top_right = dm if even else d2
        left.append(top_left | (d2 << k))
        right.append(top_right | ((col ^ d2) << k))
    return left, right


def subset_sums(cols):
    values = [0]
    for col in cols:
        values += [x ^ col for x in values]
    return values


def dimension(even, primes):
    left, right = monsky(even, primes)
    freq = Counter(subset_sums(left))
    size = sum(freq[x] for x in subset_sums(right))
    if not size or size & (size - 1):
        raise ArithmeticError("Kernel size is not a power of two")
    return size.bit_length() - 1


def scan():
    counts, by_k, selected = Counter(), Counter(), []
    for n, primes in squarefree(BOUND):
        s = dimension(n % 2 == 0, primes)
        counts[s] += 1
        by_k[len(primes), s] += 1
        if s >= 4:
            selected.append((n, s))
    print("Squarefree count:", sum(counts.values()))
    print("Dimension counts:", sorted(counts.items()))
    print("k = 0, 2:", sorted((k, s, c) for (k, s), c in by_k.items() if k in (0, 2)))
    print("Dimension >= 4:", len(selected))
    return selected


if __name__ == "__main__":
    selected = scan()
    if len(sys.argv) == 2:
        lines = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
        expected = [tuple(map(int, line.split("\t"))) for line in lines]
        if selected != expected:
            raise SystemExit(f"First discrepancies: {sorted(set(selected) ^ set(expected))[:10]}")
        print("All ordered TSV rows agree.")
    else:
        print("Use an optional TSV argument to compare the selected rows.")
