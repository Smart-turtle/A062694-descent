"""Exact rank lower bounds via one Kummer character on a quadratic field.

Use `python audit/lower.py` to check the standalone JSON witness file.
The proof is in Section 6 of docs/algebra.md. Python 3.9+, no dependencies.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json

ENTRIES = (
    42486, 68839, 80189, 82205, 83845, 88502, 92045, 112326, 116645, 125749,
    142222, 182005, 199805, 202742, 270805, 275286, 282613, 287246, 295222,
    342205, 372742, 392502, 440453, 450079, 473263, 477581, 487302, 488047,
)


def rational_sqrt(x):
    if x < 0:
        return None
    r = Q(isqrt(x.numerator), isqrt(x.denominator))
    return r if r * r == x else None


def quadratic_square(a, b, d):
    """Test if a + b sqrt(d) is a square in Q(sqrt(d))."""
    s = rational_sqrt(a*a - d*b*b)
    if s is None:
        return False
    return any(
        rational_sqrt((a + t)/2) is not None
        and rational_sqrt((a - t)/(2*d)) is not None
        for t in (s, -s)
    )


def check(n, e, points):
    if e not in (0, n, -n) or len(points) != 3:
        raise ValueError(f"Incorrect curve or point count at n={n}")
    d = -1 if e == 0 else 2
    products = [(Q(1), Q(0))]
    # Include the rational point of order two in the independence test.
    for x, y in [["0", "0"]] + points:
        x, y = Q(x), Q(y)
        if y*y != x * (x*x - 6*e*x + 4*n*n - 3*e*e):
            raise ValueError(f"Off-curve point at n={n}")
        a, b = x - 3*e, Q(-2*n)
        products += [(a*u + d*b*v, a*v + b*u) for u, v in products]
    for mask, (a, b) in enumerate(products[1:], 1):
        if quadratic_square(a, b, d):
            raise ValueError(f"Dependent rows at n={n}, mask={mask}")
    return len(products) - 1


def main():
    data = json.loads((Path(__file__).resolve().parents[1] / "data/rank_three.json").read_text(encoding="ascii"))
    if tuple(row["n"] for row in data) != ENTRIES:
        raise ValueError("Incorrect list or order of entries")
    total = 0
    for row in data:
        n = row["n"]
        if n <= 0 or n > 488047 or any(n % (j*j) == 0 for j in range(2, isqrt(n)+1)):
            raise ValueError(f"Range or squarefreeness check failed at n={n}")
        total += check(n, row["e"], row["points"])
    print(f"{len(data)} squarefree entries, {3*len(data)} points, "
          f"{total} nonsquare products. All have rank at least 3.")


if __name__ == "__main__":
    main()
