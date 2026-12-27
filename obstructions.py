"""Extract two explicit, independent obstructed covers for each entry."""
from itertools import combinations

from descent import classes, require
from split import hilbert, local_values, tangents


def witness(n, factors, conics, matrix):
    basis = list(classes(n, factors))
    e = (0, n, -n)
    # Choose a short pair among basis vectors with nontrivial pairing.
    pairs = ((i, j) for i, j in combinations(range(len(matrix)), 2)
             if (matrix[i] >> j) & 1)
    i, j = min(pairs, key=lambda ij: max(max(basis[k]) for k in ij))
    d, other = basis[i], basis[j]
    L = tangents(e, d, conics[i])
    negative = []
    for p in sorted({2, *factors}):
        vals = local_values(e, d, L, p)
        if sum(hilbert(x, y, p) for x, y in zip(vals, other)) % 2:
            negative.append(p)
    require(len(negative) % 2 == 1)
    return [n, d[0], d[1], other[0], other[1], i, j, " ".join(map(str, negative))]
