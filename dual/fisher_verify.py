"""Exact Fisher 3.1 certificates for the 27 nonsplit auxiliary curves."""
from math import gcd
from pathlib import Path
import json
if __package__:
    from .quad_selmer import selmer
else:
    from quad_selmer import selmer


def require(condition, message="invalid certificate"):
    if not condition:
        raise ValueError(message)


def invariants(g):
    a, b, c, d, e = g
    return (12*a*e - 3*b*d + c*c,
            72*a*c*e - 27*a*d*d - 27*b*b*e + 9*b*c*d - 2*c**3)


def model(n, t):
    require(t in (0, -1, 1))
    e = n*t
    return (16*(45*e*e - 12*n*n), 64*(594*e**3 - 216*e*n*n))


def primitive(x):
    h = gcd(*x)
    require(h > 0, "zero polynomial")
    return tuple(v//h for v in x)


def cubic(g):
    # Three times Fisher's cubic invariant z(g), in the basis 1,phi,phi^2.
    a, b, c, d, e = g
    return (3*b*b - 8*a*c, 4*a, 0)


def unit(z, I, J):
    """Check that z is linear and invertible in the cubic algebra."""
    a, b, c = z
    require(c == 0)
    return a**3 - 3*I*a*b*b - J*b**3 != 0


def hessian(g, I):
    # 18 H(x,z) in Fisher (4), as three coefficients in Q[phi].
    a, b, c, d, e = g
    return ((18*b*b - 48*a*c, 24*a, 0),
            (12*(b*c-6*a*d), 12*b, 0),
            (2*(2*c*c-24*a*e-3*b*d) + 4*I, 4*c, -4))


def times(x, y, I, J):
    # Multiplication modulo phi^3 - 3I phi + J.
    a, b, c = x
    d, e, f = y
    h = b*f + c*e
    k = c*f
    return (a*d - J*h, a*e+b*d + 3*I*h - J*k, a*f+b*e+c*d + 3*I*k)


def gamma(g1, g2, R, I, J):
    z1, z2 = cubic(g1), cubic(g2)
    require(unit(z1, I, J) and unit(z2, I, J), "cubic invariant is not a unit")
    z3 = times(times(z1, z2, I, J), times(R, R, I, J), I, J)
    require(unit(z3, I, J), "third cubic invariant is not a unit")
    m = times(z2, R, I, J)
    return primitive([times(m, h, I, J)[2] for h in hessian(g1, I)])


def value(g, x, z):
    return sum(a*x**(len(g)-1-i)*z**i for i, a in enumerate(g))


def primes(a):
    a = abs(a)
    require(a > 0)
    p = 2
    while p*p <= a:
        if a % p == 0:
            yield p
            while a % p == 0:
                a //= p
        p = 3 if p == 2 else p+2
    if a > 1:
        yield a


def places(n, a):
    return [0] + sorted({2, 3, 5, 7, *primes(n), *primes(a)})


def valuation(a, p):
    require(a != 0, "zero Hilbert argument")
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v, a


def leg(a, p):
    require(a % p != 0)
    return int(pow(a, (p-1)//2, p) != 1)


def square(a, p):
    if not p:
        return a >= 0
    if a == 0:
        return True
    v, u = valuation(a, p)
    return v%2 == 0 and (u%8 == 1 if p == 2 else leg(u, p) == 0)


def hilbert(a, b, p):
    require(a != 0 and b != 0)
    if p == 0:
        return int(a < 0 and b < 0)
    r, u = valuation(a, p)
    s, v = valuation(b, p)
    if p == 2:
        return ((u-1)*(v-1)//4 + r*((v*v-1)//8) + s*((u*u-1)//8)) % 2
    return (r*s*((p-1)//2) + s*leg(u, p) + r*leg(v, p)) % 2


def verify(row):
    """Check one certificate and return (n, e/n)."""
    n, t, g1, g2, R, pts = row
    require(0 < n <= 488047 and all(n%(p*p) for p in primes(n)), "range or squarefreeness")
    I, J = model(n, t)
    require(invariants(g1) == invariants(g2) == (I, J), "mismatched invariants")
    D = (-2**24 if t == 0 else 2**21)*n**6
    require(16*(4*I**3 - J**2) == 27*D)
    G = gamma(g1, g2, R, I, J)
    a = g2[0]
    S = places(n, a)
    require(len(pts) == len(S))
    total = 0
    for p, pt in zip(S, pts):
        x, z, u, v = pt
        require((x or z) and (u or v))
        require(square(value(g1, x, z), p), f"first quartic, n={n}, place={p}")
        require(square(value(g2, u, v), p), f"second quartic, n={n}, place={p}")
        total ^= hilbert(a, value(G, x, z), p)
    require(total == 1, f"vanishing pairing at n={n}")
    require(len(selmer(n, t*n)) == 32, f"wrong Selmer count at n={n}")
    return n, t


def verify_all(path=None, expected=None):
    """Check all rows. Optionally match a dictionary n -> e/n, allowing str keys."""
    if path is None:
        path = Path(__file__).with_name("dual_certificates.jsonl")
    certs = {}
    for line in Path(path).read_text(encoding="ascii").splitlines():
        n, t = verify(json.loads(line))
        require(n not in certs, f"duplicate entry at n={n}")
        certs[n] = t
    require(len(certs) == 27, "expected 27 distinct entries")
    if expected is not None:
        require(certs == {int(n): t for n, t in expected.items()}, "model list mismatch")
    return certs


if __name__ == "__main__":
    import sys
    path = sys.argv[1] if len(sys.argv) > 1 else None
    expected = json.loads(Path(sys.argv[2]).read_text()) if len(sys.argv) > 2 else None
    print(len(verify_all(path, expected)), "certified upper bounds of two")
