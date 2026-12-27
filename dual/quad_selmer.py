"""Exact Kummer images for the three 2-isogenous models of E_n."""
from math import isqrt
from itertools import product


def odd_primes(n):
    if n % 2 == 0:
        n //= 2
    primes = []
    p = 3
    while p*p <= n:
        if n % p == 0:
            primes.append(p)
            n //= p
        p += 2
    if n != 1:
        primes.append(n)
    return primes


def mul(x, y, d):
    a, b = x
    c, e = y
    return (a*c + d*b*e, a*e + b*c)


def norm(x, d):
    a, b = x
    return a*a - d*b*b


def prime_above(p, d):
    # A found norm +/-p certifies its own prime factorization.
    for b in range(1, isqrt(2*p)+2):
        for v in (d*b*b+p, d*b*b-p):
            if v >= 0 and isqrt(v)**2 == v:
                return (isqrt(v), b)
    raise ValueError(f"Missing split prime generator for {p}")


def binary_span(rows):
    s = {0}
    for x in rows:
        s |= {r ^ x for r in s}
    return s


def local_two(d, sign):
    def mod8(z):
        return tuple(t % 8 for t in z)

    unit_squares = {mod8(mul(z, z, d)) for z in product(range(8), repeat=2)
                    if norm(z, d) % 2}

    def encode(z):
        a, b = z
        if a == b == 0:
            raise ValueError("Zero square-class representative")
        v = 0
        if d == -1:
            while (a+b) % 2 == 0:
                a, b = (a+b)//2, (b-a)//2
                v ^= 1
        else:
            while a % 2 == 0:
                a, b = b, a//2
                v ^= 1
        return v, min(mod8(mul((a, b), s, d)) for s in unit_squares)

    def rational_two_square(x):
        if not x:
            return False
        while x % 4 == 0:
            x //= 4
        return x % 8 == 1

    def image(n):
        t = n % (8 if n % 2 else 16)
        e = sign*t
        out = {encode((1, 0))}
        group = [(1, 0)]
        for x in range(-64, 65):
            y2 = x * (x*x - 6*e*x + 4*t*t - 3*e*e)
            if x == 0 or rational_two_square(y2):
                z = (x - 3*e, -2*t)
                if encode(z) not in out:
                    more = [mul(z, w, d) for w in group]
                    group += more
                    out.update(encode(w) for w in more)
            if len(out) == 4:
                return out
        raise ValueError(f"Missing local basis at 2 for {d}, {n}")

    return encode, image


def allowed_odd(p, n, e, d):
    r = next((i for i in range(1, p) if (i*i - d) % p == 0), None)
    if r is None:
        def allowed(z):
            a, b = z
            while a % p == b % p == 0:
                a, b = a//p, b//p
            # The nontrivial generator is -rho. Its unit part has square norm.
            return pow(norm((a, b), d) % p, (p-1)//2, p) == 1

        return [(p, 0)], allowed

    # The two embeddings send sqrt(d) to opposite roots mod p^k.
    def unit_bit(a):
        if a % p == 0:
            raise ValueError("Expected a p-adic unit")
        return int(pow(a % p, (p-1)//2, p) != 1)

    m = n//p
    u, v = 3*(e//n)+2*r, 3*(e//n)-2*r
    h = 4*r
    t0 = 1 + 2*unit_bit(-m*u) + 4 + 8*unit_bit(-m*v)
    tr = 2*unit_bit(u*h) + 4 + 8*unit_bit(m*h)
    span = binary_span([t0, tr])
    M = p*p
    R = r + p*(((d-r*r)//p * pow(2*r, -1, p)) % p)

    def cls(x):
        if x % p:
            return 2*unit_bit(x)
        if x % M == 0:
            raise ValueError("A split valuation exceeds one")
        return 1 + 2*unit_bit(x//p)

    def allowed(z):
        a, b = z
        return (cls(a+b*R) + 4*cls(a-b*R)) in span

    a, b = prime_above(p, d)
    return [(a, b), (a, -b)], allowed


def positive_conjugate(z):
    a, b = z
    if a >= 0 and b <= 0:
        return True
    if a <= 0 and b >= 0:
        return False
    return (a > 0) == (a*a > 2*b*b)


def selmer(n, e):
    """Representatives for a positive squarefree n and e in {0,n,-n}."""
    if e not in (0, n, -n):
        raise ValueError("Unexpected isogeny")
    d = -1 if e == 0 else 2
    gens = [(0, 1), (1, 1)] if d == -1 else [(-1, 0), (1, 1), (0, 1)]
    tests = []
    if e < 0:
        tests.append(positive_conjugate)
    if e > 0:
        tests.append(lambda z: norm(z, 2) > 0)
    for p in odd_primes(n):
        extra, allowed = allowed_odd(p, n, e, d)
        gens.extend(extra)
        tests.append(allowed)
    encode, image = local_two(d, e//n)
    S2 = image(n)
    tests.append(lambda z: encode(z) in S2)
    candidates = [(1, 0)]
    for g in gens:
        candidates += [mul(z, g, d) for z in candidates]
    return [z for z in candidates if all(test(z) for test in tests)]
