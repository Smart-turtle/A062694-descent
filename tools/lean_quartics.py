"""Print the contents of lean/Quartics.lean with regenerated certificate literals."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
MARK = "-- Generated local certificates"
sys.path.insert(0, str(ROOT))
from dual.fisher_verify import gamma, model, valuation, value


def factored(n):
    p = 2
    while p*p <= n:
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        if k:
            yield p, k
        p += 1
    if n > 1:
        yield n, 1


def lit(values):
    return "⟨" + ", ".join(map(str, values)) + "⟩"


def emit():
    text = (ROOT / "lean/Quartics.lean").read_text(encoding="utf8")
    print(text.split(MARK)[0] + MARK)
    for line in (ROOT / "dual/dual_certificates.jsonl").read_bytes().splitlines():
        n, t, g, h, r, pts = json.loads(line)
        ps = [(0, 0)] + list(factored(210*n*abs(h[0])))
        G = gamma(g, h, r, *model(n, t))
        def certificate(p, k, pt):
            x, z, u, v = pt
            vals = [value(g, x, z), value(h, u, v), h[0], value(G, x, z)]
            facts = [lit(valuation(a, p) if p and a else (0, a)) for a in vals]
            return lit([p, k, *pt, *facts])
        places = ",\n     ".join(certificate(p, k, pt) for (p, k), pt in zip(ps, pts, strict=True))
        print(f"""
theorem cert_{n} : check {n} ({t})
    {lit(g)}
    {lit(h)}
    {lit(r)}
    {lit(G)}
    [{places}] = true := by
  decide +kernel

#print axioms cert_{n}""")
    print("\nend A062694.Fisher")


if __name__ == "__main__":
    emit()
