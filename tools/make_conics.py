"""Regenerate the rational tangent points. Not needed for verification."""
from pathlib import Path
import json
import sys
from math import gcd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from cypari import pari as gp
from descent import classes, require, sqfree

def triple(d):
    sol = gp(f"qfsolve(matdiagonal({list(d)}))")
    a, b, c = map(int, sol)
    g = gcd(a, b, c)
    require(g > 0)
    t = (a // g, b // g, c // g)
    require(sum(x*x*y for x, y in zip(t, d)) == 0)
    return t


def tangents(n, fac):
    e = (0, n, -n)
    qs = []
    for d in classes(n, fac):
        pts = []
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            pts.append(triple((d[j], -d[k], e[j] - e[k])))
        qs.append(pts)
    return qs


if __name__ == "__main__":
    gp.allocatemem(64000000, silent=True)
    gp("setrand(1)")
    ns = {int(t) for t in (ROOT / "data/split_ids.txt").read_text().split()}
    with (ROOT / "data/conics.jsonl").open("w", encoding="utf8") as out:
        for n, fac in sqfree(max(ns)):
            if n in ns:
                ts = tangents(n, fac)
                print(json.dumps([n, ts], separators=(",", ":")), file=out)
