"""Read-only, independent consistency checks on the two CSV tables.

Count Tunnell representations by grouping x and z together. For each
binary matrix use the full set of row subset sums instead of elimination.
"""
from collections import Counter
from csv import DictReader
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"


def read(name):
    with (DATA / name).open(encoding="ascii", newline="") as f:
        return list(DictReader(f))


def test(condition, n):
    if not condition:
        raise ArithmeticError(n)


def tables(bound):
    all_pairs = [0] * (bound+1)
    even_pairs = [0] * (bound+1)
    for z in range(-isqrt(bound//8), isqrt(bound//8)+1):
        offset = 8*z*z
        limit = isqrt(bound - offset)
        for x in range(-limit, limit+1):
            all_pairs[offset+x*x] += 1
            if not z % 2:
                even_pairs[offset+x*x] += 1
    return all_pairs, even_pairs


def count(n, table):
    target, q = (n, 2) if n % 2 else (n//2, 4)
    r = isqrt(target // q)
    return sum(table[target-q*y*y] for y in range(-r, r+1))


def main():
    all_pairs, even_pairs = tables(488047)
    rows = read("results.csv")
    covers = read("obstructions.csv")
    by_n = {int(row["n"]): row for row in covers}
    test(len(by_n) == len(covers) == 28, "cover count")
    test([int(row["n"]) for row in covers] ==
         [r["n"] for r in json.loads((DATA / "rank_three.json").read_bytes())], "cover keys")
    last = 0
    cases = Counter()
    for row in rows:
        n = int(row["n"])
        case = row["case"]
        test(last < n <= 488047, n)
        last = n
        value = 2*count(n, even_pairs) - count(n, all_pairs)
        test(value == int(row["tunnell"]) and bool(value) == (case == "Tunnell"), n)
        cases[case] += 1
        test((case == "entry") == (n in by_n), n)
        if case in ("entry", "split"):
            s = int(row["pure_selmer_dim"])
            masks = list(map(int, row["split_pairing_rows"].split()))
            test(len(masks) == s and all(0 <= h < 2**s for h in masks), n)
            sums = {0}
            for h in masks:
                sums |= {u ^ h for u in sums}
            test(len(sums) == 2**int(row["split_pairing_rank"]), n)
            if case == "entry":
                cover = by_n[n]
                i, j = int(cover["i"]), int(cover["j"])
                test(0 <= i < j < s and (masks[i] >> j) % 2 == 1, n)
                places = list(map(int, cover["negative_places"].split()))
                test(len(places) % 2 and all(2*n % p == 0 for p in places), n)
        else:
            test(row["split_pairing_rows"] == row["split_pairing_rank"] == "", n)
    test(cases == dict(Tunnell=1827, split=1123, entry=28, nonsplit=27,
                       derivative=2, points=7), "case counts")
    print(len(rows), "Tunnell counts,", cases["split"] + cases["entry"],
          "binary ranks,", len(covers), "cover indices verified")


if __name__ == "__main__":
    main()
