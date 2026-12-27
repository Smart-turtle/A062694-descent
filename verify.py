"""Verify the complete A062694 interval with Python 3.10+ and its standard library."""
import argparse
import csv
import io
import json
from collections import Counter
from math import isqrt
from pathlib import Path

from descent import image_rank, require, sqfree
from dual.fisher_verify import verify_all
from obstructions import witness
from points import ENTRIES, verify as verify_points
from prefix import FACTORS, check as check_prefix
from split import pairing

LIMIT = 488047
DATA = Path(__file__).resolve().parent / "data"


def load(name):
    return json.loads((DATA / name).read_text(encoding="ascii"))


def binary_theta(bound, q):
    """Number of ordered integer pairs x^2 + q*y^2 = k, including signs."""
    counts = [0] * (bound + 1)
    for y in range(isqrt(bound // q) + 1):
        j = q * y * y
        weight = 1 if y == 0 else 2
        counts[j] += weight
        for x in range(1, isqrt(bound - j) + 1):
            counts[j + x*x] += 2 * weight
    return counts


def tunnell(m, counts):
    """Signed sum of representations of m by x^2 + q*y^2 + 8*z^2."""
    return counts[m] + sum((-2 if z % 2 else 2) * counts[m - 8*z*z]
                           for z in range(1, isqrt(m // 8) + 1))


def sieve():
    hist = Counter()
    large = {}
    for n, factors in sqfree(LIMIT):
        s = image_rank(n, factors)
        require(s >= 0)
        hist[s] += 1
        if s >= 4:
            large[n] = s, factors
    print("Squarefree integers checked", sum(hist.values()))
    print("Pure Selmer dimensions", sorted(hist.items()), flush=True)
    require(hist == dict(enumerate([72864, 129332, 72576, 18909, 2892, 121, 1])))
    return large


def certificates():
    data3 = load("rank_three.json")
    data4 = load("rank_four.json")
    blocks = verify_points(data3, data4)
    require(blocks == {int(k): v for k, v in load("blocks.json").items()})
    print("Independent Kummer blocks", len(blocks), flush=True)
    dual = verify_all(expected=load("dual_models.json"))
    print("Nonsplit models with rank at most two", len(dual), flush=True)
    conics = {}
    for line in (DATA / "conics.jsonl").read_text(encoding="ascii").splitlines():
        n, pts = json.loads(line)
        require(n not in conics)
        conics[n] = pts
    require(list(conics) == list(map(int, (DATA / "split_ids.txt").read_text().split())))
    print("n conductor prefixes minimum final")
    for n, primes in FACTORS.items():
        check_prefix(n, primes)
    return conics, dual, {int(n) for n in data4}


def verify():
    """Construct the accepted list from point, pairing and analytic bounds."""
    large = sieve()
    conics, dual, four = certificates()
    routes = (set(conics), set(dual), four, set(FACTORS))
    supplied = set().union(*routes)
    require(len(supplied) == sum(map(len, routes)), "overlapping cases")
    odd = binary_theta(LIMIT, 2)
    even = binary_theta(LIMIT // 2, 4)
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(["n", "pure_selmer_dim", "tunnell", "split_pairing_rows",
                     "split_pairing_rank", "rank_condition", "case"])
    covers = io.StringIO()
    cover_writer = csv.writer(covers, lineterminator="\n")
    cover_writer.writerow(["n", "a", "b", "a_prime", "b_prime", "i", "j", "negative_places"])
    found = []
    used = set()
    tally = Counter()
    pairs = Counter()
    for n, (s, factors) in large.items():
        value = tunnell(n, odd) if n % 2 else tunnell(n // 2, even)
        masks, k = [], ""
        if value:
            # Positive rank would make n congruent, forcing zero.
            case, bound = "Tunnell", "r=0"
        else:
            require(n in supplied, f"missing certificate at n={n}")
            used.add(n)
            if n in conics:
                masks, k = pairing(n, factors, conics[n])
                require(len(masks) == s and 0 <= k <= s)
                pairs[s, k] += 1
                upper = s - k
                if upper < 3:
                    case, bound = "split", f"r<={upper}"
                else:
                    # The lower bound was verified in verify_points.
                    require(n in ENTRIES and upper == 3 and s == 5, f"unresolved at n={n}")
                    cover_writer.writerow(witness(n, factors, conics[n], masks))
                    found.append(n)
                    case, bound = "entry", "r=3"
            elif n in dual:
                case, bound = "nonsplit", "r<=2"
            elif n in four:
                case, bound = "points", "r>=4"
            else:
                require(n in FACTORS)
                case, bound = "derivative", "r=1"
        tally[case] += 1
        writer.writerow([n, s, value, " ".join(map(str, masks)), k, bound, case])
    require(used == supplied, "unused certificate")
    require(tuple(found) == ENTRIES, "computed set differs from the specified list")
    print("Split pairing counts by (s, rank)", sorted(pairs.items()))
    print("Cases at pure dimension at least four", sorted(tally.items()))
    print("Entries with rank three and dim Sha[2] = 2", found)
    return {"results.csv": output.getvalue(), "obstructions.csv": covers.getvalue()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-ledgers", type=Path, help="regenerate both CSV files in this directory")
    args = parser.parse_args()
    for name, ledger in verify().items():
        if args.write_ledgers is not None:
            (args.write_ledgers / name).write_bytes(ledger.encode("ascii"))
        else:
            require((DATA / name).read_text(encoding="ascii") == ledger, f"mismatch in {name}")
    print("PASS for every integer from 1 through", LIMIT)
