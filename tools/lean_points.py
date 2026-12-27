"""Convert rational point and character data into Lean kernel checks."""
from fractions import Fraction
from pathlib import Path
import json

DATA = Path(__file__).resolve().parents[1] / "data"


def load(name):
    return json.loads((DATA / name).read_bytes())


def args(pts):
    def literal(p):
        x, y = map(Fraction, p)
        return f"⟨{x.numerator}, {x.denominator}, {y.numerator}, {y.denominator}⟩"
    return ",\n     ".join(literal(p) for p in pts)


def emit():
    print("""import Mathlib.Data.Nat.Squarefree

/-!
# Exact coordinates and local evaluations for the rational rank witnesses

The curve equations are cleared of the two rational denominators. Each
row checks the prime and the additive quadratic character of each column.
The torsion columns precede the other points, in the order of docs/blocks.md.
The argument interpreting these characters is separate.
-/

namespace A062694.Points

structure RatPoint where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def onCurve (n e : ℤ) (split : Bool) (P : RatPoint) : Bool :=
  let linear := if split then -n^2 else 4*n^2 - 3*e^2
  decide (0 < P.b ∧ 0 < P.d ∧ P.c ≠ 0 ∧
    P.c^2 * P.b^3 = P.a * (P.a^2 - 6*e*P.a*P.b + linear*P.b^2)*P.d^2)

def column (r : ℤ) (P : RatPoint) : ℤ := (P.a - r*P.b)*P.b

def testEntries (p : ℕ) : List ℤ → ℕ → Bool
  | [], mask => mask == 0
  | z :: zs, mask =>
    let u := z % (p : ℤ)
    let value := u^((p-1)/2) % (p : ℤ)
    (value == (if mask % 2 = 0 then 1 else (p : ℤ) - 1)) &&
      testEntries p zs (mask / 2)

def testRow (n e : ℤ) (split : Bool) (pts : List RatPoint)
    (p r mask : ℕ) : Bool :=
  let pp : ℤ := p
  let a : ℤ := r
  decide (p.Prime ∧ 2 < p ∧ n % pp ≠ 0) &&
  if split then
    if r = 0 then testEntries p ((-1) :: n :: pts.map (column 0)) mask
    else r == 1 && testEntries p ((-n) :: 2 :: pts.map (column n)) mask
  else
    let d : ℤ := if e = 0 then -1 else 2
    let root := 3*e + 2*n*a
    decide ((a^2-d) % pp = 0) &&
      testEntries p ((-root) :: pts.map (column root)) mask

def check (n : ℕ) (e : ℤ) (split : Bool) (pts : List RatPoint)
    (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  let m : ℤ := n
  decide (0 < n ∧ n ≤ 488047 ∧ Squarefree n) &&
  (if split then decide (e = 0 ∧ pts.length = 4 ∧ rows.length = 6)
   else decide ((e = 0 ∨ e = m ∨ e = -m) ∧ pts.length = 3 ∧ rows.length = 4)) &&
  pts.all (onCurve m e split) &&
  rows.all (fun t => testRow m e split pts t.1 t.2.1 t.2.2)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000""")
    data = [(r["n"], r["e"], False, r["points"]) for r in load("rank_three.json")]
    data += [(int(n), 0, True, pts) for n, pts in load("rank_four.json").items()]
    blocks = load("blocks.json")
    for n, e, split, pts in data:
        rows = ", ".join(map(str, map(tuple, blocks[str(n)])))
        print(f"""
theorem input_{n} : check {n} ({e}) {str(split).lower()}
    [{args(pts)}]
    [{rows}] = true := by
  decide +kernel

#print axioms input_{n}""")
    print("\nend A062694.Points")


if __name__ == "__main__":
    emit()
