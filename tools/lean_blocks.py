"""Print the exact contents of lean/BlockChecks.lean from data/blocks.json."""
from pathlib import Path
import json

BASE = Path(__file__).resolve().parents[1]


def inverse(rows):
    """Gauss-Jordan with the identity appended on the right."""
    k = len(rows)
    a = [x | (1 << (k+i)) for i, x in enumerate(rows)]
    for i in range(k):
        j = next(j for j in range(i, k) if (a[j] >> i) & 1)
        a[i], a[j] = a[j], a[i]
        for j in range(k):
            if j != i and (a[j] >> i) & 1:
                a[j] ^= a[i]
    if [x % (1 << k) for x in a] != [1 << i for i in range(k)]:
        raise ValueError("singular")
    return [x >> k for x in a]


def literal(rows):
    bits = [", ".join(str((r >> j) & 1) for j in range(len(rows))) for r in rows]
    return "!![" + ";\n     ".join(bits) + "]"


def emit():
    print("""import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

/-!
# Finite matrix certificates for A062694

The input to each rank bound is an integral factorization reducing to the
displayed evaluation block. The arithmetic interpretation of the factors
and the coordinates on the curves are justified separately in docs/blocks.md.
Regenerate this file with tools/lean_blocks.py.
-/

namespace A062694
open Matrix

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) (ZMod 2)

theorem cut_bound {k d : ℕ} (L : Matrix (Fin k) (Fin d) ℤ)
    (H : Matrix (Fin d) (Fin k) ℤ) (C : Mat k)
    (cert : C * (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = 1) : k ≤ d := by
  have h : (L * H).det ≠ 0 := by
    intro he
    have ht := congrArg Matrix.det cert
    rw [det_mul, ← RingHom.map_det, he, map_zero, mul_zero, det_one] at ht
    exact zero_ne_one ht
  have h' := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h'
  exact h' ▸ (Matrix.rank_mul_le_left L H).trans L.rank_le_width

def dot_eq {k : ℕ} (X : Mat k) (i j : Fin k) : Bool :=
  decide (X i j = if i = j then 1 else 0)

theorem cert_of_dot {k : ℕ} (X : Mat k)
    (h : ∀ i j : Fin k, dot_eq X i j = true) : X = 1 := by
  apply Matrix.ext
  intro i j
  simpa only [dot_eq, Matrix.one_apply, decide_eq_true_eq] using h i j

#print axioms cut_bound
set_option maxHeartbeats 4000000""")
    blocks = json.loads((BASE / "data/blocks.json").read_bytes())
    if len(blocks) != 35:
        raise ValueError("expected 35 blocks")
    for n, data in blocks.items():
        n = int(n)
        rows = [v[2] for v in data]
        k = len(rows)
        t = {4: 1, 6: 2}[k]
        print(f"""
def B{n} : Mat {k} :=
  {literal(rows)}

def C{n} : Mat {k} :=
  {literal(inverse(rows))}

theorem inverse_{n} : C{n} * B{n} = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_{n} (r : ℕ) (L : Matrix (Fin {k}) (Fin (r + {t})) ℤ)
    (H : Matrix (Fin (r + {t})) (Fin {k}) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B{n}) :
    {k-t} ≤ r := by
  have h := cut_bound L H C{n} (by rw [input, inverse_{n}])
  omega

#print axioms bound_{n}""")
    print("\nend A062694")


if __name__ == "__main__":
    emit()
