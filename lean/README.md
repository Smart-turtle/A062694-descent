# Scope of the Lean checks

The files in this directory test selected steps of the [computer-assisted proof](../README.md). The target theorem about $(E_n(\mathbb Q),\operatorname{Sha}[2])$ is [specified here](https://github.com/lefttosolve2/open-math-agents/blob/c0b2e0a616d9c89c1b1be450720807b0f7290aee/statements/oeis-a062694.lean). It still requires the mathematical arguments and the interval computation in the parent directory.

| File | What it checks |
|---|---|
| [CurveIdentities.lean](CurveIdentities.lean) | The covering equation after clearing denominators, root translation, the two-isogeny and duplication identities, the auxiliary Jacobian formula and two polynomial identities for Fisher's conic argument |
| [PointChecks.lean](PointChecks.lean) | Squarefreeness and range of the 35 inputs, the 112 rational curve equations with denominators cleared, splitting roots, the primes and all 700 evaluation bits |
| [BlockChecks.lean](BlockChecks.lean) | Explicit left inverses of the 35 binary matrices and the deduction $k\le d$ from a factorization through $d$ integral coordinates that gives such a block modulo two |
| [Quartics.lean](Quartics.lean) | The quartic invariants, conic witness, primitive quadratic form, factorization of the integer determining the relevant finite places, local square tests and product of signs for each of the 27 nonsplit certificates |
| [Classification.lean](Classification.lean) | The arithmetic consequences of the rank inequalities and $s=r+h$, the interval totals, the two conductor expressions, the floor bound and numerical cutoff inequality |

The point checks and block checks share the same row masks through their generators. The Lean theorems in the block file take the factorization as an explicit hypothesis. The construction of its factors from Kummer characters is the mathematical argument in [blocks.md](../docs/blocks.md). For the quartics the case $p=0$ represents the real place. For finite places each nonzero value is supplied with its valuation and unit, checked by exact multiplication and a residue test.

The complete Selmer enumeration, the global and local descent theorems, the interpretation of the pairing formulas, the analytic proof and the transfer of rank through isogenies have no full Lean formalization here. In particular, running these files alone does not prove the original statement.

## Running the files

The checked environment uses Lean 4.33.1 and [Mathlib at commit 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a Mathlib environment with this toolchain and its compiled dependencies on `LEAN_PATH`, run from the repository root.

```sh
lean --trust=0 lean/CurveIdentities.lean
lean --trust=0 lean/PointChecks.lean
lean --trust=0 lean/BlockChecks.lean
lean --trust=0 -j1 lean/Quartics.lean
lean --trust=0 lean/Classification.lean
```

Each file prints the axiom dependencies of the relevant final declarations. They use at most `propext`, `Classical.choice` and `Quot.sound`. The concrete matrix and point checks use kernel reduction. No extra axioms are declared here.

The scripts [lean_points.py](../tools/lean_points.py), [lean_blocks.py](../tools/lean_blocks.py) and [lean_quartics.py](../tools/lean_quartics.py) print the corresponding source files so the generated literals can be compared with the checked-in versions. The third script reads the definitions from the beginning of `Quartics.lean`. Save its output in a different file when comparing.
