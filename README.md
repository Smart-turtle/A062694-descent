# A062694 through 488047

[中文说明](README.zh-CN.md) · [Proof](#proof) · [All 3,014 cases](data/results.csv) · [Explicit covers](data/obstructions.csv) · [Lean checks](lean/README.md)

**A computer-assisted proof of the finite equivalence, including every gap in the list.** The mathematical argument is below. Run `python -B verify.py` with Python 3.10 or newer to check all finite certificates. It uses the standard library and needs no network access.

The target is the [Left to Solve problem](https://lefttosolve.com/p/oeis-a062694) for [OEIS A062694](https://oeis.org/A062694), specifically the [precise finite statement](https://github.com/lefttosolve2/open-math-agents/blob/c0b2e0a616d9c89c1b1be450720807b0f7290aee/statements/oeis-a062694.lean). The formal statement is credited to [speech115](https://github.com/speech115). Some finite steps have [Lean checks](lean/README.md). The proof of the full theorem combines mathematical arguments with exact computation and has no claim of complete Lean formalization.

## Theorem

For $1\le n\le488047$ let $E_n$ be the rational elliptic curve

$$
Y^2=X^3-n^2X.
$$

Then $n$ is squarefree, $E_n(\mathbb Q)$ has rank three and $\operatorname{Sha}(E_n/\mathbb Q)[2]\ne0$ if and only if $n$ occurs in the following list.

```text
 42486   68839   80189   82205   83845   88502   92045
112326  116645  125749  142222  182005  199805  202742
270805  275286  282613  287246  295222  342205  372742
392502  440453  450079  473263  477581  487302  488047
```

For each listed integer the two-torsion in the Tate–Shafarevich group has dimension **two** over $\mathbb F_2$. The [obstruction table](data/obstructions.csv) gives **two explicit covers** representing a basis in every case. For a pair $(a,b)$ the cover in the question is

$$
ax^2-by^2=nw^2,\qquad ax^2-abz^2=-nw^2.
$$

It has a nonzero solution over $\mathbb R$ and every $\mathbb Q_p$, and none over $\mathbb Q$. We include possible solutions at $w=0$ throughout.

## What required proof

[Elkies's earlier tables](docs/algebra.md#9-relation-to-earlier-computations) already report the exceptional cases making up the 28 positive entries. The finite question asks in addition for an exclusion of **every other integer** through the endpoint. A [public research note](https://github.com/oneski/left-to-solve-dossiers/blob/83bc45471a1833359b40be703cb11a4663eb86ef/dossiers/oeis-a062694.md) identifies a remaining set of 1,159 unlisted candidates after preliminary tests. The proof below accounts for all 1,159. No assertion of historical priority is intended.

## Proof

### 1. Reduce to 3,014 integers by exact local conditions

Write $r=\operatorname{rank}E_n(\mathbb Q)$, $h=\dim_{\mathbb F_2}\operatorname{Sha}(E_n/\mathbb Q)[2]$ and

$$
s=\dim_{\mathbb F_2}\operatorname{Sel}_2(E_n/\mathbb Q)-2.
$$

The [Kummer argument](docs/algebra.md) proves that the obstruction in the question is precisely $h>0$. It gives $s=r+h$ because the four points of order dividing two are rational. Hence the desired condition for squarefree $n$ implies $s\ge4$. In particular **dimension four cannot be discarded by assuming parity**.

[descent.py](descent.py) sieves by prime squares. At a prime $p$ the sieve records divisibility by $p$ and removes all multiples of $p^2$. Every composite encountered already has a recorded smaller prime divisor or has been removed. This covers the interval inclusively, retaining $1$ with no factors. On each retained integer the program computes the kernel of the explicit local conditions of [Section 4](docs/algebra.md#4-finite-description-of-the-local-tests). The kernel dimension minus two gives $s$.

| $s$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Count | 72,864 | 129,332 | 72,576 | 18,909 | 2,892 | 121 | 1 |

There are 296,695 squarefree inputs, of which 293,681 are immediately excluded. The remaining 3,014 have one row each in [results.csv](data/results.csv). An [independent Monsky matrix calculation](docs/monsky.md) checks the dimensions one by one.

### 2. Exclude 1,827 more by a necessary condition

Set $(m,q)=(n,2)$ for odd $n$ and $(n/2,4)$ for even $n$. Form the integer

$$
T(n)=\sum_{x^2+qy^2+8z^2=m}(-1)^z
$$

over all signed integer triples. If $r>0$, a rational point with $Y\ne0$ gives a rational right triangle of area $n$ with side lengths the absolute values of $(X^2-n^2)/Y$, $2nX/Y$ and $(X^2+n^2)/Y$. Therefore $n$ is congruent and [Tunnell's theorem, as stated in Conrad, Theorem 4.10](https://kconrad.math.uconn.edu/ross2007/congnumber.pdf#page=9) implies $T(n)=0$. Indeed the representations with even $z$ are exactly the representations with the coefficient of $z^2$ replaced by $32$. The signed sum counts twice those representations minus the total. Only the necessary direction is used.

The functions `binary_theta` and `tunnell` in [verify.py](verify.py) count the $(x,y)$ pairs by their value, then sum over $z$. Zero coordinates have weight one, and positive absolute values weight two. A nonzero result proves $r=0$ in 1,827 cases. The 1,187 survivors include all 28 entries.

### 3. Resolve the 1,187 survivors

The following cases are disjoint. The program checks that their union equals precisely the set remaining from Step 2. The upper bounds use only the fact that the Cassels–Tate pairing kills the classes of rational points.

| Certificate | Count | Deduction |
|---|---:|---|
| Split pairing, $s=4$ and pairing rank 2 | 1,031 | $r\le2$ |
| Split pairing, $s=5$ and pairing rank 4 | 91 | $r\le1$ |
| Split pairing, $s=6$ and pairing rank 4 | 1 | $r\le2$ |
| Two-isogenous model and binary quartics | 27 | $r\le2$ |
| Four independent points modulo torsion | 7 | $r\ge4$ |
| Nonvanishing central derivative | 2 | $r=1$ |
| Split pairing, $s=5$ and pairing rank 2, plus three independent points | 28 | $r=3$, $h=2$ |

**Split pairing.** The [explicit Cassels calculation](docs/pairing.md) uses rational tangent planes to three conics for each basis triple. A pairing of rank $k$ on the pure Selmer space gives $r\le s-k$. The program certifies all local values using integers, verifies the conic points, recomputes the pairing and checks its rank.

**Two-isogenous models.** For [27 further cases](dual/README.md), a quadratic-field Kummer calculation gives full Selmer dimension at most five on a rationally two-isogenous model with one rational two-torsion generator. Two everywhere locally soluble quartics with nonzero pairing force the radical to have dimension at most three. Thus $r+1\le3$. Rank is invariant under rational isogeny. We never transfer an assertion about the size of the Tate–Shafarevich group between models.

**Lower bounds.** Each of the [35 invertible blocks](docs/blocks.md) evaluates Kummer characters on the supplied rational points and torsion columns. The blocks of size six on the original model show $r\ge4$ for seven unlisted values. The blocks of size four on the auxiliary models show $r\ge3$ for all 28 listed values. In each of those cases the split pairing has already given $r\le3$, so $h=5-3=2$.

**The two analytic cases.** For $390133$ and $410822$ we [prove analytic rank one](docs/analytic.md) by a lower bound on every prefix of the weighted coefficient sum through $8{,}000{,}000$, followed by a strict tail estimate. The sign is negative in both cases and the derivative is positive. Gross–Zagier and Kolyvagin give algebraic rank one. No floating-point nonvanishing test is involved.

### 4. Recover the covers and the list

For each of the last 28 cases choose two basis vectors with pairing bit one. Their images in $\operatorname{Sha}[2]$ are both nonzero and independent because the pairing is alternating and kills point classes. They are a basis since $h=2$. In [obstructions.csv](data/obstructions.csv), the pairs $(a,b)$ and $(a',b')$ correspond to zero-based row and column $i,j$ of the reconstructed matrix. The last column records the primes at which the local product is $-1$. Their number is odd. For example, $n=42486$ gives $(73,1)$ and $(1,73)$ with the single negative place $73$.

Conversely, every other squarefree integer in the interval was excluded by $s<4$, $r<3$ or $r>3$. The other 191,352 integers fail squarefreeness. The verifier compares the resulting ordered list with the one in the statement and rejects any missing, overlapping or unused certificate. This proves both implications.

## Verification and dependencies

Run from the repository root.

```sh
python -B -S verify.py
python -B -S audit/compare_all.py
python -B -S audit/reverse.py
python -B -S audit/upper.py
python -B -S audit/ledgers.py
```

The first command suffices for the main computation. It regenerates the contents of both CSV files in memory and compares them with the published copies. A successful run ends with `PASS for every integer from 1 through 488047`. To save the regenerated tables in an existing directory use `--write-ledgers DIRECTORY`.

The additional checks serve different purposes.

* `compare_all.py` compares the two Selmer calculations throughout the interval.
* `reverse.py` checks the split pairings and point blocks by other algorithms.
* `upper.py` independently establishes the 28 positive cases by isogeny descent.
* `ledgers.py` recounts the Tunnell representations by grouping the variables differently, checks binary ranks by subset enumeration, and checks the selected cover indices.

[PARI/GP](https://pari.math.u-bordeaux.fr/) was used to find rational points, suggest which models to try and generate witnesses. The verification commands do not call it or use its rank output. The optional search scripts [make_conics.py](tools/make_conics.py) and [make_fisher.py](dual/make_fisher.py) use `cypari`. The mathematical inputs are the cited theorems and the derivations in the linked sections. No BSD, GRH, rank-parity conjecture or finiteness assumption for the Tate–Shafarevich group is used.

## Methodological context

Our starting point is the classical side of the finite-level constructions in [*Synthetic arithmetic cohomology II*, Selmer kernel and point quotient](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L30351-L30427), here at $p=2$ and level one. The local conditions define a kernel. First we quotient by the classes of the two independent rational torsion points to obtain $S'$ of dimension $s$. Quotienting by the remaining rational point image gives $\operatorname{Sha}[2]$. We work directly with the Kummer exact sequence. The lower-bound blocks use the zero-error integral case of [*Arithmetic tensor geometry*](docs/blocks.md#an-integral-identity-block). Both finite arguments are given explicitly. The proof needs no comparison conjecture or general rank estimate from those manuscripts.
