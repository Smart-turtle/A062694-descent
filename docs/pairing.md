# Cassels pairings on the split curves

The computation in [split.py](../split.py) uses the tangent-plane formula for a cubic with three rational roots. We give the indexing, local arithmetic and rank argument because a sign error or an incorrect quotient can change the list.

## The rank bound

Let $S=\operatorname{Sel}_2(E_n/\mathbb Q)$ with $E_n$ and its Kummer coordinates as in [Sections 1–4 of the algebraic argument](algebra.md). Put $S'=S/\delta(E_n(\mathbb Q)[2])$, so $\dim S'=s$ and the remaining image of rational points has dimension $r$ in $S'$. We use the following facts.

* The explicit Cassels pairing on $S'$ is bilinear, alternating and given by the local formula below. See [Shenxing Zhang, Section 2.2](https://faculty.hfut.edu.cn/_resources/group1/M00/00/1A/rB_zR2jNVJmARqweAAMM-d9kkeE917.pdf#page=6), which states it for these curves, and J. W. S. Cassels, *Second descents for elliptic curves*, J. reine angew. Math. 494 (1998), 101–127.
* The pairing on Selmer classes agrees with the Cassels–Tate pairing after mapping to the Tate–Shafarevich group, by [Fisher, Schaefer and Stoll, final theorem](https://arxiv.org/pdf/0710.2079#page=7) with $m=2$. All rational point classes therefore lie in its radical.

If a pairing matrix on $S'$ has rank $k$, its radical has dimension $s-k$. We obtain

$$
r\le s-k.
$$

This uses no claim of nondegeneracy on the entire Tate–Shafarevich group. A zero pairing by itself gives no improvement to $r\le s$.

## Basis and tangent planes

The three roots in our cyclic order are $(e_0,e_1,e_2)=(0,n,-n)$. Put $d_0=a$, $d_1=b$, $d_2=ab/\gcd(a,b)^2$ using squarefree representatives. We can and do take $a,b>0$ and $b$ odd. Indeed the torsion class $(-1,-n)$ switches both signs and the class $(n,2)$ preserves the signs and switches the valuation parity of the second component at two. These two bits therefore pick a unique representative in each coset of the torsion image. The function `classes` in [descent.py](../descent.py) adds those two linear conditions to the local tests and uses one null vector per free variable. In particular all three $d_i$ are positive. The third variable is rescaled by $\Gamma_2=\gcd(a,b)z$ from the statement, valid even at $t=0$.

For each basis triple $d$ the three equations for the covering are

$$
H_i=d_j\Gamma_j^2-d_k\Gamma_k^2+(e_j-e_k)t^2=0,
\qquad (i,j,k)\text{ cyclic in }(0,1,2).
$$

Their sum vanishes identically. The common value $X=d_i\Gamma_i^2+e_it^2$ parametrizes the squares. For each $i$ take a primitive integral point $(A,B,C)$ on the ternary conic $H_i=0$ in coordinates $(\Gamma_j,\Gamma_k,t)$. The tangent form, with a common factor two removed, is

$$
L_i=d_j A\Gamma_j-d_k B\Gamma_k+(e_j-e_k)Ct .
$$

The [conic data](../data/conics.jsonl) are pairs `[n, points]`, in increasing $n$. For each basis element there are three triples $(A,B,C)$ in cyclic order. The checker verifies the equation and primitivity before use. The optional [generator](../tools/make_conics.py) only searches for witnesses.

For a second basis element $d'$ the bit in the pairing matrix is

$$
\sum_v\sum_{i=0}^2 [L_i(P_v),d'_i]_v\pmod2
$$

where $P_v$ is a local point of the first covering avoiding all the tangent zeros and $[a,b]_v$ is $0$ for Hilbert symbol $+1$ and $1$ for $-1$. These are the same equations and indexing as in the tangent-plane formula after a cyclic relabelling. Scaling a tangent by a rational constant does not affect the global answer by Hilbert reciprocity.

## Omitted places

The real contribution vanishes since every $d'_i>0$. Now let $p\nmid 2n$. Choose primitive integral homogeneous coordinates for a local point. Such points avoiding the finitely many tangent zeros exist because the intersection of the two independent quadrics is a smooth curve with a local point. Smoothness also follows directly from the equations, as no two of the four projective coordinates vanish simultaneously and the coefficient columns of any two variables are independent. Each projection to the three coordinates of $H_i$ is primitive. Otherwise, the remaining coordinate would also be divisible by $p$, by the covering equations and the fact that $d_i$ is a unit.

The bilinear form of $H_i$ is unimodular over $\mathbb Z_p$. Extend the primitive isotropic vector $Q_i=(A,B,C)$ to a hyperbolic pair by choosing a vector pairing to one with it and subtracting half its own norm times $Q_i$. In a basis consisting of this pair and a generator of its orthogonal complement, the conic equation reads $2xy+uz^2=0$ with $u$ a unit and $L_i=y$. If $p\mid y$, then $p\mid z$ and $x$ is a unit by primitivity. Hence $v_p(y)=2v_p(z)$ whenever $y\ne0$. The tangent values have even valuation. All $d'_i$ are units at $p$, so the symbols are trivial.

## Local points and absolute precision

The checker only has to find one usable point at each remaining place, and explicitly checks all the necessary square roots. It stops on failure.

* At $p=2$ it tries $t=1,2,4$ with $1\le X\le256$, looking for three nonzero $X-e_it^2$ in the classes of $d_i$.
* At odd $p\mid n$ the valuation parities of the three $d_i$ add to zero. When all are units, try $t=1$ and $X=1+lp$. Otherwise take the unique $i$ with $p\nmid d_i$, set $t=1$ and try $X=e_i+p^2d_i(1+lp)$. The local torsion description in [Section 4](algebra.md) explains these choices. In both searches $0\le l\le4$.

For each ratio $(X-e_it^2)/d_i$ the verifier checks that its valuation is nonnegative and even, say $2h$. In the 2-adic case this follows also from the squarefreeness of $d_i$ and the square-class test. The remaining unit is tested for squareness in the residue field when $p$ is odd, or modulo $8$ for $p=2$. For absolute precision $D=9,18,36$ the unit square root is lifted modulo $p^D$ for odd $p$ or $2^{D+1}$ at two. The lifts are checked by squaring. Hensel's lemma ensures an actual root congruent to the approximation modulo $p^D$, since the derivative has valuation zero or one respectively. Multiplication by $p^h$ preserves at least this precision.

Signs can be chosen independently because the equations use only squares. Since $L_i$ has integral coefficients, each value is accurate modulo $p^D$. Accept values only if their valuations are below $D$ at an odd prime or at most $D-3$ at two. This certifies the exact valuation and unit residue modulo $p$ or $8$, respectively, and excludes zero. These are exactly the data required by the Hilbert symbol. For $a=p^u x$ and $b=p^v y$ with unit factors, its bit is

$$
\begin{cases}
uv(p-1)/2+u\ell_p(y)+v\ell_p(x) & p\text{ odd},\\
(x-1)(y-1)/4+u(y^2-1)/8+v(x^2-1)/8 & p=2
\end{cases}
\pmod 2,
$$

where $\ell_p$ denotes the additive quadratic character.

## Reproduction

The main verifier checks symmetry and alternation, then computes the rank by binary elimination. The pairing rows in [results.csv](../data/results.csv) are integers, with column $j$ in bit $j$ counting from zero. For instance at $n=42486$ the rows are $0,12,26,22,12$, of rank two. That gives $r\le5-2=3$. The independent lower bound is in [blocks.md](blocks.md).

| Pure dimension $s$ | Pairing rank $k$ | Cases | Bound |
|---:|---:|---:|---:|
| 4 | 2 | 1,031 | $r\le2$ |
| 5 | 2 | 28 | $r\le3$ |
| 5 | 4 | 91 | $r\le1$ |
| 6 | 4 | 1 | $r\le2$ |

For an additional check run `python -B audit/reverse.py`. It checks independence of the selected triples modulo torsion, uses a different local search and square-root lifting procedure, recomputes the local rows, and compares the resulting matrices. The 1,151 matrices use 4,725 basis elements and 17,343 local rows.
