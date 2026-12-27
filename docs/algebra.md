# Algebraic justification of the A062694 certificate

Let $n$ be a positive squarefree integer. The change of variables $(X,Y)=(nx,n^2y)$ identifies the curve $ny^2=x^3-x$ over $\mathbb Q$ with

$$
E=E_n:\quad Y^2=f(X)=X(X-n)(X+n).
$$

Its discriminant is $64n^6\ne0$. The rank $r$ of $E(\mathbb Q)$ is the dimension of $E(\mathbb Q)\otimes_{\mathbb Z}\mathbb Q$ over $\mathbb Q$, which agrees with the integral module rank in [the formal statement](https://github.com/lefttosolve2/open-math-agents/blob/c0b2e0a616d9c89c1b1be450720807b0f7290aee/statements/oeis-a062694.lean). The proof below establishes the algebraic implications used to check a finite list. The [main verifier](../verify.py) checks the numerical inputs. Sections 6 and 7 give an independent check of the positive cases.

## 1. Full descent in the coordinates of the statement

For $K=\mathbb Q,\mathbb R$ or $\mathbb Q_p$, write $[a]$ for the class of $a$ in $D_K=K^\times/K^{\times 2}$. Put $T_e=(e,0)$ for $e=0,n,-n$. Identify $H^1(K,E[2])$ with $D_K^2$ so that the Kummer injection $\delta_K:E(K)/2E(K)\hookrightarrow D_K^2$ has the following values.

| Point | First class | Second class |
| --- | --- | --- |
| $O$ | $[1]$ | $[1]$ |
| $T_0$ | $[-1]$ | $[-n]$ |
| $T_n$ | $[n]$ | $[2]$ |
| $T_{-n}$ | $[-n]$ | $[-2n]$ |
| $(X,Y)$ with $Y\ne0$ | $[X]$ | $[X-n]$ |

These are the coordinates in [Dujella, Janfada and Salami, Theorem 1](https://cs.uwaterloo.ca/journals/JIS/VOL12/Janfada/janfada3.pdf#page=3). Here is a direct check that the same choice works over every field in question. For each root $e$ write $u=X-e$ and $B=f'(e)=3e^2-n^2$. Then $Y^2=u^3+3eu^2+Bu$. The tangent formula gives

$$
g_e(Q)^2=X(2Q)-e,\qquad g_e(Q)=\frac{u(Q)^2-B}{2Y(Q)}.
$$

As rational functions, $g_e(Q+T)/g_e(Q)$ for $T\in E[2]$ are constant signs, defining a character $\chi_e$ of $E[2]$. Translation by $T_e$ takes $(u,Y)$ to $(B/u,-BY/u^2)$, so $\chi_e(T_e)=1$. The character is nontrivial. Otherwise $g_e$ would descend through $[2]$, whose four deck transformations are these translations, making $X-e$ a square in the function field of $E$ over an algebraic closure. This would yield a function with divisor $(T_e)-(O)$, impossible on a genus-one curve. Thus $\ker\chi_e=\{O,T_e\}$. The three characters are the three distinct nontrivial characters, and their product is trivial.

The first two characters, for $e=0,n$, identify $E[2]$ with $\mu_2^2$. For $2Q=P$, applying $\chi_e$ to $\sigma Q-Q$ gives the sign of $\sigma$ on $\sqrt{X(P)-e}$ whenever $P\ne O,T_e$. This proves the square-class formula by Kummer theory. At $T_e$ use the product of the other two classes, namely $[f'(e)]$, for the exceptional coordinate. The image of $O$ is trivial. All these identifications commute with restriction to completions.

## 2. The projective equations, including the exceptional points

For $a,b\in K^\times$ let $C_{a,b}(K)$ denote the nonzero quadruples up to simultaneous scaling satisfying

$$
ax^2-by^2=nw^2,\qquad ax^2-abz^2=-nw^2 .
$$

These are precisely the witnesses in `hasCoverPoint` after choosing representatives. We claim

$$
C_{a,b}(K)\ne\varnothing \quad\Longleftrightarrow\quad
([a],[b])\in\operatorname{im}\delta_K. \tag{1}
$$

* If $w=0$, the three values $ax^2,by^2,abz^2$ are equal and nonzero. Hence $[a]=[b]=[ab]$, which forces both classes to be trivial. Conversely, if $a=A^2$ and $b=B^2$, take $(x,y,z,w)=(1/A,1/B,1/(AB),0)$. This is exactly the class of $O$.
* If $w\ne0$, scale to $w=1$. Put $X=ax^2$, so $X-n=by^2$ and $X+n=abz^2$. Then $Y=abxyz$ gives a point of $E(K)$. When all three coordinates $x,y,z$ are nonzero the classes are $[a],[b]$ as asserted. If one vanishes, the other two cannot vanish since the roots are distinct. The missing class is the product of the other two, which is exactly the rule for $T_e$ above.
* Conversely take a finite point whose pair equals $([a],[b])$. Each of $X/a,(X-n)/b,(X+n)/(ab)$ is a square or zero by the three-character formula. Choose square roots for $x,y,z$ and take $w=1$. This works even when one of the three values is zero.

This argument handles every nonzero rational pair of coefficients and every place. In particular, the use of projective coordinates introduces no extra obstruction.

## 3. The quotient by rational points

Let $S$ be the subspace of $D_{\mathbb Q}^2$ whose restriction at every place $v$ belongs to $\operatorname{im}\delta_{\mathbb Q_v}$. By (1), $S$ parametrizes the pairs with everywhere locally soluble equations. It is precisely the full $2$-Selmer group. The Kummer sequence for multiplication by $2$ gives

$$
0\longrightarrow E(\mathbb Q)/2E(\mathbb Q)
\xrightarrow{\delta_{\mathbb Q}} S
\longrightarrow \operatorname{Sha}(E/\mathbb Q)[2]\longrightarrow 0.
\tag{2}
$$

Indeed a lift in $H^1(\mathbb Q,E[2])$ of any locally trivial class in $H^1(\mathbb Q,E)[2]$ lies locally in the Kummer images by exactness over each completion. The kernel consists precisely of global Kummer images. See [Stoll, *Descent on elliptic curves*, §§1.1–1.3](https://arxiv.org/pdf/math/0611694#page=2).

Thus `nonzeroShaTwo n` is equivalent in **both directions** to $\operatorname{Sha}(E/\mathbb Q)[2]\ne0$. In one direction an obstructed pair maps to a nonzero quotient class. In the other direction lift any nonzero quotient class, choose rational representatives $a,b\ne0$, and apply (1) over every completion and over $\mathbb Q$.

Subtracting a rational point class from a Selmer element means multiplying the two square-class coordinates by those of the point, since every square class is its own inverse. This preserves membership in $S$ and preserves the class in (2). A class outside the span of a *partial* list of known points need not be outside the whole global image. Dimension comparisons must use the actual rank or a proved upper bound.

Write $h=\dim_{\mathbb F_2}\operatorname{Sha}(E/\mathbb Q)[2]$ and $s=\dim_{\mathbb F_2} S-2$. By Mordell–Weil the group of rational points is finitely generated. For its finite torsion subgroup $F$ one has $|F/2F|=|F[2]|=4$, since all three nonidentity points of order two are rational. Therefore

$$
\dim_{\mathbb F_2}\operatorname{im}\delta_{\mathbb Q}=r+2,\qquad s=r+h. \tag{3}
$$

The two torsion classes $(-1,-n),(n,2)$ are independent over $\mathbb Q$. The first has negative first coordinate, and the second has nonsquare second coordinate. They span the image of torsion. For a set of rational points on $E$ whose Kummer classes together with these two rows have binary rank $d+2$, (3) gives $r\ge d$. No saturation or height estimates are required.

## 4. Finite description of the local tests

At a finite prime $p$ the group $G=E(\mathbb Q_p)$ contains a finite-index subgroup $U$ isomorphic to $\mathbb Z_p$ by the formal group theorem [Silverman, *The Arithmetic of Elliptic Curves*, VII.6.3](https://doi.org/10.1007/978-0-387-09494-6). Applying multiplication by $2$ to $0\to U\to G\to G/U\to0$ shows that

$$
|G/2G|=|G[2]|\,|U/2U|=
\begin{cases}4& p\ne 2,\\8& p=2.\end{cases}
$$

Here $U[2]=0$ and the kernel and cokernel of doubling on the finite quotient have equal orders.

**Away from $2n$.** At an odd prime $p\nmid n$ each coordinate of the Kummer image has even valuation. For nonintegral $X$, the three factors of $f(X)$ have the same valuation, which must be even. For integral $X$ and $Y\ne0$, at most one factor has positive valuation, and its valuation must be even. The torsion values satisfy the same condition. The space of pairs of unit square classes has order four, so these conditions suffice as well. It follows that a global pair can be represented by two products of distinct elements of $\{-1,2\}\cup\{p\text{ odd prime}:p\mid n\}$, and then all these places are automatic.

**At infinity.** A finite real point has $X\in[-n,0]\cup[n,\infty)$. Using also the exceptional classes, the two signs must agree and both possibilities occur.

**At odd $p\mid n$.** The two torsion rows have valuation parities $(0,1)$ and $(1,0)$ since $n$ is squarefree. They generate the local image of order four. For representatives $a,b$ write $\alpha=v_p(a)\bmod2$, $\beta=v_p(b)\bmod2$ and $a_0,b_0$ for their $p$-adic unit parts. Subtracting $\beta\,\delta(T_0)+\alpha\,\delta(T_n)$ kills the valuation bits. The remaining two unit characters must vanish. Equivalently, if $\ell_p(u)$ is zero for a square unit and one for a nonsquare unit, the two equations over $\mathbb F_2$ are

$$
\ell_p(a_0)+\alpha\ell_p(n/p)+\beta\ell_p(-1)=0,\qquad
\ell_p(b_0)+\alpha\ell_p(2)+\beta\ell_p(-n/p)=0.
$$

**At $2$.** A nonzero $2$-adic number is a square exactly when its valuation is even and its odd unit is $1$ modulo $8$. The valuation parity and the two bits encoding $u\mapsto ((u\bmod 8)-1)/2$ for the odd part $u$ are additive under multiplication, with bitwise addition modulo two. The two torsion rows and the following third class form a basis.

* For odd $n$ take $X=-4$. Then $f(X)=4(n^2-16)$ is a $2$-adic square. Its first class is $[-1]$ and its second class differs from $[-n]$ by the factor $1+4/n\equiv5\bmod8$. The second coordinate has even valuation, which rules out a contribution from $T_n$.
* For even squarefree $n$ take $X=-3$. Now $f(X)=3(n^2-9)\equiv1\bmod8$. The first class $[-3]$ has valuation zero and unit residue $5\bmod8$. In the span of the two torsion rows the only first classes of even valuation are $[1]$ and $[-1]$.

In each case the torsion rows are themselves independent by the indicated valuation and unit tests. The local image has dimension three, proving sufficiency. A program may use any third point whose class raises the dimension to three. It may replace $n$ by its positive residue $t$ modulo $8$ for odd $n$ or modulo $16$ for even squarefree $n$. Indeed $n/t=c^2$ in $\mathbb Q_2^\times$ and $(X,Y)\mapsto(c^2 X,c^3Y)$ identifies $E_t$ with $E_n$ without changing the two classes.

Together the tests describe $S$ by linear equations. If there are $m$ generators of the global square-class space per coordinate and the matrix of all tests has rank $k$, then $s=2m-k-2$. The subtraction of two takes place once, after computing the full kernel.

## 5. The three rational two-isogenies

With $e\in\{0,n,-n\}$ and $u=X-e$, write $A=3e$, $B=3e^2-n^2$. The map from $Y^2=u^3+Au^2+Bu$ given by

$$
(U,V)=\left(u+A+B/u,\ Y(1-B/u^2)\right)
$$

has target

$$
E'_e:\quad V^2=U^3-2AU^2+(A^2-4B)U
       =U^3-6eU^2+(4n^2-3e^2)U .
$$

Indeed $U=Y^2/u^2$ and $(U-A)^2-4B=(u-B/u)^2$. The map extends across the two poles of $U$, namely $O$ and $T_e$, sending both to the origin of the target. This nonconstant origin-preserving morphism of smooth elliptic curves is a homomorphism. Its kernel has order two. The reverse isogeny is obtained by applying the same construction with coefficients $-2A,A^2-4B$, then dividing the two coordinates by $4,8$ respectively and undoing the translation. These are the usual dual maps [Husemöller, *Elliptic Curves*, formulas (5.2)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Husemoller.pdf#page=119).

Both maps are defined over $\mathbb Q$ and have finite kernel, so each gives a rank inequality in one direction by tensoring rational points with $\mathbb Q$. Consequently

$$
r(E_n)=r(V^2=U^3+4n^2U)
      =r(V^2=U^3+6nU^2+n^2U)
      =r(V^2=U^3-6nU^2+n^2U).
$$

Rank bounds may therefore be combined by taking the largest lower bound and the smallest upper bound across these models. The calculation of $h$ in (3) always uses the Selmer dimension of the original curve $E_n$. A two-isogeny does not in general preserve the dimension of the two-torsion in the Tate–Shafarevich group.

## 6. A short independence certificate on a quadratic splitting field

A lower bound can be checked directly from points on any of the three auxiliary curves. This avoids assuming that a search has produced a full basis. Write

$$
d=\begin{cases}-1&e=0,\\ 2&e=\pm n,\end{cases}\qquad
K=\mathbb Q(\sqrt d),\qquad \rho=3e+2n\sqrt d.
$$

Then the cubic of $E'_e$ has roots $0,\rho,\bar\rho$. The only nonzero rational point of order two is $T=(0,0)$. The same character calculation as in Section 1 over $K$ yields a homomorphism on $E'_e(\mathbb Q)$ given by

$$
\lambda(O)=[1],\qquad
\lambda(U,V)=[U-\rho]\quad\text{in }K^\times/K^{\times2}.
$$

The root $\rho$ is irrational, so the finite formula includes $T$. For rational points $P_1,\ldots,P_k$, verify their curve equations and form $P_0=T$. If every one of the $2^{k+1}-1$ nonempty subset products of $U(P_i)-\rho$ is nonsquare in $K$, then the classes $\lambda(P_i)$ are independent. The map factors through $E'_e(\mathbb Q)/2E'_e(\mathbb Q)$, which has dimension $r+1$ by the torsion count. Hence $r\ge k$. This is a sufficient criterion. Injectivity upon restriction to the quadratic field is unnecessary.

The test uses only rational arithmetic. For $z=a+b\sqrt d\ne0$, compute $N=a^2-db^2$. If $N$ is a square in $\mathbb Q$, try both rational roots $t$ of $t^2=N$. Then $z$ is a square exactly when one choice gives two rational squares

$$
\frac{a+t}{2},\qquad \frac{a-t}{2d}.
$$

To see this, expand $(u+v\sqrt d)^2$ and take $t=u^2-dv^2$. Conversely choose square roots $u,v$ of the two displayed quantities. Their product satisfies $4u^2v^2=b^2$, and signs can be chosen to give $2uv=b$, also when $b=0$. If $N$ has no rational square root the test fails immediately.

The accompanying [rational coordinates](../data/rank_three.json) were found with PARI/GP. The [standalone verifier](../audit/lower.py) uses the $e=0$ model in 26 cases and $e=-n$ for $392502$ and $450079$. Running `python audit/lower.py` verifies the range and squarefreeness of all 28 entries, the 84 curve equations for the supplied points, and the 420 nonsquare subset products. This verifies $r\ge3$ on the list using only exact rational arithmetic.

## 7. A self-contained rank upper bound for the 28 entries

The [second verifier](../audit/upper.py) uses $e=-n$ for $275286,392502,450079$ and $e=0$ otherwise. These choices are independent of the models used for the lower bounds. The program enumerates a finite set containing the image of the auxiliary curve modulo doubling. Its cardinality is at most 16 in every case, so $2^{r+1}\le16$ and $r\le3$. Here are the details needed to justify this enumeration.

### 7.1. The single coordinate captures divisibility

Use the notation $K,\rho,\lambda$ of Section 6. In fact $\lambda$ induces an injection $E'_e(\mathbb Q)/2E'_e(\mathbb Q)\to K^\times/K^{\times2}$. If a point $P$ has trivial image, its conjugate coordinate at $\bar\rho$ is trivial too. Full descent over $K$, using these two roots in Section 1, gives $P=2Q$ with $Q\in E'_e(K)$. Let $\sigma$ denote the nontrivial automorphism of $K/\mathbb Q$. Then $\sigma Q-Q$ is a point of order dividing two fixed by $\sigma$, so it is $O$ or $T=(0,0)$. In the second case replacing $Q$ by $Q+(\rho,0)$ makes $Q$ rational, because $\sigma(\rho,0)-(\rho,0)=T$. This proves injectivity. The argument also works over a quadratic local field extension. At split places use both coordinates in the two factors of $K\otimes\mathbb Q_p$.

### 7.2. Enumerating possible global classes

The ring of integers is $\mathbb Z[\sqrt d]$ for $d=-1,2$. It is Euclidean for the absolute norm. Rounding the two rational coefficients of a quotient to the nearest integers gives a difference of absolute norm at most $1/2$. In particular unique factorization holds. For $d=-1$ the units modulo squares are generated by $i$. For $d=2$ use $-1$ and $1+\sqrt2$. To check the latter assertion, multiply a unit by a sign and a power of $1+\sqrt2$ so its positive real value $v$ lies in $[1,1+\sqrt2)$. If the norm is $1$, the integer $(v+1/v)/2$ lies in $[1,\sqrt2)$, so $v=1$. For norm $-1$ the integer $(v-1/v)/2$ lies in $[0,1)$, which would make the unit an integer multiple of $\sqrt2$, impossible for norm $-1$.

The differences between the three roots of the auxiliary cubic are units at all primes away from $2n$. As in Section 4, the valuations of $U-\rho$ there are even. Thus the global candidates are products, with exponents zero or one, of the unit generators and one prime element for each prime over $2n$. For $2$ use $\pi=1+i$ or $\pi=\sqrt2$, respectively. For odd $p\mid n$ with $d$ nonsquare modulo $p$, use $p$. If $d$ is a square modulo $p$, the program finds an element of absolute norm $p$ and uses it and its conjugate. Each returned norm can be checked directly. Failure to find a generator stops the calculation. The bound on the search need not be assumed sufficient a priori.

### 7.3. Odd local tests

The local cardinality calculation of Section 4 applies to $E'_e$, with the number of local points of order dividing two in place of four.

* At an inert odd $p\mid n$ the local image has order two. The class of $-\rho$ at $T$ has valuation one, and its unit part $-\rho/p$ has norm $(4n^2-3e^2)/p^2$, a square in $\mathbb F_p^\times$. A unit in the unramified quadratic extension is a square exactly when its residual norm is a square. Indeed taking its residual norm and raising it to $(p-1)/2$ amounts to raising the original residue to $(p^2-1)/2$. Thus the unit part must have square norm, with either valuation parity allowed.
* At a split odd $p\mid n$ the local image has order four. Choose a root of $d$ in $\mathbb Q_p$ and order the embeddings accordingly. In the two coordinates, the classes of $T$ and $(\rho,0)$ are
  $$
  (-\rho,-\bar\rho),\qquad
  (\rho(\rho-\bar\rho),\rho-\bar\rho).
  $$
  Their valuation parities are $(1,1)$ and $(0,1)$, so they generate. Write $m=n/p$ and let $r_0$ be the chosen root modulo $p$. Put $u=3e/n+2r_0$, $v=3e/n-2r_0$ and $h_0=4r_0$. The corresponding unit parts modulo $p$ are $(-mu,-mv)$ and $(m^2uh_0,mh_0)$. The program records the valuation parity and unit quadratic character in each component and tests for membership in the binary span. To evaluate a candidate $a+b\sqrt d$, it lifts $r_0$ to a root $R$ modulo $p^2$ by Hensel's formula and uses $a\pm bR$. Each split valuation is at most one by construction, so this precision suffices.

### 7.4. The places at two and infinity

The extension at two is ramified in both cases. Its ring of integers is $\mathbb Z_2[\sqrt d]$, with $v_\pi(2)=2$. A local square class is specified by the parity of the $\pi$-adic valuation and the remaining unit modulo unit squares modulo $8$. Indeed a square modulo $8$ with a unit square root lifts to a square by Hensel's lemma, since the residual error has valuation at least $6>2v_\pi(2)=4$. The verifier divides out $\pi$ exactly and enumerates all unit squares in the finite ring using the 64 possible coefficient pairs modulo $8$. It uses the least pair obtained upon multiplying a unit by a unit square as the representative of its coset.

There are two rational points of order dividing two over $\mathbb Q_2$ on the auxiliary curve, so its local image has order four by the same finite-index argument as in Section 4. Replacing $n$ by $t$ as in Section 4 preserves the classes, with $e$ correspondingly replaced by $0$ or $-t$. The program takes $U$ among the integers from $-64$ through $64$, retaining $U=0$ and every value for which the auxiliary cubic gives a nonzero square in $\mathbb Q_2$. It forms products of their images until it obtains four distinct classes. Each retained value certifies a local point and the order proves completeness. Failure to reach four classes raises an error.

The complex place in the case $d=-1$ imposes no restriction. For $d=2$ and $e=-n$ one has $\bar\rho<\rho<0$. Every real point with $U\ne\bar\rho$ has $U-\bar\rho>0$, and the exceptional coordinate at $\bar\rho$ is also positive. Hence the conjugate embedding of a global candidate must be positive. The code compares integer squares to determine its sign.

### 7.5. Conclusion for the listed integers

Run `python audit/upper.py` from the repository root. Only Python's standard library is required. It checks the lower bounds, obtains 16 surviving auxiliary classes in every case and enumerates exactly 128 full Selmer classes on the original split curve in every case by Section 4. The auxiliary count gives $r\le3$ by injectivity. Combined with the lower bound this proves $r=3$. The original count gives $s=7-2=5$ and $h=5-3=2$ by (3). Thus each of the 28 curves has $\operatorname{Sha}(E_n/\mathbb Q)[2]\simeq(\mathbb Z/2\mathbb Z)^2$ and satisfies the projective obstruction of the statement. These computations verify the direction from membership in the list to the arithmetic conditions independently of the rank software used to find the points. The reverse direction requires the additional interval exclusions.

## 8. The criterion for the whole interval

Finally, for the original $E_n$, (1)–(3) give

$$
\bigl(r=3\text{ and the cover obstruction holds}\bigr)
\quad\Longleftrightarrow\quad (r=3\text{ and }s\ge4).
$$

Thus an entry with $s\ge4$, an independent rank-three lower certificate and an upper bound of three satisfies both requested conditions. For a squarefree integer outside the list any one of $s<4$, $r\le2$, or $r\ge4$ excludes it. The case $s=4$ must be checked. No step assumes that $h$ is even, that the whole Tate–Shafarevich group is finite, or that the Birch and Swinnerton-Dyer conjecture holds.

## 9. Relation to earlier computations

Noam Elkies had already reported the affirmative cases in the exceptional lists on his pages for congruent-number curves with $n$ congruent to [5](https://people.math.harvard.edu/~elkies/cong_r3_5a.html), [6](https://people.math.harvard.edu/~elkies/cong_r3_6a.html), and [7](https://people.math.harvard.edu/~elkies/cong_r3_7a.html) modulo 8. Restricting those exceptional lists to $n\le488047$ gives 13, 11, and 4 entries respectively. Their union is exactly the 28-term prefix. For those exceptions Elkies reports rank three by descent on an isogenous curve and a subgroup of the Tate–Shafarevich group isomorphic to $(\mathbb Z/2\mathbb Z)^2$. The surrounding tables address the congruent number problem and include conjectural rank statements. The equivalence in the formal statement requires a separate argument for *every gap* in the prefix.

The [LMFDB auxiliary dataset supplied by Randall L. Rathbun](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers) tabulates ranks and generators up to one million. Its analytic orders of the Tate–Shafarevich group are rounded. [Deshpande, Karnataki and Shingavekar, §2.3](https://arxiv.org/pdf/2509.03129#page=5), describe their use of these data, independent computations of two-Selmer ranks and further rank bounds. Their description distinguishes unconditional bounds from subsequent procedures involving conjectures when bounds disagree. These references provide useful comparisons. The rank tests and exclusions here do not use any tabulated rank, analytic order of the Tate–Shafarevich group, or conjectural parity rule.
