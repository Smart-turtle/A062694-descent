# Local characters and exact rank lower bounds

The [point checker](../points.py) constructs 35 square blocks of quadratic characters. Each full block proves a rank lower bound over $\mathbb Q$ by a finite linear algebra argument. The actual rational points are included. Prime selection only shortens the certificate.

## From a Kummer character to a bit

Let $F/\mathbb Q$ be one of the curves in [the algebraic argument](algebra.md), with rank $r$ and $2^t$ rational points killed by two, including the identity. Then $V=F(\mathbb Q)/2F(\mathbb Q)$ has dimension $r+t$ over $\mathbb F_2$. For any odd prime $p$, the map

$$
z\longmapsto \ell_p(p^{-v_p(z)}z)
$$

on $\mathbb Q_p^\times$ is additive in the multiplicative argument and vanishes on squares. Here $\ell_p$ is zero for a nonzero square residue and one for a nonsquare. So any Kummer square-class coordinate followed by an embedding into $\mathbb Q_p$ and this character is a linear functional on $V$. In evaluating the selected columns we keep only rows on which each coordinate is a unit. For a unit $u/v$ in lowest terms we test $uv$ modulo $p$ since their ratio is $v^2$.

* For each [entry](../data/rank_three.json), use $F=E'_e$ of algebraic Section 5, with $e=0$ except for $392502$ and $450079$ where $e=-n$. Here $t=1$. The four columns are $(0,0)$ followed by three supplied points. Over $K=\mathbb Q(\sqrt d)$ with $d=-1$ or $2$, use the coordinate $U-(3e+2n\sqrt d)$ of Section 6. Each root $a^2\equiv d\bmod p$ gives a simple Hensel lift and hence an embedding into $\mathbb Q_p$. For unit testing we may substitute the integer $a$ for the lifted root. We use $p\nmid 2n$.
* For the [seven exclusions](../data/rank_four.json) use $F=E_n$ with $t=2$. The six columns are $T_0,T_n$ followed by four supplied points. Use either $X$ or $X-n$ as Kummer coordinate. The exceptional values for the two torsion columns are exactly $(-1,-n)$ and $(n,2)$ as pairs of square classes.

All point coordinates are rational numbers checked by substitution, and all supplied nontorsion candidates have nonzero second coordinate. Independence is established by the following block calculation.

## An integral identity block

Let $B$ be the $k\times k$ binary matrix of evaluations. Here $k$ is four or six. Choose any basis of $V$. Writing $H$ for the point coordinates in this basis and $L$ for the matrix of the chosen linear functionals gives $B=LH$ over $\mathbb F_2$, with intermediate dimension $r+t$. Binary elimination provides a left inverse $C$ of $B$. Lift all matrices to integer matrices entry by entry. For some integral $G$,

$$
I_k=CLH+2G .
$$

The determinant of $CLH$ is odd and therefore nonzero. Its rational rank is $k$ and at most $r+t$. Thus $r\ge k-t$. This is the exact, one-cut identity case of [*Arithmetic tensor geometry*, robust cut rank bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L473), with modulus two and zero error. The determinant argument proves all that is used here. Equivalently one can take the rank of $B=LH$ directly over the residue field.

The result is $r\ge3$ for the 28 entries on the isogenous models, hence on $E_n$ by the rational isogenies. It is $r\ge4$ for the other seven on $E_n$. No regulator estimate, saturation calculation or assertion that the points form a full Mordell–Weil basis is needed.

## Reading a certificate

Each line of the matrix for a given $n$ in [blocks.json](../data/blocks.json) has the format `[prime, coordinate, mask]`. The middle value is the residue $a$ of the chosen square root for the auxiliary model, or $0,1$ for the first or second coordinate of the split model. The low bit is the first column. The verifier recomputes every row from the rational points and checks equality with the supplied blocks. The largest prime used is $97$.

For $n=42486$ the four pairs $(p,a)$ are $(5,2),(13,5),(17,4),(37,6)$. The masks $14,3,7,8$ give

$$
B=\begin{pmatrix}
0&1&1&1\\
1&1&0&0\\
1&1&1&0\\
0&0&0&1
\end{pmatrix}.
$$

It is invertible modulo two. The [pairing calculation](pairing.md) bounds the rank from above by three. Together with $s=5$ the two bounds give $r=3$ and $\dim\operatorname{Sha}[2]=2$.

An optional check via `python -B audit/reverse.py` tests all $28(2^4-1)+7(2^6-1)=861$ nonempty subset products directly in the global square-class groups. The test for being a square in the quadratic field is explained in [Section 6](algebra.md).
