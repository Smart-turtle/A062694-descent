# A062694 · Exact analytic rank certificates for two exclusions

Let $E_n$ denote $Y^2=X^3-n^2X$. We prove

$$
\operatorname{rank} E_{390133}(\mathbb Q)
=\operatorname{rank} E_{410822}(\mathbb Q)=1.
$$

Both indices lie outside the listed prefix. This argument excludes them from the rank-three condition. It makes no assumption about the Birch and Swinnerton-Dyer conjecture.

## 1. Conductors and signs

The base curves $E_1$ and $E_2$ have conductors $32$ and $64$, respectively, and both have root number $+1$. The models and L-functions are tabulated as [32.a3](https://www.lmfdb.org/EllipticCurve/Q/32/a/3) with [sign](https://www.lmfdb.org/L/EllipticCurve/Q/32/a), and [64.a3](https://www.lmfdb.org/EllipticCurve/Q/64/a/3) with [sign](https://www.lmfdb.org/L/EllipticCurve/Q/64/a/). These small local computations can also be reproduced in PARI/GP.

```gp
for (j=1,2,E=ellinit([0,0,0,-j^2,0]); print([ellglobalred(E)[1],ellrootno(E)]))
```

For a fundamental discriminant $D$ coprime to twice the base conductor $N_0$, twisting by $\chi_D=(D/\cdot)$ gives conductor $N=N_0D^2$, root number $w=w_0\chi_D(-N_0)$, and coefficient $a_m(E^{(D)})=\chi_D(m)a_m(E)$. See [Radziwiłł and Soundararajan, *Moments and distribution of central L-values of quadratic twists of elliptic curves*, p. 2](https://www.math.mcgill.ca/radziwill/QuadraticTwists.pdf#page=2), shifting their central point from $1/2$ to $1$.

| $n$ | Base | $D$ | $N$ | $w$ |
|---:|:---:|---:|---:|---:|
| $390133=17\cdot53\cdot433$ | $E_1$ | $390133$ | $4\,870\,520\,246\,048$ | $-1$ |
| $410822=2\cdot17\cdot43\cdot281$ | $E_2$ | $-205411$ | $2\,700\,395\,450\,944$ | $-1$ |

Indeed $D$ is odd, squarefree and $1\bmod 4$ in both rows. Twisting $E_j$ by $D$ gives the displayed model with $n=j|D|$ because the new linear coefficient is $-j^2D^2$. In the first row $\chi_D(-1)=1$ and $\chi_D(2)=-1$, so $\chi_D(-32)=-1$. In the second row $\chi_D(-1)=-1$ and $64$ is a square, so $\chi_D(-64)=-1$. The negative discriminant in the second row keeps the twisting character unramified at $2$.

## 2. The derivative as an integral of partial sums

Write $L(E_n,s)=\sum_{m\ge1} a_m m^{-s}$ in its half-plane of convergence, $\lambda=2\pi/\sqrt N$, and $g(t)=\sum_{m\ge1}a_m e^{-\lambda mt}$. The weight-two modular form for $E_n$ satisfies $g(1/t)=-t^2g(t)$ since the sign is $-1$. Splitting its Mellin integral at $1$ gives

$$
\lambda^{-s}\Gamma(s)L(E_n,s)=
\int_1^\infty g(t)\big(t^{s-1}-t^{1-s}\big)\,dt .
$$

The right side is entire. In particular $L(E_n,1)=0$. Differentiating at $1$ and integrating each exponential against $\log t$ by parts gives

$$
\frac{L'(E_n,1)}{2}
=\sum_{m\ge1}\frac{a_m}{m}E_1(\lambda m)
=\int_1^\infty \frac{e^{-\lambda u}}{u} F(u)\,du,\qquad
F(u)=\sum_{1\le m\le u}\frac{a_m}{m},
$$

where $E_1(x)=\int_x^\infty e^{-v}\,dv/v$ here denotes the exponential integral. For each summand substitute $v=\lambda u$ and interchange summation and integration. All these operations are justified by the Euler factor bound $|a_m|\le \tau(m)\sqrt m\le 2m$, where $\tau$ counts divisors. The first inequality follows from the absolute values $\sqrt p$ of the two good-prime Frobenius roots and the prime-power recurrence. The bad primes here have zero coefficients. The second inequality follows by pairing divisors.

## 3. Exact computation of the coefficients

Put $d=|D|$ and $\chi_4(x)=(-1)^{(x-1)/2}$ for odd $x$. For both cases the coefficient vanishes unless $m\equiv1\bmod4$. Otherwise the formula used in [prefix.py](../prefix.py) is

$$
a_m=\left(\frac{m}{d}\right)
\sum_{\substack{x^2+y^2=m\\x>0,\ x\ {\rm odd},\ y\ {\rm even}}}
 x\chi_4(x)\,\epsilon(y),\qquad
\epsilon(y)=
\begin{cases}
(-1)^{y/2},& n=390133,\\
1,& n=410822 .
\end{cases}
$$

Here $(m/d)$ is the Jacobi symbol, including value zero at non-coprime arguments. Quadratic reciprocity identifies it with $\chi_D(m)$ for odd $m$.

To verify the base formula, assign to each odd-norm ideal of $\mathbb Z[i]$ its unique generator $x+iy$ with $x$ odd, $y$ even and $x+y\equiv1\bmod4$. Unique factorization gives the generator up to units, and these congruences fix the unit. The convention is multiplicative since the difference between the sum of the coordinates of a product and $(x_1+y_1)(x_2+y_2)$ is $-2y_1y_2$, a multiple of four. The sum of the generators of norm $m$ is real by conjugation. Enumerating the associate pairs with $x>0$ yields the real contributions $x\chi_4(x)(-1)^{y/2}$.

We check its Euler factors against $E_1$. At $2$ both local factors are $1$ by additive reduction and the odd-norm restriction. If $p\equiv3\bmod4$ is prime, the terms in the quadratic character sum for $x^3-x$ cancel under $x\mapsto-x$. The inert prime ideal has generator $-p$ and norm $p^2$, giving exactly the required factor $(1+p^{1-2s})^{-1}$.

If $p\equiv1\bmod4$, take a quartic character $\psi$ with $\psi^2=\eta$ the quadratic character. Extend both by zero at zero. Put $J=\sum_t\psi(t)\eta(1-t)$. Summing first over $x^2=t$ gives

$$
-a_p(E_1)=\sum_x\eta(x^3-x)=J+\overline J .
$$

Indeed $\sum_{x^2=t}\eta(x)=\psi(t)+\overline{\psi(t)}$. Also $J\in\mathbb Z[i]$ has norm $p$ by the elementary Gauss sum identity $G(\psi)G(\eta)=J G(\psi\eta)$ and $|G(\rho)|^2=p$ for nontrivial $\rho$. To fix its sign, take $i^2=-1$ in $\mathbb F_p$. The point $(i,1-i)$ doubles to $(0,0)$, and the full rational two-torsion then gives $8\mid\#E_1(\mathbb F_p)$. Thus the real coordinate $x=-\Re J=a_p(E_1)/2$ is odd and congruent to $(p+1)/2\bmod4$. For $p=x^2+y^2$ this last number is $1-y\bmod4$ since $y$ is even. Hence $-J$ and its conjugate are precisely the two chosen generators above $p$. Their sum and product give the required Euler factor.

For $E_2$, at all odd primes one twists these coefficients by $(2/m)$, and at $2$ the local factor remains $1$. On the terms $x^2+y^2=m$ above, $(2/m)=(-1)^{y/2}$, which cancels the corresponding sign. This proves the formula in both rows.

## 4. Integer certificate and tail

Take $R=8\,000\,000$ and $B=10^8$. Run `python prefix.py` with Python 3.9 or later. It uses arbitrary-precision integers and the standard library. The output is

```text
n conductor prefixes minimum final
390133 4870520246048 2000000 100000000 196238625
410822 2700395450944 2000000 100000000 294461771
```

For each $x>0$ odd, the script visits exactly $0\le v\le\lfloor\sqrt{R-x^2}/2\rfloor$. It counts $y=0$ once and $y=\pm2v$ twice when $v>0$, at index $(m-1)/4=(x^2-1)/4+v^2$. It computes the twisting factors from the nonzero squares modulo each prime divisor of $d$. It then forms all relevant integer prefixes

$$
P(k)=\sum_{m\le k}\left\lfloor\frac{B a_m}{m}\right\rfloor .
$$

The omitted indices have $a_m=0$. Integer division rounds down even for negative terms. The minimum in each row shows $F(u)\ge P(\lfloor u\rfloor)/B\ge1$ for every $1\le u\le R$.

The displayed conductors give $1/400000<\lambda<1/10$ using $3<\pi<4$. The contribution of $[1,2]$ to $L'(E_n,1)/2$ is at least $e^{-2\lambda}/2>1/4$, and that of $[2,R]$ is nonnegative. Since $|F(u)|\le2u$, the absolute contribution of $[R,\infty)$ is bounded by

$$
\frac{2e^{-\lambda R}}{\lambda}
<800000e^{-20}
<800000(2/5)^{20}<1/4 .
$$

Consequently $L'(E_n,1)>0$ in both rows. No numerical evaluation of an exponential integral or rounded L-value enters the certificate.

## 5. Algebraic ranks and scope

The two curves are elliptic curves over $\mathbb Q$ of analytic rank exactly one. The Gross–Zagier and Kolyvagin theorem, together with modularity and the established auxiliary nonvanishing results, gives algebraic rank one. See [Wiles, *The Birch and Swinnerton-Dyer Conjecture*, theorem on p. 4](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf#page=4) or [Tian, *The congruent number problem and elliptic curves*, p. 4](https://ems.press/content/book-chapter-files/33187?nt=1#page=4). This is the unconditional analytic-rank-one implication.

For the finite-prefix equivalence, these two rows therefore fail the rank requirement regardless of their two-torsion in the Tate–Shafarevich group. The other rows require their own descent or analytic certificates.
