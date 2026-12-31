# Excluding the signed shift at the square-root scale

**Jacob Sussman** · AI-assisted proof draft for review

We address the remaining scale of [SignedScale](SignedScale.md). The argument uses four simultaneous denominator constraints, rounding by quantiles and two comparisons with the Dickman distribution. The polynomial theorem below needs no conjectural assumptions. The application to odd integers in the last section **does** assume the earlier height and path arguments. It still allows the largest prime to be below every fixed power of the number.

## 1. Statement

Use the signed nodes of [SignedScale, Section 1](SignedScale.md#1-statement). Thus $m=rn$ is odd and squarefree, $r\equiv1\bmod4$ is prime, $r=13$ or $r\ge29$, and $\chi$ is the quadratic character modulo $r$. For $\rho,\rho'\in\{1,-1\}$ put
$$
 A=A_{m,\rho}=\prod_{a\in(\mathbb Z/m)^\times}
       (z-\rho\chi(a)e^{2\pi i a/m}),\quad
 t=\varphi(m),\quad S=\sqrt r,\quad Q=A_{m,\rho'}(S).
$$
For **even** $t\le k<2m$ put $R=z^k\bmod A$, $L=\deg R$, $J=t-L$, $K=t/J$, $P$ the largest prime factor of $m$, $\Lambda=m/t$, and $M$ the maximum of 2 and the root moduli of $R$.

**Theorem.** No sign $\sigma$ satisfies both
$$
       A(y)/Q+\sigma R(y)>0\quad(y>1),\qquad
       \sigma R(y)<0\quad\text{for all sufficiently large }y.        \tag{1}
$$

We record how small a root bound suffices. From [SignedScale, Section 2](SignedScale.md#2-a-volume-estimate), the leading coefficient of $R$ has magnitude at least one and its multiplicative Mahler measure satisfies
$$
 \log\mathcal M(R)\le K Z_0,\quad
 Z_0=\log\Delta_m+\tfrac14\log r+1/(2\mathrm e)
       \le0.75\log P+0.41,\qquad
 \Delta_m^2=\prod_{p\mid m}(1-1/p)p^{1/(p-1)} .
$$
The $1/(2\mathrm e)$ may be replaced by $1/(2K)$ since $-(1-1/K)\log(1-1/K)\le 1/K$. If $M\le M_*=\exp(KZ)$ with $M_*\ge 2\sqrt r$, take $y=2M_*$. A root $\beta$ costs at most
$$
     -\log(1-|\beta|/y)\le M_*^{-1}
                      +(\log2)\frac{\log^+|\beta|}{\log M_*},
$$
by the chord bound in $\log^+|\beta|$. Using (1) at $y$, the product over roots, and SignedScale (4) gives
$$
       \tfrac12\log r < Z+M_*^{-1}+
          \frac{1.7+(\log2)(1+Z_0/Z)}{t}.                            \tag{2}
$$
Here $1.7$ bounds $\sqrt r/(S-1)+\sqrt r/(y-1)$ since $y\ge4\sqrt r$. We will contradict this inequality.

### Two lower bounds on the gap parameter

First, $K\ge(r-1)/2$. Put $a=(r-1)/2$, $d=\varphi(n)$, so $t=2ad$. Reduction at $\sqrt r$ gives $A\equiv \Phi_n(z^2)^a$ as in [SplitOne, Section 2](SplitOne.md#2-ramification-at-the-base). Since $k$ is even, $R$ reduces to $H(z^2)$ with $H(y)\equiv y^{k/2}\bmod\Phi_n(y)^a$ over $\mathbb F_r$. If $L<2(a-1)d$, the polynomial $yH'-(k/2)H$ has degree below $(a-1)d$ and is divisible by $\Phi_n^{a-1}$, so is zero. Hence $H=y^s H_0(y^r)$ for $s\equiv k/2\bmod r$, $0\le s<r$, and $2\deg H_0<d$. On primitive $n$-th roots, $H_0$ agrees with a monomial since $r$-th powering permutes them. Writing $j=\deg H_0$, the polynomial $y^j H_0(y)H_0(1/y)-y^j$ has degree below $d$ and vanishes on those roots, so is identically zero. Thus $H$ is monomial. Its exponent differs from $k/2$ by a positive number below $m$ divisible by $r$. For $n>1$ comparison at inverse primitive roots forces divisibility by $n$ too since $n$ is odd. This is impossible, also for $n=1$.

Second, when $r<P$ we may assume $K\ge P-1$. Otherwise the rotation in SignedScale, Section 2 gives $R=z^c R_0(z^P)$ with $\deg R_0<\varphi(m/P)$ and $J\le P(\varphi(m/P)-\deg R_0)$. Use the signed volume bound on that smaller grid. The proof only needs modulus one on the grid and leading coefficient of magnitude at least one. For roots above one it gives
$$
 \frac{\log|\beta|}{K}\le
         \frac{0.75\log P+0.41}{P-1}<0.17 .
$$
Here $P\ge17$. This already contradicts (1) by taking $y=2\exp(0.17K)$, since $K\ge6$ and $|R(y)|\ge(y/2)^L$. In fact $\log S<0.17+\log2+(1.4+\sqrt P)/t<1.28$ by SignedScale (4), using $t\ge12(P-1)$.

For $P=13$ we have $r=13$ and $\log\Delta_m<0.386$. Thus $Z=1.12$ suffices by the volume estimate with $1/(2K)$, and (2) is impossible for $t\ge24$. If $m=13$ alone then $\log\Delta_m<0.067$ and $Z=0.81$ suffices in the same way.

## 2. Interpolation with midpoint quantiles

Write $\mu$ for counting measure on the signed nodes in turns on $\mathbb R/\mathbb Z$. Use
$$
 P_s(x)=\sum_{j\in\mathbb Z}e^{-s|j|+2\pi i j x},\quad
 U_s(x)=-\log|1-e^{-s+2\pi i x}|,\quad g_s=P_s*\mu-t .
$$
For a probability measure $\nu$, $0<b\le1/8$, put
$$
  h=\sup U_b*\nu,\quad v_s=P_{s+b}*\nu-1,\quad
  I=\int(U_{2b}*\mu)\,d\nu .
$$
Suppose $I-Jh\le CK$ uniformly. Write $d=2mb$. We claim
$$
   \log M\le CK+d+\log G,\qquad
   G=2+2.3/d+1.1\log(10m/d),                                          \tag{3}
$$
for $C\ge0$. In particular when $d=1$, $B\ge5$, $P\le e^B$, we have $\log G\le B+\log4$ by [Rosser and Schoenfeld (3.15)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7).

By [NoOrdinaryShift, Section 6](NoOrdinaryShift.md#6-from-potentials-to-polynomial-interpolation), compact bilinear minimax gives a nonnegative measure $\lambda$ of mass $J$ with
$$
                  U_{2b}*\mu-U_b*\lambda\le CK.
$$
Round at the quantiles $1/2,3/2,\ldots,J-1/2$ in linear order, using repeated points at atoms. For the resulting sum of point masses $\lambda_0$ the cumulative difference $F$ of $\lambda_0-\lambda$ lies between $-1/2$ and $1/2$. Cut the circle at a nonatom. Consider
$$
        D(z)=\exp\int\log(1-ze^{-2\pi i x})\,d(\lambda_0-\lambda)(x),
                         \qquad |z|<1 .
$$
Use the branch vanishing at $z=0$ inside the integral. Integration by parts gives $\arg D(e^{-b+2\pi i x})=-\pi[(P_b*F)(x)-\int F]$, since the imaginary part of the derivative in the integration variable is $\pi(P_b-1)$. Thus after a fixed rotation $D$ has nonnegative real part. The rotated function equals an imaginary constant of modulus at most one plus an integral of $(1+zw)/(1-zw)$ against a positive measure on the unit circle of mass at most one. Indeed apply the Poisson formula for the real part on radii tending to one and take a weak subsequential limit of the boundary measures, whose masses are bounded by $|D(0)|=1$. The imaginary constant matches the value at zero.

Take $W(z)=\prod_{x_i\in\lambda_0}(z-e^{-b+2\pi i x_i})$ with multiplicities. At the $2m$-th roots of unity, $C_0=(1-z^{2m})/A(z)$ satisfies
$$
 |C_0(z)W(z)|\le e^{d+CK}|D(e^{-b}z)|.
$$
Indeed each root of $C_0$ costs at most a factor $e^b$ in moving to radius $e^{-2b}$, and the numerator there costs $1-e^{-2d}<1$.

The average of $2/|1-e^{-b}zw|$ over the $2m$-grid is at most its integral plus its maximum divided by $2m$, by counting grid points in each superlevel arc. The maximum term costs at most $2.3/d$. For $|x|\le1/2$ the denominator squared is at least $e^{-b}(b^2+16x^2)$, so the integral is at most $e^{b/2}\operatorname{arsinh}(2/b)\le1.1\log(5/b)$. Thus the average of $|D|$ is at most $G-1$. At the signed nodes $|C_0(\omega)|=2m/|A'(\omega)|$. Evaluating the partial fractions of $RW/A$ at a zero $\beta$ of $R$ outside the unit disk now gives
$$
 |\beta|-1\le\sum_\omega |W(\omega)|/|A'(\omega)|
               \le e^{d+CK}(G-1)
$$
by $|R(\omega)|=1$ and the leading coefficient lower bound, proving (3).

### The integral to estimate

The Fourier identities of [NoOrdinaryShift, Section 5](NoOrdinaryShift.md#5-a-bound-for-every-test-measure) give
$$
 I=\int_0^\infty\langle g_{s+b},v_s\rangle ds,\qquad
 \int_0^\infty\|v_s\|_2^2ds\le h,\qquad
 \|v_s\|_1\le\min(2,4h/(\pi s)).
$$
With $a_0\le1$ positive, subtract $a_0 J\|v_s\|_2^2$ from the integrand. Completing the square on an interval $[s_0,s_1]$ gives a contribution to $C$ of at most
$$
 \frac{V(s_0,s_1)}{4a_0},\qquad
 V(u,v)=\frac1t\int_u^v\|g_s\|_2^2ds ,                                 \tag{4}
$$
also valid with both endpoints translated by $b$, by monotonicity of the squared norm.

For $d=1$ the contribution below $s_0$ is at most either of
$$
               (2ms_0+1)/K,\qquad (ms_0+2r+2)/K .                    \tag{5}
$$
Indeed $v_s+1$ is a probability density, so use the maximum of $g_{s+b}$, first bounded by $2m\coth(ms+1/2)$ from the full grid. Integrating in $ms$ gives the first estimate, since $-\log(1-e^{-1})\cdot2<1$. For the second, after $ms=r$ use instead $(r-1)(m/r)\coth((ms+1/2)/(2r))$, since the signed grid is contained in $r-1$ translates of the $m/r$ grid by fixing the residue at $r$. The excess over slope one after integrating is at most $r+1-2(r-1)\log(1-e^{-1})<2r+2$. At $r=13$ this last bound is below 26, so we may use $ms_0+26$.

## 3. Signed variance and a comparison variable

Let $Y$ be the random product of primes dividing $n=m/r$, selected independently with probabilities $1/(p-1)$. By [SignedScale (5)](SignedScale.md#3-the-variance-and-fourth-moment),
$$
 \frac{s}{t}\|g_s\|_2^2
 =\mathbb E\left[\frac{rF(x)-F(rx)}{r-1}-\tfrac12(F(2x)-F(2rx))\right],
 \qquad x=ms/(rY),\qquad F(x)=\frac{2x}{e^{2x}-1}.
$$
Put $h_0(v)=F(e^{-v}/2)$, the distribution function of a real variable $W$. Replacing $-F(rx)$ by $-F(2rx)$ bounds the bracket by
$$
 H_r(v)=\frac{h_0(v)}{r-1}+
    \tfrac12(2h_0(v)-h_0(v-\log2))+
    \left(\tfrac12-\frac1{r-1}\right)h_0(v-\log(2r)),
 \qquad v=\log(rY/(2ms)).
$$
This is a distribution function since $2h_0(v)-h_0(v-\log2)=e^{-v}/\sinh(e^{-v})$ is one. Also $H_r\le H_{13}$, since increasing $r$ transfers mass to the later term and delays that term. Let $W_*$ have distribution function $H_{13}$, independent of $Y$.

The integral of $h_0$ from $-\infty$ to $v$ is $g(v)=-\log(1-\exp(-e^{-v}))=\mathbb E(v-W)_+$. Since $g(v)-v\to0$ at infinity, $\mathbb E W=0$. Also $\mathbb E W^2/2=\int(g(v)-v_+)\,dv\le1.09$ by the two tail estimates of [NoOrdinaryShift, Section 4](NoOrdinaryShift.md#4-the-variance-integral), integrating the two one-sided positive parts. Thus
$$
 \mu_*=\mathbb E W_*=\tfrac12\log13-\tfrac1{12}\log26>1.010,\quad
 \operatorname{Var}(W_*)\le2.18-\tfrac12\log^2 2+
                   \tfrac5{12}\log^2 26-\mu_*^2<5.4 .
$$
In particular with $l=\log(s_1/s_0)$,
$$
 V(s_0,s_1)\le\mathbb E\min\{l,(\log Y-\log(2ms_0)+\log r-W_*)_+\}.    \tag{6}
$$
We allow $l=\infty$.

### Small largest prime

For $17\le P<149$ put $k_0=P-1$ when $r<P$ and $(P-1)/2$ otherwise. Take $d=k_0/4$ in (3), $a_0=1$ and use the translated interval $[b,\infty)$ in (4). In (6) include all odd primes up to $P$ other than $r$ in the selection for $Y$, increasing the bound. The variable in the positive part then has mean at most $E$ and variance at most $V_0$ where
$$
 E=\log(4r/k_0)-1.010+\sum_{p\ne r}\frac{\log p}{p-1},\qquad
 V_0=5.4+\sum_{p\ne r}\frac{(p-2)(\log p)^2}{(p-1)^2}.
$$
The sums are over that same list. The expected positive part is at most $(E+\sqrt{E^2+V_0})/2$ by Cauchy–Schwarz. The checker verifies over all 191 pairs that
$$
       \frac14+\frac{E+\sqrt{E^2+V_0}}8+
         \frac{\log G}{k_0}<\tfrac12\log r-0.19 ,
$$
using $\log m\le\sum_{3\le p\le P}\log p$. Hence this last right side works for $Z$ in (2). But $Z_0<4.2$, $Z>1.09$, $K\ge14$ and $t\ge28$, so (2) is impossible.

## 4. A uniform estimate for the positive part

Henceforth $P\ge149$. If $r=P$ let $B=\log P$. Otherwise let $B=\log(K+1)$. Thus $X=e^B\ge P$, $B\ge5$, $K\ge(X-1)/2$ and $K=X-1$ if $r<P$. Put
$$
 R_1=\log(r/13),\qquad T=B+\begin{cases}0.13&B<12,\\0.09&B\ge12.\end{cases}
$$
Let $Z_D$ be the sum of a Poisson process of intensity $dx/x$ on $(0,1)$. We use the distribution calculation in [NoOrdinaryShift, Section 4](NoOrdinaryShift.md#4-the-variance-integral). The variable has mean one and density bounded by $c=e^{-\gamma}$, equal to $c$ on $(0,1)$ and $c(1-\log z)$ on $(1,2)$. Write $\mathcal J(z)=\mathbb E(Z_D-z)_+$. For $0\le z\le2$,
$$
 \mathcal J(z)=1-z+c\left(\tfrac12z^2-
   \mathbf1_{z>1}(\tfrac12 z^2\log z-\tfrac34 z^2+z-\tfrac14)\right).
$$

**Packing by ordinary length.** For the full set of odd primes through $X$ except $r$, pack intervals of lengths $w_p=(\log p)/(p-1)$ from $T$ downwards, in decreasing prime order. Each lower endpoint is at least $\log p$, and the unused interval at the bottom has length at least $1.27+w_r$.

Here are the details of the prime estimates. Write $A(x)=\sum_{3\le p\le x}w_p$. Through $10^5$ the checker gives $\log p-A(p^-)<1.27$, $\log p-A(p)>1.14$ for $p\ge149$, $\log(10^5)-A(10^5)>1.266$, and
$$
 \max_{3\le p\le10^5}[\log p+A(10^5)-A(p^-)-\log(10^5)]<0.0022 .
$$
For $10^5\le x\le X$, [Rosser and Schoenfeld (3.21)–(3.22)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) give
$$
 A(X)-A(x)\le B-\log x+\frac1{2B}+\frac1{2\log x}
                                     +\frac{1.001(\log x+1)}{x-1}.
$$
The last term bounds the tail of $\sum\log p/(p(p-1))$ by integral comparison (for real $x$ use the integral from $\lfloor x\rfloor$ with the extra factor $1+1/\lfloor x\rfloor$). For the endpoint at $p>10^5$ take $x$ tending to $p$ from below. The total error is below $0.0853$ for $B\ge12$ and below $0.0872$ otherwise. These estimates give the packing, first including all primes, then deleting $r$ and sliding the intervals for primes smaller than $r$ up by $w_r$.

For a Poisson process of intensity $dx/x$ on $(0,T)$ the sum on the interval for $p$ has mean $w_p$ and is zero or at least $\log p$. Thus it dominates the Bernoulli contribution to $\log Y$ for expectations of convex functions, by the chord through zero and $\log p$. Adding the independent sum on the unused interval **minus its mean** only increases such expectations. Consequently for increasing convex tests the full $\log Y$ is bounded by $TZ_D-1.27-w_r$ in expectation against the test.

This can be used in (6) without the cap. For $s_0=c_1 X/m$ insert missing primes directly. For $s_0=e^{-16}K^2/t$ we must insert them also in $\Lambda$. This is allowed by Jensen since each additional contribution to $\log Y-\log\Lambda$ has nonnegative mean, as $w_p>\log(p/(p-1))$. The full $\Lambda$ including $r$ is then at least $0.89B(1-1/(2B^2))$ by Rosser and Schoenfeld (3.28).

Since $w_{13}-w_r\le0.25R_1$ by differentiation, (6) with the cap dropped gives
$$
 V(s_0,\infty)\le T\mathcal J(A_*/T)+1.52/T+1.25R_1,                 \tag{7}
$$
where we can use either threshold below.
$$
 \begin{array}{ll}
 A_*=B+\log(2c_1)-0.08 & s_0=c_1 X/m,\\
 A_*=2B-16+\log B+0.49 & s_0=e^{-16}K^2/t,\quad B\ge12,\ K=X-1 .
 \end{array}
$$
Indeed $1.27+w_{13}+\mu_*-\log13>-0.08$. For the second line add $\log(2\Lambda/B)+2\log(1-e^{-B})$ to this constant using the full product lower bound. Centering $W_*$ costs at most $c\cdot5.4/(2T)<1.52/T$, by the Lipschitz bound $c$ on $\mathcal J'$.

### Consequences of (7)

Use $d=1$ and $a_0=1$. For $5\le B\le12$, $r<P$, take $c_1=0.085$ and lower the threshold to $B-1.86$. Add to the first two terms in (7) divided by four the following errors from (3) and (5).
$$
  (B+3.43)/(X-1)+
       \begin{cases}
        0.086+26/(X-1)&r=13,\\
        0.172&r\ge29 .
       \end{cases}
$$
The sums are below $1.22,1.34$ respectively by checking $B=5,12$ with $T=B+0.13$. This upper estimate with that choice of $T$ is valid also at 12 by the packing argument. It is convex since $T\mathcal J(A_*/T)$ is the perspective of a convex function at affine arguments, and the error terms are convex by differentiation. Adding $1.25R_1/4$ leaves $\log M/K<\tfrac12\log r-0.05$.

For any $B\ge5$ with $r\ge e^{B/2}$, including $r=P$, take $c_1=0.04$. In (7) one can use $T=B+0.13$, $A_*=B-2.61$. The first two terms total at most $0.281B+2.1$ by the formula below one for $\mathcal J$ and $B\ge5$. The remaining errors from (3) and (5) are at most $0.16+2(B+3.47)/(X-1)<0.28$. Thus
$$
 \log M/K\le0.071B+0.805+0.3125R_1<\tfrac12\log r-0.05
$$
by $R_1\ge B/2-\log13$.
In both ranges (2) is impossible, since $t\ge X-1$ (use $t\ge K$ when $r<P$), $K\ge(X-1)/2$ and $Z_0\le0.75B+0.41$. Only $B\ge12$, $r<P$, $r<e^{B/2}$ remains.

## 5. A fourth moment with the four size restrictions retained

For the ordinary reduced residues of an odd squarefree modulus $q$ supported on primes $\le e^B$, write $t_q=\varphi(q)$, $\Lambda_q=q/t_q$, $H=qs$. Assume $B\ge12$, $s>0$. In the absolute sum for the fourth moment of $g_s$ one can either use all nonzero frequencies ($b=2$), or only odd frequencies ($b=1$). After normalization by $(t_q/s)^2$ the bounds are respectively
$$
       1850+0.096\,\Lambda_q(0.91B)^8/H,\qquad
       1170+0.024\,\Lambda_q(0.91B)^8/H .                                      \tag{A}
$$
Use the notation and grid count of [NoOrdinaryShift, Section 3](NoOrdinaryShift.md#3-counting-four-fractions), with $m$ there replaced by $q$. For clarity, we sum over $j_i\ne0$ of sum zero, with weights $\exp(-s\sum_i |j_i|)\prod_i1/\varphi(d_i)$ before multiplication by $t_q^4$, where $d_i=q/(q,j_i)$. Write $X=2H/v$, using the upper bound from integrating $\mathbf1_{\max_i |j_i|/q\le 1/X}$ against $e^{-v}dv$. Every $d_i\ge X$. The primes in exactly positions $i,j$ form $q_{ij}$, those absent only at $i$ form $t_i$, and those in all four form $u$. No prime occurs just once. Write
$$
 c_p=p/(p-1),\qquad
 \mathcal W=\prod_{p\mid\mathrm{lcm}(d_i)}c_p^{a(p)}/p ,
$$
where $a(p)$ is the number of occurrences. This is the mass on the enlarged grids subject to sum zero modulo one with the specified weights.

Choose $i$ with $d_i$ smallest. From the other three indices choose $k,l$ with $C=(d_k,d_l)$ largest, leaving $j$. Set $D=d_j/q_{ij}$. Exposing $i,j,k$ in order gives conditional grid sizes $d_i,D,C$, and the last lift is fixed. Counting nonzero first lifts as before, we get
$$
 \mathcal W\,\frac2X\left(\frac bX+\frac1D\right)
                      \left(\frac bX+\frac1C\right).                  \tag{B}
$$
For the odd restriction the translated grids of possible lifts in the second and third positions have twice the spacing, since the numerators must be odd and all denominators are odd.

The term with $b^2$ uses the product in NoOrdinaryShift (6). For the mixed terms we claim
$$
       \sum\mathcal W/D\le144\Lambda_q^2,\quad
       \sum\mathcal W/C\le540\Lambda_q^2,\quad
       \sum\mathcal W\,X/(DC)\le480\Lambda_q^2 .                      \tag{C}
$$
Indeed $1/D\le q_{ij}/\sqrt{d_i d_j}$ by minimality. The six pairs and the product in NoOrdinaryShift (7) give the first bound, with normalized product below 24 by the same numerical test. For the second use
$$
 \frac1C\le[(d_j,d_k)(d_j,d_l)(d_k,d_l)]^{-1/3}
                   (d_jd_kd_l/d_i^3)^{1/12}.
$$
For fixed $i$ the sum of unrestricted weights including this factor is bounded above by the product with local factors
$$
 1+\big[6c_p^2p^{-1/6}+c_p^3(3p^{-1/4}+p^{-3/4})+c_p^4/p\big]/p.
$$
For a triple containing $i$ we enlarged $p^{-5/12}$ to $p^{-1/4}$. After division by $c_p^2$ and replacing each factor below one by one, the product is below 135. Indeed the factors are at most one past $10^5$ by direct comparison with $c_p^2\ge1+2/p$. There are four choices of $i$.

### The last term

Put $V=\log u+\tfrac12\sum\log t_i$, $a_i=\log(d_i/X)\ge0$. From $d_i DC=\prod_j d_j/\mathrm{lcm}(d_j)$ we get
$$
             X/(DC)=e^{-V}\exp(\min_i a_i-\tfrac12\sum_i a_i).
$$
The exponential on the right is the sum of $\exp(-\tfrac12\sum a_i)$ and
$$
         \int_0^\infty e^{-h}\mathbf1_{\min a_i\ge h}
                          \exp(-\tfrac12\sum_i(a_i-h))\,dh.
$$
Both terms use the same estimate with any lower cutoff $h\ge0$.

Keep $q_{13},q_{23}$ free with the triples and $u$. For each of $q_{12},q_{14},q_{24},q_{34}$ expand the factor $\prod_{p\mid q_{ij}} c_p^2$ as a divisor sum with prime weights $c_p^2-1$. Keep the four extracted divisors disjoint from one another and all free variables. Bound the four remaining quotients by summing over arbitrary odd positive integers, independently with weight $1/n$. Their logs enter $a_i-h$ at the two incident vertices. We show that the sum of $\exp(-\tfrac12\sum_i(a_i-h))$ restricted by $a_i\ge h$ with these four weights is at most 10, uniformly in the fixed shifts.

For the three edges $12,14,24$ write the variable logs as $x,y,z$ respectively. With $34$ temporarily fixed, the three conditions at $1,2,4$ are
$$
             x+y-A\ge0,\quad x+z-C'\ge0,\quad y+z-B'\ge0 .
$$
The sum in $x$ of the exponential of minus half the first two left sides is at most $1.5 e^{-|y-z-A+C'|/2}$. This uses that the measure $\sum_{n\ {\rm odd}}\delta_{\log n}/n$ gives mass at most $1+a/2$ to any interval of length $a$, by integral comparison. In particular integrating any unimodal nonnegative function on the real line against it costs at most its maximum plus half its Lebesgue integral, by level sets.

Put $v'=y-(B'+A-C')/2$, $w=z-(B'-y)$. The remaining exponential weight is $\exp(-(w+|2v'-w|)/2)$ for $w\ge0$. Its sum in $z$ is at most $e^{-|v'|}(1.5+(v')_+)$ by the same unimodal estimate. The sum in $y$ is at most $3+1/\mathrm e+1/2$ by applying that estimate separately to the two terms. Finally the condition at 3 uses only edge $34$ among the four, giving a sum at most $\sum_{n\ {\rm odd}}n^{-3/2}<1.69$ if the required lower bound on its integer is at most one. For a first allowed odd integer $n_0\ge3$ the bound is at most $1/n_0+1$ by integral comparison starting at $n_0$. Thus the four sums cost at most $1.5(3+1/\mathrm e+1/2)1.69<10$.

Restoring the free variables, $e^{-V}$ and the extracted divisors gives the product with factors
$$
     1+\big[2c_p^2+4c_p^3/\sqrt p+c_p^4/p+4(c_p^2-1)\big]/p .
$$
The product divided locally by $c_p^2$ is below 24, using the checker through $10^5$ and a log tail bounded by $\int_{10^5}^\infty 7x^{-3/2}\,dx$. Every normalized factor is at least one. Accounting for both terms of the $h$ representation proves the last bound of (C).

Multiply (B) by $H^2/\Lambda_q^2$ and integrate against $e^{-v}dv$. The three terms from (C) cost $b(144+540)+480$. The unrestricted term costs $1.5 b^2$ times the normalized full-grid product divided by $H$.
This product is at most $0.016\,\Lambda_q(0.91B)^8$. Indeed even after dividing the original local factor by $c_p^3$ it is greater than one. Insert every odd prime through $e^B$ after that division and use the product after division by $c_p^{11}$ in NoOrdinaryShift (6). This proves (A), with room for the stated constants.

### Transfer to the signed grid

Assume $m=rn$, $P\le e^B$ and $r\ge13$. For the signed nodes we have
$$
         \|g_s\|_4^4/(t/s)^2
                 \le 6700+0.072\,r(0.91 B)^8/(ts).                  \tag{D}
$$
Indeed the even part uses $q=m$ with scale $2s$, so its normalized cost is a quarter of the first bound in (A) at $2s$. The odd part uses $q=n$ and the second bound at $s$, multiplied by $(r/(r-1))^2$ by the power sums in [SignedScale](SignedScale.md#3-the-variance-and-fourth-moment). If the two costs are $a_e,a_o$, odd cross terms vanish by translation by half a turn. Thus the fourth moment costs at most $a_e+6\sqrt{a_e a_o}+a_o\le7a_e+2.5a_o$. The constant is at most $7(1850/4)+2.5\cdot1170(13/12)^2<6700$. The coefficient of $(0.91 B)^8/(ts)$ is at most $0.084+0.060 r^2/(r-1)<0.072r$.

## 6. The two tails of the integral

For $B\ge12$, $K=X-1$, $13\le r\le e^{B/2}$, take $d=1$ in (3). Use (D) in the threshold estimate of [NoOrdinaryShift, Section 5](NoOrdinaryShift.md#5-a-bound-for-every-test-measure). In detail, for
$$
 E(s)=\langle g_{s+b},v_s\rangle-a_0J\|v_s\|_2^2,\quad
 x=ts/K^2,\qquad H=ht/K^2
$$
a threshold $l>0$ gives
$$
  E(s)\le l\|v_s\|_1+\|g_{s+b}\|_4^4/(64a_0Jl^2).
$$
This uses $(u-l)_+\le u^2/(4l)$ in completing the square. Minimize in $l$. With $c_0=1.5/(32a_0)^{1/3}$ we obtain
$$
 \frac{E(s)\,ds}{K}\le c_0
 \left(6700x+\frac{0.073\,r(0.91B)^8}{e^{2B}}\right)^{1/3}
 \min(2,4H/(\pi x))^{2/3}\,\frac{dx}{x}.                            \tag{8}
$$
Here $K^{-2}\le(0.073/0.072)e^{-2B}$ and using $s$ for $s+b$ only increases the fourth moment bound. Recall that $Jh/K=H$.

### The range $12\le B\le40$

Use $a_0=1$. For $x\ge e^{-16}$ use (4) and (7) with the second threshold. Below this use the second bound of (5) up to $ms=0.12 X$ or the end of the interval, whichever is earlier. Together with $(1+\log G)/K$ this costs at most
$$
       \frac{0.12X+2e^{B/2}+3+B+\log4}{X-1}<0.127.
$$
The remaining lower interval is contained in
$$
       \frac{0.12e^{-B}}{0.91B}\le x\le e^{-16}
$$
since $\Lambda\le0.91B$ by Rosser and Schoenfeld (3.29). In (8) use $c_0\,2^{2/3}=0.75$. It now suffices to bound
$$
 \begin{aligned}
 &0.127+\frac{T\mathcal J((2B-16+\log B+0.49)/T)+1.52/T}{4}
                      -\frac{3R_1}{16}\\
 &\quad +0.75\int_0^{(B+\log(0.91B/0.12)-16)_+}
       \left(6700e^{-16-v}+0.073\cdot13\,e^{R_1-2B}(0.91B)^8\right)^{1/3}dv .
 \end{aligned}                                                       \tag{9}
$$
This bounds $(\log M)/K-R_1/2$. For fixed $B$ it is convex in $R_1$ since $(a+b e^x)^{1/3}$ is convex for $a,b\ge0$. The checker bounds (9) by $1.242$ and $0.916$ at $R_1=0$ and $R_1=B/2-\log13$, respectively. It covers the whole interval with steps of $1/20$ in $B$. For the term involving $\mathcal J$ and $1.52/T$, take the larger endpoint value by convexity (the argument before division by $T$ is concave and $\mathcal J$ decreases). The negative term uses the left endpoint, the integral length the right endpoint, and the integrand the left endpoint since $B^8e^{-3B/2}$ decreases. Use upper rectangles of width at most $1/20$ in $v$.

### A capped variance bound for $B\ge40$

We claim
$$
 V(e^{-17.5}K^2/t,e^{24.5}K^2/t)\le4.25+1.09R_1 .                    \tag{10}
$$
This time use the cap $l=42$ in (6). Pack the primes $13\le p\le X$ downwards from $T'=1.005 B$ by intervals of **logarithmic** lengths $\log((p-1)/(p-2))$. Each lower endpoint is at least $\log p$. Indeed for $x\ge10^5$, $x\le X$, Rosser and Schoenfeld (3.28)–(3.29) give
$$
 \sum_{x<p\le X}\log\frac{p-1}{p-2}
 \le\log(B/\log x)+\frac{0.5}{B^2}+\frac{0.51}{(\log x)^2}+
                          \frac{1.001}{x-1}<\log(B/\log x)+0.00418 .
$$
Here the difference from $\log(p/(p-1))$ is at most $1/(p(p-2))$, summed by telescoping. Again use left limits. The finite test through $10^5$ gives
$$
 \max_{13\le p\le10^5}\frac{\log p}{\log(10^5)}
          \prod_{p\le q\le10^5}\frac{q-1}{q-2}<1.00020,\qquad
                    1.00020 e^{0.00418}<1.005 .
$$
For a Poisson process of intensity $dx/x$ on $(0,T')$, occupation of each interval now has probability exactly $1/(p-1)$. Thus the corresponding part of $\log Y$ is bounded pointwise in a coupling by the sum $T'Z_D$. For $\log\Lambda$ keep the term $\log(r/(r-1))$ and all the terms for primes below 13. The residual small-prime variable
$$
 U=\sum_{p\mid m,\,p<13}
            (\mathbf1_{p\mid Y}\log p-\log(p/(p-1)))
$$
is independent of this Poisson sum and of $W_*$. It has mean below $0.64$ and variance below 2 by direct summation. Put $\epsilon=U-\mathbb E U-W_*+\mu_*$, of variance at most 7.4.

The capped positive part is increasing and 1-Lipschitz. Use $\log((r-1)/12)\le(13/12)R_1$. Up to an additive $1.09R_1$ the right side of (6) is at most the expected capped positive part of
$$
            T' Z_D+\epsilon-(2B-18.93).
$$
Indeed $17.5-\log 2+\log12+0.64-\mu_*-2\log(1-e^{-B})<18.93$.

Put $c'=0.56145<c$ and use the convex upper bound for the survival probability
$$
 U_0(z)=
 \begin{cases}
 1-c'z&z\le1,\\
 1-c'(2z-z\log z-1)&z\ge1 .
 \end{cases}
$$
For $z\ge2$ the density formula $\mathbb E[\mathbf1_{z<1+Z_D}/(1+Z_D)]$ from NoOrdinaryShift gives a derivative of the density equal to minus the density at $z-1$ divided by $z$. Thus the density is at least $c(1-\log z)$ past 2 as well. Integration yields the bound through $\mathrm e$ and the displayed upper function increases thereafter. Its derivative is $c'$-Lipschitz. Integrating the tail bound for the expected capped positive part, and using Taylor's inequality on the centered $\epsilon$, now costs at most
$$
       \int_0^{42}U_0((2B-18.93+u)/T')\,du+
                               0.281\cdot42\cdot7.4/(T')^2 .
$$
This is convex in $1/B$. At $B=40$ it is below 4.24 by upper trapezoids of width $0.1$. At $1/B=0$ it is below 4.021. This proves (10).

### Completing the estimate

Use $a_0=0.98$ on this last range and reserve $0.02H$ of the normalized height penalty. On the interval of (10) use (4). Below it use the first bound of (5) through $ms=0.01X$, costing less than $0.021$ including $(1+\log G)/K$. In the remainder apply (8) with the bound 2. By subadditivity of the cube root, the contribution of $6700x$ is at most
$$
              3c_0(4\cdot6700e^{-17.5})^{1/3}<0.128 .
$$
The other term costs at most
$$
  0.76\cdot1.21 B\big(0.073(0.91B)^8 e^{-1.5B}\big)^{1/3}<0.001 ,
$$
using $r\le e^{B/2}$ and the log interval length at most $B+\log(91B)$, then monotonicity from $B=40$.

Above $x=e^{24.5}$ the parenthesis before the cube root in (8) is at most $6701x$. Use $4H/(\pi x)$, integrate and subtract the reserved penalty. Maximizing in $H\ge0$ gives at most
$$
              \frac{4c_0^3(4/\pi)^2\cdot6701e^{-24.5}}{0.02^2}
              <0.001.
$$
In all,
$$
           (\log M)/K\le (4.25+1.09 R_1)/3.92+0.153<1.25+R_1/2.
$$
This also follows from (9) for $12\le B\le40$. Use $Z=1.25+R_1/2$ in (2). Its error beyond $Z$ is below $0.001$ since $K=X-1\ge e^{12}-1$, $t\ge K$ and $Z_0\le0.75B+0.41$. But $\tfrac12\log13>1.28$. This proves the theorem. $\square$

## 7. Conditional consequence for divisor sums

Assume all inputs of [SignedScale, Section 6](SignedScale.md#6-the-remaining-arithmetic-form), including the rational logarithmic frame hypothesis [(F)](Jets.md#2-the-exact-height-input), the preceding divisor-path arguments and the earlier polynomial reductions. We have not independently verified the [external height input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) or that entire chain.

**Conditional theorem.** For every fixed $\epsilon>0$ there exist $C,N_0,\delta>0$ such that whenever
$$
 N>N_0,\quad N\text{ odd},\quad 4\nmid\sigma(N),\quad
 N/\gcd(N,\sigma(N))<N^\delta,
$$
and its largest prime divisor $q$ satisfies $q\ge N^\epsilon$, $v_q(N)>1$, **every** prime $r\mid N$ with $q\mid\sigma(r^{v_r(N)})$ satisfies
$$
                        v_r(N)+1\le C .
$$
In particular every such $r$ satisfies $r>q^{1/C}$. The constants may depend on $\epsilon$ and are ineffective here.

**Proof.** If the bound fails, take a countersequence for fixed $\epsilon$ with $C,N_0$ tending to infinity and $\delta$ tending to zero. The reduction of SignedScale, Section 6 leaves only $S=\sqrt r$. The case $r=17$ is excluded by [SplitOrders, Section 9](SplitOrders.md#9-ruling-out-the-unshifted-case-without-an-order-cutoff), since $r-1$ is a power of two and $r$ divides the supplier length on this subsequence. There is another supplier as $q$ receives its full exponent, and $r$ contributes only once by [OrderTransfer](OrderTransfer.md). For that supplier [SplitOne, Section 1](SplitOne.md#1-hypotheses-and-notation) uses an even $k$, and [SplitOrders, Section 6](SplitOrders.md#6-conditional-application-to-shifted-labels) gives (1) with $Q=A_{m,\rho'}(\sqrt r)$. This contradicts the polynomial theorem. The size assertion follows from $q\le\sigma(r^{v_r(N)})<r^{v_r(N)+1}$. $\square$

If we also assume [Strict, Theorem 1](Strict.md#1-a-gap-for-repeated-prime-factors), there are exactly $v_q(N)$ such primes, each contributing a single copy. We can tighten the cutoffs for both results at once. Thus for fixed $\epsilon$ every direct supplier has log size at least $(\epsilon/C)\log N$, and even the number of direct suppliers is bounded by $1/\epsilon$.

For odd perfect $N$ the reduced denominator is one and $\sigma(N)=2N$ is twice an odd number. For odd harmonic $N$, the condition $\sigma(N)\mid N\tau(N)$ implies the denominator is at most $\tau(N)$ by $\sigma(N)\ge N$, and $\tau(N)=N^{o(1)}$. The condition on 4 must still be imposed in the harmonic case.

The result only bounds immediate suppliers in the indicated regime. A prime with growing exponent could still supply a predecessor of $q$. The estimate does not prohibit a system with bounded immediate supplier lengths, $v_q(N)=1$, a largest prime smaller than every fixed power of $N$, or an isolated solution below the cutoffs. It does not resolve either the odd perfect number problem or the restricted Ore problem.

## 8. Checks

Run the [checker](source/SquareRootShift-source/verify.mjs) with `node verify.mjs`. It uses integer bounds with denominator $10^{18}$ as in [NoOrdinaryShift, Section 7](NoOrdinaryShift.md#7-constants-and-checks), including the bounds $0.56145<e^{-\gamma}<0.56147$. Lower exponential estimates truncate positive series. Logarithms use a rescaled inverse hyperbolic tangent series. Root bounds use integer comparisons. Only diagnostic output uses floating point.

The three product bounds in Section 5 before tails were below 22.519, 134.694 and 22.100. The smallest margin in Section 3 was above 0.197. The two upper bounds in (9) were below 1.24112 and 0.91578. The endpoints of the capped estimate were below 4.23977 and 4.01996. These tests address the numerical inequalities. They are not a formal verification of the argument.
