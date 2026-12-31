# Excluding the nonsplit cyclotomic shift at bases at least seven

**Jacob Sussman** · AI-assisted proof draft for review

The real sign test in [FiniteOrders](FiniteOrders.md) previously left a finite, uncomputed list. We give an explicit exclusion at all integer bases at least seven. The proof replaces the asymptotic fourth moment input by a direct estimate with numerical constants. A comparison with a Poisson process handles the transition between small and large scales.

The polynomial assertion is independent of the height conjectures. Its application in Section 8 retains the assumptions of the earlier papers. It leaves the signed construction open.

## 1. Statement

Let $m$ be odd and squarefree with at least 21 prime factors. Put
$$
 A=\Phi_m,\quad t=\varphi(m),\quad t<k<m,\qquad R=z^k\bmod A,
 \qquad L=\deg R,\quad J=t-L,\quad K=t/J .
$$
Write $P$ for the largest prime factor of $m$, $B=\log P$, and $\Lambda=m/t$. All logs are natural.

**Theorem.** For real $S\ge7$ and signs $\epsilon,\sigma$, set $Q=A(\epsilon S)$. It is impossible to have both
$$
    A(\epsilon y)/Q+\sigma R(\epsilon y)>0 \quad(y>1),\qquad
    \sigma R(\epsilon y)<0\quad\text{for all sufficiently large }y.     \tag{1}
$$

We give a uniform bound on the moduli of the roots of $R$. It is important here to control the product of the log radius and the relative gap $1/K$. The degree and the number of prime factors have no upper cutoff.

### Elementary reductions

Let $M$ be the maximum of 2 and the moduli of all roots of $R$. We claim it suffices to prove
$$
                             \log M\le 1.91 K .                       \tag{2}
$$
Indeed [CofactorSize, Sections 3–4](CofactorSize.md#3-the-elementary-real-bound) gives $\log\|R\|_1\le12\sqrt m$ and $Q\ge S^t/2$, $A(\epsilon y)\le4 y^t$ for $y\ge2$. Apply Harnack's inequality to the nonnegative harmonic function $\log\|R\|_1-\log|z^L R(1/z)|$ on $|z|<1/M$. Its value at zero is at most $\log\|R\|_1$ since the leading coefficient is a nonzero integer. At $z=\epsilon/y$, $y=M(1+\delta)$, we obtain
$$
 \log |R(\epsilon y)|\ge L\log y-24\sqrt m/\delta .
$$
Here the eventual sign already holds. Thus (1) with $\delta=0.01$ implies
$$
 \log S< K^{-1}\log M+\delta+(\log 8+24\sqrt m/\delta)/t<1.93 .
$$
For the last inequality use (2), $\Lambda\le j+1$ with $j$ prime factors, and $t>10^{27}2^{j-21}$ by the first 21 odd primes. This contradicts $S\ge7$.

When $P\le500$, the volume bound of [CofactorSize, Section 2](CofactorSize.md#2-a-volume-estimate) proves (2). In fact
$$
 K^{-1}\log M\le\max\left(\log2,\tfrac14\log2+
      \tfrac12\sum_{p\mid m}\big(\log(1-1/p)+(\log p)/(p-1)\big)\right)<1.82
$$
by summing over all odd primes up to 500. The summands are positive. For $K<P-1$, the rotation argument in [FiniteOrders, Section 2](FiniteOrders.md#2-large-gaps-and-interpolation) gives (2) as well.
Indeed, with $n=m/P$, the bound there for a root $\beta$ of modulus above one is $(\log\Delta_n+1/(2\mathrm e))/(P-1)$ on $K^{-1}\log|\beta|$, with $\Delta_n^2=\prod_{p\mid n}(1-1/p)p^{1/(p-1)}$. Each factor is less than two, and there are at most $(P-1)/2$ factors.

Henceforth $P>500$, $K\ge P-1$. We use [Rosser and Schoenfeld, Theorem 8, (3.28)–(3.29)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). With $\gamma$ Euler's constant,
$$
 e^\gamma\log x\left(1-\frac1{2\log^2 x}\right)
 < \prod_{p\le x}\frac p{p-1}
 < e^\gamma\log x\left(1+\frac1{2\log^2 x}\right).
$$
The lower bound holds for $x>1$, the upper for $x\ge286$. Thus $\Lambda<0.91B$ since the prime 2 is omitted.

## 2. Smoothing the reduced residues

Use probability Lebesgue measure on $\mathbb R/\mathbb Z$. Let $\mu$ be counting measure on the primitive fractions $a/m$ modulo one. For $s>0$ put
$$
 P_s(x)=\sum_{j\in\mathbb Z} e^{-s|j|}e^{2\pi i j x},
 \quad U_s(x)=-\log|1-e^{-s+2\pi i x}|,\qquad g_s=P_s*\mu-t .
$$
The coefficients of $\mu$ are Ramanujan sums $c_m(j)$. For $d=m/\gcd(m,j)$ they have absolute value $t/\varphi(d)$ by multiplication at primes. With a random divisor $D$ of $m$ in which the primes $p\mid m$ are independently absent with probabilities $1/(p-1)$, we have
$$
 \frac s t\|g_s\|_2^2=\mathbb E\frac{2Ds}{e^{2Ds}-1} .                \tag{3}
$$
Indeed $|c_m(j)|^2=\sum_{d\mid(m,j)}\prod_{p\mid d}p(p-2)$, and the summand divided by $dt$ is the probability of $D=d$. Apply Parseval and sum the geometric series.

**Fourth moment bound.** For $H=ms\ge0.04P$, or for $B\ge15$ and $H\ge0.01P$, we have
$$
                   \|g_s\|_4^4\le300000(t/s)^2 .                      \tag{4}
$$
We give the proof next. We use this bound only at the ends of a scale integral, where the large constant still suffices.

## 3. Counting four fractions

Expanding the fourth moment, divide by $t^4$ and take absolute values. This gives an upper bound by the sum over nonzero integers $j_i$ with $\sum_{i=1}^4 j_i=0$ of
$$
            \exp(-H\textstyle\sum_i |j_i|/m)\prod_i 1/\varphi(d_i),
                \qquad d_i=m/\gcd(m,j_i).
$$
Since the sum of the absolute values is at least twice the maximum, bound the exponential by
$$
       \int_0^\infty e^{-v}\mathbf1_{\max_i |j_i|/m\le1/X}\,dv,
                         \qquad X=2H/v .
$$
We keep the diagonal solutions too. For each assignment of denominators $d_i\mid m$ every prime in their union must occur at least twice. Use pairwise coprime squarefree products for the eleven possible nonempty patterns. Write $q_{ij}=q_{ji}$ for primes in precisely positions $i,j$, $t_i$ for primes in all positions except $i$, and $u$ for primes in all four. Empty products equal one.

Enlarge to all fractions on the four grids with denominators $d_i$ and sum zero modulo one. There are $\prod_i d_i/\operatorname{lcm}(d_i)$ such tuples by surjectivity of addition to the common grid. Including the weights, this gives mass
$$
              \mathcal W=\prod_{p\mid\operatorname{lcm}(d_i)}
                 \frac{c_p^{\,a(p)}}p,\qquad c_p=\frac p{p-1},
$$
where $a(p)$ is the number of positions using $p$. For any ordering $i,j,k,l$ expose the first three entries of a uniform tuple successively. Their successive conditional grids have sizes
$$
          d_i,\qquad B_{j|i}=d_j/q_{ij},\qquad C_{kl}=(d_k,d_l).
$$
Indeed the prime coordinates are independent and uniform subject to sum zero, so a coordinate is prescribed when it is the last one at that prime. The fourth lift is fixed by exact addition. The expected number of nonzero short lifts of the first coordinate is at most $2/X$, by counting nonzero integers up to $d_i/X$ in absolute value. On a translated grid of size $D'$ the expected number of short lifts is at most $2/X+1/D'$. Thus the mass in this assignment is at most
$$
             \mathcal W\frac{2}{X}
             (2/X+1/B_{j|i})(2/X+1/C_{kl}).                          \tag{5}
$$
The counting works also when there are several lifts. We retain the restriction $d_i\ge X$ for every original fraction.

Put
$$
       w=\max_{i,j,k,l}\frac{\min(X,B_{j|i})\min(X,C_{kl})}{X}
$$
over the 24 orderings. Then $w\le X$, and (5) is at most $18\mathcal W/(X^2 w)$.

### Case 1. The full value $w=X$

Bound $\sum\mathcal W$ over this class by the unrestricted product
$$
   \prod_{p\mid m}\left(1+\frac{6c_p^2+4c_p^3+c_p^4}{p}\right)
                            \le 0.016\,\Lambda^2(0.91B)^9.             \tag{6}
$$
Indeed after division at each prime by $c_p^2$ the local factor exceeds one. Insert every odd prime through $P$. After division by $c_p^{11}$ instead, each factor is at most one by expansion in $c_p-1$, and the product through 97 is below 0.016. Apply the prime product bound in Section 1. This case includes $X\le1$.

### Case 2. Some $C_{ij}\ge X$ but $w<X$

Here $B_{k|l},B_{l|k}\le w$. Thus $1/w\le(B_{k|l}B_{l|k})^{-1/2}$. In this product the two pair products $q_{ij},q_{kl}$ are absent. Four other pairs and two triples occur once, two triples and the fourfold product occur twice. Summing over all assignments and the six choices of the distinguished pair yields
$$
 \sum\mathcal W/w \le 6\prod_{p\mid m}\left(1+
 \frac{2c_p^2+(4c_p^2+2c_p^3)/\sqrt p+(2c_p^3+c_p^4)/p}{p}\right)
                            \le 150\,\Lambda^2 .                       \tag{7}
$$
The final elementary product estimates here and below are detailed in Section 7.

### Case 3. All $C_{ij}<X$ and $w<X$

For each opposite pair,
$$
         w\ge C_{kl}/q_{ij}=q_{kl}t_i t_j u/q_{ij}
$$
by $d_j\ge X$. Put $V=\log u+\tfrac12\sum_i\log t_i$. Applying the inequality in reverse gives $w\ge e^V\ge1$. For fixed triples and fourfold product, sum with
$$
         1/w=\int_{\log w}^\infty e^{-z}\,dz .
$$
For $z\ge V$ put $h=z-V$. In the sum on $w\le e^z$ each pair product, given its opposite, is restricted to an interval of log length $2h$ by the two inequalities.

For an interval of log length $a$, a single pair product contributes at most
$$
 \sum_{n\ \mathrm{in\ interval,\ odd\ squarefree}}\frac1n\prod_{p\mid n}c_p^2
                              \le 1.8(1+a/2).                        \tag{8}
$$
Expand $\prod_{p\mid n}(1+(c_p^2-1))$ over divisors, then drop squarefreeness of the remaining odd integer. Its reciprocal sum is at most $1+a/2$ by integral comparison. The residual product $\prod_{p\ge3}(1+(c_p^2-1)/p)$ over odd primes is below 1.8.

Leave $q_{12},q_{13}$ free. To bound the other four pair products, distinguish two possibilities.

* If some $C_{kl}>e^z$ among indices $2,3,4$, let $i$ be the remaining index among those three. Then $B_{1|i}\le Xe^z/C_{kl}$, and $q_{1i}\le e^z C_{kl}$ by the reverse inequality above. Thus $X\le d_1\le Xe^{2z}$. This restricts $q_{14}$ to an interval of log length $2z$ regardless of the choice of $i$.
* Otherwise $q_{23}\le C_{23}\le e^z$, giving log length $z$.

In either case the other three products now have opposite partners fixed. Dropping coprimality restrictions on the four bounded variables and using (8), their total cost over both cases is at most $1.8^4(2+1.5z)(1+h)^3$. For the remaining variables keep disjointness. With the factor $e^{-V}$ their total mass is
$$
     \prod_{p\mid m} F_p\le 11\Lambda^2,\qquad
     F_p=1+\frac{2c_p^2+4c_p^3/\sqrt p+c_p^4/p}{p}.
$$
Under its probability normalization the expectation of $V$ is at most
$$
         \sum_{p\ge3}\frac{(2c_p^3/\sqrt p+c_p^4/p)\log p}{pF_p}<2.35 .
$$
Thus the sum of $\mathcal W/w$ for this case is at most
$$
    11\Lambda^2\,1.8^4\int_0^\infty e^{-h}
                (2+1.5(h+2.35))(1+h)^3\,dh <18700\Lambda^2 .          \tag{9}
$$

### Combining the three cases

To normalize by $(t/s)^2$ restore the factor $t^4$ and multiply by $(s/t)^2$, giving $H^2/\Lambda^2$. Cases 2 and 3 cost at most $9(150+18700)$ after integrating $18H^2/X^2$ against $e^{-v}dv$. Case 1 costs at most
$$
 \frac{13.5}{H}\,0.016(0.91 B)^9\le
           \frac{13.5\cdot0.016}{0.04}(0.91\cdot9/\mathrm e)^9<112000,
$$
using $\int_0^\infty v^3e^{-v}dv=6$ and $P=e^B$. For $B\ge15$ and $H\ge0.01P$, replace $0.04$ by $0.01$ and $9/\mathrm e$ by $15e^{-15/9}$ in this upper bound, since $B^9 e^{-B}$ decreases past 9. The result is below 109000. This proves (4).

## 4. The variance integral

Put
$$
    s_0=\max\{e^{-20}K^2/t,\, e^{-2.5}P/(2m)\},\qquad
    s_1=e^{30}K^2/t.
$$
For the second endpoint $s_1>s_0$ since $K\ge P-1$. We claim
$$
 \frac1t\int_{s_0}^{s_1}\|g_s\|_2^2ds
    =\mathbb E\log\frac{1-e^{-2Ds_1}}{1-e^{-2Ds_0}}
 \ \le\begin{cases}4.9&B<10,\\6.1&10\le B<15,\\6.6&B\ge15 .\end{cases}                \tag{10}
$$
The identity is (3). Let $Y=m/D$, $T=\log(2ms_0)$, $a=\log(s_1/s_0)\le50$, and $g(v)=-\log(1-\exp(-e^{-v}))$. The quantity inside the expectation is
$$
                g(\log Y-T)-g(\log Y-T-a).
$$
Here $g'(v)=e^{-v}/(\exp(e^{-v})-1)$ increases from zero to one. Thus this difference is increasing and 1-Lipschitz in $\log Y$. Decrease $T$ to $T_0=\max(B-2.5,2B-19.32)$, allowed by $P>500$, $K\ge P-1$ and $\Lambda\ge1$, and increase $a$ to 50.

### Comparison with a Poisson sum

Take independent Poisson variables $N_p$ for all odd primes through $P$, of means $\log c_p$. An indicator of probability $1/(p-1)$ can be coupled to include the event $N_p>0$ of probability $1/p$ by adding independent extra successes on zero counts. Thus the expected positive part of $\log Y-\sum N_p\log p$ is at most
$$
                        \sum_{p\ge3}\frac{\log p}{p(p-1)}<0.445 .
$$

Compare the jump measures $\nu_1=\sum_{3\le p\le P}\log c_p\,\delta_{\log p}$ and $\nu_0(dx)=\mathbf1_{0<x<B}\,dx/x$. Map a single rate-one Poisson process on $(0,\infty)$ through their decreasing inverse tails, assigning zero past the total mass when finite. In other words, the input points producing jumps above $x$ are those in the initial interval of length $\nu_i((x,\infty))$. Disjoint jump intervals therefore give independent Poisson counts with the prescribed means. The two sums of jumps have distributions $\sum N_p\log p$ and $BZ$ respectively, where $Z$ is the sum of the points of a Poisson process of intensity $dz/z$ on $(0,1)$. Both have finite expectation.

Integrating the difference of the two indicators at each level bounds the expected positive difference of the sums by
$$
   \int_0^B\left(\nu_1((x,\infty))-\log(B/x)\right)_+ dx
                          \le 1/(2B)+0.511/5 .
$$
Indeed the first prime product at $P$ in this tail ratio is at most $e^\gamma B(1+1/(2B^2))$. For $0<x\le5$ its denominator $2\prod_{3\le p\le e^x}c_p$ is at least $e^\gamma x$ by checking the left limits through the prime 149. For $x\ge5$ apply the lower product bound of Section 1 and $-\log(1-1/(2x^2))\le0.511/x^2$.

### Estimating the comparison sum

The Dickman variable $Z$ has mean one and density bounded by $c=e^{-\gamma}$. Its density equals $c$ on $(0,1)$ and $c(1-\log z)$ on $(1,2)$. Indeed the largest jump is uniform on $(0,1)$ by the no-point probability, and the process below it rescales independently. Equivalently take negative logs of the points and use the independent exponential spacings.
Thus $Z$ has the law of $U(1+Z')$ for independent uniform $U$ and copy $Z'$. The density is $\mathbb E[\mathbf1_{z<1+Z'}/(1+Z')]$ for $z>0$, giving the two formulas up to normalization by integration. Its value near zero follows from
$$
  \lim_{v\to\infty}v\,\mathbb E e^{-vZ}
       =\lim_{v\to\infty}v\exp\left(-\int_0^v(1-e^{-x})\,dx/x\right)
       =e^{-\gamma}.
$$
The Laplace formula follows first for step functions of the jumps from independent Poisson counts, then by approximation. The last limit follows by integration by parts and $\int_0^\infty e^{-x}\log x\,dx=-\gamma$.

Replacing $g(v)$ by $v_+$ in the first term with $v=BZ-T_0$ costs at most $1.09c/B$. Indeed $0\le g(v)-v_+\le e^{-v}/2$ for $v\ge0$ by $2\sinh(x/2)\ge x$ at $x=e^{-v}$. For $v<0$ use $g(v)\le1/(\exp(x)-1)\le0.59/x$ for $x\ge1$. Integrate against the density bounded by $c/B$. Replacing the subtracted term only increases the bound.

For $B\le70$ simply drop that subtracted term. The expectation $\mathbb E(BZ-T_0)_+$ is convex on each of the intervals separated by $B=16.82$. With $z=T_0/B$ in $(0,2)$ it is
$$
 B-T_0+cB\left(\frac{z^2}{2}
    -\mathbf1_{z>1}\left(\frac{z^2\log z}{2}-\frac{3z^2}{4}+z-\frac14\right)\right).
$$
At $B=6,10,15,16.82,70$ the expression is respectively below $3.08,4.08,5.425,5.924,5.60$.

For $B\ge70$ retain both positive parts. Their expected difference is the integral of $\Pr(BZ>v)$ from $T_0$ to $T_0+50$. The density of $Z$ is below $0.26$ on $[2-19.32/B,2]$. The integral is thus at most
$$
     50\Pr(Z>2)+0.26(19.32)^2/(2B)<5.40,\qquad
     \Pr(Z>2)=1-c(3-2\log 2).
$$
Adding $1.09c/B+0.445+1/(2B)+0.511/5$ to the applicable bounds proves (10).

## 5. A bound for every test measure

Let $b=1/m$. For any probability measure $\nu$ on the circle set
$$
 h=\sup_x (U_b*\nu)(x),\qquad v_s=P_{s+b}*\nu-1,\qquad
 I=\int (U_{2b}*\mu)\,d\nu .
$$
The nonconstant Fourier coefficients of $U_b$ are $e^{-b|j|}/(2|j|)$, and its mean is zero. By Fourier expansion,
$$
 I=\int_0^\infty\langle g_{s+b},v_s\rangle ds,\qquad
 \int_0^\infty\|v_s\|_2^2ds=\int(U_{2b}*\nu)d\nu\le h.
$$
Here $U_{2b}=P_b*U_b$ and all integrated series converge absolutely. We also have
$$
              \|v_s\|_1\le\min(2,4h/(\pi s)).
$$
Indeed $v_s=-2(\partial_s P_s)*(U_b*\nu-h)$ and $\|U_b*\nu-h\|_1=h$.
The kernel $P_s$ is the periodization of $2s/(s^2+4\pi^2 x^2)$ by the Fourier transform, so $\|\partial_s P_s\|_1\le 2/(\pi s)$ by integrating the absolute derivative on the line. The bound 2 follows from positivity.

Put $a_0=0.98$, $A_0=300000$, and $c_0=1.5/(32a_0)^{1/3}$. Bound at each scale the expression
$$
 E(s)=\langle g_{s+b},v_s\rangle-a_0J\|v_s\|_2^2 .
$$
Completing the square on $s_0\le s\le s_1$ gives $E(s)\le\|g_s\|_2^2/(4a_0J)$ by monotonicity of the squared norms. Thus the integral on this interval divided by $K$ is at most the right side of (10) divided by $4a_0$.

On the remaining scales where (4) applies at $s+b$, a threshold $l>0$ gives
$$
 E(s)\le l\|v_s\|_1+
     \frac{\|(|g_{s+b}|-l)_+\|_2^2}{4a_0J}
 \le l\|v_s\|_1+\frac{A_0t^2}{64a_0 J l^2 s^2},
$$
since $(u-l)_+\le u^2/(4l)$ for $u\ge0$. Minimize over $l$ and put $x=ts/K^2$, $F=ht/K^2$. This yields
$$
   E(s)\,ds/K\le c_0 A_0^{1/3} x^{-2/3}
              \min(2,4F/(\pi x))^{2/3}\,dx .
$$

For $s<s_0$ use the full-grid bound at the shortest scales. Namely for $ms\le c_1P$, positivity and summation over the entire $m$-grid give $g_{s+b}\le m\coth(1/2)$ by the Fourier series. Since $g_{s+b}$ has mean zero, its pairing with $v_s$ is its average against a probability density. This part contributes at most $c_1(P/K)\coth(1/2)$ after division by $K$. If $s_0=e^{-2.5}P/(2m)$, take $c_1=e^{-2.5}/2$, for a cost below 0.090 over this entire interval.

Otherwise take $c_1=0.04$ when $B<15$ and $c_1=0.01$ when $B\ge15$, at cost below 0.087 or 0.022 respectively. For the rest of $s<s_0$ we can use (4). Extending the resulting positive bound to all $0<x<e^{-20}$ costs at most
$$
                     3c_0(4A_0e^{-20})^{1/3}<0.194 .
$$
At the upper end integrate over $x>e^{30}$, reserving $0.015Jh$ of the height penalty. The normalized upper bound including this penalty is
$$
         3c_0 A_0^{1/3}(4/\pi)^{2/3}e^{-10} F^{2/3}
                     -0.015 F <0.001
$$
by maximizing over $F\ge0$. Since $Jh/K=F$, combining all ranges gives
$$
 \frac{I-0.995Jh}{K}\le
 \begin{cases}
  1.54 & B<10,\\
  1.84 & 10\le B<15,\\
  1.901 & B\ge15 .
 \end{cases}                                                         \tag{11}
$$

## 6. From potentials to polynomial interpolation

Write $C_B$ for the applicable right side in (11). As in [FiniteOrders, Section 6](FiniteOrders.md#6-from-a-measure-to-a-monic-polynomial), compact convex minimax for the continuous bilinear pairing of $U_{2b}*\mu-U_b*\lambda$ with $\nu$ gives a positive measure $\lambda$ of mass $0.995J$ with
$$
                \sup_x(U_{2b}*\mu-U_b*\lambda)(x)\le C_B K .
$$
Indeed for fixed $\nu$ the minimizing measure places all its mass at a maximizer of $U_b*\nu$. Both measure spaces of fixed mass are weakly compact, and the kernels are even. Adding $0.005J$ times the uniform probability measure does not change the potential.

Split the enlarged measure in circular order into $J$ pieces of mass one, splitting atoms when necessary. The supporting intervals have disjoint interiors and lengths at most $l=\min(1,200/J)$. Let $x_i$ be their barycenters in linear lifts. For every $x$ the absolute error from replacing the pieces by unit point masses in the $U_b$ potential is at most
$$
                        2\log(1+40l/b)+32 .
$$
To see this, intervals at circular distance at most $l$ from $x$ lie within distance $2l$. Sum their oscillations, bounded by the total variation there. The kernel is monotone up to distance $1/2$, and the ratio of $|1-e^{-b+2\pi i z}|$ to $1-e^{-b}$ for $|z|\le2l$ is at most $1+4\pi l/(1-e^{-b})\le1+40l/b$. At circular distance $d>0$, $|U_b''|\le8/d^2$ by differentiation and $|1-e^{-b+2\pi i d}|^2\ge16e^{-b}d^2$ for $d\le1/2$.
For an interval of length $l_i$ at distance $d_i>l$ the first derivative cancels at its barycenter. The error is at most $4l_i^2/d_i^2$. Every point of the interval has distance at most $2d_i$, so summing costs at most $16l\int_{d>l}d^{-2}\,dx\le32$.

Put $W(z)=\prod_{i=1}^J(z-e^{-b+2\pi i x_i})$ and $C(z)=(1-z^m)/A(z)$. On the unit circle, $\log|W(e^{2\pi i x})|=-\sum_i U_b(x-x_i)$, while
$$
 \log|C(e^{2\pi i x})|\le 1+\log 2+(U_{2b}*\mu)(x).
$$
Indeed each unit root $w$ of $C$ satisfies $|z-w|\le e^b|e^{-2b}z-w|$ for $|z|=1$, so the product costs at most $e^{bm}=\mathrm e$ before using the quotient for $C$ at the contracted argument. Since $l/b\le200\Lambda K$, it follows that
$$
 \log\|CW\|_\infty\le C_B K+34+2\log(1+8000\Lambda K).
$$
For any root $\beta$ of $R$ outside the unit disk the partial fraction expansion of $RW/A$ has nonzero integer constant part equal to the leading coefficient of $R$. Evaluating at $\beta$ and using $|R(\xi)|=1$ at the primitive roots gives
$$
 |\beta|-1\le\sum_\xi\frac{|W(\xi)|}{|A'(\xi)|}
               \le (t/m)\|CW\|_\infty ,
$$
since $|C(\xi)|=m/|A'(\xi)|$.
We conclude
$$
       K^{-1}\log M\le C_B+
               \frac{35+2\log(1+8000\cdot0.91 B K)}{K}<1.91 .
$$
For the last fraction use $K\ge e^B-1$ and the decreasing upper bound $(35+2\log(8000 B)+2B)/(e^B-1)$ for $B\ge6$, checking at $6,10,15$ for the three ranges. This proves (2) and the theorem. $\square$

## 7. Constants and checks

The following bounds explain the finite work. All Euler products and sums in this section use odd primes.

* In (7), divide each local factor by $c_p^2$. Both this normalized factor and $F_p/c_p^2$ are at least one since $1+2c_p^2/p\ge c_p^2$. Through $10^5$ their products are below 22.6 and 10.4 respectively. The sum for the expectation in (9) through the same point is below 2.16. The product in (8) there is below 1.774.
* For larger primes the logs of either normalized factor are at most $7/p^{3/2}$, that of the factor in (8) at most $3/p^2$, and the summand in (9) at most $2.1(\log p)/p^{3/2}$ by direct substitution. Integrating these bounds from $10^5$ over all reals proves the indicated constants. The integrals of $(1+h)^3$ and $h(1+h)^3$ against $e^{-h}dh$ on the positive ray are 16 and 49.
* The sum of $\log p/(p(p-1))$ through 149 is below 0.403 and the remaining sum is at most $(150/149)(1+\log149)/149$ by integral comparison. For the left limits in Section 4 the minimum of $2\prod_{3\le q<p} c_q/\log p$ through 149 exceeds 1.79.

A [JavaScript checker](source/NoOrdinaryShift-source/verify.mjs) checks the numerical bounds above. Run it with `node verify.mjs`. It uses integer fixed-point bounds with denominator $10^{18}$ for the products over the 9,591 odd primes through 100,000, the probability comparison and the final constants. For logs it rescales to $[1,2]$ and truncates the inverse hyperbolic tangent series with argument at most $1/3$ after 21 terms. Positive exponential series give lower bounds. Only the printed diagnostics are converted to floating point. The first three normalized products in (6), (7) and the estimate for $F_p$ were below $0.014701$, $22.518768$ and $10.356652$ at their respective endpoints before tail estimates. The checker does not certify the analytic arguments or any earlier reduction.

## 8. Conditional application to odd perfect numbers

In the setting of [SplitOne, Section 7](SplitOne.md#7-uniform-bounds-for-both-constructions), one can remove the nonsplit alternative. More explicitly, use the same conditional inputs, including [(F)](Jets.md#2-the-exact-height-input) and the path, integral-element and polynomial arguments of the earlier drafts. For each $\epsilon_0>0$ take the cutoffs there, making them stricter if needed. Suppose $N$ is odd, $4\nmid\sigma(N)$, its reduced denominator $D_N=N/\gcd(N,\sigma(N))$ is below $N^\delta$ and its largest prime divisor $q\ge N^{\epsilon_0}$ has exponent above one. If $r\mid N$ supplies $q$ and $n_r=v_r(N)+1$ exceeds the cutoff, **only the split construction can remain**. In particular
$$
       r\equiv1\bmod4,\quad r\ge13,\quad r\mid n_r,\qquad
                         \operatorname{ord}_q(r)\ \text{odd}.
$$

Indeed, otherwise pass to the countersequence of that paper with fixed $\epsilon_0$, growing cutoffs, $D_N=N^{o(1)}$ and a growing supplier length. In the nonsplit case [GapField, Section 1](GapField.md#1-statement-and-inputs) and [BoundedBase](BoundedBase.md) give a squarefree odd $m$ with at least 21 prime factors and, from another supplier of $q$, precisely the two signs (1) with $S=r^{aD}$ for positive integers $a,D$ and $t<k<m$. The elementary lemma of [SplitOrders, Section 9](SplitOrders.md#9-ruling-out-the-unshifted-case-without-an-order-cutoff) excludes $r-1$ a power of two in both cases, since a bounded divisor above one of $n_r$ is present. Hence $r\ge7$ and the polynomial theorem applies. In the remaining split construction $r$ divides the odd order parameter $e$ which divides $n_r$ and $r\equiv1\bmod4$, giving the stated restrictions. In fact $w=n_r/g$ and $e=\operatorname{ord}_q(r^w)$ are both odd in this construction, so $\operatorname{ord}_q(r)\mid ew$.

The cited [external height statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) and the entire earlier chain have not been independently verified here. Even if all hold, the signed case involves different interpolation nodes. The argument also leaves bounded supplier lengths, $v_q(N)=1$, largest primes below every fixed power of $N$, and isolated solutions outside the cutoffs. It does not prove nonexistence.
