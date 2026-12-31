# Finiteness of split auxiliary orders in the growing prime cofactor construction

**Jacob Sussman** · AI-assisted proof draft for review

The split polynomials in [Offsets](Offsets.md) have primitive roots of unity with signs determined by a quadratic character. We prove a finite-order result for these polynomials, extending [FiniteOrders](FiniteOrders.md). A fourth moment calculation directly for the Poisson kernel gives the extra saving needed at the smallest base, five.

## 1. A polynomial theorem

Let $m=rn$ be odd and squarefree, where $r$ is a prime congruent to 1 modulo 4. Write $\chi$ for the Legendre symbol modulo $r$, $\xi_m=\exp(2\pi i/m)$ and $P$ for the largest prime dividing $m$. For a sign $\rho$ set
$$
  A_{m,\rho}(z)=\prod_{a\in(\mathbb Z/m)^\times}
                       (z-\rho\chi(a)\xi_m^a),\quad
  A=A_{m,\rho},\qquad t=\varphi(m).
$$
The implicit prime $r$ is kept in the notation through $\chi$. Write
$$
  R=z^k\bmod A,\quad 0\le k<2m,\quad
  L=\deg R,\qquad J=t-L,\qquad K=t/J,
$$
and let $B$ be the maximum of 2 and the moduli of the zeros of $R$. The coefficients of $A$ in even degrees are integers and in odd degrees are in $\sqrt r\,\mathbb Z$. By monic division the coefficients of $R$ have these types according as the degree agrees with $k$ modulo two or not. In particular its leading coefficient has absolute value at least one.

**Theorem.** There are only finitely many possibilities for $(m,r,k,S)$ with $S=r^{a/2}$, $a$ a positive integer, for which some signs $\rho,\rho',\sigma$ give
$$
   Q=A_{m,\rho'}(S),\qquad
   A(y)/Q+\sigma R(y)>0\quad(y>1),\qquad
   \sigma R(y)<0\quad\text{for all sufficiently large }y.               \tag{1}
$$
The signs of the two factors need not agree. We do not compute a cutoff. The theorem itself has no conjectural height hypothesis. Section 9 also rules out the unshifted split supplier under the arithmetic assumptions, with no order cutoff.

Write $\tau=1-e^{-\gamma}(3-2\log2)$ with $\gamma$ Euler's constant. We will show uniformly as $P\to\infty$ that
$$
 \begin{array}{ll}
  K^{-1}\log B\le c+o(1),&
        r\text{ fixed},\quad
        c=\max\{\log 2,\tfrac{\tau}4\,12^{6/5}(24/\pi)^{1/5}\}<0.70,\\
  K^{-1}\log B\le(1/4+o(1))\log r,& r\to\infty .
 \end{array}                                                           \tag{2}
$$
The constant $c$ is about $0.69592$. The first bound is strictly below $(\log5)/2$.

**Deduction of the theorem.** The power sums of the roots of either signed polynomial have absolute value at most $\sqrt r\,j$ at index $j\ge1$, by the character calculation below. By the logarithmic series after extracting the leading power, for $y\ge2$ this gives
$$
               |\log A_{m,\rho}(y)-t\log y|\le\sqrt r/(y-1).
$$
The same bound for the logarithm of the modulus of $A$ on $|z|=e^{-v}$ is $\sqrt r/v$, by reciprocity. Taking $v=r^{1/4}/\sqrt m$, Cauchy's estimate gives the coefficient bound $\exp(3r^{1/4}\sqrt m)$ for $A,1/A$ up to degree $2m$. Reversed monic division, as in [CofactorSize, Section 4](CofactorSize.md#4-a-harmonic-estimate), therefore gives $\log\|R\|_1=O(r^{1/4}\sqrt m)=o(t)$ since $m/t=O(\log P)$ by Mertens' theorem.

For fixed $\delta>0$ take $y=B(1+\delta)$. The sign in (1) holds there and the Harnack estimate in the same section gives $|R(y)|\ge y^L\|R\|_1^{-2/\delta}$. Hence
$$
         \log S\le K^{-1}\log B+\delta+o(1).
$$
This contradicts $\log S\ge(\log r)/2$ along any sequence with $P\to\infty$, by (2) with small fixed $\delta$, passing to a subsequence with $r$ fixed or tending to infinity. Bounded $P$ leaves finitely many $m,r,k$. Then evaluation at any fixed sufficiently large $y$ in (1) bounds $Q$ and thus $S$. $\square$

## 2. Exact variance for the signed points

Use probability Lebesgue measure on $\mathbb R/\mathbb Z$. Let $\mu$ be the sum of the point masses at the arguments of the roots of $A$ in turns. Use
$$
 P_s(x)=\sum_{j\in\mathbb Z} e^{-s|j|}e^{2\pi ijx},\qquad
                         g_s=P_s*\mu-t .
$$
For even $j$ we have the ordinary Ramanujan sum $c_m(j)$. For odd $j$, separating the two components modulo $r$ and $n$ gives a quadratic Gauss sum at $r$ times $c_n(j)$ up to sign. Thus
$$
 |\widehat\mu(j)|^2=c_n(j)^2
       \big(r-(r-1)\mathbf1_{2\mid j}-r\mathbf1_{r\mid j}
                                    +r(r-1)\mathbf1_{2r\mid j}\big).    \tag{3}
$$
In particular $|\widehat\mu(j)|\le\sqrt r\,|j|$ for nonzero $j$.

As in [FiniteOrders, Section 3](FiniteOrders.md#3-two-variance-formulas), take a random divisor $D$ now of $n$, with probabilities $a_d/(d\varphi(n))$, $a_d=\prod_{p\mid d}p(p-2)$. Using $c_n(j)^2=\sum_{d\mid(n,j)}a_d$ in (3) and summing the four geometric series gives
$$
   \frac{s}{t}\|g_s\|_2^2=\mathbb E\,T_rF(Ds),\qquad F(x)=\frac{2x}{e^{2x}-1},
   \qquad T_rF(x)=\frac{rF(x)-F(rx)}{r-1}-\frac{F(2x)-F(2rx)}2 .         \tag{4}
$$
It is at most one. Indeed $F$ decreases and is convex with $F(0)=1$ by continuity, so $rF(x)\le (r-1)+F(rx)$. For convexity the second derivative has the sign of $(x-1)e^{2x}+x+1$, nonnegative by differentiating twice.

For fixed $r$ and $P\to\infty$, if $ns\ge P^2/(\log P)^8$ this bound improves to $\tau+o(1)$, uniformly. In fact $P$ is eventually the largest prime of $n$ and the tail estimate of FiniteOrders gives
$$
  \Pr(n/D>P^2/(\log P)^{10})\le\tau+o(1).
$$
Outside this event $Ds\ge(\log P)^2$ and $T_rF(Ds)=o(1)$.

## 3. An estimate for the fourth moment

Here is the off-diagonal bound we use. It is in the spirit of the denominator grouping in Montgomery and Soundararajan, [*Primes in short intervals*](https://arxiv.org/pdf/math/0409258), Section 1. We include the proof for the exponential weights and exact frequency sums needed here.

**Lemma.** For squarefree $q\ge1$ and $H\ge8$, let
$$
   w(j)=\frac{\exp(-H|j|/q)}{\varphi(q/(q,j))},\qquad j\in\mathbb Z\setminus\{0\}.
$$
For ordered quadruples of nonzero integers of sum zero with no pair of sum zero, we have
$$
               \sum_{(j_1,j_2,j_3,j_4)}\prod_i w(j_i)
                      \ll(q/\varphi(q))^{11} H^{-2-1/400}.             \tag{5}
$$

**Proof.** Group the fractions $j_i/q$ modulo 1 by their reduced denominators $d_i\mid q$, and write $D_0=\operatorname{lcm}_i d_i$. Each prime involved occurs in at least two denominators by the sum condition. Enlarge to the full four grids of denominators $d_i$ with sum zero modulo 1, keeping the weights $1/\varphi(d_i)$. There are $\prod_i d_i/D_0$ grid tuples by surjectivity of the addition map to the group of order $D_0$. Summing this count times the four denominator weights over allowed patterns costs at most $(q/\varphi(q))^{11}$. At a prime $p\mid q$ the factor is
$$
            1+(6x^2+4x^3+x^4)/p\le x^{11},\qquad x=p/(p-1),
$$
by expansion in $x-1$.

Set $X=H^{199/200}$ and $\delta=1/50$. If any $|j_i|/q>1/X$, remove half the exponential weight to gain $\exp(-H/(2X))$. For each grid point the sum of the remaining weight over all integer lifts of the fraction is bounded absolutely by a geometric series, even dropping the exact sum constraint. Thus this part satisfies (5).

For the remaining short fractions, lifts are unique. Retain the original reduced denominators, so $d_i\ge X$. Put $A_i=\log_X d_i$. Let $q_{ij}$ be the product of primes in exactly denominators $i,j$, and set
$$
               B_{ij}=\log_X q_{ij},\qquad C_{ij}=\log_X (d_i,d_j).
$$
For any permutation $i,j,k,l$, expose the first three coordinates of a uniform full grid tuple, with the sum constraint. The successive conditional grids have sizes $d_i$, $d_j/q_{ij}$ and $(d_k,d_l)$, possibly translated. Indeed, independently at each prime the involved coordinates are uniform subject only to their sum. A coordinate is prescribed precisely when it is the last involved one at that prime. A grid of size $d$ puts a fraction at most $2/X+1/d$ in the short arc. Thus the proportion of short tuples is at most
$$
        27X^{-1-\min(1,A_j-B_{ij})-\min(1,C_{kl})}.                    \tag{6}
$$
If the exponent in absolute value reaches $2+\delta$ for some ordering, this suffices by the total grid weight, since $(199/200)(2+\delta)>2+1/400$.

Otherwise for every permutation,
$$
 \begin{aligned}
     \min(1,C_{kl})&\le B_{ij}+\delta,\\
     A_j-B_{ij}&\le1+\delta-\min(1,C_{kl})\qquad(C_{kl}>\delta).
 \end{aligned}                                                         \tag{7}
$$
The first uses $A_j\ge1$. If $B_{ij}\ge1$, the first inequality with pairs exchanged gives $C_{kl}\ge B_{kl}\ge1-\delta$. By the second, $(d_i/q_{ij})(d_j/q_{ij})\le X^{4\delta}$. But the nonzero sum of the fractions in positions $i,j$ has denominator dividing this product, since the primes exclusive to $i,j$ disappear by comparison with the other pair. This contradicts absolute value at most $2/X$ for large $X$. Bounded $X$ is covered by the grid weight and geometric series above.

Thus $B_{ij}<1$ always. For each $j$ some $i$ has $C_{ij}\ge1/3$, since $d_j$ divides the product of its three pairwise gcds. Then $C_{kl}\ge B_{kl}\ge1/3-\delta$ and $B_{ij}\le\min(1,C_{kl})+\delta$, by exchanging the pairs in (7). Hence $A_j\le1+2\delta$ for every $j$, and some $q_{ij}\ge X^{1/3-2\delta}$.

Now $D_0\le(\prod_i d_i)^{1/2}\le X^{2+4\delta}$. Given such a pair $i,j$, the ten remaining products of primes grouped by their exact index sets of size at least two have product at most $X^{5/3+6\delta}$. There are at most $X^{5/3+6\delta}(1+2\log X)^9$ choices by summing reciprocal products of the first nine integers. The four signed reduced numerators are nonzero with absolute values at most $X^{2\delta}$, giving at most $16X^{8\delta}$ choices. The missing $q_{ij}$ is determined uniquely by the exact zero sum, since the sum for the other pair is nonzero. Each tuple has weight at most $(q/\varphi(q))^4 X^{-4}$. With six choices of pair this bounds this part by
$$
       O\left((q/\varphi(q))^4 X^{-7/3+14\delta}(1+2\log X)^9\right).
$$
Since $(199/200)(7/3-14\delta)>2+1/400$, this proves (5). $\square$

## 4. Applying the fourth moment bound

For $r\le P^{1/2000}$ and $ms\ge\sqrt P$, we have
$$
          \|g_s\|_4^4\le 3\|g_s\|_2^4+o((t/s)^2) .                      \tag{8}
$$
Indeed the three pairings of opposite nonzero frequencies contribute at most the main term. The remaining sum is bounded in absolute value using (5) with $q=m$, $H=ms$, since
$$
        |\widehat\mu(j)|/t\le \sqrt r/\varphi(m/(m,j)).
$$
After division by $(t/s)^2$ the error is $O(r^2(\log P)^{11}H^{-1/400})=o(1)$ uniformly. This calculation uses the exponential Fourier weights of the Poisson kernel directly.

For $r>P^{1/2000}$ it suffices to prove
$$
             \|g_s\|_4\ll\sqrt{t/s}\qquad(ns\ge(\log P)^{8000}).         \tag{9}
$$
Split $g_s$ into its even and odd Fourier frequencies, both real functions with second norms at most $\sqrt{t/s}$ by (4). Treat the fourth norm of each separately and use the triangle inequality. For even nonzero frequencies use (5) with $q=m$, $H=ms$ without the factor $\sqrt r$, by (3). For odd frequencies use
$$
        |\widehat\mu(j)|/t\le\frac{\sqrt r}{(r-1)\varphi(n/(n,j))}
$$
and (5) with $q=n$, $H=ns$. In either case the error divided by $(t/s)^2$ is $O((\log P)^{11}(ns)^{-1/400})=o(1)$, since $t\le(r-1)n$. These estimates include $n=1$. This gives (9).

## 5. Interpolation and minimax

First suppose $r\le P^{1/2000}$, so $P\ne r$ for large $P$. The large-gap argument of [FiniteOrders, Section 2](FiniteOrders.md#2-large-gaps-and-interpolation) still applies when $K<P-1$. Indeed multiplication by a primitive $P$-th root preserves the sign on the common roots because $r\mid m/P$. At exactly $t-\varphi(m/P)$ roots of $A$ the product is another root. Writing $d=\varphi(m/P)$, we get
$$
 R=z^a R_0(z^P),\quad a=k\bmod P,\qquad
 R_0=z^{(k-a)/P}\bmod A_{m/P,\rho},\qquad J=P(d-\deg R_0)-d-a.
$$
The identification of $R_0$ uses that the $P$-th powers are exactly the signed roots for the smaller order. The volume argument there gives, for any root $\beta$ of modulus greater than one,
$$
              K^{-1}\log|\beta|
               \le \frac{\tfrac12\log d+1/(2\mathrm e)}{P-1}.
$$
In place of the explicit discriminant, $A_{m/P,\rho}$ has nonzero discriminant in $\mathbb Z$ since its conjugate is obtained by negating the variable. The normalized evaluation determinant therefore has absolute value at least $d^{-d/2}$. Again $|R_0|=1$ at the interpolation nodes and the leading coefficient has absolute value at least one. Finally $\log d\le\sum_{p\le P}\log p\le(2\log2+o(1))P$, since the product of primes in $(\lceil x/2\rceil,x]$ divides the middle binomial coefficient for integer $x$, and we can iterate with ceilings. This suffices for (2) in this case.

For the rest of the proof set $b=1/(2m)$, $C=(1-z^{2m})/A$ and $U_s(x)=-\log|1-e^{-s+2\pi ix}|$. For any probability measure $\nu$ write
$$
 h=\sup_x(U_b*\nu)(x),\qquad v_s=P_{s+b}*\nu-1,\qquad
                I=\int U_{2b}*\mu\,d\nu .
$$
For every fixed $0<\delta<1$, the argument of [FiniteOrders, Sections 5–6](FiniteOrders.md#5-a-dual-bound-uniform-in-the-test-measure) gives a monic polynomial $W$ of degree $J$ with
$$
 \begin{aligned}
   B&\le 2+\|CW\|_\infty,\\
   \log\|CW\|_\infty
     &\le \sup_\nu\{I-(1-\delta)Jh\}
                              +O_\delta(1+\log(1+K\log P)).             \tag{10}
 \end{aligned}
$$
To spell out the changes, at a root $\omega$ of $A$ one has $|C(\omega)|=2m/|A'(\omega)|$. Partial fractions of $RW/A$ work since $|R(\omega)|=1$ and the leading coefficient of $R$ has magnitude at least one. All roots of $C$ lie on the unit circle and radial comparison costs at most $\exp(2mb)=\mathrm e$. Hence $\log|C(e^{2\pi ix})|\le1+\log2+(U_{2b}*\mu)(x)$. As before, minimize the supremum after subtracting the $U_b$ potential of a measure of mass $(1-\delta)J$. Compact convex minimax gives the right-hand supremum in (10). Adding uniform mass $\delta J$ and rounding to barycenters of $J$ consecutive pieces of mass one has error $O(1+\log(1+1/(\delta Jb)))$ by the variation and second derivative estimates there. Place the roots of $W$ at these angles with radius $e^{-b}$. This gives (10) since $m/t=O(\log P)$.

It remains to bound the supremum. The Fourier and energy identities in the cited proof give
$$
 I=\int_0^\infty\langle g_{s+b},v_s\rangle\,ds,\qquad
 \int_0^\infty\|v_s\|_2^2\,ds\le h,\qquad
 \|v_s\|_1\le\min(2,4h/(\pi s)).
$$
On any interval of scales with $\|g_{s+b}\|_{5/2}\le M\sqrt{t/s}$, the pairing integral in absolute value is at most
$$
             M\,12^{3/5}(8/\pi)^{1/10}\sqrt{th}.                        \tag{11}
$$
This is exactly the integration in [FiniteOrders, Section 5](FiniteOrders.md#5-a-dual-bound-uniform-in-the-test-measure), using $\|v_s\|_{5/3}\le\|v_s\|_1^{1/5}\|v_s\|_2^{4/5}$. We estimate the other norm by $\|g\|_{5/2}\le\|g\|_2^{3/5}\|g\|_4^{2/5}$.

**Small $r$ relative to $P$.** We now have $K\ge P-1$ here. The range $s<s_1=\sqrt P/m$ costs $O(\sqrt P)=o(K)$ since the full grid of $2m$ points bounds $\|g_{s+b}\|_\infty$ by $O(m)$. For larger $s$, (4) and (8) give $M=O(1)$ in (11). If $r\to\infty$ this already gives $\log B/K=O(1)$ by (10), maximizing over $\sqrt h$ and using the rounding error $o(K)$.

For fixed $r$ use $s_0=P^2/(n(\log P)^4)$. The intermediate range from $s_1$ to $s_0$ costs $O(\sqrt t\,s_0^{1/10}h^{2/5})=o(K+Jh)$ by Hölder as in FiniteOrders, since $ts_0/K^2\to0$. For $s\ge s_0$ the sharper bound in Section 2 and (8) give $M=3^{1/10}\sqrt\tau+o(1)$. Thus
$$
          I\le \sqrt\tau\,12^{3/5}(24/\pi)^{1/10}\sqrt{th}+o(K+Jh).
$$
Maximizing the right side minus $(1-\delta)Jh$ gives at most $(c/(1-\delta)+o(1))K$. Apply (10) and let $\delta\downarrow0$ to prove the first part of (2).

**Large $r$ relative to $P$.** Suppose $r>P^{1/2000}$, with no gap restriction. Put $s_2=(\log P)^{8000}/n$. On $0<s<s_2$ use Cauchy–Schwarz, (4) and the energy bound, giving
$$
  \left|\int_0^{s_2}\langle g_{s+b},v_s\rangle\,ds\right|
       \le\sqrt{th\log(1+s_2/b)}
       =(1+o(1))\sqrt{th\log r}.
$$
Indeed $s_2/b=2r(\log P)^{8000}$ and $\log\log P=o(\log r)$. The remaining scales cost $O(\sqrt{th})$ by (9) and (11). Thus the supremum in (10) is at most $(1/(4(1-\delta))+o(1))K\log r$. The error in (10) is $o(K\log r)$ uniformly for $K\ge1$. Letting $\delta\downarrow0$ proves (2) in the last case and completes the proof. $\square$

## 6. Conditional application to shifted labels

We now assume the setup, frame and path inputs of [SplitUnits, Section 1](SplitUnits.md#1-setup-and-result), specifically [(F)](Jets.md#2-the-exact-height-input) and the polynomial construction in [OrderTransfer](OrderTransfer.md#2-how-the-polynomial-identities-arise). The [external input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) remains conditional here. We also use the polynomial arguments in [BoundedBase](BoundedBase.md). These assumptions concern the arithmetic applications in Sections 6–7 and 9 only.

Retain the split case with $e=mD$, $w=n_r/g$ odd, $r\mid m$ and $r\equiv1\bmod4$. Suppose at least one other supplier of $q$ has the shifted label. With $k$ now denoting the **even** exponent $2k$ of (1) in SplitUnits, at the actual arguments we have
$$
   Z=r^{wD/2},\quad Qq=A(Z),\quad Qx=f(Z),\quad
       f=A+\sigma Q R,\qquad t\le k<2m,\qquad x/q\to1.                  \tag{12}
$$
Indeed $k<t$ would give an odd remainder and make $x$ even. The integer $Q$ is odd and coprime to $r$ since it divides $\Phi_e(r^w)$. On the filter it is bounded and can be fixed. To see this, the path label is positive for $Z>1$ by [OrderTransfer, equation (4)](OrderTransfer.md#2-how-the-polynomial-identities-arise). The remainder has negative signed value for all sufficiently large $Z$ by $x<q$, with $A,R,\sigma$ fixed. Evaluating at any fixed such argument bounds $Q$ from above. Thus the two signs required in (1) hold.

**Conditional corollary.** On the filter we have one of the following alternatives.

1. $Q=1$ and every prime factor of $w$ divides $e$.
2. $w=ap$ with $a$ bounded and $p\to\infty$ prime outside $e$. In this case
$$
   S=r^{aD/2},\qquad Q=A_{m,\rho\chi(p)}(S),\qquad
         q=A_{mp,\rho}(S),\qquad \gcd(Q,m)=1.                            \tag{13}
$$
In the second alternative the parameters $m,r,k,a,D,e,Q$ belong to absolute finite sets, independent of the fixed positive exponent threshold used to select $q$. The growing prime $p$ is not bounded by the result.

Indeed, if $p\mid w$ is prime outside $e$, direct comparison of signed root sets gives
$$
         A_{m,\rho}(z^p)=A_{m,\rho\chi(p)}(z)A_{mp,\rho}(z).
$$
Here $p$ is odd. Among preimages, those with odd part of the order $m$ pick up $\chi(p)$ and those with odd part $mp$ keep the sign. At $z=r^{(w/p)D/2}\ge\sqrt5$ both factors are positive integers, by the coefficient types and oddness of $(w/p)D$. They exceed one by the product bound $(z-1)^{\deg}$. The second tends to infinity since its degree is $(p-1)t$ and $w\to\infty$. Hence $q$ divides the second factor, the first is bounded by $Q$, $a=w/p$ is bounded and $p\to\infty$. No fixed prime divides the second eventually since it divides $\Phi_{ep}(r^a)$. Modulo any fixed prime other than $r$ the order of a root of this cyclotomic polynomial would eventually be divisible by $p$. Thus the second factor is exactly $q$. Now (1) bounds the stated parameters up to finitely many choices.

If every prime of $w$ divides $e$, then some $L\mid m$ has $v_L(w)\to\infty$. For any fixed prime dividing $Q$, the order of $r^w$ modulo it eventually has no $L$-part. Since $Q\mid\Phi_e(r^w)$, the cyclotomic order formula forces that prime to be $L$. Thus it suffices in both alternatives to exclude a prime shared by $Q$ and $m$.

## 7. No shared prime in the shifted case

In this section let $L$ denote a prime dividing both $Q$ and $m$, replacing its earlier use for a degree. Set $M=m/L$, $B=A_{M,\rho}$, $d=\varphi(M)$. Then $L\ne r$, $M\mid L-1$, $L\ge 2M+1$, and $v_L(Q)=1$. Indeed the order of $r^w$ modulo $L$ is $e/L^{v_L(e)}$, and the geometric sum for the last factor of $L$ has valuation one by the binomial theorem, as in [BoundedBase, Section 2](BoundedBase.md#2-two-places-of-the-supplier-field). In particular $r\mid M$ and $\chi(L)=1$, so
$$
                           B(z) A(z)=B(z^L).
$$

Use the rational path coordinate $Z=\lambda\kappa T^{b_0}$ of SplitUnits with $\lambda=\sqrt r$, $\kappa$ a power of $r$ and $b_0$ a positive integer. Write $X(T)=f(Z)/Q$, take a root $\theta$ and put $K_0=\mathbb Q(\kappa\theta^{b_0})$ and $F_1=\mathbb Q(\theta)$. The polynomial $X$ is irreducible by the path input and $F_0(v)=\lambda^{-t} f(\lambda v)$ is the monic minimal polynomial in the first field.

The polynomial $f$ cannot be reciprocal up to sign. At a signed root $\omega$ we have $f(\omega)=\sigma Q\omega^k$, so comparison at inverse roots would give $m\mid 2k-t$ as in SplitUnits. But $4\mid t$, $2\mid k$ and $0<2k-t<4m$, impossible for odd $m$. Therefore $r$ does not supply $x$, and $F_1$ contains a nontrivial root of unity of odd order by the argument in [SplitUnits, Section 2](SplitUnits.md#2-a-necessary-root-of-unity). In the degree comparison the order-two alternative already fails since $\deg X=b_0t$ and it would require an Euler supplier of degree at least $a_x b_0 t$ with $a_x\ge2$.

By the translated Eisenstein argument of BoundedBase, $F_1$ has a place at $L$ with residue field $\mathbb F_L$. In fact $f(\lambda\kappa T^{b_0})$ has unit leading coefficient there and its value at the actual point has valuation one. After translation, lift the primary factor at zero modulo $L$. Its constant has valuation one, so it is Eisenstein. Also $F_1$ embeds into $\mathbb Q_x$ by simplicity at the growing prime $x$. We have $q\equiv1\bmod L$ but $x\equiv1+\sigma Z^k\not\equiv1\bmod L$, since $L\mid A(Z)$ and $Z^k$ is an integral power of $r$. Hence $\zeta_L\notin F_1$, and reduction at $L$ shows all roots of unity in $F_1$ have orders dividing $L-1$.

Now $a_x$ distinct suppliers contribute once each, by [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers) and $x/q\to1$. Their residues at $x$ are distinct, since these are odd primes less than $2x$. Their orders divide $L-1$ by the path labels at $\theta$. All but possibly one are nonidentity odd orders. Thus $a_x\le (L-1)/2$, and the order of $x$ modulo $q$ divides $a_x+1<L$. This is the order of $\sigma\omega^k$ at a signed root, so $L\mid k$.

Put $k=sL$, $C_0(y)=y^s\bmod B$. Since $A\mid B(z^L)$ and $(d-1)L<t$, we have
$$
 R(z)=C_0(z^L),\qquad B(z)f(z)=U(z,z^L),\qquad
 U(X,Y)=B(Y)+\sigma Q B(X)C_0(Y).                                       \tag{14}
$$
In particular $J=t-\deg R\ge L-d>M$.

**If the odd-order root requires a radical lift.** Suppose $K_0$ has no root of odd prime order. The argument of [Conductor, Section 4](Conductor.md#4-two-tests-on-f) applies to $F_0$, which is monic over $\mathbb Z_2$, and requires $F_0(\eta z^2)\equiv F_0(z)F_0(-z)\bmod4$ for a sign $\eta$. This argument uses local integrality above 2 only. Scaling and reversing gives the same test on the reversal of $f$ with the argument $\eta\lambda z^2$ on the left, since $\lambda^t\equiv1\bmod4$. The reversal agrees with $A$ through degree $J-1$ in $z$. Thus its product with its value at $-z$ still agrees with $A(z)A(-z)$ modulo $z^J$. With $u=z^2$ only indices $2j<J$ are controlled. Using $A(z)A(-z)=\Phi_m(z^2)$ we obtain
$$
                    A(\eta\lambda u)\equiv\Phi_m(u)\pmod{4,u^{\lceil J/2\rceil}}.        \tag{15}
$$
Work at a prime over 2 in the odd cyclotomic field. Write $e_a=(\eta\lambda\rho\chi(a)-1)/2\bmod2$, defined since $\lambda\equiv1\bmod2$ in this unramified ring. Expanding the products for (15) to first order in 2 after division by $\Phi_m(u)$ gives
$$
           \sum_{a\in(\mathbb Z/m)^\times}e_a\xi_m^{aj}=0
                                    \quad(1\le j,\ 2j<J)
$$
in the residue field. Indeed the linear correction for each factor is $-2e_a\xi_m^a u/(1-\xi_m^a u)$ before reduction. Choose $1\le j_0<M$ coprime to $M$ with $\chi(j_0)=-1$ by the Chinese remainder theorem. Let $j=\min(j_0,M-j_0)$. Then $\chi(j)=-1$ since $\chi(-1)=1$, and $2j\le M-1<J$. Also $j$ is prime to $m$ since $j<L$. Reindexing by $j$ exchanges the two values of $e_a$, which differ by one. Adding the identities for 1 and $j$ gives $\sum_a\xi_m^a=0$, contradicting $\mu_{\rm Mob}(m)=\pm1$ for squarefree $m$, where $\mu_{\rm Mob}$ is the Möbius function.

**If an odd prime-order root is already in $K_0$.** Let its order be $p$, so $p\mid L-1$. For $p\ne r$ the polynomial $f\bmod p$ is a $(p-1)$-st power, since scaling is by a unit and the $p-1$ conjugate monic factors of $F_0$ over $\mathbb Q(\zeta_p)$ reduce identically by total ramification. Here $p\nmid Q$. Otherwise $p\mid m$ is excluded by the same reduction at $x$ as for $L$, and for $p\nmid m$ the reduction $A\bmod p$ is separable. For $p=r$ we already know $r\nmid Q$.

We use the following two resultant estimates from [BoundedBase, Sections 4–5](BoundedBase.md#4-the-power-test-away-from-m), spelling out the hypotheses in the altered setting. In both, $C_0$ is coprime to $B$ in every reduction since $B(0)=1$ and $C_0$ represents a power. Its degree is below $d$. Also $B$ has nonzero linear and penultimate coefficients at primes other than $r$, since the linear coefficient is $\pm\sqrt r$ by (3) at frequency 1 and reciprocity.

* If $p\nmid M$, then $B$ is separable, $p\nmid L$, and $2pM\mid L-1$. The Section 4 argument for (14) gives $L\le1+6d<1+6M$. In detail, $U$ is squarefree over $\overline{\mathbb F}_p(X)$ in $Y$ by separability of $B/C_0$. Some irreducible factor does not divide $(X\partial_X+LY\partial_Y)U$, since otherwise the two top $X$-degrees of the second summand would require equal Euler weights. Such a factor has the same degree $g$ in either variable by the two degree-$d$ maps $B$ and $B/C_0$ on the defining curve. The [resultant bound](LargeFactor.md#5-multiple-roots-after-substitution) gives $Lg\le g+2d+4dg$ as all nonzero roots of $f$ are multiple. This is impossible.
* If $p\mid M$ and $p\ne r$, reduction gives $B=B_0^{p-1}$ where $B_0=A_{M/p,\rho\chi(p)}\bmod p$ is squarefree. This follows from the substitution identity of Section 6 and Frobenius, which acts on $\sqrt r$ by $\chi(p)$. Put $a=p-1$. Now (14) is exactly the repeated-root setup of BoundedBase, Section 5. That proof requires $B=B_0^a$ with $B_0$ squarefree, $a\ge2$ prime to the characteristic, $L>d$ prime to the characteristic, nonzero scalar and an $a$-th power for $f$. Its estimate before converting to a bound on $M$ gives $L\le (a+1)d/(a-1)$. Since $d\le Ma/(a+1)$ this implies $L\le2M$, again impossible.
* If $p=r$, scale each conjugate factor $H$ of $F_0$ of degree $j$ by $\lambda^j H(z/\lambda)$ as in [SplitUnits, Section 3](SplitUnits.md#3-the-first-field-away-from-the-base). These are integral factors of $f$ in $\mathbb Q(\zeta_r)$. Within each of the two cosets of the subgroup fixing $\lambda$ all scaled factors reduce identically by total ramification. Thus $f\bmod r$ is an $a$-th power for $a=(r-1)/2$. Also $B\bmod r=\Phi_{M/r}(z^2)^a$ and $C_0$ reduces to an even polynomial since $s$ is even. Consequently (14) descends to the variable $z^2$ with degree $d'=d/2$ for the new $B$. The descended $f$ is still an $a$-th power over the algebraic closure since $f(0)\ne0\bmod r$ by $f(Z)=Qx$ and $Z\equiv0$ above $r$. The same repeated-root estimate applies with squarefree inner polynomial $\Phi_{M/r}$, giving $L\le(a+1)d'/(a-1)\le3d/2<2M$.

For precision, the repeated-root bound just used depends on the multiplicity $a$ through exactly the branch count and the contact estimate. With $d$ denoting the degree before substitution in the applicable variable, put $d_0=d/a$. The product of the factors not dividing the Euler derivative has degree $g\ge d-d_0$ in either variable by the distinct slopes at the $d_0$ roots. The resultant inequality at the end of that proof reads
$$
   d_0g+(a-1)(Lg-d)/a\le (2d_0+\deg C_0)g .
$$
It gives the asserted bound since $\deg C_0\le d-1$. These steps use $a\ne0$ in the field for the distinct slopes and do not require $a$ to equal the characteristic minus one. This finishes the exclusion of a shared prime and proves the conditional corollary. $\square$

**Scope.** The first alternative $Q=1$ remains open. So do the surviving finite choices in the second alternative, since (2) does not explicitly bound them or eliminate the growing prime parameter. Section 9 below shows that every other supplier must in fact use the shifted label in this arithmetic setting.


## 8. Reproducible checks

Run `node verify.mjs` with the [checker](source/SplitOrders-source/verify.mjs). It uses the fixed-point estimates of [FiniteOrders, Section 8](FiniteOrders.md#8-checks-and-references) and $\pi>3.14$ to bound the second entry in the maximum defining $c$ by $0.70$. Also $\log 2<0.70$ by the exponential series. The following counts are from Node.

* For seven signed grids with $r=5,13,17,29$, invert the candidate squared Fourier coefficients in (3) on the grid of size $2m$ and compare with direct counts of pair differences. All 2,066 comparisons agree. These checks use integers with $2m\le770$.
* Construct the signed polynomials from their Newton sums with arbitrary-precision integers and a formal $\sqrt r$. Check 14 substitution identities from Section 6 and 16 failures of (15), using both signs of $\rho$ and of the argument where applicable.
* Check the conditional grid sizes in (6) by enumerating all 144 ordered denominator patterns supported at 3 and 5 in which every occurring prime appears at least twice.

These are checks on individual identities and estimates. They do not formally verify the analysis or any path hypothesis.

## 9. Ruling out the unshifted case without an order cutoff

There is an extra constraint from the original arithmetic. It eliminates the exceptional base in [SplitUnits](SplitUnits.md), regardless of the auxiliary order. The counting argument is related to the fixed-prime bounds in [QuarterGap](QuarterGap.md).

**Elementary lemma.** Let $N$ be odd with $4\nmid\sigma(N)$, put $D_N=N/\gcd(N,\sigma(N))$ and let $q$ be the largest prime of $N$. Suppose $r\mid N$ is a prime with $r-1$ a power of two. Then
$$
                  r^{a_r}\le D_N\tau(N)(q+1),                          \tag{16}
$$
where $a_p=v_p(N)$ and $\tau(N)$ counts divisors. If in addition $r$ supplies $q$, then for every divisor $j>1$ of $n_r=a_r+1$,
$$
                         q^{1/j}<2rD_N\tau(N).                         \tag{17}
$$

**Proof.** There is at most one prime $E$ with odd exponent and then $n_E\equiv2\bmod4$, by the hypothesis on $\sigma(N)$. For $p\ne r$ with $r\mid\sigma(p^{a_p})$, the order of $p$ modulo $r$ divides $n_p$ and is a power of two. For ordinary primes it must be one. When the order is one, the lifting formula for odd $r$ gives $v_r(\sigma(p^{a_p}))=v_r(n_p)$. The only remaining possibility is order two at $E$, where the valuation is $v_r(E+1)+v_r(n_E)$ by applying the same formula to $E^2$. The row of $r$ never contributes to $r$. Thus the $r$-part of $\sigma(N)$ is at most $\tau(N)(q+1)$ since $\tau(N)=\prod n_p$. Multiplication by $D_N$ covers any deficit, proving (16).

For $j$ as stated put $Y=r^{n_r/j}$. The prime $q$ divides
$$
               r^{n_r}-1=(Y-1)(1+Y+\cdots+Y^{j-1}).
$$
Thus $q+1\le2Y^{j-1}$, by the geometric series bound and $Y\ge3$, and $q<Y^j$. By (16),
$$
                   Y^j\le rD_N\tau(N)(q+1)\le2rD_N\tau(N)Y^{j-1}.
$$
This proves (17). $\square$

**Consequence under the path assumptions.** In the setup of SplitUnits we have $q\ge N^\epsilon$ for fixed $\epsilon>0$, $\log D_N=o(\log N)$ and $\log r=o(\log N)$ since $n_r\to\infty$. Also $\log\tau(N)=o(\log N)$ by the elementary divisor bound. For instance, for any fixed $\eta>0$, $a+1\le2^a\le p^{\eta a}$ at primes $p\ge2^{1/\eta}$, while the remaining finitely many primes cost $O_\eta(\log\log N)$ on the log scale. Equation (17) precludes any bounded divisor $j>1$ of $n_r$ when $r-1$ is a power of two.

In particular an unshifted split label would force $r=5$ by SplitUnits and $5\mid m\mid e\mid g\mid n_r$ by the split construction. Taking $j=5$ would give $q^{1/5}<10D_N\tau(N)=N^{o(1)}$, a contradiction. **Every other supplier in the split case therefore has the shifted label.** This argument supersedes the finite cutoff in Section 6 of SplitUnits for the arithmetic application. It does not prove the abstract polynomial tests at five impossible without the original divisor sums.

Combining the two cases, under the frame and path inputs, for each fixed $\epsilon>0$ one can adjust the constants of [BoundedBase, Theorem 1](BoundedBase.md#1-conditional-theorem) so that whenever $r$ has $n_r>K_*$ and supplies the largest prime $q\ge N^\epsilon$ with $a_q>1$, every other supplier $x$ satisfies
$$
                        0<q-x<q^{1-\gamma}
$$
for some $\gamma=\gamma(\epsilon)>0$. Neither case permits a base $r$ with $r-1$ a power of two. Indeed the common $e>1$ of OrderTransfer divides $n_r$ and is bounded on the filter, so (17) applies also in the nonsplit case. For the gap, run the countersequence proof with $\gamma\to0$. In the nonsplit construction use [UnitValues, Section 5](UnitValues.md#5-conditional-application-to-the-largest-prime). In the split construction (12) gives $q\asymp Z^t$ and $q-x=O(Z^{t-1})$ with fixed data on that filter. There are only boundedly many other suppliers as $a_q\le1/\epsilon$. Thus neither construction can violate the gap along the countersequence.

The surviving split possibilities now consist of the two alternatives of Section 6, with $r\ge13$. For $Q>1$ the fixed parameters range over finite sets in both constructions by this theorem and FiniteOrders. For $Q=1$ the nonsplit case was excluded in [UnitCofactor](UnitCofactor.md), while the shifted split case is still open. None of this handles all possible sizes of the largest prime or all possible exponents.

**Additional check.** The same checker forms divisor sums directly for odd $3\le N\le150001$ with $4\nmid\sigma(N)$. It checked (16) on 2,070 prime rows and (17) on 16 eligible lengths, using integer powers. These small examples test the elementary inequalities alone.
