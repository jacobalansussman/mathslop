# A single remaining scale for the signed cyclotomic shift

**Jacob Sussman** · AI-assisted proof draft for review

We adapt the explicit bound of [NoOrdinaryShift](NoOrdinaryShift.md) to the signed grids of [SplitOrders](SplitOrders.md). The fourth moment loses a factor at the character prime on the low side of the integral. On the high side we avoid that loss by separating the even and odd frequencies. This distinction gives a bound that eliminates every odd powering above one in the conditional arithmetic application.

## 1. Statement

Let $m=rn$ be odd and squarefree, where $r\equiv1\bmod4$ is a prime at least 13. Write $\chi$ for the Legendre symbol at $r$, and $\xi=\exp(2\pi i/m)$. For signs $\rho,\rho'$ set
$$
 A(z)=A_{m,\rho}(z)=\prod_{a\in(\mathbb Z/m)^\times}(z-\rho\chi(a)\xi^a),
 \qquad t=\varphi(m),\quad R=z^k\bmod A,\quad t\le k<2m .
$$
Put $L=\deg R$, $J=t-L$, $K=t/J$, $P$ the largest prime factor of $m$, $B=\log P$, $\Lambda=m/t$. Use $M$ for the maximum of 2 and the moduli of the roots of $R$.

**Theorem.** For real $S\ge r^{3/2}$ set $Q=A_{m,\rho'}(S)$. No sign $\sigma$ gives both
$$
       A(y)/Q+\sigma R(y)>0\quad(y>1),\qquad
       \sigma R(y)<0\quad\text{for all sufficiently large }y.         \tag{1}
$$
This is a polynomial assertion. Section 6 explains the separate hypotheses needed for the application. In particular this theorem does **not** treat $S=\sqrt r$.

## 2. A volume estimate for the signed grid

The coefficients of $A$ in even degrees are integral, those in odd degrees belong to $\sqrt r\,\mathbb Z$, by the quadratic character action on the roots. Indeed Galois sends the signs either to themselves or to their common negatives, and the anti-invariant algebraic integers in the quadratic field are integer multiples of $\sqrt r$. Division gives the corresponding coefficient types for $R$, according to the parity relative to $k$. Its leading coefficient has magnitude at least one. Also $K\ge2$. Otherwise $R(z)z^L R(1/z)-z^L$ vanishes identically by evaluation at the $t$ roots, so $R$ is monomial. Squaring its values at the roots would force $m\mid k-L$ by comparing $a=1,2$. Then $k-L=m$, impossible since the $m$-th powers of the roots vary with $\chi$.

Define
$$
 \Delta_m^2=\prod_{p\mid m}(1-1/p)p^{1/(p-1)},\qquad
 Z_0=\log\Delta_m+\tfrac14\log r+1/(2\mathrm e).
$$
The multiplicative Mahler measure $\mathcal M$ satisfies
$$
                        \log\mathcal M(R)\le K Z_0.                    \tag{2}
$$
To verify the determinant in this estimate, use $A(z)A(-z)=\Phi_m(z^2)$. The squares of the signed roots run through the primitive $m$-th roots bijectively. At such a signed root $\omega$ we have
$$
                 A'(\omega)A(-\omega)=2\omega\Phi_m'(\omega^2).
$$
In the product of $|A(-\omega)|$ over the signed roots the diagonal factors contribute $2^t$. The off-diagonal absolute values are $|1+\xi^{a-b}|$ for equal signs or $|1-\xi^{a-b}|$ for opposite signs.

The absolute product equals its geometric mean over all cyclotomic Galois conjugates since the sign comparisons are invariant under common multiplication by a unit modulo $m$. The plus factors have geometric mean one by $\Phi_d(-1)=1$ for odd $d>1$. For the minus factors only prime order contributes by $\Phi_d(1)$. Such an order must be $r$, as opposite signs require $a\ne b\bmod r$. For each $a$ there are $(r-1)/2$ choices of $b$ agreeing modulo $n$ and opposite at $r$, each giving mean $r^{1/(r-1)}$. Thus the product is $2^t r^{t/2}$.

It follows that $|\operatorname{disc} A|=|\operatorname{disc}\Phi_m|r^{-t/2}$. The normalized evaluation determinant on degrees zero through $t-1$ has magnitude $(\Delta_m r^{1/4})^{-t}$. The volume argument of [CofactorSize, Section 2](CofactorSize.md#2-a-volume-estimate) now gives (2). In detail, apply this matrix to the coefficient columns of $z^iR$ for $0\le i<J$, completed by an orthonormal basis of their orthogonal complement. Gram–Schmidt and Jensen give initial volume at least $\mathcal M(R)^J$, since each residual is $R$ times a monic polynomial. After evaluation the first $J$ columns have norm one. The remaining $L$ squared norms total at most $t$ by the Frobenius norm, so the new volume is at most $(t/L)^{L/2}$. Use $-(L/t)\log(L/t)\le1/\mathrm e$.

For $P\le1100$ direct summation over all odd primes up to 1100 gives $\log\Delta_m<1.98$. For any $P$, [Rosser and Schoenfeld, (3.24)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) and the prime sum in [NoOrdinaryShift, Section 7](NoOrdinaryShift.md#7-constants-and-checks) give
$$
        \log\Delta_m\le\tfrac12\sum_{p\mid m}\frac{\log p}{p-1}
                      \le(B+0.445)/2,\qquad Z_0\le0.75B+0.41.          \tag{3}
$$
The power sums at both signs are at most $\sqrt r\,j$ in magnitude at index $j\ge1$ by the calculation in Section 3. Hence for $y>1$ and either sign,
$$
                  |\log A_{m,\rho}(y)-t\log y|\le\sqrt r/(y-1).        \tag{4}
$$
If $P\le1100$ or $r=P$, put $Z=2.25+(\log r)/4$ in the former case and $Z=0.75B+0.41$ in the latter when $P>1100$. We have $M\le\exp(KZ)$ by (2) and $K\ge2$. At $y=2\exp(KZ)$ we have $|R(y)|\ge(y/2)^L$. The sign (1) and (4) imply
$$
       \log S< Z+\log2+\frac{\sqrt r}{t}
                           \left(\frac1{S-1}+\frac1{y-1}\right)
                    <Z+\log2+0.01<1.5\log r .
$$
Here $t\ge12$, $S\ge r^{3/2}$, $y\ge 2e^{4.5}\sqrt r$. This contradiction covers these cases.

We are left with $P>1100$, $r<P$. When $K<P-1$, [SplitOrders, Section 5](SplitOrders.md#5-interpolation-and-minimax) gives, for roots $\beta$ of $R$ of modulus above one,
$$
       \frac{\log|\beta|}K\le
          \frac{\log(\varphi(m/P))/2+1/(2\mathrm e)}{P-1}<1.
$$
Indeed $J>d=\varphi(m/P)$ forces $R(\omega z)=\omega^kR(z)$ for primitive $\omega$ of order $P$, since the difference vanishes at $t-d>L$ common nodes. Then $R=z^a R_0(z^P)$ with $a=k\bmod P$, $\deg R_0<d$. On the smaller signed grid $R_0$ again has modulus one. Since $J\le P(d-\deg R_0)$, the same volume proof with discriminant at least one gives the claimed bound by $|\beta|^P\le\mathcal M(R_0)$. The discriminant is an integer because conjugation negates the variable. For the numerical inequality use $\log d\le\sum_{p\le P}\log p\le P(1+1/(2B))$ by Rosser and Schoenfeld (3.15).

## 3. The variance and fourth moment

Now assume $K\ge P-1$, $P>1100$, $r<P$. Use the notation of [NoOrdinaryShift, Sections 2–5](NoOrdinaryShift.md#2-smoothing-the-reduced-residues), taking $\mu$ to be the counting measure of the signed nodes and $g_s=P_s*\mu-t$. The two estimates reused from NoOrdinaryShift, (4) and (10) there, need no lower bound on the number of prime factors. Their proofs only require an odd squarefree modulus, its largest prime $P>500$, the respective scale conditions, and for (10) a real parameter $K\ge P-1$. The factor count in that paper was used to return from a root bound to (1), which we do separately in Section 5 here.

Write $F(x)=2x/(e^{2x}-1)$. For even $j$ the Fourier coefficient is $c_m(j)$, a Ramanujan sum. For odd $j$ it vanishes for $r\mid j$ and has magnitude $\sqrt r\,|c_n(j)|$ otherwise by separating the additive characters at $r$ and $n$ and using the quadratic Gauss sum. These formulas also give the power sum bound used in (4), since $|c_m(j)|\le(m,j)$.

For the random divisor $D$ of $n$ omitting primes independently with probabilities $1/(p-1)$, [SplitOrders, Section 2](SplitOrders.md#2-exact-variance-for-the-signed-points) gives
$$
 \frac st\|g_s\|_2^2=\mathbb E\left[
    F(rx)+\frac r{r-1}(F(x)-F(rx))-\frac12(F(2x)-F(2rx))
                  \right]_{x=Ds}.                                  \tag{5}
$$
We use $s_1=e^{30}K^2/t$ and the two lower endpoints
$$
 s_0=\max(e^{-20}K^2/(r^2 t),\, e^{-2.5}P/(2m)),\qquad
 s_*=\max(e^{-20}K^2/t,\,e^{-2.5}P/(2m)).
$$
Thus $s_*/s_0\le r^2$. Write $C=4.9,6.1,6.6$ in the ranges $7\le B<10$, $10\le B<15$, $15\le B$ respectively. Then
$$
 \frac1t\int_{s_0}^{s_1}\|g_s\|_2^2ds
              \le C +\tfrac{31}{12}\log r+\tfrac12\log2.               \tag{6}
$$
Indeed the first term of (5) on $[s_*,s_1]$, integrated against $ds/s$, costs at most $C$ by [NoOrdinaryShift, (10)](NoOrdinaryShift.md#4-the-variance-integral), as the coupled divisor of $m$ is either $D$ or $rD$ and $F$ is decreasing. Its remaining integral costs at most $2\log r$. For $G(x)=F(x)-F(rx)$ we have $0\le G\le1$ and $\int_0^\infty G(x)dx/x=\log r$ by cancelling overlapping intervals. The integral of $G(x)-G(2x)$ on any positive interval with measure $dx/x$ is at most $\log2$ by the same cancellation. Use $r/(r-1)-1/2\le7/12$.

For $A_0=300000$ put $c_1=0.04$ for $B<15$ and $c_1=0.01$ otherwise. Two different fourth moment bounds will be used:
$$
 \begin{aligned}
  \|g_s\|_4^4&\le r^2 A_0(t/s)^2       &&(ms\ge c_1P),\\
  \|g_s\|_4^4&\le 16 A_0(t/s)^2        &&(s\ge s_1).                  \tag{7}
 \end{aligned}
$$
For the first bound use $|\widehat\mu(j)|\le\sqrt r\,|c_m(j)|$ and the fact that the proof of [NoOrdinaryShift, (4)](NoOrdinaryShift.md#3-counting-four-fractions) bounds the entire absolute sum of the nonzero-frequency products. For the second, apply that same estimate separately to the even and odd parts. For even frequencies the factor $\sqrt r$ disappears. For odd frequencies use modulus $n$, which still has largest prime factor $P$ and $ns\ge\Lambda e^{30}K^2/r\ge c_1P$. Compared with $A_0(t/s)^2$, the extra factor is $r^2\varphi(n)^2/t^2=(r/(r-1))^2$. To keep the stated constant 16, note that the even-frequency bound improves by a factor of four by writing $j=2i$, $c_m(2i)=c_m(i)$ and using parameter $2s$. Thus by the triangle inequality the total fourth root multiplier is at most $1/\sqrt2+\sqrt{13/12}<2$.

## 4. Interpolating on the signed nodes

Take $b=1/(2m)$ and use $I,h,v_s$ of [NoOrdinaryShift, Section 5](NoOrdinaryShift.md#5-a-bound-for-every-test-measure) with our signed $\mu$. The Fourier and energy identities there are unchanged. We claim for every probability measure in that estimate that
$$
 \frac{I-0.995Jh}{K}\le
      \frac{C+(31/12)\log r+(\log2)/2}{3.92}
                  + 4.35c_1 +0.194+0.002 .                         \tag{8}
$$
Here are the changes to the calculation, including the effects at the endpoints.

* Complete the square over $[s_0,s_1]$ as before with $0.98J$. Equation (6) gives the first term.
* If the second term in the maximum defining $s_0$ realizes it, use the grid of $2m$ points containing the signed nodes to bound $g_{s+b}\le2m\coth(1/2)$. The lower interval then costs at most $e^{-2.5}(P/K)\coth(1/2)<0.18$, covered by $4.35c_1+0.194$. Otherwise use this grid bound only up to $ms=c_1P$, costing at most $4.35c_1$. On the rest of the lower interval use the first bound in (7). In the variable $x=ts/K^2$ the upper endpoint is $e^{-20}/r^2$, exactly cancelling the $r^2$ in the fourth moment bound after integration. The resulting upper bound is $3c_0(4A_0 e^{-20})^{1/3}<0.194$ with $c_0=1.5/(32\cdot0.98)^{1/3}$.
* On the upper interval use the second bound in (7). After reserving $0.015Jh$ and maximizing the resulting expression in $ht/K^2$, the normalized cost is at most
$$
       \frac{4c_0^3(4/\pi)^2\,16A_0e^{-30}}{0.015^2}<0.002 .
$$

Use the minimax and barycenter argument of [NoOrdinaryShift, Section 6](NoOrdinaryShift.md#6-from-potentials-to-polynomial-interpolation) with $(1-z^{2m})/A$ in place of $(1-z^m)/A$ there.
The leading coefficient of $R$ has magnitude at least one. At a node $\omega$ the complementary polynomial has magnitude $2m/|A'(\omega)|$. The radial comparison costs $\exp(2mb)=\mathrm e$ as before, and the barycenter interval length divided by $b$ is at most $400\Lambda K$. Hence $(\log M)/K$ is at most the right side of (8) plus
$$
               (36+2\log(1+16000\Lambda K))/K .
$$
With $\Lambda\le0.91B$, $K\ge e^B-1$, bound this term by $(36+2\log(16000B)+2B)/(e^B-1)$, decreasing in $B\ge7$. The three ranges give bounds below $3.47,3.71,3.71$ respectively when $\log r$ in (8) is set to $\log13$. Since the coefficient of $\log r$ is below $1.5$, we obtain
$$
                     \log M\le K(1.5\log r-0.06).                    \tag{9}
$$
This also holds in the rotation case of Section 2.

## 5. Returning to the signs

It remains to check that the real-value test is effective even for the smallest degrees with $P>1100$ and $r<P$. Put $M_*=\exp(K(1.5\log r-0.06))$, $y=(1+1/t)M_*$. Since $K\ge2$, $M_*>1900$. In the product for $|R(y)|/y^L$ each root of modulus at most $\sqrt{M_*}$ costs at most $-\log(1-1/\sqrt{M_*})<0.024$ in log loss. The number of remaining roots is bounded by (2) and (3) by
$$
         \frac{2\log\mathcal M(R)}{\log M_*}
          \le \frac{2(0.75B+0.41)}{1.5\log r-0.06}<0.5B .
$$
Each of these costs at most $\log(t+1)$ by (9). Applying (1) at $y$ and using (4) gives
$$
   \log S<1.5\log r-0.06+
     \frac1t+0.024+\frac{B\log(t+1)}{2t}+
        \frac{\sqrt r}{t}\left(\frac1{S-1}+\frac1{y-1}\right).
$$
But $t\ge P-1$, so $B\log(t+1)/(2t)\le B^2/(2(e^B-1))<0.023$ by $B\ge7$. Also $1/t<0.001$ and the last term is below $0.001$ by $S\ge r^{3/2}$ and $y\ge e^{-0.12}r^3$. This contradicts $S\ge r^{3/2}$ and proves the theorem. $\square$

## 6. The remaining arithmetic form

Assume the same inputs as [NoOrdinaryShift, Section 8](NoOrdinaryShift.md#8-conditional-application-to-odd-perfect-numbers), including the rational logarithmic frame hypothesis [(F)](Jets.md#2-the-exact-height-input) and all preceding path and polynomial reductions. Write $n_p=v_p(N)+1$ at each prime dividing $N$.

**Conditional corollary.** For every fixed $\epsilon>0$ there are cutoffs $K_*,N_0,\delta>0$ such that the following holds. Let $N>N_0$ be odd with $4\nmid\sigma(N)$ and $N/\gcd(N,\sigma(N))<N^\delta$. Let $q$ be its largest prime divisor, $q\ge N^\epsilon$, with $v_q(N)>1$. Suppose $r\mid N$, $q\mid\sigma(r^{v_r(N)})$ and $n_r>K_*$. Then, with the bounded parameters of [SplitOne, Section 7](SplitOne.md#7-uniform-bounds-for-both-constructions), we have
$$
 n_r=gp,\quad p\text{ prime},\ p\nmid g,\quad
 e=\operatorname{ord}_q(r^p)=m,\quad
 q=A_{mp,\rho}(\sqrt r),\quad Q=A_{m,\rho\chi(p)}(\sqrt r)>1 .
$$
Here $m$ is squarefree and odd, $r\mid m\mid g$, $r\ge13$ and $r\equiv1\bmod4$. In particular $\operatorname{ord}_q r=mp$ after making the cutoffs stricter.

**Proof.** In the countersequence argument of SplitOne the nonsplit case is excluded by NoOrdinaryShift. In the signed case [SplitOrders, Section 6](SplitOrders.md#6-conditional-application-to-shifted-labels) and SplitOne give $n_r=gap$ with $p$ a growing prime outside $ga$, $a$ odd, $e=mD$ odd, and precisely (1) with $S=r^{aD/2}$, since the other supplier is shifted. The theorem requires $aD<3$. Thus $a=D=1$. The order of $r$ modulo $q$ now divides $mp$, and its quotient by its gcd with $p$ equals $m$. Order $m$ is impossible since $r,m$ are bounded along the countersequence and $q\to\infty$. This proves the claimed refinement. $\square$

The bound for $g$ here may depend on $\epsilon$. No absolute bound on $g$ is claimed. No independent verification of the [external height input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) or the full conditional chain is claimed. The argument gives no contradiction for $S=\sqrt r$, and it does not cover small largest primes relative to $N$, exponent one at the largest prime, or bounded supplier lengths.

## 7. Reproducible checks

The [checker](source/SignedScale-source/verify.mjs) runs with `node verify.mjs`. It uses integer bounds with outward rounding as in the earlier [numerical checks](NoOrdinaryShift.md#7-constants-and-checks). The bounds at the three range endpoints in Section 4, rounded up, were 3.465607, 3.708502 and 3.702450. The log volume term $\log\Delta_m$ for the product of the odd primes through 1100 was below 1.970473.

For odd squarefree $m\le231$, both signs and the indicated character primes, the script also checks the resultant and discriminant identities modulo a prime congruent to one modulo $2m$. These 84 grids include 21,144 checks of the squared power sums through index $2m$. They are finite tests. They do not verify the general estimates or the conditional deductions.
