# A quarter bound for the power of 3 and a four-step return

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The proposed bound

Let $N$ be odd perfect, write $H=\log N$, and let $f$ be a fixed odd prime with $f-1$ a power of two. Examples include $3,5,17,257$ and $65537$. Put $a=v_f(N)$, $A=f^a$, and $W=\log A$. We obtain

$$
                   A^4\le 64 f^2\,\tau(N)^4 N,                      \tag{1}
$$

where $\tau(N)$ counts the positive divisors of $N$. In particular $W/H\le1/4+o(1)$ along any hypothetical sequence with $N\to\infty$. The finite inequality also allows $f$ to vary. We give a stronger local bound in the proof.

The walk considered here selects one of the copies of the current prime uniformly and moves to the prime power whose divisor sum supplied that copy. Let $\pi$ denote its stationary probability. For fixed $f$ **with $a\to\infty$**,

$$
         \pi_f\le W/H+o(1),\qquad \liminf \mathbb E_f\tau_f^+\ge4,    \tag{2}
$$

where $\tau_f^+$ is the first positive return time. If $W/H\to1/4$, the probability of first returning in exactly four steps tends to one. A thin set of long excursions could still affect the mean. In that limiting case the [middle step](Intermediate.md) spreads over components whose exponents escape every fixed bound, with no single component retaining a positive share.

For $f=3$, compare [Scales, Proposition 12 and Theorem 7](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/05-Harmonic/Scales.pdf). The earlier finite estimate gives the exponent $1/3$ asymptotically. Its separate strict $1/5$ result assumes a height conjecture. The calculation here uses neither that hypothesis nor a radical conjecture. These are necessary conditions. We make no priority claim.

## 2. Following the supplier twice

Write $N=\prod_i i^{a_i}$ over its prime divisors and $s_i=G_{a_i+1}(i)$, where $G_n(x)=1+x+\dots+x^{n-1}$. Put $m_{ij}=v_j(s_i)$. The equation $\prod s_i=2N$ implies $\sum_i m_{ij}=a_j$. There is exactly one prime $E$ with odd exponent $\alpha$, and $\alpha\equiv E\equiv1\bmod4$ since the total valuation at two is one. Call every other prime ordinary. The abundancy $I(D)=\sigma(D)/D$ is at most two for divisors $D$ of $N$, strictly less for proper divisors, by multiplicativity and strict increase on each prime power.

Set $k=v_f(E+1)$, $F=f^k$, $t=a-k$, $T=f^t$. We have

$$
                         F\mid A,\qquad T\mid \tau(N).               \tag{3}
$$

Indeed $E+1\mid s_E$. An ordinary source $i\ne f$ can supply $f$ only for $i\equiv1\bmod f$, as its order divides both $a_i+1$ and $f-1$. Its contribution is then $v_f(a_i+1)$ by lifting the exponent. The Euler source has length $\alpha+1$ with exactly one factor of two. The possible orders are one and two, giving at most $v_f(\alpha+1)+k$ by the same calculation, also valid as an upper bound for $E=f$. The source $f$ contributes nothing. This proves (3). Also $\log\tau(N)=o(H)$ elementarily. For every $\epsilon>0$, $b+1\le 2^b\le p^{\epsilon b}$ for all sufficiently large primes, and for each remaining prime the ratios $(b+1)p^{-\epsilon b}$ are bounded.

When $k=0$ the claim follows at once. Otherwise $E\ne f$, $C=(E+1)/F$ is even and $E\ge 2F-1\ge F$. If $\alpha\ge5$, then $N\ge A F^5\ge A^4/T^4$. In the remaining case $\alpha=1$ there is exactly one supplier $p$ of $E$, with even exponent $b=a_p$. Write

$$
                  G_{b+1}(p)=mE,\qquad E+1=CF.
$$

If $p=f$, reduction modulo $F$ gives $m\equiv-(F-1)/(f-1)\pmod F$, hence $m>F/2$. As $mE<2A$, we have $F<4T$. The odd integer $mE=s_f$ divides $N/A$, since it is coprime to $f$. Thus $N>A^2$ and $A^2<16T^4$, sufficient for (1).

## 3. Limiting the short return

Assume $p\ne f$, and put $P=p^b$, $D=N/(AEP)$, $B=fT$, $g=f^{v_f(m)}$. The powers of $p$ supplied by $f$ and $E$ are

$$
                J=p^\ell=p^{v_p(s_f)},\qquad Q=p^{v_p(E+1)}.
$$

Then $g\mid T$, $Q\mid C$ and $JQ\mid P$ by the exact demands at $f,p$. The useful estimate is

$$
                  Jg\le4 B(C+B)m\le 8 B^2P/F.                      \tag{4}
$$

This limits the shortcut $f\to p\to E\to f$ in the delivery direction. The first and last deliveries need to be considered together.

To prove it, note that $f^{a+1}\equiv1\bmod J$ and

$$
            Cm f^{a+1}= B(G_{b+1}(p)+m).
$$

Since $\ell\le b$, multiplication by $p-1$ gives
$$
              J\mid Z=(p-1)(C-B)m+B .
$$
Also $g\mid Z$, and $Z$ is odd, hence nonzero. For $p\le3B$, we obtain $Jg\le |Z|\le 4B(C+B)m$. For $p>3B$ and $\ell\ge1$, use the original congruence before multiplication,

$$
                J\mid Y=(C-B)m-BG_\ell(p).
$$

Here $Y\ne0$, since $v_f(Cm)=v_f(g)\le t$ while $v_f(B)=t+1$. The last term has size $B(J-1)/(p-1)<J/2$. Therefore $J\le2(C+B)m$, enough since $g\le T$. For $\ell=0$ the same size bound is immediate. Finally $C+B\le CB$ and $P>(2/3)mE>mCF/2$, as $E\ge5$. This proves (4).

The supplies still required from $D$ obey
$$
              \frac{P}{JQ}\frac{T}{g}\ \mid\ \sigma(D).
$$
As $2D\ge\sigma(D)$, $E/C\ge F/2$, and $FT=A$, we get

$$
 N\ \ge\ \frac{A^2P^2}{4Jg}
 \ \ge\ \frac{A^3P}{32 f^2 T^3}
 \ \ge\ \frac{A^4}{64 f^2 T^4}.                                    \tag{5}
$$

For the last step use $P>F/2$. This proves (1), including $f$ absent. For $f=3$ one can also see that $b\ge4$ in this branch, since $E\equiv2\bmod3$ and primes other than 3 dividing $G_3(p)$ are $1\bmod3$.

## 4. Relating ordinary size and stationary probability

Write $h_i=a_i\log i$, $b_i=\log I(i^{a_i})$, and $L=\log2$. Let $P_{ij}=m_{ji}/a_i$ denote the transition probabilities, distinguished by subscripts from $P=p^b$. They form an irreducible finite chain. Otherwise there is a nonempty proper supplier-closed set, whose product of components divides its own divisor sum and has abundancy strictly between one and two.

Set $M_{ij}=h_iP_{ij}$ and $r_i=\pi_i/h_i$. The row sums of $M$ are $h_i$, the column sums $h_i+b_i-L{\bf1}_{i=E}$. Since $h_jr_j=\sum_i M_{ij}r_i$, the minimum density is attained only at $E$ and $r_E\le1/H$.

For a source $j$ and any group of its recipients $U$, there is a useful uniform estimate

$$
 \left|\sum_{i\in U}\pi_i P_{ij}
       -r_j\sum_{i\in U}m_{ji}\log i\right|\le Lr_j.                 \tag{6}
$$

In fact for $S=\{i:r_i>u\}$ with $u\ge r_E$, stationarity across the cut gives
$$
 \sum_{i\in S,\,j\notin S} M_{ij}(r_i-u)
 +\sum_{i\notin S,\,j\in S} M_{ij}(u-r_i)
 =u\sum_{i\in S} b_i\le uL.
$$
Use $u=r_j$ for the positive deviations into $j$ and let $u$ increase to $r_j$ from below for the negative ones. When $j=E$ there are no negative ones. This proves (6). Thus the total absolute error summed over individual recipients is at most $2Lr_j$.

For any ordinary supplier $j$ of $f$, the stationary flow from $f$ to $j$ is at most
$$
                 \pi_j\,\frac{\log(a_j+1)+L}{a_j\log j}
$$
by (6) and Section 2. The coefficient tends uniformly to zero as $h_j\to\infty$. Summing over $h_j>R$ gives at most the supremum of these coefficients. For fixed $R$, the finitely many possibilities with $h_j\le R$ supply only $O_R(1)$ copies in total, so their flow is $O_R(1/a)$. First let $a\to\infty$ and then $R\to\infty$. The flow to $E$ is at most $r_E(W+L)$ by (6), even if $f=E$ where that flow is zero. Hence (2) follows from (1) and the mean return identity $\mathbb E_f\tau_f^+=1/\pi_f$. For the identity, the expected occupation counts from $f$ up to but excluding its first return give a finite invariant measure with mass one at $f$. Normalize by the expected length of this excursion.

More generally, along any sequence with $a\to\infty$ and $\pi_f$ bounded away from zero, the first step from $f$ goes to $E$ with probability tending to one. Thus concentration of stationary probability forces concentration of the actual suppliers.

## 5. A quantitative four-step test

Consider a sequence for fixed $f$ with $\liminf W/H>1/5$. Throughout this section $N\to\infty$. By (3), $k>0$ eventually. The branches $\alpha\ge5$ and $p=f$ from Section 2 are impossible eventually. Put
$$
 z=\log E,\quad X=\log P,\quad R=\log D,\quad
 d_q=m_{qp}\log p,\quad e_q=m_{fq}\log q\quad(q\mid D).
$$
For the last two variables $q$ ranges over prime divisors. By (3)–(5),

$$
 \begin{aligned}
 z&\ge W-o(H),&X&\ge z-O(1),& H&\ge3W+X-o(H),\\
 \log J&\le X-W+o(H),& \log Q&\le z-W+o(H),& R&=H-W-z-X .
 \end{aligned}
$$

The first two steps $f,E,p$ occur with probability $k/a=1-o(1)$. The probability from $p$ of two further steps through $D$ to $f$ is exactly
$$
               \frac1X\sum_{q\mid D}d_q\,\frac{e_q}{h_q}.
$$
We have $\sum d_q=X-\log J-\log Q$ by the demand at $p$. Also $\sum e_q=W+b_f-\log J$ since $s_f$ is odd, coprime to $f$, and does not supply $E$. Each $0\le e_q\le h_q$ and $d_q\le h_q+b_q$. Hence
$$
 \begin{aligned}
 \sum_{q\mid D} d_q\,\frac{e_q}{h_q}
 &\ge X-\log J-\log Q-\sum_{q\mid D}(h_q-e_q)-L\\
 &\ge X+W-R-2\log J-\log Q-L\\
 &\ge 5W-H-o(H).
 \end{aligned}
$$

This gives the explicit asymptotic tests

$$
 \Pr_f(\tau_f^+=4)\ \ge\ \frac{5W-H}{H-3W}-o(1),
 \qquad
 \Pr_f(\tau_f^+\le 4)\ \ge\ \frac{4W+X-H}{X}-o(1).               \tag{7}
$$

For the first use $X\le H-3W+o(H)$. For the second also count the disjoint route $f,E,p,f$ with probability $(k/a)(\log J)/X$, saving one $\log J$ in the calculation. In particular $W/H\to1/4$ forces a four-step first return with probability tending to one.

The first estimate has an inverse form. An upper bound $u+o(1)$ for the probability of a four-step first return, $0\le u\le1$, would give
$$
                       \limsup W/H\le (1+u)/(5+3u).
$$
This follows on any subsequence with limiting ratio above $1/5$, and below that threshold the bound already holds. For example an upper bound of $1/2$ would give $3/13$.

## 6. Which suppliers can approach the bound?

**The prime $p$ must grow already above one fifth.** Suppose instead that $p$ is fixed along a subsequence in Section 5. Then $\log J=o(H)$ by lifting the exponent at the fixed order of $f$ modulo $p$. For $q\mid D$, put $c=a_q$. The $p$-part of $G_{c+1}(q)$ divides the $p$-part of $(q^{p-1}-1)(c+1)$, by lifting at the order of $q$ modulo $p$ when this order divides $c+1$, and trivially otherwise.

Apply [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/abs/1708.08290) to the separable polynomial $x^{p-1}-1$ and the fixed set $\{p\}$. Given $\epsilon>0$, the log of that polynomial's $p$-part is at most $(1+\epsilon)\log q+O_{p,\epsilon}(1)$. Summing costs $\log\tau(N)=o(H)$ for the lengths and $o(H)$ for the constants since $2^{\omega(N)}\le\tau(N)$. Each $c\ge2$. Letting $\epsilon$ decrease gives $\sum d_q\le R/2+o(H)$. Thus
$$
 X\le z-W+R/2+o(H),\qquad H\ge3W+3X-z-o(H)\ge5W-o(H),
$$
a contradiction. This fixed-prime estimate is the sole use here of the cited approximation theorem. It is not needed for (1), (2) or (7).

**At one quarter the number of intermediate suppliers diverges.** Suppose $W/H\to1/4$. Then $z,X,R=W+o(H)$, and $\log J,\log Q=o(H)$. Consequently
$$
 \sum_{q\mid D}(h_q-e_q)=o(H),\qquad
 \sum_{q\mid D}(h_q+b_q-d_q)=o(H).                                 \tag{8}
$$
Thus most logarithmic mass in $D$ is both supplied by $f$ and delivering to $p$. In fact no fixed number of components of $D$ can account for all but $o(H)$ of its mass.

To see this, suppose a bounded collection does. Pass to a subsequence fixing its cardinality and the limits of each $h_q/H$ and $(\log q)/H$. Move every component of zero limiting share to the residual divisor $D_0$, still with $\log D_0=o(H)$. Include $A,E,P$ among the selected components, also fixing the corresponding limits. We have finitely many selected powers $r^c$ each with $c\log r\ge\eta H$ for some fixed $\eta>0$. Replace their abundancies as follows.

* If $\log r=o(H)$, use $r/(r-1)$. The error is $r^{-c}/(r-1)$.
* If $(\log r)/H$ has positive limit, use one. The error is at most $1/(r-1)$.

Multiply these rational approximations by the exact $I(D_0)$. The result differs from two by at most $O(\exp(-\delta H))$ for some fixed $\delta>0$, by the finite number of factors. Its denominator is at most $D_0$ times a product of finitely many $r-1$ with $\log r=o(H)$, hence $\exp(o(H))$. Yet its numerator before cancellation is odd, since $E$ was selected and every remaining exponent is even. It cannot equal two. This contradicts the rational gap of at least the reciprocal denominator.

The primes in $D$ both supplied by $f$ and supplying $p$ account for all but $o(H)$ by (8), so their number must tend to infinity, and so must $b$ since they use at least one copy each. This also shows why the return in (7) can be hard to rule out. Its length concentrates while the number of intermediate choices has to grow. No uniform gap below one for this return probability has been proved here.

## 7. A second way to beat the quarter threshold

Specialize to $f=3$. Write $V=\log\operatorname{rad}(s_f)$, the sum of the logs of the distinct primes dividing $s_f$. In Section 5, every prime dividing $s_f$ except possibly $p$ occurs in $D$ with exponent at least two. Also $b\ge4$. Therefore
$$
 R\ge2V-2\log J,\qquad R\ge2V-X/2.
$$
The first estimate uses the fact that the $p$-part is $J$, possibly one. The second uses $\log p=X/b$. Adding one third of the first and two thirds of the second, and applying $\log J\le X-W+o(H)$, yields
$$
 H=W+z+X+R\ \ge\ (8/3)W+2V-o(H).
$$
The first estimate by itself gives $H\ge4W-X+2V-o(H)$. Since $X\le H-3W+o(H)$, we also obtain $2H\ge7W+2V-o(H)$. As $V\le W+O(1)$, both conclusions hold asymptotically below or at $W/H=1/5$ too. Together with (1), they yield

$$
             H\ge \max\{4W,(7/2)W+V,(8/3)W+2V\}-o(H).               \tag{9}
$$

At $W/H\to1/4$ this forces $V\le W/2+o(H)$. The [spacing argument](spacing/README.md) gives a stricter restriction at this endpoint. Write $R_2$ for the sum of $h_q$ over squares in $D$. That argument gives $R_2\le(2/3)R+o(H)$. Since $R=W+o(H)$ and $\log p=o(H)$, we obtain
$$
             V\le\log p+R_2/2+(R-R_2)/4
               \le (5/12)W+o(H).                                    \tag{10}
$$

The [intermediate component argument](Intermediate.md) strengthens (10) to $V=o(H)$ at this endpoint. A uniform lower bound $V\ge\epsilon W$ for any fixed $\epsilon>0$ along these candidates would therefore separate $W/H$ from $1/4$. The hypothetical bound $V\ge W-o(H)$ would give $3/14$ by (9). Neither lower bound for the radical is assumed or established. Ruling out these large powers alone would leave the general existence problem open.

[Exact finite checks and coefficient search](Learning.md) accompany this argument.
