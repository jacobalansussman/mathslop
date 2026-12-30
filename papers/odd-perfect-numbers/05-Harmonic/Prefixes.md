# An upper bound from partial products of abundancy

**Jacob Sussman** · AI-assisted proof draft for review

Write $K=\omega(N)$ for the number of distinct prime divisors of an odd perfect number $N$, and $L=\log N$. All logarithms are natural. We give a conditional bound, with no restriction on the exponents or any matrix rank.

**Theorem.** Assuming ordinary rational $abc$ for every positive error exponent, we have
$$
                      \log N\ll (2.985)^K .                       \tag{1}
$$
In fact along any sequence with $K\to\infty$,
$$
           \limsup L^{1/K}\le 3e^{-1/195}<2.985.              \tag{2}
$$

For comparison [Nielsen](https://mathdept.byu.edu/~pace/BestBound_web.pdf) gives $10^{12} P^2N<2^{4^K}$ unconditionally, where $P$ is the largest prime divisor. Our change in the base comes with extra hypotheses. We have not independently replayed the checks in [Sutherland's report](https://math.mit.edu/~drew/abc/). Only the three-term rational case is used. No explicit multiplicative constant is supplied. The proof gives no upper bound on $K$.

## 1. Two events per prime

For each $p\mid N$ put $a_p=v_p(N)$, $S_p=\sigma(p^{a_p})$, $Y_p=p^{a_p+1}$ and
$$
                       h_p=\log p,\qquad y_p=\log Y_p .
$$
Start at 1 and perform the following multiplications in increasing order of the indicated times.

| Time | Factor | Operation |
|---|---|---|
| $h_p$ | $p/(p-1)$ | Open the row |
| $y_p$ | $1-1/Y_p$ | Complete the row |

The times are distinct by unique factorization. The combined factor is $S_p/p^{a_p}$, so the final product equals two.

At a proper prefix let $I$ be the primes that have opened, $J\subseteq I$ the completed ones, and $s$ the next event time. Write the current product **divided by two** as $R=A/D$ in lowest terms. We always have $A\ne D$. If an open row remains unfinished, it contributes at most $-1$ to the 2-adic valuation of the product, while all completed rows together contribute at most one by $\sigma(N)=2N$. With no unfinished row the product is a proper subproduct of factors strictly above one.

The remaining factors have total absolute log size at most $4Ke^{-s}$, using $|\log(1-u)|\le2u$ for $0\le u\le1/2$. Consequently with $M=\max(A,D)$,
$$
           1\le |A-D|\le M\min(1,4Ke^{-s}).                         \tag{3}
$$
Indeed $1-e^{-|\log R|}\le|\log R|$.

Fix $0<\eta<1/10$. Use ordinary $abc$ in the form
$$
 (1-\eta)\log\max(|u|,|v|,|w|)
 \le \log\operatorname{rad}|uvw|+C_\eta
$$
for primitive nonzero triples of sum zero, with $C_\eta\ge0$. Set
$$
 b=K^2+\log(64K)+C_\eta+1,\qquad
 B=b+\sum_{p\in I} h_p,\qquad
 T=B+\sum_{p\in J}y_p,\qquad
 C=\sum_{p\in J}h_p .
$$
We have $\log M\le\log 2+\sum_{p\in I}h_p+\sum_{p\in J}y_p$, by taking the two event factors separately. Thus (3) gives $s\le T$.

Every odd prime factor of $S_p$ for $p\in J$ belongs to $I$. It divides $N$ and is smaller than $Y_p$. The fraction for a completed row has no $p-1$ in the denominator. Consequently
$$
 \log\operatorname{rad}(AD)\le\log 2+2(B-b)-C .
$$
Apply ordinary $abc$ to $A,-D,D-A$ and bound $\log|D-A|$ by (3). We obtain
$$
                            s\le 2B-C+\eta T .                        \tag{4}
$$
At a completion also apply ordinary $abc$ to $1+(p-1)S_p=Y_p$. The same opening argument includes the odd factors of this $S_p$ already, even just **before** completion. Hence
$$
              (1-\eta)y_p\le B+h_p,\qquad y_p\le 3B .                \tag{5}
$$

## 2. Controlling the total error

Use $Z=B+\sqrt\eta\,T$. At an opening $Z$ increases by $(1+\sqrt\eta)s$ and at a completion by $\sqrt\eta\,y_p$. From (4) and (5) the respective multipliers are at most
$$
                    3+2\sqrt\eta,\qquad 1+3\sqrt\eta .
$$
Indeed $2B+\eta T\le2Z$. Each operation occurs $K$ times and $T$ ends above $L$. Thus
$$
 L\le \frac{1+\sqrt\eta}{\sqrt\eta}\, b\,
           \big((3+2\sqrt\eta)(1+3\sqrt\eta)\big)^K .
$$
Already this implies $\limsup L^{1/K}\le3$ by first fixing $\eta$ and then decreasing it. We next use integer rounding to get a strict inequality.


## 3. Accounting for the shortfall

Choose $\eta\to0$ sufficiently slowly that $\log(b/\sqrt\eta)=o(K)$, possible by using successive fixed values on sufficiently late tails. Track also
$$
              U=B+\sum_{p\in J}(y_p-2h_p).
$$
One has $\log M\le\log 2+U-b$. Indeed the completed factors together have product at most two and denominator dividing $\prod_{p\in J}p^{a_p}$. The remaining opened rows each cost at most their base log. Thus
$$
                     s\le U,\qquad \log|A-D|\le U-s .                 \tag{6}
$$
A completion increases $U$ by at most $(1+o(1))B$ by (5).

Index openings by $i$, using subscripts for the state immediately before each. Let $m_i$ count completions after opening $i$ and before the next, including all remaining completions for the last opening. Set
$$
  \xi_i=2-s_i/Z_i,\qquad E=\sum_i\xi_i,\qquad
  u=\#\{i:m_i=0\}=\sum_i(m_i-1)_+ .
$$
Here $w_+=\max(w,0)$. We used $\sum_i m_i=K$. Also $m_K>0$ and $0\le\xi_i\le2$ by (4). We have $s_i/B_i\ge2-\xi_i$. Whenever $\xi_i\le1$, (4) gives $Z_i\le s_i\le2B_i+\eta T_i$, so $\eta T_i/B_i=o(1)$ and
$$
                 s_i/B_i\le2+o(1),\qquad C_i/B_i\le\xi_i+o(1).      \tag{7}
$$
All small errors below are uniform in the indicated indices.

Define
$$
 x_i=U_i/B_i-1,\quad z_i=(x_i-1.5)_+,\quad
 \alpha_i=1/(3-\xi_i),\quad S=\sum_{i:m_i>0}(1-\alpha_i)z_i .
$$
Take $x_{K+1},z_{K+1}$ at the end. An opening adds the same amount to $U$ and $B$. Together with the completion bound this gives
$$
              x_{i+1}\le\alpha_i x_i+(1+o(1))m_i .
$$
If $m_i>0$ then
$$
       z_{i+1}\le\alpha_i z_i+(m_i-1)+\xi_i/2+o(1)m_i
$$
because $1.5\alpha_i-0.5\le\xi_i/2$. If $m_i=0$ then
$$
 z_i-z_{i+1}\ge\min(z_i,(1-\alpha_i)x_i)
                      \ge1.5-\xi_i-3\xi_{i+1}.
$$
Indeed $s_{i+1}\le U_{i+1}$ forces $x_i\ge(1-\xi_{i+1})_+(3-\xi_i)$. Substitution bounds both arguments of the minimum. Summing and using $z_1=0$, $z_{K+1}\ge0$ gives
$$
                              u/2+S\le4E+o(K).                      \tag{8}
$$
The costs from $\xi_i/2$ at positive $m_i$ and from $\xi_i$ at zero $m_i$ total at most $E$, and the shifted terms cost at most $3E$.

## 4. When the next two gaps each contain one completion

Consider a starting index $1\le i\le K-2$ satisfying
$$
       m_i=m_{i+1}=1,\qquad z_i+\xi_i+2\xi_{i+1}<0.16,\qquad
                    \xi_{i+2}<0.16 .                               \tag{9}
$$
For all sufficiently large $K$ we show there can be **at most one** such index.

Take either $j=i$ or $j=i+1$. Use $X$ for the prime opening at $P=s_j$, and write $Q=s_{j+1}$, $B=B_j$, $\xi=\xi_j$, $\xi'=\xi_{j+1}$. We have $\xi,\xi'<0.16$. By (7),
$$
     (2-\xi)B\le P\le(2+o(1))B,\qquad
     Q-2P\ge(2-3\xi'-o(1))B.                                       \tag{10}
$$
Indeed $Q\ge(2-\xi')(B+P)$. Also $\log K=o(B)$ by the choice of $b$.

Let $Y=Y_p$ be the unique power completing in this gap. We have
$$
             h_p\le C_{j+1}\le(3\xi'+o(1))B<P .
$$
Necessarily $X\mid Y-1$. Otherwise every odd prime dividing $S_p$ had already opened before $X$, so the same argument as in (5) gives
$$
       (1-\eta)\log Y\le B+h_p\le(1+3\xi'+o(1))B<(1-\eta)P,
$$
contradicting the order of events. Write $Y=1+cX$ with $c\ge2$ even. By (5) at completion,
$$
            \log c\le (B+P+h_p)/(1-\eta)-P
                       \le(1+3\xi'+o(1))B .                         \tag{11}
$$

## 5. Two integer roundings

The two events together multiply the reciprocal ratio (two divided by the product) by
$$
       f=\frac{(X-1)(cX+1)}{cX^2}=1-\frac h{cX^2},
                  \qquad h=(c-1)X+1 .
$$
Write the reciprocal ratio immediately after completion as $1+e$. It is the product of all remaining event factors, so $|e|\ll K\exp(-Q)=o(1/X)$ by (10). Since $1/(2X)<1-f<1/X$, the reciprocal ratio immediately before the opening must exceed one. Write it as $D/A=1+d/r$ with $d,r$ coprime positive integers. Here **$r$ is odd**. In fact any prefix product has 2-adic valuation at most one, so its reciprocal multiplied by two has nonnegative valuation at 2.

From $(1+d/r)f=1+e$,
$$
 \frac rd=\frac f{1-f+e}=\frac{cX^2}{h}-1-\Delta,\qquad
  \Delta=\frac{fe}{(1-f)(1-f+e)},\qquad
  |\Delta|\ll X^2|e|\le\exp((-2+3\xi'+o(1))B).
$$
Integer division yields the exact identities
$$
 \begin{aligned}
   d(cX-c)-(c-1)r&=d(X-1)/h+d(c-1)\Delta,\\
    (c-1)^2 r&=dJ_0+dc/h-d(c-1)^2\Delta,\\
       J_0&=cX(c-1)-(c-1)^2-c .
 \end{aligned}                                                       \tag{12}
$$

Use the first gap $j=i$. By (6), $d=|A-D|$ satisfies
$$
           \log d\le U_i-P\le(0.5+z_i+\xi_i)B .
$$
In particular $dc|\Delta|=o(1)$ and $d^3|\Delta|=o(1)$. Indeed by (11) their log upper bounds divided by $B$, up to $o(1)$, are respectively
$$
                -0.5+z_i+\xi_i+6\xi_{i+1},\qquad
                -0.5+3z_i+3\xi_i+3\xi_{i+1}.
$$
Both are below $-0.02$ by (9).

The left side of the first identity in (12) is odd since $c$ is even and $r$ is odd. The right side is positive up to $o(1)$, so the integer is at least one. Thus $1\le d/(c-1)+o(1)$, giving $c-1\le2d$. In the second identity $dc/h\le2d/X=o(1)$ and $d(c-1)^2|\Delta|\le4d^3|\Delta|=o(1)$. Their signed difference is an integer, hence zero. As $\gcd(J_0,c-1)=1$, reduction yields
$$
                  d=(c-1)^2,\qquad r=J_0,\qquad e=\frac1{rX^2}.
$$
The last identity follows by substituting $(r+d)h=cdX^2-c$ in $(1+d/r)f=1+e$.

Thus in the **second** gap $j=i+1$ we start with $d=1$. Now $c|\Delta|=o(1)$ because the exponent divided by $B$ is at most $-1+6\xi_{i+2}+o(1)<-0.03$ eventually. The same odd integer argument gives $1\le1/(c-1)+o(1)$, forcing $c=2$. Since $p-1\mid 2X$ and $p<X$, this forces $p=3$. The completion of the row at 3 can occur in just one gap. Its position determines the starting index $i$, proving the assertion.

## 6. Summing the losses

At most $2u$ indices have $m_i\ne1$, so at most $4u$ starts fail the first test in (9). Among the remaining starts, failure of the middle test costs at most $10S+18.75E$ starts. Indeed if $\xi_i<0.16$ then $z_i\le1.6(1-\alpha_i)z_i$. If $\xi_i\ge0.16$ the $\xi_i$ term alone covers the threshold. Thus each failure contributes at least $0.16$ to the sum of
$$
                1.6(1-\alpha_i)z_i+\xi_i+2\xi_{i+1}
$$
over starts with $m_i=1$. The last test costs at most $6.25E$ starts. By Section 5 and (8),
$$
                   K\le4u+10S+25E+3\le65E+o(K).
$$
At opening $i$ the multiplier on $Z$ is $1+(1+\sqrt\eta)(2-\xi_i)$. Its logarithm is at most $\log3-\xi_i/3+O(\sqrt\eta)$ by concavity. Each completion contributes $O(\sqrt\eta)$ to the logarithm. As $L\le Z_{\rm final}/\sqrt\eta$, we get
$$
            \log L\le K\log3-E/3+o(K)
                  \le K(\log3-1/195)+o(K).
$$
This proves (2), hence (1) with bounded $K$ covered by Section 2. $\square$

The argument constrains rapid growth. Slower growth remains possible in these inequalities. [Finite checks](source/Prefixes-source/verify.py) test the partial products, constants, two rounding identities and counts. They do not verify the height hypothesis.
