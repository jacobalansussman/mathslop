# A quantitative obstruction to bounded multiplicative rank

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. A ceiling which conflicts with low rank

Write $\sigma$ for the sum of positive divisors, $I(m)=\sigma(m)/m$ for abundancy and $v_p$ for the prime valuation. Let $N$ be odd and perfect, so $I(N)=2$. Write $a_p=v_p(N)$ and $G_n(p)=(p^n-1)/(p-1)$. One prime $E$ has odd exponent since $v_2(\sigma(N))=1$. At every other prime, called ordinary, $n_p=a_p+1$ is odd and at least three. Put
$$
 r=\operatorname{rank}_{\mathbb Q}
     \big(v_q(G_{n_p}(p))\big)_{p\mid N,\ p\ne E;\ q\mid N}.
$$
Every prime factor of an ordinary row belongs to $N$. Thus $r$ is the multiplicative rank of the ordinary divisor sums. No reduction modulo two is used in defining this rank.

**Proposed theorem.** With $\log^* x$ counting natural logarithms until the result is at most one, there is an absolute constant $C$ such that
$$
 \boxed{\log^* N\le 7r+\log^*(r+2)+C.}                         \tag{1}
$$
Section 6 sharpens the coefficient from seven to **two**. In particular a uniform rank ceiling leaves only finitely many possibilities. If one erases any $h$ vertices and calls the remaining ordinary submatrix rank $s$, use $r\le s+2h$ in (1). This remains valid when $h$ varies. A nonzero order-$r$ minor needs at least one nonzero permutation term. Drawing an arrow $p\to q$ for a positive valuation, the full graph contains at least $r$ arrows with different sources and different targets. Each chosen arrow meets at most two others, so at least $r/3$ can be taken with disjoint endpoints.

This is a very slow lower bound. A uniform rank ceiling on all odd perfect numbers remains unproved. We use classical published estimates, with no assumption on $abc$. No priority or formal verification is claimed.

## 2. Short bases at very high rows

Use row heights $H_p=\log G_{n_p}(p)$ and base sizes $u_p=\log p$. The following argument works for an arbitrary finite family of different odd primes, one length $n_p\ge3$ per prime, with the full valuation vectors of the outputs of rational rank at most $r$. Let
$$
 \theta=1/[20(r+1)],\qquad T_0=\exp(\exp(c(r+1)^2))
$$
with a sufficiently large absolute $c$. Fix any $T\ge T_0$. Modulo the span of the rows with $H_p<T^\theta$, the rows satisfying
$$
 T\le H_p<\exp(\sqrt T),\qquad u_p\le T^\theta                 \tag{2}
$$
are linearly independent.

**Proof.** Otherwise take a minimal dependence using rows (2) and an independent basis chosen from the low rows. It involves at most $r+1$ rows. Every valuation entry is at most $\exp(\sqrt T)/\log 2$. Cofactors of a full-rank minor produce integer coefficients $b_p$, not all zero, with
$$
 \log\max_p|b_p|\le \log(r!)+r(\sqrt T+1).
$$
This gives $\sum b_p\log G_{n_p}(p)=0$ by prime factorization. Leave the low rows as they are and replace the high logarithms by $n_p\log p-\log(p-1)$. The resulting linear form is
$$
 \Lambda=-\sum_{\rm high} b_p\log(1-p^{-n_p}).
$$
It is nonzero. Otherwise the products of the fractions $1-p^{-n_p}$ with positive coefficients and with absolute negative coefficients would agree. The two reduced denominators are coprime since the base primes are different. The common value would be an integer, impossible since at least one side is strictly between zero and one.

As $p^{n_p}>G_{n_p}(p)$, the upper bound is $|\Lambda|\le 2(r+1)\max|b_p|\exp(-T)$. We apply Matveev's estimate for integer logarithms as stated in [Yamada, Lemma 2.1](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=5). This is a variation on the elimination used in his Lemma 4.1. There are at most $2r+2$ logarithms of integers at least two. Their arguments have logarithm at most $T^\theta$, including the low outputs. Use the same height parameter $T^\theta$ for all arguments. Since $n_p\le1+H_p/\log3$, the log coefficient bound for the form is $O((r+1)\sqrt T)$. The displayed constant in that lemma, including its dimension factor, is bounded by $\exp(O((r+1)\log(r+2)))$. Consequently
$$
 -\log|\Lambda|
 \le\exp(O((r+1)\log(r+2)))T^{1/2+(2r+2)\theta}
 \le T^{3/4},
$$
after enlarging $c$. This contradicts the upper bound, which is at most $\exp(-T/2)$. All choices of $c$ below are uniform in $r$.

## 3. Rank accounting and the reciprocal tail

From any starting value $T\ge T_0$ form consecutive intervals $[T_j,T_{j+1})$ by taking $T_0$ temporarily equal to that starting value and $T_{j+1}=\exp(\sqrt{T_j})$. Write $R_j$ for the rank of rows of height below $T_j$. Then $T_{j-1}<T_j^\theta$ for $j\ge1$. By Section 2 the number of rows satisfying (2) over the entire sequence is at most
$$
     R_1+\sum_{j\ge1}(R_{j+1}-R_{j-1})\le 2r.                 \tag{3}
$$
The first interval uses only independence, without the quotient. The sum telescopes once all ranks have stabilized.

In particular, for $Z\ge T_0$ start at $T=Z^{1/\theta}$. At most $2r$ bases with $u_p\le Z$ have $H_p\ge T$. For smaller rows project to $r$ independent columns (or fewer if appropriate). The projection distinguishes different row vectors. Each entry has at most $3T$ choices. Given the output and the length, the base is unique by monotonicity, and $n_p\le 1+T/\log3$. Hence
$$
 \#\{p:u_p\le Z\}\le 2r+(3Z^{1/\theta})^{r+1}\le Z^{50(r+1)^2}.
$$
This bound concerns ordinary rows. Including the one remaining prime of an odd perfect number, we have for $Z\ge T_0$
$$
 \#\{p\mid N:u_p\le Z\}\le Z^{51(r+1)^2},
 \qquad \sum_{p\mid N,\ u_p\ge Z}1/p\le \exp(-Z/2).            \tag{4}
$$
For the second bound, sum over unit intervals starting at $Z$. For $t\ge T_0$, $(t+1)^{51(r+1)^2}\le\exp(t/4)$, leaving a geometric sum.

## 4. A rank jump or a bound on the size of a row

Return to the original $T_0$. Suppose all prime factors of $G_n(p)$ are at most $\exp(U)$, for $U\ge T_0$. Then
$$
                   \log G_n(p)\le\exp(\exp(C_1 U))            \tag{5}
$$
for an absolute $C_1$. Indeed $n<\exp(U)$ by the primitive divisor theorem [Yamada, Lemma 2.3](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=5), since $p$ is odd and $n\ge3$. Strip cubes from the output to write $G_n(p)=b y^3$ with $\log b\le2U\exp(U)$. The polynomial $G_n$ has $d=n-1\ge2$ distinct roots and coefficients one. [Bérczes, Evertse and Győry, Theorem 2.1](https://arxiv.org/pdf/1301.7168#page=4) over the rationals with just the infinite place, exponent three and joint coefficient height $\log b$ gives
$$
 \log p\le (6d)^{378d^3}\exp(72d^3\log b).
$$
Now $\log G_n(p)<n\log p$ gives (5).

Call an interval a jump if $R_{j+1}>R_j$. At most $r$ intervals jump. If $j\ge3$ and none of $j-3,j-2,j-1,j$ jumps, every row of height below $T_{j+1}$ is in the span of rows below $T_{j-3}$. Its support is contained in theirs. Formula (5) bounds its height by $\exp(\exp(C_1 T_{j-3}))<T_j$, since $\log\log T_j=\tfrac12\exp(\sqrt{T_{j-3}}/2)$. Thus every occupied ordinary height interval either has index below three or is one of the four intervals starting with a jump.

## 5. No long gap is possible

Mark an interval when it contains a height $H_p$ or a base size $u_p$ of any component, including $E$ with $H_E=\log\sigma(E^{a_E})$. For an ordinary height in interval $j$, its base either satisfies (2), or lies in interval $j-1$ or $j$ (or below $T_0$ if $j=0$), since $u_p<H_p$. Consequently each jump accounts for at most five occupied indices when the preceding interval is included. By (3) there are at most $2r$ additional ordinary base marks. Adding the three initial indices and at most two marks for $E$, at most $7r+5$ intervals are marked. Choose an unmarked index $j\le 7r+5$, and write $T=T_j$, $V=T_{j+1}$.

For each component with $H_p<T$ use its exact abundancy. For a base $u_p<T$ with $H_p\ge V$, use $p/(p-1)$ instead. Omit the bases $u_p\ge V$. This covers all possibilities because the interval is empty and $u_p<H_p$ for all components. Denote the rational product by $J$. By (4), the logarithm of its denominator is at most
$$
                T^{51(r+1)^2+1}< V/8 .
$$
Each included factor has denominator at most $\exp(T)$, and each infinite-series substitution costs at most $2\exp(-V)$ in the logarithm. By (4) the omitted logarithms total at most $2\exp(-V/2)$. Since the true product is two, this gives $|J-2|<\exp(-V/4)$. The denominator bound forces $J=2$.

The exact factors have total 2-adic valuation at most one. Each infinite-series substitution has strictly negative 2-adic valuation. Therefore none was made. The exact factors alone give abundancy two, forcing all components to have been included since every proper divisor has smaller abundancy. Hence $\log N\le T^{51(r+1)^2+1}<T_{j+1}$. Iterating $\log T_{i+1}<T_i$ and using $\log^* T_0\le\log^*(r+2)+O(1)$ gives (1).

## 6. A sharper estimate by grouping heights

The same ingredients give
$$
              \boxed{\log^* N\le 2r+\log^*(r+2)+O(1).}         \tag{6}
$$
Order the ordinary rows by height, selecting a row whenever it increases the rank. For each of the $r$ selected rows let $B$ be its height rounded up to $T_0$ if smaller. Assign each row of height at least $T_0$ to the last selected row at or before it in the ordering. All support primes of the assigned row come from selected rows up to that point, so have logarithm at most $B$. Its height is therefore in $[B,\exp(\exp(C_1B))]$ by (5).

Applying (3) to the sequence of intervals starting at $B$, at most $2r$ rows assigned to this selection have $u_p\le B^\theta$. Thus all ordinary heights and base sizes at or above $T_0$ are covered by $r$ closed intervals
$$
              [B^\theta,\exp(\exp(C_1B))]
$$
and at most $2r^2$ single points. Include two more points for $E$.

Set $M=100(r+1)^2$, $D=2M/\theta$ and start at $T=T_0$. Look for a gap $[T,T^M)$. If it hits a closed interval, then $B<T^{M/\theta}$. Replace $T$ by $\exp(\exp(T^D))$, beyond that interval. If it hits only single points, replace $T$ by $T^M$, passing at least one of them. Hence at most $r$ double exponential steps and at most $2r^2+2$ power steps are required. For the resulting gap the rational argument of Section 5 applies unchanged with $V=T^M$, giving $\log N<T^M$. Count this last power as one more power step.

For precision put $A=M^{2r^2+3}$. A block of power steps raises its input to an exponent at most $A$. The initial block ends at $x_0\le T_0^A$, and each double exponential step together with subsequent power steps gives
$$
 x_{i+1}\le\exp(\exp(x_i^D+\log A))\le\exp(\exp(x_i^{D+1})).
$$
Take $W_0=T_0^{A(D+2)}$ and $W_{i+1}=\exp(\exp(W_i))$. Induction gives $W_i\ge x_i^{D+2}$ since $x_i^{D+2}\ge x_i^{D+1}+\log(D+2)$. Now $\log\log W_0=O((r+1)^2\log(r+2))$, so $\log^* W_0\le\log^*(r+2)+O(1)$. This proves (6).

## 7. Allowing signed integer approximations

Let $v_p$ denote the ordinary row of valuations in Section 1, and for this section let $r$ be the rational rank of a family of **signed integer** rows $z_p$ on the same columns. Suppose that for some $b\ge 1$,
$$
 \max_{p\ne E}\ \sum_{q\mid N}|v_{p,q}-z_{p,q}|\log q\le b.
$$
Then, uniformly in the approximations and in $b$,
$$
        \boxed{\log^* N\le 2r+\log^*(r+2+b)+O(1).}            \tag{7}
$$
Thus even if a bounded amount of prime factorization is changed separately in every row, the resulting rank must grow along any unbounded sequence. We use the full ordinary divisor sums throughout.

**Proof.** Write $\gamma_p=\prod_{q\mid N}q^{z_{p,q}}$ and
$$
 G_{n_p}(p)=\gamma_p\,m_p/d_p,\qquad
 \gcd(m_p,d_p)=1,\qquad \log(m_pd_p)\le b
$$
with $m_p,d_p$ positive integers. By unique factorization $\log(m_pd_p)$ equals the weighted error of row $p$. Keep $H_p$ and $u_p$ defined using the original components. Keep $\theta$ as in Section 2 and enlarge the starting threshold to
$$
 T_*=\exp\!\big(\exp(c(r+1)^2)+20(r+1)b\big).
$$
In particular $b\le T_*^\theta$ and $e^{2b}\le T_*$. Every $z_p$ has weighted absolute sum at most $H_p+b$.

**Independence.** For $T\ge T_*$, the approximating rows in (2) are independent modulo the span of the approximating rows of original height below $T^\theta$. In the contrary case the minor argument gives a relation $\sum c_p\log\gamma_p=0$ involving at most $r+1$ rows and at least one high row. Since the absolute entries are at most $(\exp(\sqrt T)+b)/\log 2$, we have $\log\max |c_p|\le\log(r!)+r(\sqrt T+2)$. For each high row replace $\log\gamma_p$ by
$$
             n_p\log p-\log((p-1)m_p)+\log d_p.
$$
For each low row use the two logarithms of the reduced numerator and denominator of $\gamma_p$. Omit logarithms of one. The resulting form is exactly $-\sum_{\rm high}c_p\log(1-p^{-n_p})$, nonzero by the same coprime-denominator argument. All argument logarithms are at most $2T^\theta$. With at most $3(r+1)$ of them the Matveev estimate of Section 2 gives
$$
 -\log|\Lambda|\le \exp(O((r+1)\log(r+2)))\,
                      T^{1/2+3(r+1)\theta}\le T^{3/4},
$$
contradicting $|\Lambda|\le\exp(-T/2)$ as before. Thus (3) holds for the ranks of the approximating rows ordered by original height.

**Counting.** For $Z\ge T_*$ start the intervals at $T=Z^{1/\theta}$. As before there are at most $2r$ high rows with $u_p\le Z$. Below height $T$, each projected coordinate of $z_p$ has at most $8T$ integer choices, including both signs. The projection onto $r$ independent columns determines $\gamma_p$. There are at most $e^{2b}$ choices of the pair $(m_p,d_p)$ and at most $3T$ possible lengths. These data determine the base by monotonicity. Including $E$ gives
$$
 \#\{p\mid N:u_p\le Z\}\le 1+2r+e^{2b}(8T)^r\,3T
                           \le Z^{51(r+1)^2}.
$$
Hence both bounds in (4) still hold above $T_*$.

**Covering the original heights.** Select rows greedily by increases in the rank of the $z_p$, in order of original height. Every row of height at least $T_*$ has $z_p\ne0$, since $z_p=0$ would imply $H_p\le b$. It can therefore be assigned to a selected row as in Section 6, rounding $B$ up to $T_*$ if necessary. At a prime $q>e^b$ no entry can have changed, because an integer change there would cost more than $b$. If such a prime divides an assigned output, it occurs in some selected row up to that point by linear dependence, so $\log q\le B$. All other prime factors satisfy $\log q\le b<B$. Formula (5) now bounds the original height by $\exp(\exp(C_1B))$.

This recovers the cover by $r$ intervals and at most $2r^2+2$ points, including the case $r=0$ when only the two exceptional points can occur. The gap argument uses the actual components of $N$, so neither the abundancy comparison nor its 2-adic test changes. In the last estimate of Section 6 use $W_0=T_*^{A(D+2)}$. Then
$$
 \log\log W_0=O\big((r+1)^2\log(r+2)+\log(b+2)\big).
$$
Consequently $\log^* W_0\le\log^*(r+2+b)+O(1)$, proving (7).

## 8. Scope and checks

This deduction concerns the full integer valuations, without reducing them modulo a prime. The 2-adic valuation singles out the exceptional component and enforces the final rational test. The proof supplies no universal upper bound on rank. The adjacent [checker](check.py) exercises the rational dependence argument, rank accounting, support containment, the interval sweep and the exact abundancy approximation on finite controls. It does not certify the analytic estimates or the infinite statement.
