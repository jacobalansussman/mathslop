# How many large prime factors survive arbitrary deletions?

**Jacob Sussman** · AI-assisted proof draft for review

Let $n>1$ be odd. Write
$$
 H=\log n,\quad L=\log H,\quad J=\log L,\quad
 k=\omega(n),\quad R=\log\operatorname{rad} n=\sum_{p\mid n}\log p,
 \qquad \frac{\sigma(n)}n=\frac UV
$$
with $U,V$ coprime. Sums indexed by $p,q$ run over prime divisors. We work as $H\to\infty$.

**Theorem 1.** Suppose $\log V\le H^{1/3}$, or that $n$ is harmonic, meaning $\sigma(n)\mid n\tau(n)$. Then
$$
 \boxed{ R\ \ge\ \left(\frac1{27\log 2}-o(1)\right)
                     \frac{L^3}{J}. }                                \tag{1}
$$
There are absolute constants $c,c'>0$ such that for every choice of $t\le cL/J$ prime divisors to ignore, forming a set $T$,
$$
 \boxed{ \sum_{p\mid n,\ p\notin T}\log p
                   \ \ge\ c'\frac{L^3}{(t+1)J}. }                    \tag{2}
$$
In particular if $k\le A L$ for fixed $A$, at least $\gg_A\sqrt{L/J}$ prime divisors have
$\log p\gg_A L^{3/2}/\sqrt J$. To see this, remove the largest $\lfloor\sqrt{L/J}\rfloor$ and bound the remaining sum by $k$ times its largest term. The proof below also shows $k\gg L$ in this regime.

**Theorem 2.** Under the same hypotheses, fix $0<\alpha<2/3$. Let $P$ be the largest prime divisor and $m_\alpha$ the number of prime divisors above $H^\alpha$. Then
$$
              \boxed{\log P\,\log(1+m_\alpha)\gg_\alpha L^2/J.}       \tag{3}
$$
For instance, if $P\le H^A$ with fixed $A$, at least $\exp(c_{\alpha,A} L/J)$ distinct primes exceed $H^\alpha$. This grows faster than any fixed power of $L$.

Both results apply to a hypothetical odd perfect number, with no bound on the number of prime divisors or their exponents. They also apply to moving groups of its prime powers. If $n$ is the product of the full components on any set of primes in such a number $N$, then
$$
             \log V=\sum_{q\mid n}v_q(\sigma(N/n))\log q .           \tag{4}
$$
Indeed the two divisor sums multiply to $2N$ and all $q$ here are odd. So the first hypothesis measures the contribution from the complement exactly. None of the primes has to be fixed in advance.

These are asymptotic necessary conditions. They do not imply finiteness, give an explicit numerical cutoff or prove nonexistence. We make no priority claim. The only quantitative logarithm estimate needed is classical. No conjectural height inequality is used.

## 1. Size, supply and a logarithm estimate

Put $a_p=v_p(n)$, $b_p=a_p+1$, $h_p=a_p\log p$, $z_p=b_p\log p$ and $s_p=(p^{b_p}-1)/(p-1)$. Trim the copies of $q$ in all the $s_p$ to total $\min(a_q,v_q(\sigma(n)))$, allocating freely among sources. Write $m_{pq}$ for retained copies and $w_{pq}=m_{pq}\log q$. Then
$$
 \sum_p w_{pq}\le h_q,\qquad
 \sum_q (h_q-\sum_p w_{pq})=\log V,\qquad
 \sum_p(\log s_p-\sum_q w_{pq})=\log U.                              \tag{5}
$$
In particular the last sum includes all prime factors outside the support. Since $\sigma(n)/n<\prod_{p\mid n}p/(p-1)\le k+1$ by ordering the primes, $\log U\le\log V+\log(k+1)$. For harmonic $n$ we can instead use $U\mid\tau(n)$, so $\log V\le\log U=O(kL)$.

Here and below we use [Bugeaud, Theorem 1.1, inequality (1.2)](https://arxiv.org/pdf/2209.00275#page=2) over $\mathbb Q$. For nonzero $\Lambda=\sum_{i=1}^d e_i\log u_i$, positive rational $u_i$ and integer $e_i$, it gives
$$
       -\log|\Lambda|\le C^d\log B\prod_{i=1}^d h^*(u_i),\qquad
       B=\max(3,\max_i |e_i|),
$$
where $h^*(a/b)=\max(1,\log a,\log b)$ in lowest terms, with absolute $C\ge3$. We drop zero coefficients and trivial logarithms. The dependence on $d$ matters. The theorem does not require multiplicative independence.

For any selected set $Q$ of targets in row $p$ let
$$
 A_p=(p^{b_p}-1)/\prod_{q\in Q}q^{m_{pq}}\ge p-1 .
$$
It is an integer. Apply the estimate to
$$
 \log(1-p^{-b_p})=-b_p\log p+\log A_p+\sum_{q\in Q}m_{pq}\log q .
$$
The left side has absolute value at most $2e^{-z_p}$ and is nonzero. All coefficients have size $O(H)$ by (5) and $b_p\ll H$. Thus
$$
 z_p-\log 2 \le C^2 L(\log p)h^*(A_p)\prod_{q\in Q}(C\log q),        \tag{6}
$$
enlarging $C$ as necessary.

## 2. Counting large components when some primes are ignored

Let $T$ be as in Theorem 1 and $R_0=\sum_{p\notin T}\log p$. In proving (2) we may suppose $R_0\le L^3$, hence $k=O(L^3)$ and $\log U,\log V\le H^{1/3}+O(L)$ for large $H$. For (1) use $T=\varnothing$ and the same reduction.

Write the abundancy as
$$
             I(n)=\frac{\sigma(n)}n
                  =\prod_{p\mid n}\frac{p}{p-1}(1-p^{-b_p}).
$$
Initially take the factors $p/(p-1)$ for $p\notin T$. Include each remaining factor in order of its time, allowing any tie rule. For $p\in T$ the time of $p/(p-1)$ is $\log p$. For every $p$ the time of $1-p^{-b_p}$ is $z_p$. Call the resulting ordered times $u_1,\ldots,u_M$ with $M=k+t$.

Every product $B$ before the last step differs from $I(n)$. If a factor $p/(p-1)$ is present without its correction, its 2-adic valuation is negative, while the full factor has nonnegative valuation. Every omitted full factor has nonnegative valuation too. Thus $v_2(B)<v_2(I(n))$ in this case. Otherwise $B$ is the abundancy of a proper product of components, strictly smaller than $I(n)$.

Immediately before step $i$, the denominator of $B$ is at most $\exp(R_0+\sum_{j<i}u_j)$. Thus
$$
    \exp\left(-\log V-R_0-\sum_{j<i}u_j\right)
              \le |B-I(n)|\le 2M(k+1)e^{-u_i}.
$$
For the upper bound telescope the remaining factors. Each differs from 1 by at most $2e^{-u_i}$ and all intermediate products are at most $k+1$. With $D=\log V+R_0+\log(2M(k+1))$ this gives
$$
       u_i\le D+\sum_{j<i}u_j,\qquad
       D+\sum_{j\le i}u_j\le 2\left(D+\sum_{j<i}u_j\right).
$$
Since $\sum u_j\ge H$, we have $2^M D\ge H$. Furthermore
$$
                      u_{M-j}\ge (2^{-j}H-D)/M
                      \quad(0\le j<M),                              \tag{7}
$$
by running the second inequality backwards and using the ordering. Here $D\le H^{1/3}+O(L^3)$. For the consequence stated after (2) with $k\le A L$, the recurrence also works with $T$ the whole set of primes. Then $R_0=0$, $M=2k$ and $2^{2k}D\ge H$ implies $k\gg L$ independently of the deletion allowance.

## 3. How many sources can use one target?

Call $w_{pq}\ge H^{1/3}$ large in Sections 3–5. Take any collection of at most $O(L)$ rows with $p\notin T$. Let $j_q$ count the large entries in column $q$ within these rows. Then for a common $b=L/3-O(J)>0$ we have
$$
                         \log q\ge b j_q .                         \tag{8}
$$
Indeed any such $p$ differs from $q$. Its order modulo $q$ divides $b_p$ and $q-1$. Lifting the exponent gives
$$
 v_q(p^{q-1}-1)\log q\ge w_{pq}-\log b_p\ge H^{1/3}-O(L).
$$
Thus all these $p$ satisfy $X^{q-1}=1\bmod q^s$, where $s=\lceil H^{1/3}/(2\log q)\rceil$. The $q-1$ nonzero residues mod $q$ each lift uniquely by the nonvanishing derivative. Form products of the supplying primes to independent exponents from 0 to $\lfloor H^{1/3}/(4L^3)\rfloor$. All products are distinct by unique factorization and have logs at most $H^{1/3}/4$, since $R_0\le L^3$. They must fit into the $q-1$ classes, proving (8).

For $j_q>0$, $\log(Cx)/x$ is decreasing for $x\ge b$ and $b j_q=O(L^2)$. Hence
$$
     j_q\log(C\log q)
         \le \frac{\log(C b j_q)}{b}\log q
         \le \frac{(2+o(1))J}{b}\log q.                             \tag{9}
$$

## 4. The full radical

For $T=\varnothing$ use the last $s=\lfloor 2L/(3\log 2)\rfloor-3$ times in (7). For large $H$ these exist, and all are correction times for distinct primes. For $0\le j<s$, $2^{-j}H\ge 2D$, so their rows have
$$
                    \log z_p\ge L-j\log 2-O(J).
$$
Take $Q$ in (6) to consist of all large entries in that row. By (5),
$$
         \log A_p\le \log p+\log U+kH^{1/3}\le H^{1/3}L^{O(1)}.
$$
As $\log p\le L^3$, (6) implies
$$
              \sum_{q\in Q}\log(C\log q)\ge \log z_p-L/3-O(J).
$$
Summing the arithmetic progression over the $s$ rows gives
$$
  \left(\frac{2}{9\log 2}-o(1)\right)L^2
       \le\sum_q j_q\log(C\log q)\le(6+o(1))\,JR/L
$$
by (9). This proves (1). $\square$

## 5. Arbitrarily large deleted primes

For (2) use the last $\lfloor L/(5\log 2)\rfloor$ times in (7). They all exceed $H^{3/4}$ for large $H$. Discard both kinds of times belonging to primes of $T$, losing at most $2t$. This leaves $\gg L$ distinct rows outside $T$, all with $z_p\ge H^{3/4}$.

Partition these rows into disjoint blocks of size $s=12(t+1)$, ignoring a final incomplete block. There are $\gg L/(t+1)$ full blocks. In each block choose integers $c_p$, not all zero, such that
$$
       |c_p|\le H^{1/8},\qquad
       \sum_p c_p m_{pq}=0\quad(q\in T).
$$
For this take differences among vectors with coordinates from 0 to $\lfloor H^{1/8}\rfloor$. Their number is at least $H^{s/8}$, and the number of images is at most $(1+O(sH^{9/8}))^t$ because $m_{pq}=O(H)$. This is strictly smaller for large $H$, uniformly for the stated range of $t$.

Use the combination
$$
                  \Lambda=\sum_p c_p\log(1-p^{-b_p}).
$$
Its absolute value is at most $2sH^{1/8}\exp(-H^{3/4})$. It is nonzero. Otherwise separating the signs gives equal rational products with coprime reduced denominators, supported on disjoint base sets. Both would be integers, but any nonempty side lies strictly between zero and one.

In each row now include in $Q$ all deleted targets and all remaining large entries. The same bound $\log A_p\le H^{1/3}L^{O(1)}$ holds because the row base is outside $T$. In the combined form every explicit retained logarithm from $T$ cancels. Primes of $T$ may still divide the cofactors, whose sizes are already controlled. Combine the cofactors into the single rational number $\prod A_p^{c_p}$ of log height at most
$$
                       sH^{1/8}H^{1/3}L^{O(1)}=H^{11/24+o(1)} .
$$
All remaining log arguments apart from this one are among the $s$ bases and the $d$ distinct undeleted large targets of the block. Each has log height at most $L^3$. The coefficient sizes are $O(s H^{9/8})$. Applying the logarithm estimate in Section 1 and taking a further log gives
$$
                 (3J+O(1))(s+d)\ge (7/24-o(1))L .
$$
Here $7/24=3/4-11/24$. Choose the absolute constant $c$ in the deletion allowance small enough. Since $s=12(t+1)$ we have $d\gg L/J$.

Every such target accounts for at least one large entry in the block. As the blocks are disjoint,
$$
                 \sum_{q\notin T} j_q\gg\frac{L^2}{(t+1)J}.
$$
Multiplication by $b$ in (8) proves (2). This cancellation is related to [OddArrows](OddArrows.md), but here the deleted columns can have arbitrarily large labels even relative to the product of the remaining bases. $\square$

## 6. Counting above a moving threshold

We prove (3). Put $Y=H^\alpha$, $G=\log P$, $m=m_\alpha$. Choose a sufficiently small $\delta>0$ depending only on $\alpha$, for example $\delta=\min(1/100,(2/3-\alpha)/10)$. If $m\ge H^\delta$ the assertion follows from $G\ge\alpha L$. Suppose $m<H^\delta$. Then $k\le Y+H^\delta$, so in either hypothesis
$$
                  \log V,\log U\ll H^{\max(\alpha,1/3)} L .        \tag{10}
$$

We will use the following consequence of [Height, Theorem 1, equation (1)](Height.md), for any odd $u$ with largest prime factor at most $Y$. With $V_u$ the reduced denominator of $\sigma(u)/u$,
$$
          \log u\ll (\log(2Y))^3\big(\log V_u+\log(2Y)\big)
                              +Y^{3/2}(\log(2Y))^4 .                \tag{11}
$$
Indeed multiply the bound there for the sum of the lengths by $\log(2Y)$ and bound the log numerator by $\log V_u+\log(1+Y)$. This also holds at $u=1$.

For clarity, a short proof sufficient here, with an $H^{o(1)}$ loss in place of the log powers, is included in Section 7. At $m=0$, (10) and (11) with $u=n$ would give $H=o(H)$. Hence $m\ge1$, $G\ge\alpha L$. If $G\ge c_0 L^2/J$ for a fixed small $c_0>0$, we are done. Assume
$$
                      \alpha L\le G<c_0 L^2/J\le L^2 .
$$

Let $u$ be the product of the components with bases at most $Y$. For each $p>Y$, its supply to primes $q\le Y$ has log at most
$$
                     Y\tau(b_p)\log p+\log b_p .                   \tag{12}
$$
In fact if $q\mid s_p$ has order $d=\operatorname{ord}_q p$, then $d\mid b_p$, $q\equiv1\bmod d$ and
$v_q(s_p)\log q\le d\log p+v_q(b_p)\log q$. There are at most $Y/d$ possible primes per order. We use $\tau(b_p)=H^{o(1)}$ uniformly from $b_p\ll H$ and the elementary divisor estimate $\tau(r)\ll_\eta r^\eta$ for every $\eta>0$. For this estimate absorb $a+1$ into $p^{\eta a}$ at large primes, allowing a bounded factor per remaining prime.

A shortage at a prime of $u$ is at most its global shortage plus the incoming copies from $n/u$. Thus
$$
               \log V_u\le\log V+mY H^{o(1)} .
$$
Combining with (10) and (11) gives $\log u=o(H)$, since $\alpha+\delta<1$ and $3\alpha/2<1$. In particular some $h_p$ with $p>Y$ is at least $H/(2m)$.

### Counting repeated large entries and forcing the rows to split

Restrict to the $m$ bases above $Y$. Retain the weights from (5) on this square submatrix, and consider only entries $w_{pq}\ge H^{3/4}$. Each column has at most
$$
                     b=\lceil 2G/L\rceil+1
$$
such entries. Indeed apply the proof of (8) to any $b$ of them with modulus $q^{\lceil H^{3/4}/(2\log q)\rceil}$, taking exponents from zero to $\lfloor H^{1/2}\rfloor$. The product log is at most $b G H^{1/2}=o(H^{3/4})$. There would be at least $H^{b/2}>P$ products, impossible.

Put $d=4b$ and call a row tall if $h_p\ge H^{7/8}$. Delete up to $d$ of the considered entries in that row. The sum of the remaining considered entries is at least
$$
                            h_p L^{-K d}                           \tag{13}
$$
for an absolute $K$ and $c_0$ chosen sufficiently small. To verify this, use (6) with $Q$ the deleted targets. Since $G\le L^2$, it gives $h^*(A_p)\ge h_p L^{-K_1 d}$ for an absolute $K_1$. We may ensure $K_1 dJ\le L/32$ by choosing $c_0$ small and then taking $H$ sufficiently large. The lower bound therefore exceeds $H^{27/32}/2$. In $\log A_p$, the contributions other than the desired sum cost at most
$$
           G+\log U+Y H^{o(1)}+mH^{3/4}=o(H^{27/32})
$$
by (10), (12) and $m<H^\delta$. This proves (13) with a larger $K$.

Take $\theta=1/(10 K d J)$, enlarging $K$ if needed. At a tall row, delete the $d$ largest considered entries. Put $v=h_p L^{-Kd}/d$. If the last deleted entry is at least $v$, then the original sum of the $\theta$-powers of the considered entries is at least $dv^\theta$. Otherwise all remaining entries are below $v$ and (13) gives the same conclusion using $w^\theta\ge w v^{\theta-1}$. There must be more than $d$ entries by (13). In either case
$$
              \sum_{q\ {\rm considered}} w_{pq}^{\theta}
                 \ge d^{1-\theta}L^{-Kd\theta} h_p^\theta
                 \ge 2b h_p^\theta
$$
for large $H$, since $L^{-Kd\theta}=e^{-1/10}$ and $\theta\log d=o(1)$. Each column contributes at most $b h_q^\theta$ by (5) and the count above. Comparing the sums gives
$$
        (H/(2m))^\theta\le \sum_{p>Y} h_p^\theta
                        \le 2m H^{7\theta/8}.
$$
Consequently $\log(1+m)\gg \theta L\gg_\alpha L^2/(GJ)$, proving (3). $\square$

## 7. A self-contained reduction to the small bases

Here is the promised substitute for (11) in the setting $u\mid n$, $Y=H^\alpha$ of Section 6, with all prime factors of $u$ at most $Y$. We show
$$
             \log u\ll H^{o(1)}\big(Y^{3/2}+\log V_u\big).          \tag{14}
$$
Use the trimming (5) afresh for $u$ alone and denote its log numerator by $B\le\log V_u+\log(1+Y)$. Put $r_p=\sum_q w_{pq}$, $c_q=\sum_p w_{pq}$. We have $\sum_p|r_p-c_p|\le 2B$ since $\sum_p|r_p-h_p|$ is at most $B+\log(\sigma(u)/u)$ and the sum of the column shortages is $\log V_u$.

First count the occupied entries. Each has an order $d\mid b_p$ dividing $q-1$. For $d\le\sqrt Y$, count at each $q$. There are at most $\tau(q-1)$ choices of $d$, each giving at most $\sqrt Y$ classes modulo $q$, with at most $2Y/q$ integers per class. Sum over $q\le Y$, using the harmonic sum. For $d>\sqrt Y$, count at each $p$. Each of at most $\tau(b_p)$ orders has at most $Y/d$ possible targets. The count in total is $\le Y^{3/2} H^{o(1)}$.

In each column drop an entry of largest weight. The sum $D_*$ of the other entries is $\le Y^{3/2} H^{o(1)}$. Indeed, entries below $12L$ cost this much by the count just proved. For larger entries the lifting argument of (8) loses at most $\log b_p\le 2L$. At a fixed $q$, products of at most six supplying primes with repetition have log at most $6L$ and are among the $q-1$ roots modulo $q^{\lceil 10L/\log q\rceil}$. If $h$ primes supply such entries, $\binom{h+6}{6}\le q-1$, so $h=O(q^{1/6})$. The $i$th largest weight, for $i=2,3$, is at most $2L+i L q^{1/i}$. Otherwise the first $i$ bases raised independently to powers through $\lfloor q^{1/i}\rfloor$ give more than $q$ distinct products below the common lifting modulus. Thus the second weight and all later large ones together cost $O(L\sqrt q)$. Sum over $q$ to prove the estimate.

For any list of nonnegative entries $v_i$ with sum $v$, use $E=v\log v-\sum v_i\log v_i$, with $0\log0=0$. This is at least $v-\max v_i$ by $-\log x\ge 1-x$ on $(0,1]$ applied to the maximum proportion. On each column it is at most $O(L)$ times the mass off a maximum. Indeed the maximum $M$ contributes $M\log(v/M)\le v-M$, and remaining positive entries are at least $\log 3$ while $v\le H$. Empty lists contribute zero. The row and column sums of $E$ differ by at most $O(LB)$ by cancellation of the entry terms and the Lipschitz bound for $x\log x$ on $\{0\}\cup[\log 3,2H]$. Hence the sum of the row weights off row maxima is $O(L(D_*+B))$.

Finally apply (6) within $u$ deleting one row maximum where available. The coefficient logs still cost $O(L)$, and all prime logs are at most $L$. The sum of the $\log A_p$ is at most $YL+B+O(L(D_*+B))$. This gives (14) on summing (6) and absorbing powers of $L$ into $H^{o(1)}$. This proof uses the order and entropy method of [Height](Height.md) and the small powers of entries used in Section 6 are related to [Energy](Energy.md).

## Checks and limitations

The [finite checks](source/RadicalGrowth-source/verify.py) test the rational approximations, removal of columns, cancellation and products modulo prime powers. They test algebraic ingredients independently of the existence question. No computation certifies the asymptotic conclusions.

The missing global step is an incompatible upper bound. For example these inequalities still allow $k$ proportional to a positive power of $H$ with many prime bases of size $H^{O(1)}$. Showing that a candidate must have many large primes does not by itself contradict $\sigma(n)=2n$.
