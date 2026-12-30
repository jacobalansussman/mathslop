# An unconditional bound for the size of an odd perfect number by its largest prime

**Jacob Sussman** · AI-assisted proof draft for review

Let $N>1$ be odd. Write $P$ for its largest prime divisor, $k=\omega(N)$, $L=\log N$, $H=\log(2P)$ and $J=\log(2H)$. Use natural logarithms. Write $\sigma(N)/N=U/V$ in lowest terms. For $p\mid N$ put $a_p=v_p(N)$, $n_p=a_p+1$, and let $S=\sum_{p\mid N} n_p$.

**Theorem 1.** With an absolute implied constant,
$$
                  S\ll H^2\log U + P^{3/2}H^3 .
 \tag{1}
$$
In particular, for odd perfect numbers and more generally all odd harmonic numbers,
$$
            \boxed{\log N\ll P^{3/2}(\log(2P))^4.}
 \tag{2}
$$
Thus $P\ge(\log N)^{2/3-o(1)}$ on any unbounded sequence in either family. No bound on the exponents or on the number of distinct graph weights is assumed. This uses classical estimates for logarithms and primes in progressions. It does not use $abc$, Vojta inequalities or the logarithmic frame hypothesis.

The proof combines the deletion argument of [Spacing, Section 2](Spacing.md), the comparison of the two conditional entropies in [Fibre, Section 5](Fibre.md), and two counts below. One bounds repeated large contributions into **one** prime by multiplying the supplying primes. The other counts distinct divisibilities by using the multiplicative order at both ends. [Finite checks](source/Height-source/verify.py) illustrate the ingredients. The constants here have not been optimized.

## 1. Trimming to the actual prime powers

Write $B=\log U$ and $S_p=1+p+\cdots+p^{n_p-1}$. Start with entries $v_q(S_p)$ on the prime factors $p,q$ of $N$. Trim each column to total at most $a_q$, removing just the excess copies in any way. Call the remaining nonnegative integers $m_{pq}$ and put
$$
 w_{pq}=m_{pq}\log q,\quad R_p=\sum_q w_{pq},\quad C_q=\sum_p w_{pq},
 \quad b_p=\log S_p-R_p .
$$
The total loss, including every prime outside $N$, is $\sum_p b_p=B$ by factorization. The column deficits $\sum_q(a_q\log q-C_q)$ sum to $\log V\le B$. Also $\sum_p(\log S_p-a_p\log p)=\log(U/V)\le B$, with nonnegative summands. Combining the last two totals gives $\log V+\log(U/V)=B$, so
$$
                   \sum_p |R_p-C_p|\le 2B .
 \tag{3}
$$

We may suppose $B\le L/2$ since otherwise $S\le 2L/\log3$ already gives (1). In this case
$$
                         \log(2+L)\ll H .
 \tag{4}
$$
Indeed on an occupied entry $p\ne q$, $d=\operatorname{ord}_q(p)$ divides both $q-1$ and $n_p$. By lifting the exponent at the odd prime $q$,
$$
                m_{pq}\le v_q(p^d-1)+v_q(n_p).
 \tag{5}
$$
Hence $\sum_{p,q}w_{pq}\le k^2 P H+\sum_p\log n_p$, whereas this sum is at least $L-B\ge L/2$. Since $\log n\le (n-1)\log3/4+O(1)$, we get $L\ll k^2 P H+k$. In particular $\log n_p\ll H$ and $\sum_p\log n_p\ll kH$. We need only consider sufficiently large $P$ by (4).

## 2. Why the rows must split

For nonnegative weights $t_i$ of total $T$ use the unnormalized entropy
$$
                 \mathcal E(t)=T\log T-\sum_i t_i\log t_i
$$
with $0\log 0=0$. Write $E_{\rm row}=\sum_p\mathcal E((w_{pq})_q)$ and $E_{\rm col}=\sum_q\mathcal E((w_{pq})_p)$. Define
$$
                  D=\sum_q\left(C_q-\max_p w_{pq}\right).
$$
The exact cancellation of the entry terms in the difference of entropies gives
$$
                   E_{\rm row}\le E_{\rm col}+O(HB)
                                   \ll H(D+B).
 \tag{6}
$$
For the first estimate use (3) and (4). All nonzero sums are at least $\log3$ and at most $L$, so $x\log x$ is Lipschitz with constant $O(H)$ on these values and zero. For the second estimate, at a column of positive sum $C$ with maximum $M$, the contribution $M\log(C/M)$ is at most $C-M$. The other terms cost $O(H)$ per unit of weight by (4).

We claim
$$
                      S\ll H^2(D+B)+kH^2J.
 \tag{7}
$$
Consider any nonempty row and choose a target $q$ of largest remaining weight, with $m=m_{pq}$. Put $n=n_p$ and
$$
                    A=(p^n-1)/q^m\ge p-1\ge2 .
$$
We first prove
$$
                         \log A\gg n/(HJ).
 \tag{8}
$$
Use [Bugeaud, Theorem 1.1, inequality (1.4)](https://arxiv.org/pdf/2209.00275#page=2) for the three positive rational numbers $p,q,A$ and coefficients $-n,m,1$. The form is
$$
               \Lambda=-n\log p+m\log q+\log A
                       =\log(1-p^{-n})\ne0,
$$
so $-\log|\Lambda|\ge n\log p-\log 2$. In the notation of that theorem $h^*(x)=\max(1,\log x)$ for our positive integers, and
$$
                 B''=\max(3,n\log p/h^*(A),m\log q/h^*(A))
                     \le 3+nH/h^*(A).
$$
Thus $z=n/h^*(A)$ satisfies $z\ll H\log(3+Hz)$ after cancelling $\log p$. It follows that $z\ll HJ$, for example by writing $v=z/H$ and using $v\ll J+\log(1+v)$. This gives (8) since $A\ge2$.

Set $s=R_p-m\log q$. Then $\log A=\log(p-1)+b_p+s$. If $b_p+\log(p-1)$ accounts for at least half the lower bound in (8), we have $n\ll HJ(b_p+H)$. Otherwise $s\ge s_0=c n/(HJ)$ for a fixed small $c>0$ and $R_p\gg n$ since $b_p\ll n/(HJ)$ and $\log S_p\ge(n-1)\log3$. If the largest entry exceeds half the row sum, group all other entries together. Binary entropy is increasing up to one half, so the row entropy is at least
$$
                        s_0\log(R_p/s_0)\gg n/H.
$$
If no entry exceeds half the sum, the row entropy is at least $R_p\log2$, also sufficient. An empty row has $b_p\ge(n-1)\log3$. Summing proves $S\ll H E_{\rm row}+HJ(B+kH)$, which gives (7) by (6).

## 3. Repeated powers at one prime

Let $I$ count the occupied ordered pairs $(p,q)$. We show
$$
                   D\ll H\left(I+\sum_{q\mid N}\sqrt q\right).
 \tag{9}
$$

For each entry replace $m_{pq}$ by $e_{pq}=\max(0,m_{pq}-v_q(n_p))$. The total weight removed is at most $\sum_p\log n_p\ll kH$. The sum except for a largest entry in each column can decrease by no more than this. Also $k$ is covered by the sum in (9). For $e_{pq}>0$, (5) gives
$$
                        p^{q-1}\equiv1\pmod{q^{e_{pq}}}.
$$

Fix $q$ and sort the numbers $e_{pq}\log q/H$ in nonincreasing order $z_1,z_2,\ldots$, padding by zeros. For any positive integer $j$ and real $t>j$, if $h$ of the numbers are at least $t$, then
$$
                           \binom{h+j}{j}\le q-1 .
 \tag{10}
$$
Indeed all products of at most $j$ of those distinct prime bases with repetition allowed, including 1, are different by unique factorization. They are at most $P^j<q^{\lceil tH/\log q\rceil}$ and are roots of $X^{q-1}=1$ modulo that prime power. There are only $q-1$ roots by simple lifting.

We give details to keep the cost of large values after the maximum to $O(\sqrt q)$. For $i\ge2$, if $z_i>i\lfloor q^{1/i}\rfloor$, take the first $i$ bases to independent powers from zero through $\lfloor q^{1/i}\rfloor$. The same proof gives more than $q$ roots, impossible. Thus
$$
                         z_i\le i q^{1/i}.
$$
For $2\le i\le \lceil\log_2 q\rceil$ the sum is $O(\sqrt q+q^{1/3}\log^2 q)=O(\sqrt q)$. For larger $i$, using powers zero and one of the first $\lceil\log_2 q\rceil$ bases bounds $z_i$ by $\lceil\log_2 q\rceil$. Only $O(q^{1/3})$ entries exceed 3 by (10) with $j=3$, so the remaining terms above 3 also sum to $O(\sqrt q)$. Terms at most 3 cost at most three times the number of occupied positions. Multiplying by $H$ and summing proves (9).

## 4. Counting occupied positions

We claim
$$
              I\ll P^{4/3}+\frac{PS^{1/3}}H + S P^{-1/6}.
 \tag{11}
$$
Group $q$ in intervals $Q/2<q\le Q$ with $Q=P,P/2,P/4,\ldots$. Intervals with $Q<P^{1/3}$ cost at most $P^{4/3}$ pairs together. For the others $\log Q\asymp H$.

In one such range consider first orders $d=\operatorname{ord}_q(p)\le Q^{3/4}$. A given $d$ requires $q\equiv1\bmod d$. By the [Brun–Titchmarsh inequality, in the form of Lemma 11.1 here](https://math.dartmouth.edu/~carlp/aks240817.pdf#page=36), the number of possible primes $q$ is at most
$$
                     \frac{2Q}{\varphi(d)\log(Q/d)}
                             \ll \frac{Q}{H\varphi(d)} .
$$
For $d=1$ the ordinary upper bound for the prime counting function also suffices. For each $q$ exactly $\varphi(d)$ residue classes have order $d$ modulo $q$ when $d\mid q-1$. Each class contains $O(P/Q)$ possible bases. We will split the orders by $\varphi(d)$.

For every $Y>0$ the number of integers $d\ge1$ with $\varphi(d)\le Y$ is $O(Y)$. Indeed, write $w(d)=d/\varphi(d)$. Expanding $w(d)^2$ over squarefree divisors with nonnegative weights gives
$$
 \sum_{d\le X}w(d)^2
 \le X\prod_{\ell\ {\rm prime}}
 \left(1+\frac{(1-1/\ell)^{-2}-1}{\ell}\right)\ll X ,
$$
since the increments are $O(\ell^{-2})$. On $2^jY<d\le 2^{j+1}Y$ for $j\ge0$, $\varphi(d)\le Y$ implies $w(d)>2^j$. The second moment gives $O(2^{-j}Y)$ possibilities. Sum over $j$ and include $d\le Y$.

Thus orders $d\le Q^{3/4}$ with $\varphi(d)\le Y$ cost $O(PY/H)$ pairs. For $\varphi(d)>Y$ in the same range fix the supplier $p$ instead. Since $d\mid n_p$ and $d>Y$, the complementary divisor $n_p/d<n_p/Y$ gives at most $n_p/Y$ choices of $d$. For each such $d$, Brun–Titchmarsh gives $O(Q/(HY))$ targets. This costs $O(Q n_p/(HY^2))$ pairs at this supplier.

Finally for $d>Q^{3/4}$ the elementary count $Q/d$ for each $d$ gives $O(n_p Q^{-1/2})$ pairs at this supplier by counting complementary divisors again. Hence in this interval we have at most
$$
             \ll \frac{PY}H + \frac{QS}{HY^2}+ S Q^{-1/2}
$$
pairs. Take $Y=(QS/P)^{1/3}$, also valid when $Y>Q^{3/4}$. Summing the two geometric series proves (11).

## 5. Putting the bounds together

By (7), (9) and (11), using $\sum_{q\mid N}\sqrt q\le P^{3/2}$,
$$
             S\ll H^2B+H^3P^{3/2}+H^2PS^{1/3}
                     +H^3 S P^{-1/6}.
$$
Absorb the final term for large $P$. If the mixed term dominates then $S^{2/3}\ll H^2 P$, giving (1). If one of the other terms dominates then (1) already holds.

For an odd perfect number $U=2$. For an odd harmonic number the harmonic mean $N\tau(N)/\sigma(N)$ is integral, so $U\mid\tau(N)$ and $B\le\sum_p\log n_p$. If $B\le L/2$ this is $O(kH)$ by (4). If $B>L/2$, the estimate $\sum_p\log n_p\le L/4+O(k)$ used in Section 1 already gives $L=O(k)$. Thus (2) follows from $L\le HS$ in both families. $\square$

## 6. A version sensitive to the set of prime factors

One can also get
$$
                S\ll H^2\log U+P^{o(1)}\sum_{p\mid N}\sqrt p .
 \tag{12}
$$
To see this again take $B\le L/2$ and fix $\epsilon>0$. On an occupied pair with $d>\sqrt q\,P^\epsilon$ the target has $q<d^2 P^{-2\epsilon}$ and $q\equiv1\bmod d$. For fixed $p$ the total number of such targets is at most
$$
                   P^{-2\epsilon}\sum_{d\mid n_p}d
                         \ll P^{-2\epsilon}H n_p
$$
by (4) and the harmonic sum. Its contribution summed over $p$ and multiplied by $O(H^3)$ in (7) and (9) can be absorbed into $S$.

Among the remaining pairs with $p\le q$, count at each target using the residue classes of order $d$. Their total at that target is at most $\sqrt q\,P^\epsilon\tau(q-1)$. If $p>q$, count at the supplier using $d\mid n_p$ and $d\le\sqrt p\,P^\epsilon$. The distinct targets of order $d$ all divide $p^d-1$, so their number is at most $dH/\log3$. Thus the count there is at most $\sqrt p\,P^\epsilon H\tau(n_p)/\log3$. The elementary divisor bound gives $\tau(q-1),\tau(n_p)\le P^{o(1)}$ uniformly by (4). Apply (7) and (9) and let $\epsilon$ decrease, proving (12). In this notation the coefficient of $H^2\log U$ can be absolute, with any fixed positive power loss and its own constant in the second term.

For odd harmonic numbers this gives $\log N\le P^{o(1)}\sum_{p\mid N}\sqrt p$ by the same argument as in Section 5. When $P$ grows, the bound still permits arbitrarily large $N$. It does not imply finiteness or exclude any one odd perfect number by itself. This draft has not been formally verified or peer reviewed. No priority claim is intended.

## Reproduction

Run `python3 source/Height-source/verify.py` from the directory of this note. The script tests all odd integers from 3 through 100001 and 60 additional inputs with prescribed exponents. It checks both orders of trimming, the integer identities, the entropy cancellation numerically, the lifting inequalities, and 411 nonempty product tests over small primes. The run covered 50,060 inputs and 46,966 incidences counted across both orders. These are checks of the proof ingredients. The asymptotic bounds rely on the arguments above.
