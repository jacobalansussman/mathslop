# Integer weights in the prime divisor graph

**Jacob Sussman** · AI-assisted proof draft for review

Every hypothetical odd perfect number gives a balanced integer flow on its graph of prime divisibilities. Comparing that flow with the actual logarithms of the primes gives restrictions at both ends of the ordering. We also bound the contribution to a single prime from all suppliers of a fixed exponent by removing a bounded number of suppliers.

For the case of ordinary exponents 2 and 6, let $b$ count the sixth-power bases. If the largest weight is less than twice the smallest, at least $b-13$ square bases $p$ must have $\Omega(p^2+p+1)\ge3$. In particular the ratio of largest to smallest weight is at least $3/2$. Section 5 gives a bound in logarithms with **no restriction on the weights**. Here $\Omega$ counts prime factors with multiplicity.

## 1. The flow and the ordering

Suppose $N$ is odd and $\sigma(N)=2N$. Index its prime divisors by the primes themselves. Put

$$
 a_p=v_p(N),\qquad S_a(x)=1+x+\cdots+x^a,\qquad
 M_{pq}=v_q(S_{a_p}(p)),\qquad D=\operatorname{diag}(a_p).
$$

There is one prime $E$ with odd exponent $\alpha$. In fact exactly one divisor sum is even, with valuation one at 2. The factors $E+1$ and $1+E^2+\cdots+E^{\alpha-1}$ show $E\equiv\alpha\equiv1\bmod4$. All other primes are called ordinary.

The column sums of $M$ are $a_q$. The directed graph with arrows $p\to q$ when $M_{pq}>0$ is strongly connected. Indeed for a sink component $C$ multiplication of the row equations gives

$$
 1<\prod_{p\in C}S_{a_p}(p)/p^{a_p}
 =2^{[E\in C]}\prod_{q\in C}q^{-\sum_{p\notin C} M_{pq}} .
$$

So every sink contains $E$ and has no incoming arrow from outside. This forces just one component.

Use the unique positive integer vector $w$ with relatively prime entries and

$$
                         Mw=Dw .
$$

Indeed $MD^{-1}$ is irreducible and column stochastic. Its stationary line is rational by linear algebra and has a positive vector by Perron–Frobenius. Apply $D^{-1}$ to that line and normalize. The same choice occurs in the [incidence construction](Incidence.pdf).

Set

$$
 f_{pq}=M_{pq}w_q,\quad x_p=p^{1/w_p},\quad R_p=\log x_p,\quad
 g_p=\log(S_{a_p}(p)/p^{a_p}).
$$

Both margins of $f$ are $a_pw_p$. We have $0<g_p<1/(p-1)$, $\sum_p g_p=\log2$, and

$$
 \sum_q f_{pq}(R_q-R_p)=g_p-[p=E]\log2. \tag{1}
$$

The $R_p$ are distinct by unique factorization. The maximum is at $E$ since every ordinary row has positive right side.

**Cut identity.** For $U=\{p:R_p\le t\}$ with $E\notin U$,

$$
 \sum_{p\in U}g_p=
 \sum_{p\in U,\ q\notin U} f_{pq}(R_q-t)
 +\sum_{p\notin U,\ q\in U} f_{pq}(t-R_q). \tag{2}
$$

Sum (1) and use the two equal margins to cancel the internal contributions after subtracting $t$. The identity also holds at one-sided limits, using the corresponding strict or non-strict cut. Both sums are nonnegative. Applying the cut at the lower end of an upward arrow or just below the upper end of a downward arrow gives

$$
                 M_{pq}w_q |R_p-R_q|<\log2 . \tag{3}
$$

In particular if $p\to q$ and $w_p\le w_q$ then $p<2q$.

## 2. The Euler row and the bottom row

For any positive integer $B$ supported on these primes let $c(B)=\sum_p w_p v_p(B)$. Write $m=\min w_p$, $W=\max w_p$.

**Proposition 1.** If $\alpha>1$, put $n=(\alpha+1)/2$. Then

$$
 c((E+1)/2)\le w_E-\Omega(n),\qquad
 w_E>\Omega(n)\log_2 E .
$$

There is also the bound

$$
 w_E>\log E\min\{E-1,(\tau(n)-1)/\log2\},
$$

where $\tau$ counts positive divisors.

**Proof.** We have $\log B\le c(B)R_E$ for every supported $B$, strictly if $B>1$ and $E\nmid B$. In the Euler output of weight $\alpha w_E$ separate $(E+1)/2$. Write the remaining quotient as a telescoping product of

$$
          \frac{E^{2d'}-1}{E^{2d}-1}
$$

along a chain from $d=1$ to $n$ with prime ratios $d'/d$. Each factor is greater than $E^{2(d'-d)}$, hence has weight at least $2(d'-d)w_E+1$. This proves the first inequality. Now

$$
 \Omega(n) R_E\le \log E-c((E+1)/2)R_E
 <\log(2E/(E+1))<\log2 .
$$

For the second bound factor the same quotient into $\Phi_d(E)\Phi_{2d}(E)$ for $d\mid n$, $d>1$. For $r>1$ put

$$
 \Delta_r=\log\Phi_r(E)-\varphi(r)\log E
 =\sum_{j\mid r}\mu(r/j)\log(1-E^{-j}).
$$

The first nonzero index is $s=r/\operatorname{rad}(r)$. Its term has magnitude at least $E^{-s}$, and the absolute tail is at most $E^{-s} E/(E-1)^2<E^{-s}$ since $E\ge5$. Thus the sign is $-\mu(\operatorname{rad}(r))$. Also $|\Delta_r|<1/(E-1)$. Indeed, terms after the first with the same sign require $j/s$ to be a squarefree divisor with a positive even number of prime factors, so $j\ge6$. Their absolute sum is at most $E^{-6}/(1-E^{-1})^2<1/(2E^2)$, while $-\log(1-E^{-1})\le 1/(E-1)-1/(2E^2)$ by the power series.

As $n$ is odd, each pair has one positive and one negative correction. If $R_E\ge1/(E-1)$, the positive member needs one extra weight unit beyond its degree times $w_E$, and the negative one cannot save a unit. This gives the first argument with $\tau(n)-1$ in place of $\Omega(n)$. For $R_E<1/(E-1)$ the asserted bound follows directly. $\square$

**Proposition 2.** Let $p$ minimize $R$. Among divisors $B$ of $S_{a_p}(p)$ with $B\le p$, all the weights $c(B)$ are distinct and less than $w_p$. There is no divisor of weight $w_p$ even without the size restriction. In particular if $a_p=2$ then

$$
                   w_p\ge \tfrac12 \tau(p^2+p+1).
$$

**Proof.** This row is ordinary. Every divisor satisfies

$$
       0\le\log B-c(B)R_p\le g_p ,
$$

with strict lower bound for $B>1$, by taking part of the sum (1). A divisor of weight $w_p$ would be odd and strictly between $p$ and $p+2$, since $\exp(g_p)<p/(p-1)$. Two different divisors of equal weight and size at most $p$ would have larger-to-smaller ratio at least $1+2/p>p/(p-1)$. For a square base the divisor sum lies strictly between $p^2$ and $(p+1)^2$, giving the last assertion. $\square$

A related observation uses the smallest prime $u$ of **minimum weight**. Its row has fewer than $a_u$ outgoing odd factors counted with multiplicity. Indeed the sum of their weights is $a_um$, so equality in the count would force all the factors to have weight $m$ and exceed $u$. Their product would be at least $(u+2)^{a_u}>S_{a_u}(u)$. In particular uniform weights are impossible by summing the column counts.

## 3. Suppliers of one prime

The next estimate uses actual labels and holds without a weight bound. It also works for prime lists unrelated to perfection.

**Proposition 3.** Fix an odd prime $P$, an exponent $a\ge1$ and any finite set $Q$ of distinct primes other than $P$. Write $a+1=P^s d$ with $P\nmid d$, let $k_q=v_P(S_a(q))$, and put $h=\gcd(d,P-1)-1$. There is a subset $J\subset Q$ of size at most $h$ such that

$$
 \sum_{q\in Q} k_q\log P
 \le s|Q|\log P+\sum_{q\in Q}\log q
        +\sum_{q\in J}(k_q-s)\log P . \tag{4}
$$

One can take the largest prime with positive excess in each nontrivial root class, as specified below. In particular the final sum is at most $h(a\log(\max Q)+\log2)$ for nonempty $Q$.

**Proof.** For $q\equiv1\bmod P$ we have $k_q=s$ by lifting the exponent. For a different residue, a positive valuation requires $q^d\equiv1\bmod P$, and then $k_q=s+v_P(q^d-1)$. There are $h$ possible nontrivial residues. Each is a simple root of $X^d-1$ and lifts uniquely at each power of $P$ since the derivative is a unit there.

For each such class consider just those $q$ for which $(k_q-s)\log P>\log q$. The intervals

$$
                       (\log q,(k_q-s)\log P]
$$

are disjoint within the class. Otherwise, for $q<q'$ with overlap, both would be positive integers smaller than $P^{\min(k_q,k_{q'})-s}$ and congruent modulo that number by uniqueness of lifting. This is impossible. Thus the excesses in that class sum to at most the right endpoint for its largest **selected** prime. Use these primes for $J$. This proves (4). The last bound follows from $P^{k_q}\le S_a(q)<2q^a$. $\square$

For instance, in any odd perfect number with ordinary exponents in a fixed finite set $\mathcal A$, apply this to $P=E$ with $Q$ the primes of each ordinary exponent. If $E>\max\mathcal A+1$, then

$$
 \alpha\log E\le \sum_{q\ne E}\log q+
      \sum_{a\in\mathcal A} a\big(a\log P_{\max}+\log2\big),
$$

where $P_{\max}$ is the largest prime factor. The first sum is over prime divisors of $N$. Each prime is charged once there, and the second term uses at most $\sum_{a\in\mathcal A}a$ exceptional suppliers. For variable $E$ the constants in this estimate are independent of the number of prime divisors.

## 4. Square and sixth-power bases

Assume from now on that all ordinary exponents are 2 or 6. Write $A$ for the set of square bases, $B$ for the set of sixth-power bases, $a=|A|$, $b=|B|$. Call $p\in A$ long if $\Omega(S_2(p))\ge3$ and let $\ell$ count these bases.

Use [the least-prime computation and congruence argument](Lengths37.md). Every prime in the support exceeds 1,000. Members of $A$ are $-1\bmod3$, members of $B$ are outside $1\bmod7$, and $E\equiv1\bmod3$. The odd output of each ordinary row goes only to the other type or to $E$. An $A$ output goes to primes $1\bmod3$, a $B$ output to primes $1\bmod7$. No bound on $\alpha$ is assumed.

Every short $A$ row has a target larger than its base. Such a target has at most one smaller $A$ supplier. Indeed for two smaller primes $p,p'$ the two roots of $X^2+X+1$ give $p+p'+1=q$, inconsistent modulo 3. Thus one can choose distinct larger targets, all in $B\cup\{E\}$, giving

$$
                        a-\ell\le b+1 . \tag{5}
$$

**Theorem 4.** If $W<2m$ then

$$
               a\ge 2b-12,\qquad \ell\ge b-13 .
$$

In all cases $W/m\ge3/2$.

**Proof.** The maximum at $E$ gives $q\le E^{w_q/w_E}<E^2$ for every $q\in B$. At most six such primes can have $E^2\mid S_6(q)$ by the unique lifts of the nontrivial seventh roots modulo $E$. For each other $q\in B$ the number of copies going to $A$ is even, since $S_6(q)\equiv1\bmod3$ and $E\equiv1\bmod3$. Two or fewer would give at most three outgoing copies in total, of total weight at most $3W<6m$, contradicting $6w_q$. Thus $2a\ge4(b-6)$ and (5) gives the second inequality.

If $W/m<3/2$ there can be no long row since its weight would be at least $3m>2W$. Then $b\le13$ and $a\le14$. This violates $\log2=\sum_p g_p<28/1000$. $\square$

More generally if $W/m<2$ then $a+b+1>1000\log2$ and $\ell\ge\max\{a-b-1,b-13\}$. For example these two estimates already give $\ell\ge222$.

## 5. An estimate with unrestricted weights

Put $H_A=\sum_{p\in A}\log p$, $H_B=\sum_{q\in B}\log q$, and let $H_{\rm long}$ be the part of $H_A$ from long rows.

**Theorem 5.** If $B$ is nonempty there exists a subset $J\subseteq B$ with $|J|\le6$ such that

$$
 H_{\rm long}>
 \frac32 H_B-\log E-\frac12\sum_{q\in J} v_E(S_6(q))\log E .
 \tag{6}
$$

In particular each unbounded family with $\log P_{\max}=o(H_B)$ has $H_{\rm long}\ge(3/2-o(1))H_B$.

**Proof.** The output of all $B$ rows is supported on $A\cup\{E\}$. The $A$ columns each take only two copies. Using (4) for $P=E$ and exponent 6 gives

$$
 6H_B<\sum_{q\in B}\log S_6(q)
 \le 2H_A+\sum_{q\in B}v_E(S_6(q))\log E
 \le 2H_A+H_B+\sum_{q\in J} v_E(S_6(q))\log E .
$$

The matching behind (5) gives $H_A-H_{\rm long}\le H_B+\log E$. Substitution proves (6). The last assertion follows from $v_E(S_6(q))\log E<6\log P_{\max}+\log2$. $\square$

These results leave the possibility of large weight variation and many long rows. In (6) even a few exceptional suppliers could carry a substantial share of the logarithmic mass. The arguments give necessary conditions. They do not exclude the mixed exponent set or settle the general existence question. The draft has not been peer reviewed or verified in a proof assistant.
