# Small prime divisors and a forced factor of the sum at 7

**Jacob Sussman** · AI-assisted proof draft for review · [Standalone verifier](source/Seven-source/verify.mjs)

Let $N$ be odd with $\sigma(N)=2N$. For primes $p\mid N$ write $a_p=v_p(N)$, $n_p=a_p+1$, and $S_b(p)=1+p+\cdots+p^b$. Write $Y,P$ for the smallest and largest prime divisors, respectively, and $E$ for the unique prime of odd exponent. All other prime divisors are ordinary. Use the [positive graph weights](Weights.md)

$$
      \sum_{q\mid N}v_q(S_{a_p}(p))w_q=a_pw_p,\qquad
      \lambda=\frac{\max w_p}{\min w_p}.
$$

**Theorem 1.** Suppose each ordinary length $n_p$ is divisible by 3 or 7. At 3 and 7 themselves, if present, assume that the only prime factors of the length are 3 and 7. Then the following hold.

1. If $7\nmid N$, then $Y>1000$.
2. If $7\mid N$, then $n_7=7^j$ or $3\cdot7^j$ with $j\ge2$, and $\lambda>21.87$. In the second case $3\mid N$ and $n_3$ is a power of 7.
3. If $7\mid N$ and $E>10^6$, then $n_7$ is a power of 7. If 3 is present its length is also a power of 7.

**Corollary 2.** Suppose every ordinary length has all prime factors in $\{3,7\}$. If $\lambda\le21.87$ then $\log P<7501\lambda$, and there are only finitely many such $N$.

More generally, along any sequence in this family with bounded $\lambda$ and $P\to\infty$, eventually $7\mid N$, $n_7=7^j$ for $j\ge2$ and either $3\nmid N$ or $n_3=7^i$ for $i\ge1$. These conditions apply to the prime divisors of each member of the sequence.

Indeed, if $Y>1000$ use [the bound for lengths supported on 3 and 7](Powers.md), which also explains why bounded $P$ implies finiteness. The maximum of $\log p/w_p$ is at $E$ by the [weight identity](Weights.md), giving $\log P\le\lambda\log E$. Hence if $E\le10^6$ then $\log P<14\lambda$. Theorem 1 now gives the corollary.

## 1. Mandatory divisors and exact capacities

As $v_2(\sigma(N))=1$, there is exactly one odd exponent. At that exponent factor the geometric sum as $(E+1)(1+E^2+\cdots+E^{a_E-1})$. This gives $E\equiv a_E\equiv1\bmod4$. Thus neither 3 nor 7 can be $E$.

The computation extends the [search for exponents 2 and 6](Lengths37.md). The change is that if $b+1\mid n_p$, then

$$
      S_b(p)\mid S_{a_p}(p),\qquad
      S_b(p)/p^b\le S_{a_p}(p)/p^{a_p}.
$$

This provides a compulsory divisor and an abundancy lower bound, even if $a_p$ is much larger than $b$. At ordinary primes other than 3 and 7 use the two choices $b=2$ and $b=6$. A true length can satisfy both. Neither sets an upper limit on the exponent there.

At $E$ the marker $b=1$ uses $(p+1)/2$ for the odd divisor and $(p+1)/p$ for abundancy. Only one Euler assignment is allowed and it requires $p\equiv1\bmod4$. At 3 and 7 use prescribed lower exponents $t,u$ with separate capacities. A capacity is zero for an absent prime, the actual exponent for an exact case, and infinite where only a divisor of the length is imposed.

The search records required primes together with a lower bound on the copies already supplied to each. Assigning a row adds its certified odd prime factors with multiplicity. If a cofactor is unresolved it is ignored. The product of the selected odd outputs divides $N$, so the lower bounds cannot exceed any known capacities. The following rules close branches.

* A required prime is absent by hypothesis or below the proposed least prime.
* An incoming count at 3 or 7 exceeds its capacity, or a proposed choice sends another copy to a full capacity.
* The product of abundancy lower bounds exceeds 2. Even before assignment a required prime contributes at least $(p+1)/p$.
* No admissible choice remains for a required prime.

The search selects one unassigned prime at each step and considers all its surviving choices. A fully assigned state without a contradiction stops verification with an error. An actual solution would retain a path at every step, so exhaustion proves exclusion.

## 2. Prime checks

Generate primes through $10^6$ by Eratosthenes. After trial division, any remaining cofactor larger than 1 and below $999983^2$ is prime. Extra factors, including $329422297$ in $S_6(4733)$, are checked for primality and divisibility. Larger prime certificates factor $n-1$ and verify that the given base has order $n-1$ modulo $n$. This forces the unit group to have at least $n-1$ elements.

When the proposed least prime is above 7, any prime $q\equiv1\bmod21$ in a selected output must be $E$. Either ordinary choice would send a copy to 3 or 7. For thirteen values of $p$ the verifier certifies $S_6(p)$ prime and in this class. It can then reject the choice if the Euler slot is taken, the prime fails the congruence modulo 4, or its successor has an odd prime factor below the proposed minimum. At $p=863$ the verifier also proves the odd half of that successor is a distinct prime in the same class, which would require a second Euler prime.

## 3. Computation with unrestricted Euler prime

When 3 and 7 are absent the start at 5 takes five calls. The 164 possible least primes from 11 through 1000 take 458 calls in total. All close.

If 3 is present, the five lower exponents $t=2,6,8,20,48$ cover the smooth possibilities there. The first two stand for the exact lengths 3 and 7. The last three mean respectively $9\mid n_3$, $21\mid n_3$, $49\mid n_3$, without an upper capacity. With 7 absent the five starts close in $19,92,4912,2554,229$ calls, proving the first assertion.

When both 3 and 7 are present use the same five cases at 3 with the following cases at 7. The entries are recursive call counts, including calls rejected at entry. The first four columns prescribe exact exponents $u$ at 7. The last two mean $27\mid n_7$ and $63\mid n_7$ respectively, without an upper capacity.

| $t$ | $u=2$ | $6$ | $8$ | $20$ | $26$ | $62$ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 34 | 870 | 13 | 64 | 3 | 3 |
| 6 | 526 | 14883 | 647 | 97392 | 58 | 576 |
| 8 | 42 | 2145 | 3 | 3 | 3 | 3 |
| 20 | 43 | 2278 | 3 | 3 | 3 | 3 |
| 48 | 1788 | 318324 | 27798 | 894738 | 525 | 2421 |

Every case closes. Every smooth multiple of 9 is either 9 or divisible by 27 or 63. The table also excludes lengths 3, 7 and 21 at 7. If 3 is absent, $3\nmid n_7$ since $7\equiv1\bmod3$, and the exact case $n_7=7$ closes in 82 calls.

It follows that whenever 7 is present, $n_7=7^j$ or $3\cdot7^j$ for $j\ge2$. In the second case 3 is present. Repeat with $u=20$ as a lower exponent and no upper capacity at 7. The three cases $t=2,8,20$ close in $64,3,3$ calls. They cover all lengths at 3 divisible by 3, leaving only powers of 7.

## 4. Additional exclusions if the Euler prime exceeds one million

Use the same search allowing Euler assignments only at primes greater than $10^6$. In each row below 3 and 7 are both present and the capacity at 7 is infinite. A star marks a lower exponent with no upper capacity at 3. The other values of $t$ are exact.

| $t$ | $u$ | Calls | Maximum depth |
|---:|---:|---:|---:|
| 2 | 48 | 36163 | 66 |
| 8 | 48 | 31145 | 53 |
| 20 | 48 | 68067 | 68 |
| 62 | 48 | 111667 | 63 |
| 26* | 48 | 33 | 8 |
| 146* | 48 | 137 | 9 |
| 6 | 146 | 331330 | 67 |
| 48* | 146 | 7701 | 33 |

The first six rows use $49\mid n_7$, proved in Section 3. They exclude every length at 3 divisible by 3, since a smooth multiple of 3 is exactly $3,9,21,63$, or divisible by 27 or 147. Thus $n_3$ is a power of 7 whenever 3 occurs.

If $3\mid n_7$, then $147\mid n_7$ and 3 is present. The last two rows exclude $n_3=7$ and $49\mid n_3$. This proves the third assertion.

## 5. One forced prime gives a weight bound

Let $7\mid N$. A single prime in the mandatory part of the row at 7 suffices. The verifier checks, with the order witness 3, that

$$
       Q=6106505825833677713
$$

is prime and divides $(7^{49}-1)/6$. Therefore $7\to Q$ in the prime divisor graph. On every arrow $p\to q$ the [cut inequality, equation (3)](Weights.md) gives

$$
         \left|\log q-\frac{w_q}{w_p}\log p\right|<\log2 .
$$

Consequently

$$
      \lambda\ \ge\ \frac{w_Q}{w_7}\
        >\frac{\log(Q/2)}{\log7}
        >\frac{2187}{100}.
$$

The final comparison uses $Q^{100}>2^{100}7^{2187}$ in integer arithmetic. This completes Theorem 1. $\square$

## 6. Reproduction and remaining cases

Run the [verifier](source/Seven-source/verify.mjs) in Node.js with no dependencies. The abundancy comparisons, divisor sums and large order tests use BigInt. Small prime labels used in branching are below $10^{12}$ and the selection scores are below $2^{53}$. The first part takes 1,373,616 calls and the large-Euler part 586,243. The maximum depth is 68.

The searches prove only the listed exclusions. In particular $7\mid N$, $n_7=7^j$ with $j\ge2$ and either 3 absent or $n_3$ a power of 7 remain possible under these tests. The growth of the weight ratio is also unrestricted in the general problem. This draft has not been peer reviewed or verified in a proof assistant.
