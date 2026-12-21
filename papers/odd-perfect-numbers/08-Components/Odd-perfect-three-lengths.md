# Higher powers of 3 and forced fourth powers

Research note · 20 December 2026

The arguments below use elementary divisibility and a finite certificate. They do not assume abc, Ore, or a bound on the size of an odd perfect number. They are subject to independent review. No priority or formal verification is claimed.

## 1. Conditions on an odd perfect number with arbitrary other exponents

Let $N$ be odd and perfect, with $3^a\parallel N$, $a>0$. Write $n=a+1$, and $I(z)=\sigma(z)/z$. Exactly one exponent of $N$ is odd. Its prime $q$ and exponent $e$ are both $1\bmod4$, since $\sigma(N)=2N$ and for an odd exponent the divisor sum factors as $(q+1)(1+q^2+\cdots+q^{e-1})$. Thus $a$ is even. For every $d\mid n$,
$$
R_d=(3^d-1)/2\mid\sigma(3^a).
$$
Every odd prime factor of a component sum divides $N$, and the sum of its valuations across those sums equals its exponent in $N$.

**Local conclusion.** For each odd prime $d<157$ dividing $n$, at least one prime in the corresponding list in CUTS in the checker has a positive even exponent at least four in $N$. There are 35 lists and 98 distinct primes in their union. Other exponents are unrestricted. Selected rows are

| $d$ | At least one base with even exponent $\ge4$ |
|---|---|
| 5 | 11 |
| 11 | 7, 23, 79 |
| 37 | 139, 499, 13097927 |
| 43 | 7, 67, 431 |
| 53 | 7, 107 |
| 83 | 7, 12119 |
| 131 | 7, 263 |
| 151 | 67, 1511 |

In particular, if 3 is the only base with even exponent greater than two, every prime divisor of $a+1$ is at least 157. The same conclusion holds if just the 98 listed primes have no even exponent above two. This is a conditional restriction on the factorization. It gives no universal lower bound of 156 on $v_3(N)$.

### Two small cases by hand

If $5\mid n$, then $R_5=121$, so $11^2\mid N$. Put $b=v_{11}(N)$, necessarily even. If $3\mid b+1$, then $7\cdot19=\sigma(11^2)\mid\sigma(11^b)$. Both bases are $3\bmod4$ and must occur to at least the second power. The contradiction is
$$
2=I(N)\ge I(3^4)I(11^2)I(7^2)I(19^2)=127/63>2.
$$
Therefore **$3\nmid b+1$ and $b\ge4$**.

If $11\mid n$, then $23\mid R_{11}=23\cdot3851$. If 23 and 79 both have exponent two once present, $\sigma(23^2)=7\cdot79$ and $\sigma(79^2)=3\cdot7^2\cdot43$ supply three factors of 7. Since 7, 23, 79 are all $3\bmod4$, the row follows. More generally, if both exponent lengths at 23 and 79 are divisible by three, the same argument forces $7^4\mid N$.

### A further supply condition when $5\mid n$ and $5\mid b+1$

This includes $b=4$. Now $5\mid\sigma(11^b)$ since $\sigma(11^4)=5\cdot3221$. We have $5\parallel N$ because
$$
I(3^4)I(11^2)I(5^2)=4123/2025>2.
$$
Thus 5 is the special prime. Also $11\nmid n$, since otherwise 23 is present and $I(3^4)I(11^2)I(5)I(23)=2128/1035>2$. Writing $n=5u$, the quotient $R_n/R_5$ is $u\bmod11$ because $3^5\equiv1\bmod11$. Consequently $v_{11}(\sigma(3^a))=2$ exactly.

The remaining $b-2$ factors of 11 must all come from components outside $3,5,11$. No ordinary square can supply 11, since an order dividing both 3 and 10 is one and $1+1+1\not\equiv0\bmod11$. At least one further prime $p$ therefore has even exponent $c\ge4$. For every such supplier either

* $p\equiv1\bmod11$ and $11\mid c+1$, or
* $p$ has order 5 modulo 11 and $5\mid c+1$.

Indeed the order divides 10 and the odd number $c+1$. The second case also requires $p\not\equiv1\bmod5$, since the only available factor of 5 is already supplied by 11. In the special case $b=4$ a lone supplier must supply $11^2$. Testing this order condition modulo 121 is a possible next step. For example if $p\equiv1\bmod11$ then the binomial expansion of the geometric sum modulo 121 gives $121\mid c+1$ when it supplies $11^2$.

## 2. The separate deficient-number question

For odd $m>1$, put $U/D=I(m)$ in lowest terms, $X$ the odd part of $U$ and $Y=\min_{p^b\parallel m}p^b$. Consider the hypotheses from Odd-perfect-smallest-component.md
$$
4/3<I(m)<2,\quad X=t^j>1\ (t\text{ prime}),\quad
\gcd(m,X)=1,\quad\sigma(mX)\equiv2\bmod4.
$$
Deleting the smallest full prime power $x$ from an odd perfect number gives $I(m)=2x/\sigma(x)$, hence $X=x<Y$ since $x$ is coprime to its own sum. The question asks whether $X<Y$ is impossible under the displayed hypotheses alone.

**Extension.** Suppose $3^a\parallel m$ with even $a\ge4$ and every other positive even exponent equal to two. An odd exponent at another prime is allowed without a size bound. If $X<Y$, then $n=a+1\ge157$. Moreover, putting $E=\{3,5,7,13,71,103\}$,

1. No odd prime below 157 outside $E$ divides $n$.
2. No two distinct members of $E$ divide $n$, and none of $9,25,49,169$ divides $n$.
3. The exact values $n=5,7,13,71,103$ are excluded.

For the lower bound, an odd $n$ between 5 and 155 satisfying the first two restrictions would have to be one of the five exact values. Powers $71^i,103^i$ with $i\ge2$ have not been excluded this way. In fact the proof only needs the restriction on even exponents at the primes in PRIMES other than 3, since no other primes are assigned by the checker. The preceding quadratic-components note covers the case $a=2$ when all even exponents equal two.

## 3. Certificate and proof of coverage

Run **python3 -B verify_three_lengths.py** with assertions enabled. The file uses only Python's standard library. The discovery computations used partial factorizations. The certificate checks a fixed set of 192 primes, independently of any factorization software. Small primes use trial division. For each larger candidate $p$ it recursively checks the distinct primes of $p-1$, divides them out completely, and finds a unit whose order is $p-1$ by testing the powers $(p-1)/r$ for every prime $r\mid p-1$. A composite $p$ has fewer than $p-1$ units, so the test proves primality.

For each divisor condition $d\mid n$ begin with the prime valuations found by dividing $R_d$ by the certified primes and the lower bound $I(3^{d-1})$. For the five exact cases use $a=d-1$ and additionally enforce $X<3^a$ and the valuation limit at 3. These last two checks are omitted for the infinite divisibility classes. The forced valuations are always lower bounds. No step assumes an unfactored remainder is prime or that all factors have been found.

Process the smallest unassigned forced prime other than 3, branching over all possible roles.

* An even exponent at a restricted base $p$ must equal two under the negation of the local conclusion, or by hypothesis in the deficient calculation. Add the factors of $p^2+p+1$ and multiply the abundancy lower bound by $I(p^2)$. The accumulated valuation at $p$ cannot exceed two. In the direct calculation, an even exponent outside the chosen list uses only the bound $I(p^2)$, without adding factors or testing capacity.
* A special prime may be assigned once when $p\equiv1\bmod4$. Add the factors of $(p+1)/2$ and the lower bound $I(p)$. Its true odd exponent may be arbitrarily large.
* In a deficient calculation one external prime $t$ can occur. This is the only possible odd prime outside $m$ in $\sigma(m)$ because $U$ is the reduced numerator. If $m$ is square, $t$ is special in $mX$ and $t\equiv j\equiv1\bmod4$. If $m$ is nonsquare, $j$ is even. Round its accumulated valuation upward to the smallest permitted exponent. Its power must be strictly below every assigned full component. No external prime is allowed in the direct calculation.

The valuation capacity for an internal base in the deficient cases follows from $\gcd(X,m)=1$. Each contributing sum is counted only once. An abundancy lower bound above two is impossible, as is equality for deficient inputs. Branches may end before all actual primes have been seen. If processing ever exhausts the forced primes without a contradiction the checker fails. Thus a genuine input would follow a branch that cannot be discarded, even with unobserved factors and arbitrarily large primes.

| Calculation | Starting cases | Leaves | Excess valuation at a square | Excess at 3 | Numerator too large | Abundancy |
|---|---:|---:|---:|---:|---:|---:|
| Square $m$ | 53 | 198 | 36 | 1 | 112 | 49 |
| Nonsquare $m$ | 53 | 1361 | 84 | 10 | 1071 | 196 |
| Direct $N$ with the individual lists | 35 | 126 | 24 | 0 | 0 | 102 |

The lists were reduced by dropping assumptions and rerunning the search. Minimality is not asserted. These are finite certificates for the stated families, not a search through integers up to a cutoff.

## 4. Open work

The general denominator bound $m\le10^{16}\operatorname{rad}(m)D^3$ and the general smallest-component question remain open here. The argument does not yield the reverse implication for Ore. A concrete next step is to extend the direct conditions to exponent lengths at 11 and 23, then distinguish a prime that needs a fourth power because its incoming valuation is too high from one whose length must avoid a small divisor because of its outgoing sum. The latter restriction persists at many higher exponents. For the deficient question, a major remaining case is a large prime length whose $R_d$ has few accessible factors, especially when one can be the external prime.
