# When two different divisor sums must supply the same prime

Research draft · 20 December 2026

## Main findings for review

Write $a_p=v_p(n)$, $D=n/\gcd(n,\sigma(n))$, $U=\sigma(n)/\gcd(n,\sigma(n))$, and $H=n/\operatorname{rad}(n)$. An **odd hit** at $q$ from $p$ means $v_q(\sigma(p^{a_p}))$ is odd. A pair requires two distinct source primes. One source contributing $q^2$ does not qualify.

Set $Y=10^8$ and $T=360\,000\,000\,000$. Suppose $N$ is odd perfect with special prime $\pi$ and **each nonspecial $a_p+1$ divisible by 3 or 5**. The following are proposed necessary conditions using the finite inputs below.

* Over **4.1 billion distinct nonspecial primes $q>T$** receive an odd hit from each of two sources or satisfy $q\mid a_p+1$ and $q\mid\sigma(p^{a_p})$ for some nonspecial $p>T$. Each target in the latter alternative divides both $N$ and $\tau(N)$.
* If every nonspecial $a_p+1\le 3T$, or if each has only 3 and 5 as prime factors, the pair conclusion alone holds. This includes exponents 2 and 4. The special exponent can be arbitrary within Euler's conditions.
* If at most four billion such targets have pairs, **over 4.68 billion** distinct nonspecial sources $p>T$ have $a_p+1>3T$ and share a prime $q>T$ between $a_p+1$ and $\sigma(p^{a_p})$. The $q$ in this last assertion need not be distinct.
* A version for general integers below gives a direct lower bound for $D$ when pairs and common factors with shifted exponents are scarce. The last section connects the argument to the original denominator conjecture.

Without the prior finite sieve counts the proof still gives over **two million** targets above $Y$ with the corresponding alternatives at cutoff $Y$. These results are separate from the prior lower bound on squares supplied by the special component. Neither argument implies the same primes are counted by both.

These are pencil-and-paper arguments with numerical checks, subject to review. No formal verification or priority claim. No contradiction or example violating the proposed uniform denominator bound has been obtained.

## A statement independent of perfection

Consider an odd integer $n$ with the following properties.

1. Every odd prime dividing $n\sigma(n)$ exceeds $Y$. The odd part of $U$ has at most one distinct prime divisor.
2. With at most one exception among the primes of $n$, all exponents are even and each $a_p+1$ is divisible by 3 or 5. Call these nonexceptional primes the sources. Their reciprocal sum exceeds $0.69314$.
3. Set aside as possible **targets** the exceptional prime and the odd prime of $U$ if present. There are at most two set-aside targets. This does not remove the latter prime from the source list if it qualifies as a source.

Then over $4.1\cdot10^9$ distinct remaining primes $q>T$ in $\gcd(n,\sigma(n))$ satisfy at least one of

* $q$ receives two odd hits from distinct prime components of $n$,
* $q\mid a_p+1$ and $q\mid\sigma(p^{a_p})$ for a source $p>T$,
* $q\mid D$.

Consequently, if at most four billion distinct targets qualify under the first two alternatives together, then
$$
D>T^{100\,000\,000}.
$$
In the second alternative produced by the proof, $a_p+1$ is divisible by $jq$ for $j=3$ or 5, so $a_p+1>3T$.

For the stated family of odd perfect numbers, [Fletcher, Nielsen and Ochem, Main Theorem](https://www.lirmm.fr/~ochem/opn/OPNS_Adam_Pace.pdf) gives the lower bound on the least prime. The only odd prime factors of $N\sigma(N)$ are those of $N$. Euler's parity condition follows since exactly one component divisor sum is even. Natural logarithms give
$$
\log 2<\sum_{p\mid N}-\log(1-1/p)
\le\sum_{p\mid N}1/p+\sum_{k>Y}1/(k(k-1)).
$$
After removing the special prime and even one further prime, the remaining sum exceeds $0.69314$. Thus both $N$ and **every** deletion $n=N/x$ of one full prime power meet the hypotheses, since $\sigma(n)\mid 2N$ and $U=2x/\gcd(2,\sigma(x))$ for a deletion. For $N$ itself, $D=1$.

## Why odd hits are unavoidable

Give a source $p$ label $j=3$ if possible and $j=5$ otherwise, with $j\mid a_p+1$. Write $F_j(X)=1+X+\cdots+X^{j-1}$. Then $F_j(p)\mid\sigma(p^{a_p})$, so $p\not\equiv1\pmod j$. Any prime $q\mid F_j(p)$ exceeds $Y$, and $p$ has order $j$ modulo $q$. Thus $q\equiv1\pmod j$. Outside the two set-aside targets, $q$ belongs to $n$ and must have the opposite label. Such a $q$ can receive factors of $F_j$ from only one label. There are at most $j-1$ corresponding root classes modulo $q$.

Let $s_p$ be the squarefree part of $F_j(p)$, retaining only primes of odd valuation. It is greater than one. For $j=3$ use consecutive squares $p^2,(p+1)^2$. For $j=5$ use $u=p^2+(p+1)/2$ and $0<u^2-F_5(p)=(p-3)(p+1)/4<2u-1$.

For $q\mid s_p$, lifting the exponent at the odd prime $q$ gives
$$
v_q(\sigma(p^{a_p}))=v_q(F_j(p))+v_q(a_p+1).
$$
Indeed $q\nmid j(p-1)$ and one lifts from $p^j-1$. If $v_q(a_p+1)$ is odd, the shifted-exponent alternative holds. Otherwise this is an odd hit. For a target outside the exceptions and outside $D$, $v_q(\sigma(n))=a_q$ is even, forcing another odd hit. This proves the classification once enough distinct $q$ occur in the $s_p$.

## Sparsity for a fixed squarefree part

For any fixed $s\ge1$ and $X\ge1$, the sum of $1/p$ over integers $p\ge X$ for which either $F_j(p)=s y^2$ with integer $y>0$ is at most $120X^{-1/3}$.

On $[X,2X)$, the ordinate $y$ differs by less than $1/X$ from
$$
(p+1/2)/\sqrt{s}\quad\text{or}\quad(p^2+p/2+3/8)/\sqrt{s},
$$
respectively. Subtracting the squares of the numerators from $F_j(p)$ leaves $3/4$ and $5p/8+55/64$. Divide these errors by the sums of the relevant square roots and by $\sqrt s$.

Fix a label and an interval of length $L=X^{1/3}/2$. For any four points the determinant with rows $(1,p,p^2,y)$ is an integer. Subtract the approximating polynomial from the last column. Expansion gives absolute value at most $4L^3/X<1$ by the Vandermonde formula. The determinant vanishes. Given three points with distinct abscissae, all the points therefore lie on a common quadratic $R$ of degree at most two. The polynomial $F_j-sR^2$ has degree at most four and is nonzero because $F_j$ has simple roots. Hence at most four points occur per interval. At most $2X^{2/3}+1$ intervals suffice per label. Summing the resulting $24X^{-1/3}$ reciprocal bound over dyadic intervals proves the assertion.

## Distributing reciprocal mass

Consider any subset of sources $p>T$ for which all $s_p$ use primes from a fixed set of at most five billion elements. Write $t_p=\omega(s_p)\ge1$ and $A=99$. At each $t\ge1$ there are at most $(5\cdot10^9)^t$ possibilities for $s_p$. By sparsity the entire contribution from $p>\exp(At_p)$ is bounded by
$$
120z/(1-z)<0.003,\qquad z=5\cdot 10^9\exp(-33).
$$
For the remaining sources split $1/p$ equally among the $t_p$ prime factors of $s_p$. Each receives at most $w(p)/p$ with $w(p)=\min(1,A/\log p)$. The weight makes it possible to sum over progressions without any upper bound on the source primes.

## Cost per root class

For one root class modulo $q$ of label $j$ and $p>T$, the following upper bounds hold for the assigned mass, after excluding the preceding tail.

| Target | Label 3 | Label 5 |
|---|---:|---:|
| $Y<q\le T$ | $1/T+B_3/q$ | $1/T+B_5/q$ |
| $q>T$ | $C/T$ | $C/T$ |

Use $L_0=3.655$, $B_3=0.823+L_0$, $B_5=2.209+1.5L_0$, $C=2.841+1.5L_0$.

For $p\ge jq e^7$ there are $j-2$ allowed classes modulo $jq$, since $p$ avoids 0 and 1 modulo $j$. In each, apply the [Montgomery–Vaughan Brun–Titchmarsh inequality, stated as Theorem 2.5 here](https://personal.math.ubc.ca/~dghioca/papers/plane_curves_giving_rise_to_blocking_sets.pdf) to bound the count through $x$ by $2x/(\varphi(jq)\log(x/(jq)))$. With $v=\log(x/(jq))$, replace $w$ by the larger $W(v)=\min(1,A/v)$. Partial summation against $W(v)/x$ drops a nonpositive lower boundary term and the upper one tends to zero. The integral factor is
$$
\int_7^\infty (W-W')\,dv/v=\log(A/7)+1+1/(2A)<L_0.
$$
The total per root here is at most $L_0/(q-1)$ for label 3 or $1.5L_0/(q-1)$ for label 5.

For $T<p<jq e^7$ start at the first candidate $p_0>T$ of the requisite parity in the root class. For label 3 also impose $p_0\equiv2\pmod3$. Write the progression as $p_0+dqn$ for $n\ge0$, with $d=6$ or $2$ respectively. Since $e^7<1100$, the indices are bounded by 550 or 2750. Coprimality of the prime candidate to the wheel modulus $M$ is equivalent to $\gcd(n+b,M)=1$ for a fixed shift $b$, since $dq$ is invertible modulo $M$.

When $q\le T$, charge $1/T$ for index zero. For $n\ge1$ use $1/(dnq)$. When $q>T$, use $1/((1+dn)T)$ from index zero. For label 3 the first estimate with $1/q$ replaced by $1/T$ already suffices here. The verifier maximizes the sums of the following weights over all cyclic shifts with the coprimality restriction, rounding each weight up at scale $10^9$.

| $d$ | $M$ | indices | weight | maximum rounded numerator |
|---:|---:|---:|---:|---:|
| 6 | 5005 | 1 to 550 | $1/(6n)$ | 822472382 |
| 2 | 15015 | 1 to 2750 | $1/(2n)$ | 2208811077 |
| 2 | 15015 | 0 to 2750 | $1/(2n+1)$ | 2840068458 |

The rounding slack in the displayed $B_3,B_5,C$ covers $q/(q-1)\le 1+1/Y$ in the integral. Each set-aside prime costs at most $6C/Y$ using the large-target argument with starting point $Y$.

## Two count bounds

**Short version.** Replace $T$ by $Y$ throughout the distribution and large-target argument. If at most two million ordinary targets appear, the mass is at most $0.003+(4\cdot2\cdot10^6+12)C/Y<0.669$. This contradicts the source hypothesis. The proof up to here uses no previous finite enumeration of source primes.

**Long version.** Use the prior finite sieve on page 3 of Odd-perfect-prime-squares.pdf. Its inputs are in Special-prime-extended.zip. The programs count_prime_squares.cpp and count_progressions.cpp retain primes in $(Y,T]$ passing the necessary tests that the indicated $F_j$ has no prime factor through $Y$. The archived outputs match the local logs. I checked the residue assignments, the two sieve programs and the use of their totals. I did not regenerate the full sieves in this run.

| Eligible source residue modulo 30 | Count used | Reciprocal sum upper bound |
|---|---:|---:|
| 11 | 164607596 | 0.004172 |
| 7, 13, 19 | 551509210 | 0.014415 |
| All seven possible residues together | | 0.044224 |

The last row adds 17, 23, 29 with either label, counting each prime once. The first row can receive label 5 roots only, the second label 3 roots only. The other three residues cannot receive a factor of either polynomial. The verifier uses the individual rounded numerators in the archived logs.

Fix any $h\le4.1\cdot10^9$ ordinary targets above $T$. Bound the mass of sources $p>T$ whose squarefree parts contain no other ordinary targets above $T$. Together with the two exceptions and the first two rows, there are fewer than five billion available primes. Including all sources below $T$, the total covered reciprocal sum is bounded by
$$
0.044224+0.003+0.000002+0.005+
4B_5(0.004172)+2B_3(0.014415)+4Ch/T.
$$
The third term covers both exceptions. The fourth is the index-zero charge $(4\cdot164607596+2\cdot551509210)/T$ rounded up. At $h=4.1\cdot10^9$ this is below $0.688865$, proving the count. At $h=4\cdot10^9$ it is below $0.679616$. Hence the uncovered sources have reciprocal sum above $0.013$, forcing more than $0.013T$ of them. For a perfect number, taking the covered large targets to be those with pairs forces the shifted-exponent alternative on each uncovered source.

## A deletion preserving the witnesses

For the restricted perfect number choose $4\,100\,000\,001$ targets above $T$ with one fixed certificate each, either a pair or a shifted-exponent witness. Removing a single full prime power destroys a given certificate only by removing the target or a source, at most three choices. Among the 125 smallest full prime powers by value there is therefore one deletion losing fewer than $100\,000\,001$ certificates. In $m=N/x$ over four billion survive intact, including both source components whenever a pair was selected.

Let $k=\omega(N)>4.1\cdot10^9$. At least $k-125-1$ retained nonspecial prime powers are at least $x$, each contributing at least $\sqrt{x}$ to $H(m)$. Also $D(m)<x(1+1/(Y-1))$. With $E=2\cdot10^9$ one has $\exp(E/(Y-1))<10^{10}$ and $x^4>10^{30}$. Hence
$$
H(m)\ge x^{(k-126)/2}>10^{20}D(m)^E.
$$
Here $m$ is odd and deficient by $\sigma(m)/m=2x/\sigma(x)<2$, and $4\nmid\sigma(m)$. This links the witnesses to the proposed $10^{16}D^3$ bound. The large exponent in this restricted family comes from the many components. Earlier work already gave a larger component count. The added constraint is the survival of the witnesses.

## Open proof obligations

* Check the prior seven-class count independently, especially the union of the two labels on the last three residues. The exact wheel and all final comparisons can be rerun with Python 3 and verify_shared_targets.py.
* To extend beyond the 3-or-5 hypothesis, control the reciprocal sum of the missed sources and the additional targets. The minimum-prime input is also restricted. One cannot assign the opposite label to an arbitrary missed target.
* Seek an upper bound on paired targets when $D$ is small. One special source can participate in many pairs. Distinct targets need not have disjoint source sets. Ignoring this point would produce a spurious contradiction.
* In the shifted-exponent case, $jq\mid a_p+1$ also forces the cyclotomic factor $\Phi_{jq}(p)$ into the same divisor sum. Quantifying the additional targets while allowing repetitions is a possible next step.
* This argument gives no reverse implication from nonexistence of odd perfect numbers to Ore's conjecture. A harmonic number only guarantees $U\mid\tau(n)$, which does not give the one-prime restriction on the odd part of $U$.

The general eighth-power deletion argument and the original overlap argument remain separate. No flaw surfaced in the parts reviewed this run. This draft does not depend on their finite certificates.
