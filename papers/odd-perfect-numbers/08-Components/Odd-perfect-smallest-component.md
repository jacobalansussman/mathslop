# A question about the smallest prime power and the numerator of abundancy

Research note · 20 December 2026

## Proposed inequality

For odd $m>1$ write $I(m)=\sigma(m)/m=U/D$ in lowest terms. Let $X$ be the odd part of $U$, and let $Y(m)=\min_{p^a\parallel m} p^a$, where the exponent is the full exponent of the prime. Consider the hypotheses

$$
4/3<I(m)<2,\qquad X=t^j>1\quad(t\text{ prime}),\qquad
\gcd(m,X)=1,\qquad \sigma(mX)\equiv2\pmod4.
$$

**Question.** Must $Y(m)\le X$? This remains open here in general. Below is a proof for at most two distinct prime factors of $m$. No formal verification or priority claim is made.

The last condition means that the only odd exponent in $mX$ and its prime base are both $1\bmod4$. Indeed an even exponent gives an odd sum, while for odd $e$ the sum splits as $(q+1)(1+q^2+\cdots+q^{e-1})$. In particular $4\nmid\sigma(m)$.

## Why a yes would suffice

Suppose $N$ is odd and perfect. Delete its numerically smallest full prime power $x$ and put $m=N/x$. Then
$$
I(m)=\frac{2x}{\sigma(x)},\qquad 4/3<I(m)<2.
$$
The bounds use $1<I(x)<3/2$. Since $x$ is a power of an odd prime, $\gcd(x,\sigma(x))=1$. Thus $X=x$ exactly, $\gcd(m,X)=1$, and $\sigma(mX)=2N\equiv2\bmod4$. Every retained full prime power exceeds $X$. This contradicts an affirmative answer.

The question drops the exact equation $D=\sigma(X)/\gcd(2,\sigma(X))$ that would restore perfection. For instance $4293=3^4\cdot53$ has $U/D=242/159$ and $X=121$. It passes all hypotheses, but $\sigma(121)=133\ne159$. A counterexample to the proposed inequality need not yield an odd perfect number.

## An elementary observation about orders

For an odd prime $l$, write $S_l(z)=1+z+\cdots+z^{l-1}$. For $z$ odd with $|z|\ge5$, $S_l(z)>l$, also for negative $z$ since $(5^l+1)/6>l$ and $(w^l+1)/(w+1)$ increases for $w\ge5$. If $l\mid S_l(z)$, then $z\equiv1\bmod l$ by Fermat's theorem, and the binomial expansion gives $S_l(z)\equiv l\bmod l^2$. Thus some prime other than $l$ divides the sum. At any such prime the order of $z$ is exactly $l$, as the prime cannot divide $z-1$. These primes are odd.

In particular if $q\ge5$ is an odd prime, $e\equiv1\bmod4$ and $e>1$, take $l\mid(e+1)/2$ prime. Then $\sigma(q^e)/2$ contains odd primes at which $q$ has orders $l$ and $2l$, respectively. Apply the observation to $q$ and $-q$ and use
$$
S_l(q)S_l(-q)=\frac{q^{2l}-1}{q^2-1}.
$$
This odd integer divides $\sigma(q^e)$. Neither of the two primes divides $q+1$. More generally, each odd prime power $l^i\mid(e+1)/2$ gives two distinct orders $l^i,2l^i$ by applying the observation to $\pm q^{l^{i-1}}$. Indeed the order after raising to $l^{i-1}$ is the original order divided by its gcd with $l^{i-1}$. Thus these pairs use mutually distinct primes, all separate from the odd part of $q+1$.

## Proof when $m$ has at most two prime factors counted without multiplicity

For one base, $I(m)>4/3$ requires base 3. Its exponent is even because $4\nmid\sigma(m)$. Hence $X=\sigma(m)>m$. For two bases, assume throughout that $X<Y(m)$.

### One odd exponent

Write $m=p^{2a}q^e$ with $q\equiv e\equiv1\bmod4$, $a\ge1$. Put
$$
A=\sigma(p^{2a}),\quad B=\sigma(q^e)/2,\quad h=(q+1)/2.
$$
Here $X$ must be a square. We have $q\mid A$ since otherwise the whole odd factor $A>p^{2a}$ survives in $X$. We claim $p\nmid h$.

* If $p=3$, then $3^{2a+1}\equiv1\bmod q$ implies 3 is a square modulo $q$. So is $-1$ since $q\equiv1\bmod4$. Hence $-3$ is a square, giving a root of $z^2+z+1$ of order three modulo $q$. Thus $q\equiv1\bmod3$.
* If $p\ge7$ and $p\mid h$, then $q\ge2p-1\ge13$ and $I(m)<(7/6)(13/12)<4/3$. If $p=5$ and $5\mid h$, then $q\equiv-1\bmod 10$ forces $q\ge19$, so $I(m)<(5/4)(19/18)<4/3$.

Consequently the odd integer $h>1$ divides $X$. If $e>1$, the order observation supplies two distinct primes of $B$ outside $h$, neither equal to $q$. At most one equals $p$. The other survives in $X$ alongside a prime of $h$, impossible for a prime power.

Thus $e=1$ and $X=(A/q)h$. Since $X<q$ and $h>q/2$, necessarily $A=q$. For $p\ge5$ this gives
$$
I(m)=(A+1)/p^{2a}<5/4+1/25<4/3.
$$
For $p=3$, we get $X=(3^{2a+1}+1)/4$. If $X=z^2$, then the coprime factors $(2z-1)(2z+1)=3^{2a+1}$ would force $2z-1=1$, impossible for $a\ge1$.

### Both exponents even

Write $m=p^{2a}q^{2b}$, $p<q$, $A=\sigma(p^{2a})$, $B=\sigma(q^{2b})$. Both $q\mid A$ and $p\mid B$ are necessary, since otherwise one full divisor sum survives and exceeds its own component. Let $d=v_q(A)$, $c=v_p(B)$. Coprimality of $X$ with $m$ gives $d\le2b$, $c\le2a$, and
$$
X=(A/q^d)(B/p^c).
$$

We have $p\in\{3,5\}$ since $(7/6)(11/10)<4/3$. The order of $q$ modulo $p$ divides both $p-1$ and $2b+1$, hence is one. The elementary lifting-the-exponent formula gives $c=v_p(2b+1)$.

The factor $S_p(q^{p^{c-1}})$ divides $B$. By the order observation, some prime divisor other than $p$ has $q$ of order $p^c$, and so exceeds $p^c$. This prime must be $t$ since it divides $B/p^c$. But $X<q^{2b}$ and $B>q^{2b}$ imply $A/q^d<p^c$. As this is a divisor of $X=t^j$, it equals one.

Put $n=2a+1$. Since $A=(p^n-1)/(p-1)=q^d$, $n$ is prime. Indeed, for any prime $l\mid n$, $q\mid S_l(p)$ and $q>p$ gives $\operatorname{ord}_q(p)=l$. If $n/l>1$, the quotient $(p^n-1)/(p^l-1)$ is a power of $q$ with valuation $v_q(n/l)$ by lifting the exponent, yet is greater than $n/l$, impossible.

Now $q\ge n+1$ and $d<n$ since $A<p^n$. If $2b>d$, then $q^{2b-d}\ge2b+1$ by induction starting at $q\ge d+2$. This gives
$$
X=B/p^c>q^{2b}/(2b+1)\ge q^d=A,
$$
contrary to $X<p^{2a}$. Thus $d=2b$ and $(p^n-1)/(p-1)$ is a square.

By the square case of the Nagell–Ljunggren theorem, the only solution with odd $n>2$ has $p=3,n=5,q^b=11$. But $11\not\equiv1\bmod3$. This proves the two-base claim. The classical theorem is stated as Theorem NL(i) in [Bugeaud and Mihăilescu, Math. Scand. 101 (2007), 177–183](https://journals.msp.org/mscand/article/download/659/658).

## Finite check and remaining question

Run the companion Python script with assertions enabled. It enumerates odd $m\le10^8$ with at least two distinct prime factors, $4/3<I(m)<2$ and $4\nmid\sigma(m)$, using the square and single-odd-exponent decomposition. The square part of a nonsquare is at least 9 and deficient. There are 491,092 such inputs. Only $117$ and $796797$ have $X<Y(m)$ before the other tests. Both are of the form $3^{2a}\sigma(3^{2a})$ with the second factor prime. Neither has square $X$. Only 15 inputs satisfy all hypotheses, of which five have at least three bases. There is no violation in this finite range. The count of five is too small to support an extrapolation.

For many bases the same prime can absorb contributions from several divisor sums. For a possible failure, choose each order-forced prime and track its exact valuation. Every prime outside $m$ used by an odd component sum must equal $t$, while each internal prime $s$ has capacity exactly $v_s(m)$ or less since $\gcd(m,X)=1$. The proof above uses the shortage of distinct recipients with two bases. The open issue is to obtain a shortage for arbitrary support by combining order restrictions, valuations and $X<Y(m)$. The weaker statement restricted to at least nine bases would already suffice given the known ten-prime lower bound for odd perfect numbers. No logical comparison with Ore's conjecture is asserted.
