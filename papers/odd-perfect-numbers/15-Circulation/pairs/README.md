# The two largest primes and the common factors left after deletion

Jacob Sussman · AI-assisted research draft for review · 30 December 2026

Let $b<c$ be **any two** prime divisors of an odd perfect number $N$. Write $a=v_b(N)$, $d=v_c(N)$, $Y=b^a c^d$, $X=N/Y$ and $W=\gcd(X,\sigma(X))$. We propose
$$
 \boxed{W\max\{b^5,(bc)^2\}<2N.}                                  \tag{1}
$$
By [the bounded-deletion argument](../WIDTH.md), $\omega(W)$ tends to infinity along every sequence of odd perfect numbers tending to infinity, even when the deleted primes depend on $N$. Thus for the second largest and largest prime divisors $b<c$,
$$
 b=o(N^{1/5}),\qquad bc=o(N^{1/2}).                              \tag{2}
$$
The same conclusions are uniform over all pairs. These statements do not assume an unbounded sequence exists. Equivalently, for every $\varepsilon>0$ only finitely many odd perfect numbers could violate either $b<\varepsilon N^{1/5}$ or $bc<\varepsilon N^{1/2}$.

For comparison, [Zelinsky, *Upper bounds on the second largest prime factor of an odd perfect number*](https://arxiv.org/abs/1810.11734) gives $b<(2N)^{1/5}$ and $bc<6^{1/4}N^{1/2}$ for the two largest primes. The factor $W$ in (1) measures the part of the remaining prime powers supplied from within $X$. The asymptotic conclusion uses its growth. We make no claim of priority or formal verification.

## 1. Exact accounting

Put $A=\gcd(Y,\sigma(Y))$ and let $\epsilon=1$ if the prime of odd exponent belongs to $Y$, and $0$ otherwise. There is exactly one such prime since $\sigma(N)=2N$ has 2-adic valuation one. For each prime $r$ of $X$, we have
$$
 v_r(\sigma(Y))=v_r(X)-v_r(\sigma(X)).
$$
For $r\mid Y$ the analogous relation shows that $v_r(\sigma(Y))\le v_r(Y)$. Thus the factors of $\sigma(Y)$ on $Y$ give $A$, those on $X$ give $X/W$, and the remaining factor is $2^\epsilon$. Consequently
$$
 N=\frac{Y W\,\sigma(Y)}{2^\epsilon A}.
$$
It suffices to show $Y\sigma(Y)/A>\max\{b^5,(bc)^2\}$. Usually the strict lower bound $Y^2/A$ suffices. We keep the full divisor sum in one case.

## 2. An elementary two-prime inequality

In fact take any odd primes $b<c$ and positive exponents $a,d$ with at least one even. This includes every pair needed above. Set
$$
 k=\min\{a,v_b(\sigma(c^d))\},\qquad
 \ell=\min\{d,v_c(\sigma(b^a))\}.
$$
Since no prime divides its own prime-power divisor sum, $A=b^k c^\ell$. Write
$$
 R=Y^2/A=b^{2a-k}c^{2d-\ell}.
$$
Then $Y\sigma(Y)/A>R\ge Y$.

**Both exponents at least two.** We have $Y\ge(bc)^2$. If $a+d\ge5$ then $Y>b^5$. Otherwise $a=d=2$, so $\sigma(b^2)=b^2+b+1<c^2$ and $\ell\le1$. Hence $R\ge b^2 c^3>b^5$.

**The smaller prime has exponent one.** Now $a=1$, $d\ge2$ and $b+1<c$. Thus $\ell=0$ and $R\ge b c^4$, which exceeds both targets.

**The larger prime has exponent one.** Now $d=1$ and $a$ is even. We have $\ell\le1$ and $b^k\mid c+1$.

* If $\ell=0$, then $R=b^{2a-k}c^2\ge (bc)^2$. For $a\ge4$ we have $R\ge b^4 c^2>b^5$. For $a=2$ and $k\le1$ we have $R\ge b^3 c^2>b^5$. For $a=k=2$, the even number $c+1$ is divisible by $b^2$, so $c\ge 2b^2-1>b^2$ and $R=b^2c^2>b^5$.
* If $\ell=1$, put $m=\sigma(b^a)/c$. For $k\ge1$, the equation $(b-1)mc=b^{a+1}-1$ implies $(b-1)m\equiv1\bmod b^k$. Since $(b-1)m>1$, we have $m>b^{k-1}$. For $k=0$ this last inequality holds as well.

In the second case, if $a=2$ then $k=0$. Indeed $k\ge1$ would give $m\equiv-1\bmod b$, and $m$ odd then forces $m\ge2b-1$. But $c\ge b+2$ gives $m\le(b^2+b+1)/(b+2)<b$. Consequently $R=b^4 c>b^5$ for $a=2$. For $a\ge4$ we have $R\ge b^a c>b^5$.

For the product bound in this second case, $b^{a-k}m\ge b^2$ follows from $k=0$ when $a=2$, and from $m>b^{k-1}$ when $a\ge4$. Retaining both divisor sums gives
$$
 \frac{Y\sigma(Y)}A=b^{a-k}m\,c(c+1)>(bc)^2.
$$
This completes the proof of (1).

## 3. Any fixed position from the top

There is a simpler, generally weaker bound for a product $Y$ of any fixed number $j\ge1$ of exact prime powers. Let $r$ be its smallest prime. Along a sequence tending to infinity, $Y$ is eventually proper by the bounded-deletion result, since $X=1$ would give $W=1$. The exact accounting in Section 1 applies verbatim. Proper deficiency gives $1<\sigma(Y)/Y<2$, so $A<Y$ and the integer $Y/A$ is at least $r$. At most one exponent is odd, hence $Y\ge r^{2j-1}$. Therefore
$$
 2N> W \frac{Y^2}{A}\ge W r^{2j}.
$$
Taking the $j$ largest prime powers **by prime base**, the $j$-th largest prime is $o(N^{1/(2j)})$ for every fixed $j$. This includes $o(N^{1/6})$ for the third largest prime. For $j=2$, Section 2 gives the stronger exponent $1/5$.

## 4. Finite controls

Run the adjacent [check.py](check.py) with Python 3.12. It tests the two-prime inequality on every pair of odd primes below 300 for exponents 1 through 10 with at least one even. It records the branches visited, including both kinds of cross-divisibility. The example $b=3,c=13,a=2,d=1$ shows why replacing $\sigma(Y)$ by $Y$ too early loses the product estimate. The script uses local prime pairs only. It does not test hypothetical odd perfect numbers or verify the asymptotic input.
