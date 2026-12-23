# Counting both directions in a square block

23 December 2026 · FM46 · ChatGPT research draft for Jacob A. Sussman's MathSlop project

## Result and scope

Let $N$ be an odd perfect number if one exists. Form $H$ by taking all full prime powers whose exponents differ from two, and including the full power of 3 once even if its exponent is two. With natural logarithms,

$$
\boxed{\log H\ \ge\ \sqrt{(\log 3)(\log N)/2}+
\frac{31}{40}\log\log N-O(1).}
$$

The implicit constant is absolute. This strengthens the $1/4$ correction in [FM45](Square-cut-2026-12-23-FM45.md). Section 5 also rules out a double return in a specific three-prime configuration through an exponent-one Euler prime. The estimate retains that Euler prime. Finiteness and nonexistence remain open.

The key change is to give a smaller source positive credit even when it pays a larger prime. This sacrifices the upper-tail property of the old charge. On the whole block, the two most expensive factors of a row then admit a near-critical fractional-power estimate. Some small cofactors can spoil that estimate. We count their occurrences against the same integer that limits the number of square rows.

## 1. Exact interface

For any odd integer $n$ write $n=ABH$, where $A=\prod_{q\in S}q^2$ uses all exact squares of primes $1\bmod 3$, $B$ uses those $2\bmod 3$, and $H$ is defined as above. Put $a=|S|$, $F(p)=p^2+p+1$, $G(p)=F(p)/3$ for $p\in S$, and reduce $\sigma(m)/m=U_m/D_m$. Use
$X=H\operatorname{odd}(U_n)$, removing the power of 2 only from the indicated numerator. Then

$$
U_A\mid X,\qquad B\le X,\qquad 3^a\mid U_A,\qquad
\max S\le D_A\le U_A\le X
\tag{1}
$$

with the maximum omitted for the empty set. Indeed
$U_A\sigma(B)\operatorname{odd}(\sigma(H))D_n=D_A B X$.
All prime factors of $F(p)$ are 3 or $1\bmod3$ by the order-three test. Thus $U_A$ is coprime to $B D_A$, and $B$ divides $\operatorname{odd}(\sigma(H))D_n=X/(I(A)I(B))$ with $I(m)=\sigma(m)/m$. Each $p\in S$ gives exactly one 3. The maximum assertion follows from the pair test below.

At each $q\in S$ keep the multiset of incoming units, one per unit of $v_q(F(p))$ for each $p\in S$. A deficient target has fewer than two units, equivalently $q\mid D_A$. For two distinct suppliers $p,r$ the difference $F(p)-F(r)$ forces either $6q\mid p-r$ or $3q\mid p+r+1$. For a repeated supplier $3q^2\mid F(p)$, so $2p+1>3q$. In either case the two ratios $(p+1/2)/q,(r+1/2)/q$ sum to at least 3. At the maximum even two copies from the largest possible source fall short, so that prime divides $D_A$.

## 2. A charge for both directions

Take $\theta=10/31$, $b=1193/4000$, $\rho=9999/10000$. Let $g$ be linear between successive points

$$
(0,0),\quad(1,b),\quad(2,1-b),\quad(3,1)
$$

and constant 1 thereafter. Give each unit the real weight
$w(p,q)=q^\theta g((p+1/2)/q)$.
Since $g$ is increasing up to 3 and $g(t)+g(3-t)=1$ there, every nondeficient column receives at least $q^\theta$. Weights only estimate a multiset already fixed over the integers. No fractional edge is used to fill an integer deficit.

Write $x=p+1/2$ and $f(t)=t^{-\theta}g(t)$. Then $w=x^\theta f(x/q)$. The function $f$ increases up to 3 and decreases thereafter. On a linear piece $g(t)=mt+c$ below 3, the derivative with respect to $\log t$ has sign $(1-\theta)mt-\theta c$. This is positive, including the last piece where $c=1-3b$. Its second derivative in the same coordinate has sign $(1-\theta)^2mt+\theta^2 c$, positive even on the middle piece where $c=3b-1<0$.

**Two-factor lemma.** For $u,v>0$ with $uv\le3$, $f(u)+f(v)\le\rho$. First cap each at 3, then increase coordinates up to product 3 within that cap. Along $v=3/u$ the sum is convex in $\log u$ between the breakpoints $1,3/2,2,3$. Up to exchange its endpoint values are

$$
b+3^{-\theta},\qquad (1-b)2^{-\theta}+\tfrac12(3/2)^{-\theta}.
$$

Both are less than $\rho$, as the checker verifies by integer powers. This applies to the two factors of $G(p)=qr$ since $x^2=3qr-3/4$. A single factor costs at most $3^{-\theta}x^\theta$.

**Limit of this relaxation.** Suppose a nonnegative rule $g$ must work for every pair of positive ratios summing to 3, with $g(0+)=0$ and continuity, and the two-factor cost must be strictly below 1 for every product 3. Then $g(3)\ge1$, $g(3/2)\ge1/2$ and $g(1)+g(2)\ge1$. Testing rows $(1,3)$ and $(2,3/2)$ forces

$$
6^{-\theta}+\tfrac12(3/2)^{-\theta}<1.
$$

The threshold is about 0.322349. Our exponent is about 0.322581. If instead all upward payments are assigned zero, continuity gives $g(1)=0$ and the necessary first term becomes $2^{-\theta}$. This distinction explains the gain. These are limitations on the stated real tests only.

## 3. Arbitrarily many factors and the extra budget

List all prime factors of $G(p)$ in decreasing order with multiplicity, including those outside $S$. Suppose there are at least three. Call a row exceptional if its third factor is below 127. On the other rows the two largest factors satisfy $q_1 q_2\le G(p)/127$. Bound each associated charge by $\min(q_j,x/3)^\theta$. The two capped quantities have product at most $x^2/(3\cdot127)$ since $G(p)<x^2$. With each capped at $x/3$, their powered sum is at most
$x^\theta(3^{-\theta}+127^{-\theta})<\rho x^\theta$.
Indeed one can increase to the product bound and maximize a convex sum in log coordinates at an endpoint. On exceptional rows use $2x^\theta$ instead.

Every subsequent factor is at most $G(p)^{1/3}<x^{2/3}$, and there are at most $2\log_7 x$ factors. Summed over all rows the cost of these subsequent factors is
$O((1+\log X)^2 X^{2\theta/3})=O(X^\theta)$ by (1). This step uses the global count, with no bound on the factorization complexity of a single row.

Let $k$ count exceptional rows and $M$ count primes $1\bmod3$ below 127. Choose one small occurrence per exceptional row. At each such prime at most two occurrences can be canceled in $A$, even across all rows. All remaining ones survive in $U_A$ and are coprime to 3. Consequently

$$
7^{\max(0,k-2M)}3^a\le U_A\le X,\qquad
k\le 2M+\frac{z}{\log 7},\quad z=\log X-a\log3.
\tag{2}
$$

The sum of $q^\theta$ over deficient primes is $O(D_A^\theta)$ since their product divides $D_A$. For example, if there are $j\ge1$, each is at most $D_A/7^{j-1}$ and $j7^{-(j-1)\theta}$ is bounded. Thus with $T=\sum_{q\in S}q^\theta$, summing the column and row bounds, using $x^\theta\le p^\theta+1$, gives

$$
T\le \rho T+O((1+k)X^\theta),\qquad
\boxed{T\ll (1+z)X^{10/31}.}
\tag{3}
$$

There is no product of uncontrolled shared primes in (3). Omitting $z$ from this argument would be unjustified. The third factor is precisely where the two-factor relaxation ceases to suffice.

## 4. Recovering height

For $a>0$, AM–GM and (1) yield with an absolute $C\ge1$

$$
n\le HX^{1+2a}\left(\frac{C(1+z)}{a}\right)^{2a/\theta}.
$$

For $N$ perfect, $X=H$. Write $h=\log H$, $L=\log N$, $d=\log3$. With $a=(h-z)/d$ this gives

$$
L\le 2h+\frac{2h^2}{d}-\frac{2hz}{d}
-\frac{2a}{\theta}\log a+\frac{2a}{\theta}\log(C(1+z)).
$$

For $h$ large, $a\log a\ge(h/d)\log h-O(h)-O(z\log h)$ by the tangent at $h/d$, taking $0\log0=0$. Half the negative $hz$ term absorbs the $O(z\log h)$ error. The rest absorbs the positive term up to $O(h)$ since $(2/\theta)\log(C(1+z))-z$ is bounded above for $z\ge0$. This gives

$$
L\le\frac{2}{d}\big(h^2-\theta^{-1}h\log h\big)+O(h).
$$

The empty case has $L\le2h$. Taking square roots after completing the square gives $\sqrt{dL/2}\le h-(2\theta)^{-1}\log h+O(1)$. Inserting $\log h\ge\frac12\log L-O(1)$ proves the claimed $1/(4\theta)=31/40$ correction. This is an asymptotic coefficient, with no numerical crossover claimed.

## 5. The exponent-one Euler return

Suppose $Q\parallel N$ is the Euler prime, supplied by $p^2\parallel N$ for $p\in S$. Suppose a larger $P\in S$ divides $Q+1$. Then

$$
\boxed{p^2\nmid F(P).}
$$

Write $F(p)=kQ$, $Q+1=2tP$, $m=2tk$, $d=k+1$. Here $3\mid k$, $m$ is a multiple of 6, $d$ is even and $d\equiv1\bmod3$. Also $mP=p^2+p+d$ and $d\le m/2+1$. The case $p=7$ cannot occur since neither prime divisor of 57 is $1\bmod4$, so $p\ge13$.

Assume $p^2\mid F(P)$. Then $3p^2\mid F(P)$, whence $P>5p/3$ by direct substitution. Thus $m<(p^2+p+1)/(5p/3-1/2)<7p/10$ for $p\ge13$, and $d<9p/20$. Reducing $m^2 F(P)$ modulo $p^2$ gives

$$
p^2\mid R=(p+d)^2+m(p+d)+m^2.
$$

But $0<R/p^2<(29/20)^2+(7/10)(29/20)+(7/10)^2<4$. The quotient must be odd and congruent to 1 modulo 3 because $p+d\equiv2\bmod3$ and $6\mid m$. This leaves only 1, impossible since $R>p^2$.

A local example has $F(307)=129\cdot733$, $733+1=2\cdot367$ and $F(283)=219\cdot367$. Thus the two steps through the Euler candidate and a second incoming unit at 367 can coexist. This is a local example only. The lemma excludes a double return, leaving split returns and longer paths unresolved.

## 6. Method and checks

The proof combines FM45's integer pair test with a common piecewise-linear function on both directions. It uses symmetry to reduce the continuous test to two endpoints. At the second stage the obstruction is the third factor, handled by the joint valuation budget (2). A separate estimate of the number of small factors would lose the logarithmic correction. No recursion over choices of prime pairs is necessary. Given the factorizations, the two largest entries and the third can be found in one pass per row. Exact column totals require storage proportional to the number of distinct targets. Factoring costs and integer bit lengths remain outside this count. No rank or complexity-class assumption is used.

Run `python3 -B verify_FM46_20261223.py` with Python 3.9 or later and compare stdout with the adjacent log. Integer-power comparisons certify the numerical endpoints. The finite samples test the valuation and return arguments only. The proof uses ordinary real inequalities after fixing integer occurrences. No novelty or formal verification claim is made.
