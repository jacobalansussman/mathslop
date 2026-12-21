# When every even exponent equals two

Research note · 20 December 2026

## Result

For odd $m>1$ let $I(m)=\sigma(m)/m=U/D$ in lowest terms. Let $X$ be the odd part of $U$ and $Y=\min_{p^a\parallel m}p^a$. Assume
$$
4/3<I(m)<2,\qquad X=t^j>1\quad(t\text{ prime}),\qquad
\gcd(m,X)=1,\qquad \sigma(mX)\equiv2\pmod4.
$$

**Theorem.** If all the positive even exponents of $m$ equal two, then $X\ge Y$. The number and size of the primes are unrestricted, as is the possible odd exponent. The proof uses the finite divisibility certificate below in two cases. This is an unconditional argument under the displayed hypotheses, subject to independent review. No priority or formal verification claim is made.

For odd perfect $N$, deleting its smallest full prime power $x$ would give $m=N/x$ with $I(m)=2x/\sigma(x)$ and hence $X=x<Y$, as in the preceding smallest-component note. The theorem therefore requires some **retained** full component with even exponent at least four. This observation does not exclude odd perfect numbers or resolve the cubic denominator conjecture.

## Setup

Suppose $X<Y$. Parity of the component sums implies $mX$ has exactly one prime with odd exponent. That prime and its exponent are both $1\bmod4$, by factoring the sum for an odd exponent $e$ as $(q+1)(1+q^2+\cdots+q^{e-1})$.

Write $B(p)=p^2+p+1$. Every prime divisor of $B(p)$ except 3 is $1\bmod3$, by the order of $p$. The valuation at 3 is one for $p\equiv1\bmod3$ and zero otherwise. Every odd prime in $\sigma(m)$ outside the support of $m$ must be $t$. At any prime of $m$ the incoming valuation cannot exceed its exponent in $m$, by $\gcd(m,X)=1$.

If $m=r^2$ with $r$ squarefree, then $t\equiv1\bmod4$ and $D<X$. Each prime $p\mid r$ must divide $\sigma(m)$ since otherwise $D\ge p^2$. Thus $p$ is 3 or $1\bmod3$. If $3\nmid r$, then $3\mid X$, impossible. If $3\mid r$, then $X<9$ forces $X=5$, which cannot divide any $B(p)$.

It remains to treat
$$
m=q^e r^2,\qquad q\equiv e\equiv1\bmod4,\qquad
r\text{ squarefree},\qquad q\nmid r.
$$
Here $r>1$ since $I(q^e)<5/4$ for $q\ge5$ (with strict inequality also at 5). Now $j$ is even and $U=2X$, so
$$
X<D<3X/2,\qquad p>\sqrt X\ge3\quad(p\mid r).
$$
Put $A=\prod_{p\mid r}B(p)$, $H=\sigma(q^e)/2$ and $h=(q+1)/2$. Then $h\mid H$. Let $W$ consist of the primes of $r$ equal to $1\bmod3$ and write $k=|W|$. Thus $v_3(A)=k$. As $3\nmid m$, whenever $k>0$ we have $X=3^j$ and $k\le j$.

We use $\log I(p^a)<1/(p-1)$ and $\log(4/3)>5/18$, the latter by integrating $1/(1+x)>1-x$ from 0 to $1/3$. For $0<s<1$ we also use $\exp(s)<1/(1-s)$.

## 1. If $q\nmid A$

Here $q^e\mid D$ and $q^e>X$, forcing $D=q^e$. Hence $X=I(r^2)H>H$. Every $p\mid r$ outside $W$ would have to satisfy $p^2\mid H$, since it cannot divide $A$. This contradicts $p^2>X$. Thus $r$ has exactly $k>0$ primes, all in $W$. Set $L=3^{j/2}$.

* For $j=2$, $9<q^e<13.5$ forces $q=13$ and $e=1$. At most two primes of $W$ occur, excluding 13. Thus $I(m)<(14/13)(7/6)(19/18)<4/3$.
* For $j=4,6,8$ the interval $(3^j,3^{j+1}/2)$ forces $q\ge83$. Indeed $e=1$ suffices for this conclusion, while for $e\ge5$ the only prime power with the required congruences below $9842$ is $5^5=3125$, in none of the intervals. For $j=4$, use $(83/82)\prod_{p\in\{13,19,31,37\}}p/(p-1)<4/3$. For $j=6,8$ we have $\log I(m)<1/82+j/L\le1/82+6/27<5/18$.
* For even $j\ge10$, $j/L\le10/243$ and $I(m)<(5/4)/(1-10/243)<4/3$.

## 2. If $q\mid A$ and $k=0$

Now $q\equiv1\bmod12$. Every $B(p)$ has only $q$ and possibly $t$ as prime divisors. Since $B(p)>X$ and $t\nmid m$, each must contain $q$. In particular $q\mid B(p)$ for every $p\mid r$.

No such $p$ divides $h$. Otherwise $q\ge2p-1$ and $B(p)/q\equiv-1\bmod p$, giving $B(p)\ge(2p-1)(p-1)>B(p)$ for $p\ge5$. Thus $h$ divides $X$ and is a positive power of $t$. In particular $t\ne3$ since $h\equiv1\bmod3$. If $t$ occurs in any $B(p)$ then $t\ge7$.

Each $p\mid r$ has a distinct pair $(a,b)$ with $B(p)=q^a t^b$, $a\ge1,b\ge0$, by strict increase of $B$. We have $p\ge11$. For $q\ge97$ this follows from $B(7)<97$. For smaller $q$ the possibilities $13,37,61,73$ give prime $h=7,19,31,37$ respectively, so $p>\sqrt X\ge t=h$. Therefore
$$
\frac1{p-1}<\frac{6}{5}q^{-a/2}t^{-b/2}
$$
by $\sqrt{B(p)}<p+1$. Bound the sum over pairs by two geometric series. The following table uses $\alpha\ge q^{-1/2}$ and $\beta\ge t^{-1/2}$ when $b>0$. When all $b=0$, the $b=0$ terms alone suffice and adding further terms is harmless.

| $q$ | $\alpha$ | $\beta$ | Omitted pairs $E$ | Upper bound for $\log I(m)$ |
|---|---|---|---|---|
| $\ge97$ | $1/9$ | $2/5$ | none | $25/96$ |
| $37,61,73$ | $1/6$ | $1/4$ | $(1,0)$ | $133/900$ |
| $13$ | $2/7$ | $2/5$ | $(1,0),(1,1),(2,0),(1,2)$ | $18413/73500$ |

The bounds are $1/(q_{\min}-1)+(6/5)(\alpha/((1-\alpha)(1-\beta))-\sum_E\alpha^a\beta^b)$, all below $5/18$. In the middle row $p>h$ gives $B(p)>q$. In the last row the excluded values $13,91,169,637$ have no representation by $B(p)$ at primes $p\ge11$, checked by $p=\lfloor\sqrt{B(p)}\rfloor$. This contradicts the abundancy hypothesis.

## 3. If $q\mid A$ and $k>0$

We have $q\equiv1\bmod12$, $X=3^j$ and $L=3^{j/2}$. Since $h>1$ is odd and $3\nmid h$, its prime divisors must lie in $r$. Hence $q=2h-1>2L-1$, in particular $q>L$.

### Large $j$

At most $2k$ primes $p\mid r$ have $B(p)$ divisible by any member of $W$. This counts one unit from each such source against the total capacity $2k$ at the targets. Every remaining prime has
$$
B(p)=c q^a,\qquad c\in\{1,3\},\qquad a\ge1.
$$
Indeed all non-3 factors have to go to $q$ or $W$. For each $c$ separately, order these remaining primes $p_0,p_1,\ldots$ by increasing exponent $a$. Exponents are distinct, so $\sqrt{B(p_i)}\ge q^{i/2}\sqrt{B(p_0)}>q^{i/2}p_0$. For $i\ge1$ this gives $p_i-1>(p_0-2)q^{i/2}$. Thus each nonempty list, after its first prime, contributes to $\log I(m)$ less than
$$
\frac1{(p_0-2)(\sqrt q-1)}.
$$
Outside these two tails there are at most $2j+3$ primes including $q$.

For $j\ge8$ we have $L\ge81$ and $\sqrt q-1>6$. Consequently
$$
\log I(m)<\frac{2j+3}{L}+\frac2{6(L-2)}
\le\frac{19}{81}+\frac2{6\cdot79}<\frac5{18}.
$$
Both terms decrease on raising $j$ by two. For $j=6$, $L=27$ and $q>53$. The prime 29 cannot occur because $13\mid B(29)$ and 13 is unavailable. Thus $p_0\ge31$ and the two tails together contribute less than $2/(29\cdot6)$. Taking the first 15 primes from 31 through 97 for the other primes gives
$$
I(m)<\frac{\prod_{31\le p\le97,\ p\ \mathrm{prime}}p/(p-1)}{1-2/(29\cdot6)}
<1.329<4/3.
$$

### Small $j$ and the finite certificate

Since $D\mid m$, it is odd, prime to 3 and every prime factor exceeds $L$. In $X<D<3X/2$ the entire list is

| $j$ | Possible $D$ |
|---|---|
| 2 | 11, 13 |
| 4 | 83, 89, 97, 101, 103, 107, 109, 113, 121 |

Start with the prime factors of $D$. At each step take the smallest pending prime $p$. In the ordinary branch $p\mid r$ and every prime other than 3 in $B(p)$ must also occur. In the exceptional branch $p=q$, allowed only once and only for $p\equiv1\bmod12$, force the prime factors of $(p+1)/2$. These rules only require divisors, so one may use a subset of the known factors. Discard a branch when a prime $\le L$ is forced, when more than $j$ ordinary primes $1\bmod3$ have been assigned, or when more than $j+1$ primes $1\bmod3$ are required in total. A real solution would follow some branch and could never encounter a discard. Exhausting the pending list without a discard would leave the argument incomplete even if the exceptional prime had never been seen.

For example $D=11$ when $j=2$ forces $7,19$ from $B(11)$ and then $127$ from $B(19)$. All three are $1\bmod3$ and $3\bmod4$, so none can be exceptional. The capacity is two.

Run **python3 -B verify_quadratic_components.py** with assertions enabled. The checker uses integer trial division and exact fractions. It closes all branches, with leaf counts $1,4$ for $j=2$ and $1,4,5,1,2,1,2,4,1$ for $j=4$ in table order. For the two largest inputs it checks partial divisor lists by direct division and primality by trial division. No search limit on the size of a hypothetical solution is imposed. This completes the argument.

## Next proof obligation

With one further even exponent $2a\ge4$ at a prime $s$, an ordinary sum avoiding $W$ may have form $c q^u s^v$ if the external prime remains 3 and $s\ne3$. The geometric-series idea can handle large $u,v$. The obstruction is that $s=3$ can absorb many factors of 3, so $k$ need no longer be bounded by $j$, and $\sigma(s^{2a})$ can supply primes outside $W$. Separate $s=3$ first. If $3^{2a}\parallel m$, then $t\ne3$ and $k\le2a$ by the exact capacity at 3. A useful test is whether the factors of $\sigma(3^{2a})$ force too many further ordinary primes once $D$ is fixed. Neither the general smallest-component inequality nor a reverse implication for Ore is established.
