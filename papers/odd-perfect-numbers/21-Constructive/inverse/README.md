# A two-part search for genuine odd deficient-perfect cores

Jacob Sussman · AI-assisted computation for review · 31 December 2026

**Computational claim.** For odd $1<Y\le 2^{126}$ the only case in this run with $0<2Y-\sigma(Y)\mid Y$ is

$$
 Y=9\,018\,009=3003^2,\quad \sigma(Y)=18\,035\,199,\quad
 2Y-\sigma(Y)=819,\quad D=11\,011.
$$

No bound on the number of factors, exponent pattern, reduced denominator or coprimality with the reduced numerator is imposed. This is a finite computer-assisted result, subject to the proof and code below. No priority, independent replication of the large run or formal verification is claimed.

For an odd deficient-perfect number, $\delta=2Y-\sigma(Y)$ is odd, so $\sigma(Y)$ is odd and every exponent of $Y$ is even. Conversely for an odd square, $\delta>0$ divides $Y$ exactly when

$$
 \frac{\sigma(Y)}Y=2-\frac1D=\frac{2D-1}{D},\qquad D=Y/\delta .
$$

Here $D$ is odd and $D\ge3$. A prime $2D-1$ coprime to $Y$ would give an odd perfect number $Y(2D-1)$. The survivor has composite $2D-1=22021=19^2\cdot61$, with $\sigma(22021)=23622>22022$. The procedure recovers Descartes' spoof, with no new example. It does not cover all choices of a higher Euler exponent. For background see [Sun and He on the four-prime case](https://arxiv.org/abs/1908.04932) and the [BYU paper on more general spoof factorizations](https://mathdept.byu.edu/~pace/Spoof_web.pdf).

## Reproduce

Run `bash run.sh` with GCC supporting unsigned 128-bit integers and OpenMP, plus Python 3. The run used GCC 14.2.0. The two main programs print deterministic counts. The small Python sieve checks all odd square roots from 3 through 1,048,575 directly. The script also rebuilds the second phase with a lower split to make it recover the known hit as a positive control. See [recorded output](replay.txt).

With the first split at $D=2^{26}$ the program considered 62,488,113 states and 143,556,340 tentative powers in phase I, then 4,353,382,500 increasing prime prefixes and 1,408,012,970 final powers in phase II. The corresponding direct search would test $2^{62}-1$ odd roots above 1. Counts of different operations do not constitute a runtime ratio.

## Phase I. Force the next power from the residual denominator

[Inverse code](inverse.cpp) · $D<2^{26}$. This specializes [the earlier inverse search](https://github.com/jacobalansussman/MathSlop/blob/8be78d5c08943efdddd688bbb753344b0adf9a02/papers/odd-perfect-numbers/20-Square-Gap/learning/README.md) by fixing the numerator in advance. At a prefix $X$ of complete components the remaining square $Z$ is coprime to $X$. The required abundancy of $Z$ is the reduced fraction $u/v=(2D-1)X/(D\sigma(X))$, initially $(2D-1)/D$. Write $R=\lfloor2^{63}/\sqrt{X}\rfloor$. Necessarily $v\mid Z$ and $\sqrt Z\le R$. If $v=1$ the only possibility is $u=1$, $Z=1$, since proper nonempty completions have abundancy strictly between 1 and 2.

Take the largest $p\mid v$, with $p^e\parallel v$. Force a complete power $y=p^{2j}$, $2j\ge e$. Reserve the least root multiple $\prod_{q\ne p} q^{\lceil v_q(v)/2\rceil}$ for the other factors of $v$. Test every $z=p^j$ that fits. With $s=\sigma(y)$, $d=\gcd(u,s)$ and $c=s/d$, the new reduced pair and root budget are

$$
 u'=(u/d)(y/p^e),\qquad v'=(v/p^e)c,\qquad R'=\lfloor R/z\rfloor .
$$

This uses $\gcd(p,s)=1$ and $\gcd(u,v)=1$. In particular a prime of the initial numerator can still enter $Y$ after its copies cancel. The search does not ban this.

Require $v'\le R'^2$, $\gcd(c,X)=1$, $1\le u'/v'<2$ and the new least root multiple at most $R'$. A residual ratio below 1 rules out every higher power of the same prime since $\sigma(p^{2j})/p^{2j}$ increases. The same stopping rule applies when $y\ge u R'^2$, since $c\ge s/u>y/u$ must divide the remaining square. Each step forces a new prime. There is no hidden branch once the remaining denominator is 1.

### Exact factoring and word sizes

Strip factors in the old list first. After trial division through $t$, a remaining $c_0$ is coprime to the current listed primes. Reserve the listed root multiple and call the leftover root room $r$. If $c_0>r^2$ the extension is impossible. Up to $t^2$ a nonunit residue must be prime. Below $t^3$ a square residue above $t^2$ must be a prime square. A nonsquare in that range is squarefree and must fit in $r$. The square root estimate is corrected by exact tests on both adjacent integers.

The final $t=2^{22}$ suffices. A surviving $c_0\ge t^3$ would force $Y\ge y c_0>2c_0^2/3>2^{126}$, because $c_0\le\sigma(y)<3y/2$. For a nonsquare above $t^2$ and below $t^3$, the same contradiction follows from $Y\ge y c_0^2>2c_0^3/3$. The initial $D$ is already smaller than $t^2$. An unresolved factorization aborts the run.

All root budgets and their admissible factors fit in 64 bits. Forty distinct pending primes cannot fit since $3^{40}>2^{63}$. Products of two root-sized numbers and the quantities $X,y,s,v',u'$ fit unsigned 128 bits. Both residual products are checked by division against $R'^2$ or $2v'-1$ before multiplication.

## Phase II. Last-prime completion with large denominator

[Prefix code](tail.cpp) · $D\ge M=2^{26}$. Enumerate complete powers in strictly increasing order of prime. For prefix $X$ set $S=\sigma(X)$, $d=2X-S>0$, and $R=\lfloor2^{63}/\sqrt X\rfloor$. A prefix with $d\le0$ cannot become deficient. At each prefix try both the last prime and a step leaving at least one further prime.

**Last-prime lemma.** If $Y=Xp^a$ is a solution, $p\nmid X$, $a\ge2$ even, then $p>S/d$. Either $p\mid S$ or

$$
                 S/d<p<S/d+2 .
$$

Indeed $\delta=d p^a-S(1+\cdots+p^{a-1})>0$ implies $dp>S$. If $p\nmid S$ then $p\nmid\delta$ and $\delta\mid X$. Thus

$$
 dp=S(1+p^{-1}+\cdots+p^{1-a})+\delta p^{1-a}
 \le S(1+2/p)<S+2d .
$$

The first upper bound uses $X\le S$ and $\sum_{i=1}^{a-1}p^{-i}+p^{1-a}\le2/p$ for $a\ge2$. At most one odd integer lies in the open interval. The code permits an extra endpoint before testing the exact equation. The other branch $p\mid S$ only requires $p\le S$. The final loop can try odd composite bases, but accepts only after deterministic trial division proves primality. Trying an extra integer cannot exclude a prime.

**Cutting off the next prime.** If $k$ primes remain with smallest $p$, then $p^k\le R$ and their abundancy is strictly below $(1-1/p)^{-k}$. Hence

$$
 \frac{S}X>(2-1/M)(1-1/p)^k\ge(2-1/M)(1-k/p).
$$

Consequently $p\max(0,2d-\lceil2X/M\rceil)<4kX$. For the last prime use $k=1$. For a nonterminal step use the upper bound $k\le\lfloor\lfloor\log_2 R\rfloor/\lfloor\log_2 p\rfloor\rfloor$ from bit lengths. This bound decreases with $p$, so the loop can stop on failure. Each attempted root power $z$ leaves $R/z\ge p$ for the next larger prime. The prefix prime sieve aborts if it runs out while an untested next prime might still fit. The final prime is independent of that sieve.

The root room is positive and at most $2^{63}$. Every visited prefix has $XR^2\le2^{126}$ and $R\ge3$. Thus $4X$, $2dR$ and $4X\lfloor\log_2 R\rfloor$ fit unsigned 128 bits. The tentative divisor sum is less than $3Xp^a\le3\cdot2^{126}$. Remaining products are performed only within their indicated budgets. Parallel splitting delegates a subtree once at the first prefix above $2^{24}$ and never alters the mathematical tests.
