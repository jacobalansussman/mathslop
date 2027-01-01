# Can one extend the Descartes square?

Jacob Sussman · 31 December 2026 · AI-assisted mathematical draft for review

**Result.** Starting from $Y=(3\cdot7\cdot11\cdot13)^2$, no coprime extension by one or two additional prime powers with arbitrary positive even exponents gives another positive integral solution of the Descartes equation. Even if more new primes are allowed, the new final factor would be composite. In fact no perfect number can be divisible by this $Y$.

The argument below is elementary except for a finite computation in Section 3. The proof of that part uses the [exhaustive checker](verify.py) and its [recorded output](replay.txt). No priority or formal verification is claimed. The results concern extensions of a fixed square. They leave open other squares, including ones formed by replacing seed components.

## 1. The family being sought

Let $Y>1$ be an odd square, $\sigma$ the positive divisor sum, and $h(Y)=\sigma(Y)/Y$. A positive exponent-one spoof has a final factor $t>1$ satisfying

$$
  h(Y)=\frac{2t}{t+1},\qquad
  t=\frac{\sigma(Y)}{2Y-\sigma(Y)}\in\mathbb Z_{>0}.
$$

The quotient must be odd since $\sigma(Y)$ is odd. If $t$ is prime and coprime to $Y$, multiplicativity proves $tY$ perfect. The word *spoof* here refers to the factorization, without imposing compositeness on $t$.

The [BYU Computational Number Theory Group paper](https://mathdept.byu.edu/~pace/Spoof_web.pdf), Corollary 4.3, rules out an infinite family of distinct positive odd spoof factorizations with a bounded number of bases. Thus an unbounded family of such squares must have $\omega(Y)\to\infty$, even before imposing primality on $t$. The infinite expansion in their equation (6.1) increases the Eulerian exponent by one and appends the negative of a geometric sum. That construction leaves the positive problem. See also [Dittmer, *Spoof odd perfect numbers*](https://doi.org/10.1090/S0025-5718-2013-02793-7) on the fixed-base problem.

### A direct restriction on perfect multiples

Suppose $N=YZ$ is perfect and $\gcd(Y,Z)=1$. Then $h(Z)=1+1/t$, so $t$ divides $Z$. A prime $r$ dividing $t$ gives

$$
  1+1/t=h(Z)\ge1+1/r\ge1+1/t.
$$

Equality throughout forces $r=t$ and $Z=r$. Thus a perfect multiple retaining every seed exponent is possible exactly when $t$ is prime and coprime to $Y$, and the multiple must then be $tY$.

If $p^a\parallel Y$, increasing its exponent by one multiplies abundancy by $1+1/(p\,\sigma(p^a))$. Therefore if $\max_{p^a\parallel Y}p\,\sigma(p^a)<t$, any increase already puts abundancy above 2. Since abundancy increases under proper divisibility, the preceding restriction then covers **all** perfect multiples of $Y$.

For Descartes' $Y=9\,018\,009$, the reduced fraction is $22\,021/11\,011$ and $t=22\,021=19^2\cdot61$. The displayed maximum is $13(1+13+13^2)=2379$. This proves the claim for all perfect multiples of the seed. The obstruction to genuine perfection does not by itself rule out other spoofs.

## 2. A positive extension inherits the old final factor

Let $B>1$ be an odd square coprime to the seed $Y$ and suppose $YB$ has a positive integer final factor $t'$. For every $p\mid B$,

$$
    1+1/p<h(B)<(t+1)/t,
$$

so $p>t$. Write $h(B)=C/E$ in lowest terms, and $D=(t+1)/2$. Put

$$
  d=(t+1)E-tC>0,\qquad t'=\frac{tC}{d}.
$$

Since $E\mid B$, we have $\gcd(d,t)=\gcd(E,t)=1$. Thus $d\mid C$ and then $d\mid(t+1)$ because $\gcd(C,E)=1$. As $d$ is odd, $d\mid D$. In particular $t\mid t'$. Strict increase of $h$ gives $t'>t$, so $t'$ is composite and $t'\ge3t$.

**One added prime is impossible.** Write $S_a(p)=1+p+\cdots+p^a$. For $B=p^a$ with $a\ge2$ even we have $E=p^a$, $C=S_a(p)$. Since $p\ge t+2$,

$$
 d=p^a-tS_{a-1}(p)=1+(p-1-t)S_{a-1}(p)\ge1+S_{a-1}(p)>D.
$$

This contradicts $d\mid D$. This part holds for every positive seed satisfying Section 1.

## 3. Two added primes, with no exponent cutoff imposed

From now on $t=22021$, $D=11011$, $B=p^a q^b$ with $t<p<q$ primes, and $a,b\ge2$ even. Both $C,E$ are odd and $E>1$ since $1<h(B)<2$. The following bounds justify the finite search.

### Bounding the bases

Since $t'\ge3t$,

$$
 \left(\frac p{p-1}\right)^2 >h(B)=\frac{(t+1)t'}{t(t'+1)}\ge1+\frac{2}{3t+1}.
$$

The left side at $p=3t+3$ is already smaller than the right side. Hence $p\le3t+2$. The first prime exceeding $t$ is $22027=t+6$, as checked by the sieve.

Suppose $q\ge p^2$. We have $E\ne p$, since otherwise the positive even integer $C-E$ would be strictly smaller than

$$
  p\left(\frac{pq}{(p-1)(q-1)}-1\right)
  =\frac p{p-1}+\frac{p^2}{(p-1)(q-1)}<2 .
$$

Since $E\mid B$, it follows that $E\ge p^2$. But then

$$
 \frac{D}{p^2}\ge \frac dE
 >\frac{p-t-1-tp/(q-1)}{p-1}>\frac4{p-1}
$$

because $p-t-1\ge5$ and $tp<q-1$. This is impossible. Therefore $q<p^2$.

### Bounding the exponents

Let $\Delta=(t+1)(p-1)(q-1)-tpq$. It is nonzero modulo $q$, since $q$ is prime and exceeds both $t+1$ and $p-1$. The exact identity

$$
 d(p-1)(q-1)-\Delta E=t E\big(qp^{-a}+pq^{-b}-p^{-a}q^{-b}\big)
$$

has a positive integer on the left. If $a\ge8$ and $b\ge6$, then $q<p^2$ makes the right side smaller than $E$. Hence $\Delta\ge1$ and $E<Dpq$. Substitution makes the right side smaller than $p^3q^2/p^a+p^4q^{1-b}<2/p<1$, impossible. Thus $a\le6$ or $b\le4$.

For a fixed $a$, let $\Delta'=(t+1)p^a(q-1)-tS_a(p)q$, again nonzero modulo $q$. Then

$$
 d p^a(q-1)-\Delta' E=t E S_a(p) q^{-b}.
$$

If $b\ge2a+2$, the right side is smaller than $E$ since $S_a(p)<2p^a$, $q>p>t$ and $p\ge3$. Hence $E<Dp^a q$. But $\gcd(B,\sigma(B))$ has $q$-part at most $S_a(p)$ since $q\nmid S_b(q)$, so $E\ge q^b/S_a(p)$. Combining gives $q^{b-1}<2D p^{2a}<p^{2a+1}$, impossible. Thus $b\le2a$ by evenness.

Interchange $p,a$ with $q,b$. The new integer $(t+1)q^b(p-1)-tS_b(q)p$ is nonzero modulo $p$. If $a\ge4b+2$, then $t S_b(q) p^{-a}<1$ since $q<p^2$. We get $E<Dq^b p$ and $p^{a-1}<2D q^{2b}<p^{4b+1}$, impossible. Hence $a\le4b$.

Together these conditions leave $a\le16$, $b\le12$, and just 18 ordered pairs of even exponents.

### An exhaustive short list for the larger prime

For fixed $p,a$ set

$$
 U=tS_a(p),\qquad L=(t+1)p^a-U>0 .
$$

Here $L>0$ follows from $p>t+1$. Write $\gcd(B,\sigma(B))=p^u q^{b-k}$ with $0\le u\le a$ and $0\le k\le b$. The condition defining $d$ is equivalent to

$$
 L=U\sum_{i=1}^b q^{-i}+d p^u q^{-k}.
$$

* If $k=0$, then $V=d p^u<L$ and $q=1+\lfloor U/(L-V)\rfloor$. Indeed $1/q<\sum_{i=1}^b q^{-i}<1/(q-1)$.
* If $k=1$, then $q=1+\lfloor(U+d p^u)/L\rfloor$. Multiplying the equation by $q$ leaves an extra positive tail $U\sum_{i=1}^{b-1}q^{-i}<L$.
* If $k\ge2$, the same tail bound gives

$$
  U/L<q<1+\frac{U+D p^a/(p+1)}{L}.
$$

These three cases include every possible $q$. The checker uses all $d\mid D$ and $0\le u\le a$ when needed. It then retains **every integer** $q$ on the resulting list with $p<q<p^2$, including composites, and uses $S_b(q)$ in the final test. For composite $q$ the geometric sum need not be the divisor sum, but the list includes all eligible primes where the equality holds.

### Computation and scope

Run `python3 -B verify.py` with Python 3.10 or later, standard library only. The code computes $Y'=Yp^a q^b$ and $T=\sigma(Y)S_a(p)S_b(q)$ independently of $d$. It tests $2Y'-T>0$ and $(2Y'-T)\mid T$ by exact integer arithmetic.

| Quantity | Count |
|---|---:|
| Smaller prime candidates | 4,129 |
| Distinct triples $(p,a,q)$, including any composite $q$ in the list | 544,441 |
| Tests of $(p,a,q,b)$ | 1,224,992 |
| Positive integer final factors | 0 |

These counts prove the exclusion in conjunction with the bounds above. The test makes no assumption that the new final factor is prime or coprime to $Y'$. For the two-prime extension the four old prime powers, two new ones and final factor would give seven bases. This is only a restricted seven-base problem. It does not classify seven-base spoofs in general.

The constructive consequence is that a search for prime final factors can reject every square having a proper product of full components that already satisfies the positive exponent-one spoof equation. A search that builds a family by repeatedly appending new primes to exact spoofs cannot reach a genuine perfect number this way.
