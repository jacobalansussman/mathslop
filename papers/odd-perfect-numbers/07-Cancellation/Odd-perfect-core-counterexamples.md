# Two counterexamples to the auxiliary core bounds

Correction · 20 December 2026

## What changes

Equations (6) and (8) in the core-product reduction are false as universal inequalities. Its proved upper estimate (3) survives. Both examples below satisfy the original cubic denominator bound even with constant one. The previous finite search used roots up to $10^7$ and missed both examples.

For an odd prime set $S$ put $B(t)=t^2+t+1$, $r=\prod_{t\in S}t$ and $m=r^2$. Write
$$
P(S)=\{p\in S:p^2\mid\prod_{t\in S}B(t)\},\quad
K_0=P(S),\quad K_{i+1}=P(K_i).
$$
Here $R=\prod_{p\in K_1}p$ and $Q_0$ is the product of primes of $S$ missing from $\sigma(m)$. Empty products equal one. Write $D(n)=n/\gcd(n,\sigma(n))$, $I(n)=\sigma(n)/n$, and $F(m)=m/(\operatorname{rad}(m)D(m)^3)$.

## Exact examples

Take $S=\{3,7,13,31,61,331,5233\}$. The arrows from 3 to 13, from 13 to 61 and from 61 back to 13 occur together with the cycle $31\to331\to5233\to31$. Both 331 and 5233 supply 7. Every base other than 3 contributes one factor 3. Direct division gives
$$
Q_0=1,\quad K_0=\{3,7,13\},\quad K_1=\{3\},\quad R=3.
$$
Thus $R>Q_0^3$. We have $1.917536<I(m)<1.917537$ and $D(m)=3275444593$.

The 82 primes given in LARGE in the accompanying checker give a 616-digit $m$ with $1.694802<I(m)<1.694803$. Every prime receives at least one factor, hence $Q_0=1$. We have
$$
K_1=\{7,13,19,31,37,43,67,73,97,151\},\qquad
R=6109043409398293>5\cdot10^{15}Q_0^3.
$$
The successive sizes starting at $K_0$ are $25,10,1,0$, with $K_2=\{7\}$. Yet $10^{-459}<F(m)<10^{-458}$. Both examples are odd squares with odd divisor sum. They disprove both proposed sufficient estimates on $R$. No conclusion about the truth of the full denominator conjecture follows from their failure.

For discovery I started with the cycles on $(31,331,5233)$ and $(43,631,307)$, adjoining non-3 prime divisors of the component sums over successive rounds. I then deleted primes while retaining the violation, removing unsupported primes after deletions. The certificate is independent of the discovery procedure. Run python3 -B verify_core_counterexamples.py with assertions enabled. Trial division certifies every base prime. Products, divisibility and comparisons are exact.

## Peeling has no uniform depth bound

For any prescribed $d\ge1$, start with $p_0=7$. Choose distinct increasing primes $p_i\equiv1\bmod3$ with $p_{i-1}^2\mid B(p_i)$ for $1\le i\le d$. Indeed the cyclic group modulo $p_{i-1}$ has an element of order three. This gives a simple root of $B$ since the discriminant is $-3$. A root $a$ lifts by choosing $k$ with $B(a)/p_{i-1}+kB'(a)\equiv0\bmod p_{i-1}$ and using $a+kp_{i-1}$. The Chinese remainder theorem combines this unit residue with $1\bmod3$, and Dirichlet's theorem supplies arbitrarily large primes in the progression.

Choose $p_i>2^{i+4}$ for $i\ge1$. Then the contribution to $\log I$ beyond $p_0$ is below $\sum_{i\ge1}2/p_i<1/8$, so $I(m)<(57/49)e^{1/8}<2$. In any prefix its largest prime receives at most one unit from smaller primes, by the two-root argument in the empty-two-core note. Two distinct smaller roots would sum to the largest prime minus one, impossible since both are 1 modulo 3. Every other prime receives at least two units from its successor. Thus each step removes precisely one largest prime. Starting at $K_0$ gives depth $d$. This construction puts no restriction on $Q_0$ and does not force $F$ to be large.

## Keeping the discarded factors

For general deficient $m>1$ let $A$ be the product of full prime powers of $m$ with base absent from $D(m)$, and $C=m/A$. Then $A\mid \sigma(A)\sigma(C)$, so $D(A)\mid\sigma(C)$. Put $L=\sigma(C)/D(A)$. Substitution gives the exact identity
$$
F(m)=\frac{I(C)}{L}
\frac{\gcd(A,\sigma(A))}{\operatorname{rad}(A)}
\frac{C^2}{\operatorname{rad}(C)D(m)^3}.
$$
For $m=r^2$ as above, put $Z=\prod_{p\in K_0,\ p\nmid\sigma(A)}p$. Counting exponents in the middle quotient gives $R/Z$, and the last quotient equals $Q_0^{-3}$. If $b$ counts bases of $C$ congruent to 1 modulo 3, then $v_3(\sigma(C))=b$. Also $v_3(D(A))\le1$ whenever $K_0$ contains 3 and another prime, since the other prime must be 1 modulo 3. When $K_0=\{3\}$ we have $v_3(D(A))=2$ instead. If $3\notin K_0$ it is zero. Accordingly, for $K_0\ne\{3\}$,
$$
F(m)=\frac{I(C)R}{L Z Q_0^3}
<\frac{2R}{3^{\max(0,b-1)} Z Q_0^3}.
$$
In the large example $b=57$ and $L$ has 445 digits. Discarding $L$ removes most of the information. Both examples satisfy the constant-one bound using just this displayed upper estimate. No uniform estimate is claimed for the remaining cases.

## Next proof obligation

Keep the valuation losses when passing between sets, especially for mixed exponents. In the general identity the last quotient contributes $p^{2a-1-3v_p(D(m))}$ at $p^a\parallel C$, which can grow already at $a=4$. The smallest-component deletion approach only needs an upper estimate on the particular deficient numbers obtained by deletion. Its restricted numerator condition may help. The calculations here provide no formal verification or priority claim.
