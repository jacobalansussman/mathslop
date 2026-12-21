# Removing the smallest component of an odd perfect number

Research note · 19 December 2026 (US Eastern) · Draft for verification

## Result and status

For a positive integer $m$, let $R(m)$ be the product of its distinct prime divisors, $I(m)=\sigma(m)/m$, $D(m)=m/\gcd(m,\sigma(m))$ and $H(m)=m/R(m)$. Throughout this note $H$ denotes the repeated prime factors, not a harmonic mean.

**Proposition (computer-assisted).** Let $N$ be an odd perfect number. Among its full prime powers $p^a\parallel N$ choose the smallest by numerical value, $x$. Set $m=N/x$. Then $m$ is odd, $I(m)<2$, $4\nmid\sigma(m)$, and

$$
\boxed{H(m)>10^{20} D(m)^7.}
$$

Consequently the proposed uniform upper bound for odd deficient $m$ with $4\nmid\sigma(m)$ can be weakened from $10^{16}D(m)^3$ to $10^{20}D(m)^7$ and would still exclude every odd perfect number. The uniform bound is **open in this work**. The proposition is a necessary condition and does not exhibit an actual counterexample. No formal verification, independent review or claim of priority is made.

The only external numerical inputs to the proposition are [Nielsen, Theorem 3.8](https://mathdept.byu.edu/~pace/BestBound_web.pdf) giving $k=\omega(N)\ge10$, and [Ochem and Rao, Theorem 1](https://www.lirmm.fr/~ochem/opn/opn.pdf) giving $N>10^{1500}$. The accompanying check_deletion.py verifies the two finite prefix bounds and numerical comparisons below. No earlier experimental estimate is required.

## 1. A bound using the excess over the smallest component

Write $N=\prod_{i=1}^k X_i$ with $X_i=p_i^{a_i}$ and $p_1<\cdots<p_k$. Let $x=X_d$ and $L=N/x^k\ge1$. Multiplicativity gives $I(m)=2x/\sigma(x)$, so $D(m)=\sigma(x)/\gcd(2,\sigma(x))<3x/2$. Also $\sigma(m)\mid 2N$. Exactly one exponent is odd, since the divisor sum of an odd prime power is even precisely for odd exponent and $v_2(2N)=1$. Write its component as $\pi^e$. Summing modulo 4 gives $\pi\equiv e\equiv1\pmod4$.

For $0\le t\le k$ put $A_t=\prod_{i\le t}p_i$ with empty product 1. We claim

$$
H(m)\ge \frac{x^{(k+t-3)/2}}{A_t}
\max\{1,(L/2)^{1/4}\}. \tag{1}
$$

For every retained component start with $\sqrt{x}$. For every retained index at most $t$, multiply this by $\sqrt{x}/p_i$, so the new allowance is $x/p_i$. There are at least $t-1$ such indices and their base product is at most $A_t$. The actual contribution $X_i/p_i$ covers this allowance with an extra factor at least $\sqrt{X_i/x}$, except possibly when $a_i=1$ outside the prefix. For this one exception discard both its allowance $\sqrt{x}$ and its extra factor. Even if there is no exception, dividing the bound by $\sqrt{x}$ is safe. This yields the power of $x$ in (1).

The product of all the extra factors before any discard is $\sqrt L$ because the deleted component has ratio one. If the exception occurs, $e=1$ and $\pi$ divides $\sigma(Y)$ for some other full component $Y$ since $\pi\nmid\sigma(\pi)$. Thus $\pi<3Y/2$ and $L\ge(\pi/x)(Y/x)>(\pi/x)^2/2$. The retained extra factors multiply to $\sqrt{L/(\pi/x)}\ge(L/2)^{1/4}$ and are at least one. This proves (1). We will also use the individual allowances without their extra factors.

Assume now that the proposition fails. Write $H=H(m)$. Then

$$
H\le10^{20}D(m)^7<10^{22}x^7. \tag{2}
$$

Using $t=0$ in (1) gives $H\ge(N/2)^{1/4}x^{(k-6)/4}>10^{374}x$. Hence $x>10^{58}$. If $k\ge17$, (1) already gives $H\ge x^{7.5}$, contradicting (2). We also have $N<2\cdot10^{88}x^{24}$ by the same $t=0$ estimate.

## 2. Bounding the product of the first few primes

Under $x>10^{58}$ we need exactly these two statements.

| Assumptions | Product bound | Enumeration depth |
|---|---|---|
| $10\le k\le16$ | $A_7<10^{46}$ | 4 |
| $k=10$ and $15\nmid N$ | $A_8<10^{46}$ | 5 |

Put $B_j=\prod_{i\le j}(p_i-1)$. Whenever $1\le j\le8$ and $A_j<10^{46}$, we have $A_j<2B_j$. Equality is excluded by parity. If $A_j>2B_j$, then

$$
I\left(\prod_{i\le j}X_i\right)
=\frac{A_j}{B_j}\prod_{i\le j}\left(1-\frac{1}{p_i X_i}\right)
\ge\frac{A_j}{B_j}\left(1-\frac{j}{3x}\right)>2,
$$

since $jA_j/(3x)<1\le A_j-2B_j$. That contradicts perfection.

For a prefix with $A_j<2B_j$ and $j<k$, all remaining bases are at least $p=p_{j+1}$. Since the product of the infinite geometric sums strictly exceeds 2, Bernoulli's inequality gives

$$
1-\frac{k-j}{p}\le (1-1/p)^{k-j}<\frac{A_j}{2B_j},\qquad
p< (k-j)\frac{2B_j}{2B_j-A_j}. \tag{3}
$$

The checker starts at $A_0=B_0=1$, uses the upper limit $K$ on $k$, and includes even the integer endpoint of (3) if prime. It checks $A_j<10^{46}$ **before** discarding any prefix above 2. In the second row it skips adding 5 after 3. At depth 4 or 5, it applies (3) once more to bound the next product without enumerating the next primes. For each further step it uses $2B_j/(2B_j-A_j)\le 1+A_j$, giving the increasing update $A_{j+1}\le (K-j)A_j(1+A_j)$. At every step the upper bound is below $10^{46}$, so the preceding argument justifies the next use of (3). This proves coverage inductively.

The two enumeration frontiers contain 2,875 and 2,764 prefixes respectively. The resulting product bounds are below $8.54\cdot10^{45}$ and $6.16\cdot10^{45}$ respectively.

## 3. All cases except ten primes including 3 and 5

For $11\le k\le16$ take $t=7$. For $k=10$ and $15\nmid N$ take $t=8$. In both cases (1) implies

$$
\frac{HA_t}{x^7}\ge\max\{\sqrt x,(N/(2x^9))^{1/4}\}.
$$

Indeed the two exponents of $x$ after dividing by $x^7$ are $(k+t-17)/2$ and $(k+2t-34)/4$. They are at least $1/2$ and $-9/4$ respectively. For $x>10^{136}$ the first term exceeds $10^{68}$. Otherwise the second term exceeds $10^{68}$ since $1500-9\cdot136=276$. This contradicts (2) and $A_t<10^{46}$.

## 4. The remaining case

Suppose $k=10$ and $15\mid N$. With $t=7$, (1) and (2) give

$$
(N/(2x^{10}))^{1/4}\le HA_7/x^7<10^{68}.
$$

Thus $x>10^{122}$. Write $r=\lfloor\log_{10}x\rfloor$. From section 1, $N<10^{114+24r}$. Since $2^4>10$, every $a_i+1\le4(114+24r)+1\le100r$. Therefore the divisor count satisfies

$$
\tau(N)\le(100r)^{10}<10^{2r/5}\le x^{2/5}.
$$

For the middle inequality raise to the fifth power, start at $r=122$ and use $(123/122)^{50}<100$ for the induction.

**Where the powers of 3 and 5 go.** For $q\in\{3,5\}$, the order of a nonzero residue modulo $q$ is a power of two. If $q\mid\sigma(p^a)$, then $p\ne q$ and the order divides $a+1$. For even $a$ it must be one. In this case $v_q(\sigma(p^a))=v_q(a+1)$ by lifting the exponent and cancelling $p-1$. For $p=\pi$ the order can also be two since $v_2(e+1)=1$. In that case lifting from $\pi^2$ gives $v_q(\pi+1)+v_q(e+1)$. These observations yield

$$
3^{v_3(N)}5^{v_5(N)}\mid(\pi+1)\tau(N).
$$

Both prime powers on the left are at least $x$. Thus $\pi+1\ge x^{8/5}$, and each of 3 and 5 divides $\pi+1$ because $\tau(N)<x$. In particular $\pi\equiv2\pmod3$.

**Where the special prime comes from.** Some nonspecial component $Y=p^a$ has $\pi\mid\sigma(Y)$. Then $Y>2\pi/3>x^{8/5}/3$, so $Y$ is retained. Its exponent cannot be two. A prime other than 3 dividing $p^2+p+1$ must be 1 modulo 3 by the order-three argument. Thus $a\ge4$ and $Y/p\ge Y^{3/4}$.

Return to the allowances in (1) with $t=7$, dropping all extra factors except the improvement for $Y$. If $p$ belongs to the prefix, the gain over $x/p$ is $Y/x>x^{3/5}/3$. Otherwise the gain over $\sqrt{x}$ is at least $Y^{3/4}/\sqrt{x}>x^{7/10}/3^{3/4}>x^{3/5}/3$. Consequently

$$
HA_7/x^7>x^{3/5}/3>10^{68}.
$$

This final contradiction proves the proposition.

## 5. What this changes

**Large common primes.** For the deletion $m$, let $T$ contain the full components of $m$ with primes above 450, and $G=\gcd(T,\sigma(m))$. The earlier exact certificate in Odd-perfect-prime-overlap.pdf, pages 4–5, gives

$$
H(m)\le 214638251297560\,D(m)^3\frac{G^3}{R(T)}.
$$

Indeed for $s=m/T$ the certificate bounds $H(s)^2$ by $M I(s)^{27}D(s)^4$. Use $D(s)\le I(T)GD(m)$, $T\le GD(m)$ and $I(s)I(T)<2$ to get the displayed estimate with constant $\lceil\sqrt{2^{27}M}\rceil$. Hence our deletion must satisfy

$$
G^3>460000\,R(T)D(m)^4.
$$

This corollary alone uses the earlier certificate. Its original verifier was rerun successfully. No independence of the two calculations is assumed.

**Harmonic squares.** The weaker uniform seventh-power bound would also exclude odd harmonic squares of squarefree bases greater than one, using the separate computer-assisted results in Odd-perfect-harmonic-squares.pdf, pages 2–4. The retained base $B$ there has at least 32 prime factors above one million, so $B>10^{192}$. It satisfies $B>10^{17}D(B^2)^{12}$. If $D(B^2)\ge4$ then $4^5>10^3$ suffices. For smaller denominators the size of $B$ suffices. This is a shared sufficient condition. It does not prove the converse from nonexistence of odd perfect numbers to Ore's conjecture.

## Verification and next steps

Run Python 3.9 or newer with assertions enabled using `python3 check_deletion.py`. The code checks the enumerations and arithmetic comparisons. The proof of their relevance is above.

For Lean, first isolate (1) as a product inequality using fourth powers to eliminate roots. Prove the prefix test using $3x>j A_j$ and then verify enumeration completeness, including the step from exact prefixes to numerical upper bounds. The final branch needs the two valuation inequalities and the order-three lemma. The input theorems on size and prime count may be kept explicit as hypotheses throughout.

A narrower target for further work is to prove the seventh-power upper bound only for odd deficient inputs with $4\nmid\sigma(m)$, at least nine distinct prime factors, all full components greater than $2D(m)/3$, reduced numerator a prime power or twice one, and the large-overlap inequality above. Each property follows for the chosen deletion, the numerator being $2x/\gcd(2,\sigma(x))$. The overlap inequality is a necessary test, not an upper estimate that settles this target.
