# A weight ratio obstruction and the primes supplied entirely by the Euler row

**Jacob Sussman** · Conditional proof draft for review · [Reproducible checks](source/Span-source/verify.mjs)

Consider an odd perfect number in which every ordinary exponent is 2 or 6. No bound is imposed on the odd exponent. We use the hypothesis

**(H)** All nontrivial zeros of the Riemann zeta function and of primitive Dirichlet $L$-functions lie on the critical line.

**Theorem 1.** Assuming (H), the largest integer weight in the prime divisor graph is **at least twice the smallest**. Corollary 3 gives the explicit bound $\log P<3000\,W/m$ for the largest prime $P$. Thus every fixed upper bound on the weight ratio permits only finitely many such numbers under (H). Neither conclusion assumes a lower bound on the least prime.

**Theorem 2.** Assume (H). If the least prime exceeds $10^5$, let $U$ consist of the square bases outside $1\bmod7$ and the sixth-power bases outside $1\bmod3$. Then

$$
                \sum_{p\in U}\frac1p>0.079 .
$$

Every prime in $U$ receives its entire exponent from the Euler row. In particular $|U|>7900$ and the Euler component exceeds $10^{79000}$. This assertion requires **no weight restriction**.

We derive Theorem 1 by forcing the least prime above $10^5$ in the narrow weight range and then bounding the sum for $U$ by $0.066$. The finite least-prime and Euler-row bounds do not use (H). The analytic part is a modification of [An exponent obstruction for odd perfect numbers](Sixth.pdf), cited as [S]. It uses the bounded number of copies of every ordinary prime to avoid iterating the sieve over the support.

## 1. Notation and inputs

Write $S_a(t)=1+t+\cdots+t^a$, $a_p=v_p(N)$, $A=\{p:a_p=2\}$, $B=\{p:a_p=6\}$, and $E$ for the unique Euler prime of odd exponent $\alpha$. All primes indexed by the graph divide $N$. The entry $M_{pq}$ is $v_q(S_{a_p}(p))$. The column sum is $a_q$ by $\sigma(N)=2N$. Use the positive relatively prime integer weights satisfying

$$
 \sum_q M_{pq}w_q=a_pw_p,\qquad
 m=\min_p w_p,\quad W=\max_p w_p .
$$

By [Integer weights in the prime divisor graph](Weights.md), these weights exist, and $R_p=(\log p)/w_p$ is uniquely maximized at $E$. Since the odd part of $S_\alpha(E)$ is $S_\alpha(E)/2$,

$$
 \sum_p M_{Ep}(w_pR_E-\log p)
 =\log2-\log(S_\alpha(E)/E^\alpha)<\log2 . \tag{1}
$$

By [the earlier finite computation](Lengths37.md) the least prime $Y$ exceeds 1,000 and $E\equiv\alpha\equiv1\bmod12$. Square bases are $-1\bmod3$ and sixth-power bases are outside $1\bmod7$. Prime divisors of the corresponding sums have orders three and seven respectively for the supplying base. Consequently every $p\in U$ has $M_{Ep}=a_p$.

## 2. The least prime if $W<2m$

Assume $W<2m$ through Section 3. By [Proposition 2 here](Four.md), $L=(E+1)/2$ is a B prime, $E\not\equiv1\bmod7$, and every B row sends at least four copies, all to A. Indeed the weight of $L$ is at most $w_E<2m$, so it is prime, and its residue modulo 3 forces B. Then $E=2L-1$ cannot be 1 modulo 7.

Every A row sends exactly two or three copies since its total weight lies in $[2m,4m)$ and each copy costs less than $2m$. It follows that $Y$ cannot be A since $(Y+2)^2>S_2(Y)$. It cannot be $E$ since $L<E$. Thus $Y$ is B. An even number of A copies occurs in its output by reduction modulo 3. Six would have product at least $(Y+2)^6>S_6(Y)$. Hence the output has exactly four copies.

**Claim.** We have $Y>100000$.

Test every possible B prime $1000<Y\le100000$. The least prime $p$ of $S_6(Y)$ must be $1\bmod7$ and satisfy $p^2\le Y(Y+1)^2$ since $S_6(Y)<Y^2(Y+1)^4$. Thus the prime table through 31,700,000 in the verifier suffices. It also covers $\sqrt{S_2(p)}$. Require $p>Y$ and $p\equiv2\bmod3$. Factor $S_2(p)$ completely using primes $1\bmod3$, the only possible factors. Require two or three copies all at least $Y$.

For each such factor $v$, at least one of the following tests must pass.

* As possible Euler prime, $v\equiv1\bmod4$, $v\not\equiv6\bmod7$ and $(v+1)/2\ge Y$ with that half prime if in the table. The residue exclusion holds since the half cannot be a multiple of seven.
* As possible B prime, $v\not\equiv1\bmod7$ and $S_6(v)$ has no prime factor below $Y$ of residue $1\bmod7$.

The successive counts starting with candidate B primes are $7859,391,32,1$. The survivor $Y=1171$ has a further prime $62189\mid S_6(Y)$, necessarily A, with $1051\mid S_2(62189)$. This proves the claim. The verifier uses BigInt for the sixth-degree sums. The smaller integer products in this search are below $2^{53}$.

## 3. The cost of the primes in $U$

Put $d=w_E/m$ and $K=E^{1/d}$. Thus $1\le d<2$, $K>\sqrt{10^5}$, and by maximality of $R_E$ all primes are below $K^2\le E^2$. Only A primes supply $E$. They occupy two root classes modulo $E$ and are $5\bmod6$. There are at most two such primes supplying two or more copies, by unique lifting modulo $E^2$ in $[1,E^2)$. No supplier gives more than three since $S_2(E^2-1)<E^4$.

We recall an elementary upper sieve to count these suppliers. For squarefree indices built out of sieving primes, let $h_j$ be multiplicative with $0<h_\ell<1$ the fraction of forbidden residues at $\ell$, and let $I_j$ indicate simultaneous membership in the forbidden residues at every prime of $j$. Use

$$
 f(\ell)=h_\ell/(1-h_\ell),\qquad
 G(z)=\sum_{j\le z}f(j),\qquad
 \lambda_j=\frac{\mu(j)}{h_jG(z)}\sum_{j\mid k,\ k\le z} f(k)
$$

with $f$ multiplicative on these indices, including 1. Then $\lambda_1=1$, $|\lambda_j|\le1$ and

$$
                  \sum_{i,j\le z}\lambda_i\lambda_j h_{[i,j]}=1/G(z). \tag{2}
$$

Indeed in the bound for $|\lambda_j|$, the factor $f(j)/h_j$ is $\prod_{\ell\mid j}(1+f(\ell))$. Multiplying out gives a subsum of $G(z)$. For the identity, use $1/h_{(i,j)}=\sum_{r\mid(i,j)}1/f(r)$ and $\sum_{r\mid j}\lambda_j h_j=\mu(r) f(r)/G(z)$, the latter by interchanging finite sums with $j\le z$. The square $(\sum_{j\le z}\lambda_j I_j)^2$ majorizes avoidance.

Apply this to each of the two progressions modulo $6E$ in the interval $(0,K^2)$. At primes $5\le\ell\le40$ exclude zeros of $p S_2(p)$, impossible by the least prime bound. The progression step is invertible, so $\rho(\ell)=1+2[\ell\equiv1\bmod3]$ classes are forbidden and $h_\ell=\rho(\ell)/\ell$. At $z=40$ direct sums give $G(z)>3.11$, $\sum_{j\le z}\rho(j)=24$ with multiplicative extension on the same squarefree support. Each $I_{[i,j]}$ has count $(K^2/(6E))h_{[i,j]}$ with error at most $\rho([i,j])\le\rho(i)\rho(j)$. Using (2) and allowing four extra copies gives

$$
                  \alpha\le K^{2-d}/(3\cdot3.11)+1156 . \tag{3}
$$

Each member of $U$ consumes at least $2m$ from the Euler output of weight $\alpha w_E$, so $|U|\le\alpha d/2$. By (1), $\sum_{p\in U}\log^+(K/p)<(\log2)/2$. Hence $\sum_{p\in U}(K/p-1)_+<1$ by expanding the product of the factors $\max(1,K/p)$. With $Z=\max(K,10^5)$ this gives

$$
 \sum_{p\in U}\frac1p\le\frac{\alpha d/2+1}{Z}
 \le\frac1{6\cdot3.11}+\frac{1157}{10^5}<0.066, \tag{4}
$$

using $dK^{1-d}\le1$. When $K<10^5$ the bound with $Z$ just uses $p>10^5$. This contradicts Theorem 2 once proved.

## 4. The remaining primes and a smoothed bound

Drop the weight restriction. Assume (H) and $Y>10^5$. Let $T_3=A\setminus U$ and $T_7=B\setminus U$. The prime bases in these sets lie respectively in the following reduced classes modulo 42.

| Index $j$ | Condition modulo 3 | Condition modulo 7 | Fraction $a_j$ of classes | Absolute coefficient sum $b_j$ |
|---|---|---|---:|---:|
| 3 | 2 | 1 | $1/12$ | 1 |
| 7 | 1 | other than 1 | $5/12$ | $5/3$ |

Here and below the indexed constants in the table concern sieve types. In the character expansion of the class indicator, one fixed unit residue costs 1 in the sum of absolute coefficients. Excluding one class out of six costs $5/6+5/6$. The Chinese remainder theorem multiplies these costs.

Let $X_0=10^8$. The verifier enumerates all primes $10^5<p<X_0$ in these classes and rejects those with a prime $\ell\le10^5$ dividing $\Phi_j(p)$, where $\Phi_j=S_{j-1}$. It suffices to reject $\ell>7$ with $\ell\equiv1\bmod j$ by crossing out all nonidentity $j$th roots of unity. Such divisors cannot occur. The two surviving reciprocal sums are at most $84191340517/10^{13}$ and $490348613830/10^{13}$, hence together below $0.058$.

Use $V(v)=6v(1-v)$ on $[0,1]$ and zero outside. We use the estimate

$$
 \left|\sum_{n\ge1}\Lambda(n)\chi(n)V(n/X)-[\chi\text{ principal}]X\right|
 \le1.7\sqrt X\log Q \tag{5}
$$

for every character modulo $Q\ge42$ and $X\ge10^8$. This is [S, Lemma 1] with an enlarged range. In the proof on pages 4–6 the error before the final numerical comparison is at most
$1.6\sqrt X\log Q+3+12\log Q+(6\log Q+120)/\sqrt X$. It is already less than the displayed bound at these thresholds. Here $\Lambda$ is the von Mangoldt function.

For $X=e^t$ set

$$
 P_j(t)=X^{-1}\sum_{p\in T_j,\ p\ge X_0}(\log p)V(p/X),
 \qquad g(t)=1/t+5/(6t^2)+1/(3t^3).
$$

The exact identity [S, (10)] is

$$
 \sum_{p\in T_j,\ p\ge X_0}1/p=
       \int_{147/8}^\infty g(t) P_j(t)\,dt. \tag{6}
$$

Indeed, with $b=\log p$ the contribution equals $(b/p)\int_0^\infty 6(e^{-2v}-e^{-3v})g(b+v)\,dv=1/p$, by the Laplace representation of $g$ with density $(s+2)(s+3)/6$. We have $147/8<\log X_0$ and $g(t)\le1/t+0.86/t^2$ on the integration interval.

## 5. The sieve on prime inputs

For $j=3,7$ take the sieving primes $\ell>7$, $\ell\equiv1\bmod j$. Use squarefree indices, and take

$$
 h_\ell=\frac{j-1}{\ell-1},\qquad
 f(\ell)=\frac{j-1}{\ell-j},\qquad
 G_j(z)=\sum_{k\le z}f(k),\qquad
 C_j(z)=\sum_{k\le z}f(k)\prod_{\ell\mid k}(1+2(\ell-1)/j).
$$

A star on a sum means that $E$ is omitted as a sieving prime. At $\ell$ the forbidden residues are the elements of order $j$ in the unit group. The fraction $h_\ell$ here is relative to units. Use the majorant of Section 3 on this support with the corresponding indicator $I_k$.

The principal character coefficient of $I_k$ on modulus $k$ is $h_k$. At $\ell$ the sum of a character over the forbidden residues is $j-1$ if it is trivial on the subgroup of order $j$, and $-1$ otherwise. The first event occurs for $1/j$ of the characters. Thus the sum of absolute Fourier coefficients is $\eta^{\omega(k)}$ for $\eta=2(j-1)/j$. By the formula for $\lambda$,

$$
 \sum_{k\le z}^{*} |\lambda_k|\eta^{\omega(k)}
      = C_j^*(z)/G_j^*(z)\le z . \tag{7}
$$

For equality interchange the divisor sums and use $\prod_{\ell\mid k}(1+\eta/h_\ell)$. The inequality uses $1+2(\ell-1)/j\le\ell$.

Multiply the expanded square by the class indicator modulo 42, $\Lambda(n)V(n/X)$, and sum over integers. Extra prime powers and extra primes have nonnegative contribution before expansion. The modulus in each term is $42[k,l]\le42z^2$. By (2), (5), (7), and $\omega([k,l])\le\omega(k)+\omega(l)$, we obtain for $t\ge\log X_0$

$$
 P_j(t)\le \frac{a_j}{G_j^*(z)}
 +1.7 b_j(4+2\log z)e^{-t/2}
      (C_j^*(z)/G_j^*(z))^2+\mathcal E(t,z). \tag{8}
$$

Here $\log42<4$. A prime of $T_j$ lost to the sieve must have $\ell\mid \Phi_j(p)$ for some sieving prime $\ell\le z$ other than $E$. Such a prime $\ell$ receives at most six copies in the whole graph. Since $V\le1.5$, we may use

$$
 \mathcal E(t,z)=
 \begin{cases}0&z\le10^5,\\9tz e^{-t}&z>10^5.\end{cases}
$$

This uses actual multiplicities in $\sigma(N)$, without excluding all the primes of $N$ from the sieving set. Omitting just $E$ gives $1/G_j^*(z)\le1.0001/G_j(z)$ since the terms containing $E$ in the unrestricted sum are bounded by $f(E)G_j^*(z)$ when $E$ is eligible. For $z\le10^5$ the sums are unchanged.

## 6. A lower bound for the denominator

For the unrestricted support of each $j$ write

$$
 M(v)=\sum_{\ell\le e^v}\frac{(j-1)\log\ell}{\ell-1},
 \qquad F(u)=G_j(e^u),\qquad I(u)=\int_0^u F(v)\,dv .
$$

We show $M(v)\ge v-4.4$ for $v\ge0$. Up to $t_0=\log X_0$ the direct verification gives even $M(v)\ge v-4$. For larger $v$ integrate

$$
 (j-1)e^{-t}\sum_{n\equiv1\bmod j,\ (n,42)=1} \Lambda(n)V(ne^{-t})
$$

from $t_0$ to $v$. The scaled indicator has principal coefficient one and character coefficient sum in absolute value $j-1$. Thus (5) gives a lower bound $v-t_0-0.008$, since $2\cdot1.7\cdot6\log(42)/10^4<0.008$.

Each term at $n$ contributes at most $(j-1)\Lambda(n)/n$, multiplied for $n\le X_0$ by $J(n/X_0)=3(n/X_0)^2-2(n/X_0)^3$. This follows by integrating the kernel to infinity. Prime powers of exponent at least two together cost less than $0.06$. Indeed for a prime $p\le10^4$ sum $\min(3p^{2k}/X_0^2,1)/p^k$ for $k\ge2$, splitting at $p^k=X_0$. The two geometric sums give at most $8/X_0$. For larger primes use $1/(p(p-1))$. Hence the cost is at most

$$
 6\left(\frac{8\cdot10^4\log(10^4)}{X_0}
       +\sum_{n>10^4}\frac{\log n}{n(n-1)}\right)<0.06
$$

by integral comparison. The early prime contribution still available on subtracting the integrated sum from $M(v)$ is at least

$$
       \sum_{\ell\le X_0} \frac{(j-1)\log\ell}{\ell}
                    (1-J(\ell/X_0))>14.15
$$

by direct verification. Since $t_0<18.422$ these estimates give the claim.

Now $uF(u)-I(u)=\sum_{k\le e^u}f(k)\log k$. Expand $\log k$ over the prime factors. Writing $F_{\neg\ell}$ for the sum excluding $\ell$, we have $f(\ell) F_{\neg\ell}(s)\ge h_\ell F(s)$ since $F(s)\le(1+f(\ell))F_{\neg\ell}(s)$. Thus

$$
 uF(u)-I(u)\ge\sum_{k\le e^u} f(k) M(u-\log k)\ge I(u)-4.4F(u).
$$

It follows that $I(u)/(u+4.4)^2$ is nondecreasing by differentiation almost everywhere and absolute continuity on compact intervals. The verifier gives $I(11.5)>21.90$ for $j=3$ and $I(11.5)>20.15$ for $j=7$. Hence

$$
       F(u)\ge c_j(u+4.4)\quad(u\ge11.5),\qquad
                c_3=0.170,\quad c_7=0.158. \tag{9}
$$

## 7. The integral and the contradiction

For $147/8\le t<80$, use intervals of length $1/8$ with left endpoints $a/8$, $147\le a<640$. The verifier uses a finite list of $z\le\min(10^5,e^{a/32})$ and evaluates the bound (8) at the left endpoint, where both that bound and the kernel bound are largest for each fixed $z$. Below $\log X_0$ the integrand vanishes, so the same positive estimate there is harmless. Taking the smallest upper estimate per interval gives the following bounds.

| $j$ | Integral through 80, upper bound | Bound used |
|---|---:|---:|
| 3 | 0.064600 | 0.066 |
| 7 | 0.305010 | 0.307 |

For $t\ge80$ use $u=\log z=7t/32-4$. By (7)–(9),

$$
 \sum_j P_j(t)\le
 \frac{1.0001\cdot32}{7t}\left(\frac{1}{12c_3}+\frac{5}{12c_7}\right)
 +1.7\cdot\frac83(4+2u)e^{-t/16-8}+18t e^{u-t}
 <\frac{14.5}{t}.
$$

After multiplication by $t$ the first term is below $14.30$, the other two terms decrease and sum to less than $0.026$ at 80. Thus the combined tail integral is at most $14.5(1/80+0.43/80^2)<0.183$.

Combining both ranges with the finite prime sum yields

$$
                \sum_{p\in T_3\cup T_7}1/p
                 <0.058+0.066+0.307+0.183=0.614 .
$$

Since $\log(S_{a_p}(p)/p^{a_p})<1/p+1/(p(p-1))$ and the remainders over integers greater than $10^5$ sum to $10^{-5}$, we have

$$
             0.69314<\log2<0.614+2\cdot10^{-5}+\sum_{p\in U}1/p .
$$

This proves Theorem 2. The component bound follows from $E^\alpha>S_\alpha(E)/2\ge\prod_{p\in U}p^2$. Equation (4) proves Theorem 1. $\square$

## 8. Removing the least-prime threshold from the growth result

There is a further sieve available even for $1000<Y\le10^5$. Keep (H) and assume only $E>10^5$ in addition to the original exponent restriction. We claim

$$
                   \sum_{p\in U}1/p>0.003 . \tag{10}
$$

In the finite prime sum, first cross out roots at all sieving primes through 1,000. Next examine primes $1000<\ell\le10^5$ in increasing order. Skip $\ell$ if it can still belong to $T_3$ or $T_7$ according to its class and the exclusions already made for that class. Otherwise cross out the corresponding roots modulo $\ell$ in the two sieves. This is valid by induction. A prime receiving a copy from an ordinary row must itself be in $T_3$ or $T_7$ or be $E$. It cannot be a member of $U$ even if it divides $N$. The Euler prime is outside this range. At each step it is therefore safe to exclude a factor $\ell$ which fails both class tests. The resulting bounds from 1,001 to $X_0$ are $220101827434/10^{13}$ and $1100708555836/10^{13}$, together less than $0.133$.

In the integral argument all sieving primes other than $E$ are still subject to the six-copy bound. For $147/8\le t<80$ the verifier in Section 7 restricts the choices to $z\le e^{t/4}$ throughout each integration interval. We now add the exceptional term in (8) even when $z\le10^5$. Its total cost in both integrals is below

$$
 18\cdot1.05\int_{147/8}^\infty e^{-3t/4}\,dt <0.00003 .
$$

The denominator proof is unchanged and above 80 the allowance for exceptional hits was already included. The bound for the reciprocal sum on $T_3\cup T_7$ is now $0.133+0.066+0.307+0.183+0.00003$. Adding $1/E<0.00001$ and a logarithmic remainder below or equal to $0.001$ gives (10) by $\log2>0.69314$.

**Corollary 3.** Assume (H). For $P$ the largest prime we have

$$
         \log P<3000\,W/m .
$$

If $Y>10^5$ then $\log P<290\,W/m$. In particular every fixed bound on the weight ratio permits only finitely many solutions for these exponents.

**Proof.** Put $K=E^{m/w_E}$. By the maximum at $E$ we have $P\le K^{W/m}$. It suffices to bound $\log K$. The case $E\le10^5$ is immediate, so suppose $E>10^5$.

Keep the more precise values in the verifier and the estimate $14.5(1/80+0.43/80^2)<0.18223$ from Section 7. The upper bounds for the early sums are $0.13210$ and, for $Y>10^5$, $0.05746$. Consequently the reciprocal sums on $U$ are greater than

$$
 \begin{aligned}
 &0.69314-(0.13210+0.06460+0.30501+0.18223+0.00104)=0.00816,\\
 &0.69314-(0.05746+0.06460+0.30501+0.18223+0.00002)=0.08382
                       \quad(Y>10^5).
 \end{aligned}
$$

Each $p\in U$ is $2\bmod3$ and outside $1\bmod7$. For either exponent this is a set of five reduced classes modulo 42 with fraction $5/12$ and absolute character coefficient sum $5/3$. Apply (8) to these classes with the A and B polynomials separately, limiting both sums to $p\ge e^T$ for any $T\ge80$. The same column bound applies and the contribution below $t=T$ is zero. For $u=7t/32-4$ and $t\ge T$ the combined bound for the two smoothed sums is

$$
 \frac{1.0001\cdot32}{7t}\frac5{12}
    \left(\frac1{c_3}+\frac1{c_7}\right)
 +1.7\cdot\frac{10}3(4+2u)e^{-t/16-8}+18t e^{u-t}
 <\frac{24}{t}.
$$

The three terms after multiplication by $t$ sum to less than $23.30$ at 80 and are nonincreasing thereafter. Applying the reciprocal integral gives

$$
               \sum_{p\in U,\ p\ge e^T}1/p
                     \le24(1/T+0.43/T^2).
$$

This is less than $0.00816$ at $T=2999$ and less than $0.08382$ at $T=289$. In the respective cases some $p\in U$ is below $e^T$. But (1) gives $p>K/\sqrt2$ since $M_{Ep}=a_p\ge2$. This proves both inequalities. For bounded $P$ the ordinary rows also bound $\alpha$ by summing their valuations at $E$, proving the finiteness assertion. $\square$

## 9. Reproduction details

Run the [standalone verifier](source/Span-source/verify.mjs) with a current Node runtime. The earlier exclusion of primes through 1,000 is a separate input with its [own verifier](source/Lengths37-source/verify.mjs). No numerical evaluation of zeros is required.

* The indicator array stores odd integers by half-index. Its first bit is the composite flag from Eratosthenes. The next two bits mark the forbidden roots for the two polynomials separately. The construction of a nonidentity root raises a trial base to $(\ell-1)/j$ until the result differs from 1. Its $j-1$ nontrivial powers are exactly the forbidden residues.
* For each of the two finite sieves, the reciprocal sum through $X_0$ adds $\lfloor10^{13}/p\rfloor+1$ using binary64 division and truncation. This is an upper bound even if division rounds up to the next integer. The quotient is below $10^{10}$ even in the sieve starting at 1,001, and rounding cannot land below the integer floor since that floor is representable. The integers accumulated are exact.
* The exponential grid brackets $\exp(i/256)$ using scale $10^{24}$, with downward and upward integer division. For one step it uses the degree-ten series and twice the next term for the tail. For indices through 4,800 it checks equality of the two integer floors. In each log interval $[j/256,(j+1)/256]$ used for progression counts, the program lower bounds $\log\ell$ by $j/256$ and upper bounds $\ell$ by the last integer allowed in the interval. The early prime lower bound also uses this upper endpoint for the increasing function $J$. Before each interval it checks the previous sum against the right logarithmic endpoint minus four.
* The squarefree sieve multiplies in one prime at a time with decreasing indices. It rounds the summands of $G$ down and those of $C$ up. The nonzero lower entries are checked to stay positive. The same grid gives upper bounds on $\log k$ in the direct sum $\sum f(k)(11.5-\log k)_+$ for $I(11.5)$. For the finite integral the upper estimate for $g$ times the interval length is $(100a+688)/(100a^2)$ at $t=a/8$. The division for $e^{-t/2}$ uses the lower exponential grid at index $16a$. Taking only some of the available sieve bounds can only weaken the estimate.

The two finite sieves use the same array. The weaker exclusions for Section 8 are performed first, then all excluded roots through $10^5$ are marked for the stronger least-prime input of Section 4. The first bit remains the composite flag throughout.

The arguments are conditional on (H) where indicated and use the smoothed estimate from [S]. There is no claim of independent verification of (H), proof-assistant verification of these arguments, or peer review. The estimates allow unbounded weight ratios, and do not exclude general odd perfect numbers.
