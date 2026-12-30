# A finite zero calculation and the weight ratio in an odd perfect number

**Jacob Sussman** · AI-assisted proof draft for review · [Standalone verifier](source/Finite-source/verify.mjs)

Let $N$ be odd with $\sigma(N)=2N$, and put $a_p=v_p(N)$ for primes $p\mid N$. Write $E$ for the unique prime with odd exponent $\alpha$. The other primes are called ordinary. Let $P$ and $Y$ be the largest and smallest prime divisors. Use the primitive positive integer weights of [the prime divisor graph](Weights.md),

$$
       \sum_{q\mid N}v_q(\sigma(p^{a_p}))w_q=a_p w_p,\qquad
       W=\max_p w_p,\quad m=\min_p w_p .
$$

**Theorem 1.** If all ordinary exponents are 2 or 6, then

$$
                  W\ge2m,\qquad \log P<2900\,W/m .
$$

Consequently only finitely many such numbers are possible under any fixed upper bound on $W/m$. The odd exponent is unrestricted. This gives a route to [the weight ratio obstruction](Span.md) using Platt's verified finite range of zeros. No hypothesis about zeros outside the verified range is needed.

A broader version uses a mild bound on the total exponents at the small primes. In the next statement the cutoff in this condition is on the prime itself, independent of the size of $N$.

**Theorem 2.** Suppose $Y>1000$, every ordinary length $a_p+1$ is divisible by 3 or 7, and

$$
    \sum_{\ell\mid N,\ \ell\ne E,\ \ell\le z}a_\ell
       \le 10^6 z^{3/2}\qquad(z\ge e^{34}). \tag{1}
$$

Then the ordinary primes $p$ with $p\equiv2\bmod3$ and $p\not\equiv1\bmod7$ have reciprocal sum exceeding 0.0099. At least one is below $e^{2899}$. If every ordinary length has all its prime factors in $\{3,7\}$, then $\log P<2900\,W/m$, with finiteness under any fixed upper bound on the ratio.

For the exponents of Theorem 1 we have $Y>1000$ by [the finite least-prime computation](Lengths37.md) and (1) is automatic. To prove the results, we reduce the contribution from the other ordinary primes in three ranges. A finite sieve handles primes below 12 billion. Next we use a smoothed explicit formula, activating congruence restrictions at different points of the integral. The infinite tail uses the large sieve on integers and explicit bounds for primes modulo 3 and 7.

## 1. Separating the primes

Assign ordinary primes to type 3 if $3\mid a_p+1$, otherwise to type 7. Thus $\Phi_j(p)=1+p+\cdots+p^{j-1}$ divides $\sigma(p^{a_p})$ at type $j$. In particular $p\not\equiv1\bmod j$, since $j\nmid N$. All prime factors of $\Phi_j(p)$ are 1 modulo $j$ by their orders.

Partition the ordinary primes as follows. The last column gives the number of possible reduced classes modulo 42.

| Set | Type | Modulo 3 | Modulo 7 | Classes |
|---|---|---:|---|---:|
| $T_3$ | 3 | 2 | 1 | 1 |
| $T_7$ | 7 | 1 | other than 1 | 5 |
| $U$ | 3 | 2 | 3, 5, 6 | 3 |
| $U$ | 7 | 2 | other than 1 | 5 |

For type 3 in $U$, residues 2 and 4 modulo 7 are excluded by $7\nmid\Phi_3(p)$. Unlike the notation in [the Euler supply estimate](Supply.md), the sets here include the full range of prime sizes. The Euler prime satisfies $E\equiv1\bmod12$ by Euler's congruence and $3\nmid E+1$. Its odd half $(E+1)/2$ divides $N$, so $E\ge2Y-1$ and $E>2000$.

## 2. The finite ranges

Set $X_0=10^8$, $X_1=12\,000\,000\,000$. The entries are upper numerators for reciprocal sums in units of $10^{-13}$.

| Range and condition | $T_3$ | $T_7$ |
|---|---:|---:|
| Below $X_0$, $Y>1000$ | 126552627499 | 688169689640 |
| Below $X_0$, $Y>10^5$ | 61521307945 | 318987878627 |
| $[X_0,X_1)$, $Y>1000$ | 34868706114 | 184214952205 |

The general total is below 0.1035. With $Y>10^5$ it is below $0.03806+0.02191$.

The verifier performs the following operations. An exclusion is made only when justified by previous exclusions or an arithmetic necessity.

* Build a table of primes below $X_0$. Start with the lower bound on $Y$ and the tests $p\not\equiv1\bmod j$ at each type. In the stronger run also exclude type 3 at 2 and 4 modulo 7.
* In up to five increasing passes through primes $11\le\ell\le90\,000\,000$ which are 1 modulo 3 or 7, check whether either ordinary type remains possible. If neither remains, still allow the prime when it is 1 modulo 12, exceeds twice the lower cutoff for $Y$ and every prime factor of its odd half $(\ell+1)/2$ has a possible ordinary type. This permits every actual Euler prime. Factor the half by the table and trial division.
* Mark every such $\ell$ failing all possibilities as absent. For $j=3,7$ with $j\mid\ell-1$ remove type $j$ from the nonidentity $j$th roots modulo $\ell$. These roots are obtained as the nonidentity powers of a base raised to $(\ell-1)/j$, trying successive bases until the result is different from 1. Count the surviving primes in the indicated classes below $X_0$.
* For the upper interval use the general run. Sieve $42k+29$ at type 3 and $6k+1$ with $7\nmid k$ at type 7. Remove multiples of primes through $10^7$ and apply the root tests for absent primes through $10^7$. Use blocks of $2^{22}$ indices, carrying the next index forward for each progression.

The modular products are exact integers below $2^{53}$. For each survivor the verifier adds $\lfloor10^{13}/p\rfloor+1$. This rounds up even with binary64 division, since rounding cannot land below the representable integer floor. The sums are below $2^{53}$.

## 3. A smoothed estimate with a finite verification of zeros

Let $K$ be the probability density of the sum of ten independent uniform variables on $[-1/25,1/25]$. Its support is $[-0.4,0.4]$ and its bilateral Laplace transform is

$$
 H(z)=\left(\frac{\sinh(z/25)}{z/25}\right)^{10}.
$$

Set $b=76.3$ and $J_{a,b}(u)=\int_a^b K(u-t)\,dt/t$. For $22.9\le a\le34$ and a Dirichlet character of modulus $1\le Q\le400000$ we use

$$
 \left|\sum_{n\ge1}\frac{\Lambda(n)\chi(n)}n J_{a,b}(\log n)
              -[\chi\text{ principal}]\log(b/a)\right|
 \le 3(\log Q+2)\frac{e^{-a/2}}a+2\cdot10^{-8}. \tag{2}
$$

**Proof.** Let $\chi^*$ be the inducing primitive character, of conductor $d$, using zeta in the principal case. The Mellin kernel for $J_{a,b}(\log x)/x$ is

$$
        F(s)=H(s-1)\int_a^b e^{(s-1)t}\frac{dt}t .
$$

Moving the integral of $-(L'/L)(s,\chi^*)F(s)$ from real part 2 to $-1/2$ gives the pole term at 1, minus the nontrivial zero sum, a possible term at zero, and the new vertical integral. We give details for the zero bound because the argument needs the critical line only up to a finite height.

For the zeros $\rho=\beta+i\gamma$ with multiplicities, the real part of the completed logarithmic derivative at 3 gives

$$
   \sum_\rho\frac{3-\beta}{(3-\beta)^2+\gamma^2}
   \le(\log Q+2)/2. \tag{3}
$$

Indeed the Hadamard formula gives the sum as
$\delta(1/3+1/2)+\frac12\log(d/\pi)+\frac12\psi((3+\epsilon)/2)+\Re(L'/L)(3,\chi^*)$, where $\epsilon$ is parity and $\delta=[d=1]$. Use $\psi(2)<0.45$ and $|(L'/L)(3)|<0.18$. The real constant in the logarithmic derivative cancels by reflection of zeros across the critical line and the functional equation. This uses the symmetry $\rho\mapsto1-\overline{\rho}$ and does not require the zeros themselves to be fixed by reflection. See the completion and contour details in [the earlier analytic estimate](Sixth.pdf), pages 4–6. In particular the corresponding bound at $2+iv$ gives $\sum_\rho(1+(\gamma-v)^2)^{-1}\ll\log(d(2+|v|))$ from Stirling's formula. Choosing horizontal segments at distance $\gg1/\log(d(2+|v|))$ from all nearby ordinates and subtracting the logarithmic derivatives at $2+iv$ and $\sigma+iv$ gives the usual $O(\log^2(d(2+|v|)))$ bound there. The transform decays at least as $|v|^{-10}$.

By [Platt, Theorem 7.1](https://arxiv.org/abs/1305.3087), all these zeros through height 250 have $\beta=1/2$ since $10^8/d\ge250$. For this part use

$$
 |H(-1/2+i\gamma)|\,\frac{6.25+\gamma^2}{2.5\sqrt{0.25+\gamma^2}}\le5.1. \tag{4}
$$

For $|\gamma|\le10$ bound the first factor by $(\sinh(0.02)/0.02)^{10}$ and maximize the second at an endpoint. For $10\le|\gamma|\le40$, set $x=|\gamma|/25$. Since $\sin x/x\le1-0.14x^2$ by the alternating series and $\sinh^2(0.02)<0.00041$,

$$
 |H(-1/2+i\gamma)|\le
 ((1-0.14x^2)^2+0.00041/x^2)^5\le e^{-1.2x^2}.
$$

Indeed $(1-0.14x^2)^2\le e^{-0.28x^2}$ and $e^{-0.24x^2}-e^{-0.28x^2}\ge0.04 x^2 e^{-0.28(1.6)^2}>0.00041/x^2$ on $[0.4,1.6]$. The second factor in (4) is at most $10.625x$ on this range. For $|\gamma|\ge40$ use $1.01(25/|\gamma|)^{10}$ for the first factor. In this last bound any $0\le\beta\le1$ works in place of $1/2$ by the bound $\cosh(1/25)^{10}<1.01$.

Integration by parts gives, on the line $\beta=1/2$,

$$
 \left|\int_a^b e^{(\rho-1)t}\frac{dt}t\right|
 \le\frac{(1+2/a)e^{-a/2}/a+e^{-b/2}/b}{|\rho-1|}.
$$

Equations (3) and (4) therefore bound the low zeros by the first term of (2). For the other zeros integration by parts gives $2/(a|\gamma|)$. Their contribution is bounded using (3) by

$$
 \frac{\log Q+2}{2}\sup_{v\ge250}
 \frac{2}{av}\,1.01(25/v)^{10}\frac{9+v^2}{2}
   < 9\cdot10^{-9}.
$$

At zero the trivial-zero contribution is at most $1.01e^{-a}/a$. On $s=-1/2+iv$ the functional equation and the digamma series give $|L'/L|\le\log d+14+3\log(1+|v|)$ as on page 6 of the earlier estimate. Since $|H(s-1)|\le1.02\min(1,(25/|v|)^{10})$, the shifted integral is at most $50e^{-3a/2}$, using $\int_a^b e^{-3t/2}\,dt/t\le2e^{-3a/2}/(3a)$ and splitting at 25. Returning to the imprimitive character costs at most $2e^{-a+0.4}\log Q/a$ by summing the omitted prime powers from $e^{a-0.4}$ upwards and using $J_{a,b}\le1/a$. All of these terms together with the high zeros fit inside $2\cdot10^{-8}$. This proves (2). $\square$

## 4. Applying the finite zero estimate

Write $X=e^{76}$. For $23.2\le u\le76$ we have

$$
        J_{22.9,76.3}(u)
    \ge\frac{1-2(1.25)^{10}/10!}{u}>\frac{0.99999}{u}. \tag{5}
$$

Indeed restrict to $|u-t|\le0.3$ and pair symmetric terms by convexity of $1/t$. The omitted probability is bounded by two simplex volumes, scaling each uniform variable to $[0,1]$. We have $\log X_1>23.2$.

For type $j$ let $B$ be the required class indicator modulo 21, with main coefficient $1/12,5/12$ and sum of absolute Fourier coefficients $1,5/3$ respectively, by character orthogonality. For each prime $\ell>7$ with $\ell\equiv1\bmod j$ in the selected list let $I_\ell$ indicate residues of order $j$ modulo $\ell$. Its corresponding coefficients are $(j-1)/(\ell-1)$ and $2(j-1)/j$, by summing a character over the subgroup and removing the identity.

Activate these primes in increasing order at the following times. The entries are ten times the activation times for all eligible primes through the upper limit.

| Type | Upper limit | Times multiplied by 10 |
|---|---:|---|
| 3 | 241 | 229, 229, 229, 229, 230, 240, 250, 250, 260, 270, 270, 280, 280, 290, 290, 300, 300, 310, 310, 320, 330, 330, 340, 340 |
| 7 | 547 | 229, 229, 229, 229, 229, 230, 240, 250, 260, 270, 270, 280, 290, 310, 320 |

At time $t$ with active set $S$ use the nonnegative majorant

$$
 B\left(1-\sum_{\ell\in S} I_\ell+
       \sum_{r,\ell\in S,\ r<\ell}I_r I_\ell\right).
$$

All primes of $T_j$ avoid the indicated order classes because the moduli being sieved out are below $Y$. To stay within the verified conductor range enlarge only positive terms. If $21r\ell>400000$, replace $B$ in this pair by the condition $1\bmod7$ for type 3. For type 7 keep just $1\bmod3$ if $3r\ell\le400000$, and otherwise drop the class condition altogether. The new main coefficients of the class tests alone are $1/6,1/2,1$, respectively, with absolute coefficient sum one. The verifier checks all final moduli.

Multiply by $\Lambda(n)K(\log n-t)/n$ and integrate with $dt/t$ over $[22.9,76.3]$. The constant term uses the whole interval. Each new single and its pairs use (2) from the activation of the later prime. The Chinese remainder theorem multiplies the coefficient bounds. Since the majorant is nonnegative at all integers and at least one on $T_j$, the integral bounds $0.99999$ times the desired reciprocal sum on $[X_1,X]$ by (5). The verifier gives the following upper bounds.

| Type | Principal term | Total error |
|---|---:|---:|
| 3 | 0.052852112 | 0.000881708 |
| 7 | 0.256195461 | 0.002556647 |

Hence the two reciprocal sums together on this interval are less than **0.31250**.

## 5. An integer sieve denominator

Here the forbidden fractions are relative to all residues, including zero. For $j=3,7$ put

$$
 \nu(\ell)=1+(j-1)[\ell\equiv1\bmod j],\qquad
 f(\ell)=\nu(\ell)/(\ell-\nu(\ell))
$$

on primes coprime to 42. Use multiplicative extension on squarefree numbers supported there, including 1. Write

$$
 F(t)=\sum_{k\le e^t} f(k),\qquad I(t)=\int_0^t F(u)\,du,\qquad
 M(t)=\sum_{\ell\le e^t}\frac{\nu(\ell)\log\ell}{\ell}.
$$

We need the following estimates with $(B,C)=(5.29,16.36)$ for type 3 and $(5.57,18.51)$ for type 7.

$$
    F(t)\ge\frac{(t+B)^2}{2C}
          \min\left(1,\left(\frac{60+B}{t+B}\right)^{0.004}\right)
                      \quad(t\ge32). \tag{6}
$$

First, for $v\ge16$,

$$
            M(v)-M(16)\ge1.996(v-16)-0.025. \tag{7}
$$

Use the Chebyshev functions $\Theta(x)=\theta(x)+(j-1)\theta(x;j,1)$. [Ramaré and Rumely, Theorems 1, 2 and Table 1](https://ramare-olivier.github.io/Maths/rumely.pdf) give $|\Theta(x)-2x|\le14.504\sqrt x$ through $10^{10}$ and at most $0.0035x$ thereafter. For the second bound the entries at moduli 1, 3, 7 are $0.000213,0.002238,0.003248$, respectively. Apply partial summation with weight $1/x$ starting at $e^{16}$. The two endpoint errors and the integral of $14.504e^{-u/2}$ together cost at most $4\cdot14.504 e^{-8}<0.020$, apart from the linear allowance in (7).

A finite grid check gives $2v-M(v)\le B-0.025$ for $0\le v\le16$. Therefore $M(v)\ge1.996v-B$ everywhere. Expanding $\log k$ in $tF(t)-I(t)$ over its prime factors gives

$$
 tF(t)\ge I(t)+\sum_{\ell\le e^t}\frac{\nu(\ell)\log\ell}{\ell} F(t-\log\ell).
$$

Indeed the version of $F$ excluding $\ell$ is at least $F/(1+f(\ell))$. Using the full lower bound for $M$ after interchanging sums gives $(t+B)F(t)\ge2.996 I(t)$. Using instead (7) on the part above $e^{16}$ gives a useful positive recurrence for $t\ge16+1/64$,

$$
 tF(t)\ge I(t)+
    \sum_{\ell\le e^{16}}\frac{\nu(\ell)\log\ell}{\ell}F(t-\log\ell)
       +1.996 I(t-16-1/64). \tag{8}
$$

Here $I$ is zero on negative arguments. This follows because the cumulative contribution from larger primes up to $e^v$ is at least $1.996(v-16-1/64)_+$. All terms in the recurrence admit downward rounding.

The verifier starts from the actual squarefree sums through $e^{16}$ and uses (8) with mesh $1/64$. It checks (6) throughout $[32,60]$ by using a lower bound for $F$ at the left endpoint and the right endpoint in the polynomial. It also gives

| Type | Upper bound for $2v-M(v)$ through 16 | Lower bound for $I(60)$ |
|---|---:|---:|
| 3 | 5.25511 | 2841.70 |
| 7 | 5.53979 | 2544.16 |

In both cases $2C\cdot2.996 I(60)\ge(60+B)^3$. The ratio $I(t)/(t+B)^{2.996}$ is nondecreasing by the full inequality, proving (6) above 60.

## 6. From the denominator to the prime tail

Fix a starting point $X=e^T$ with $T\ge76$. For $x\ge X$ set $z=\sqrt{x/1680}$, so $z>e^{34}$. On a fixed class modulo 42 of one type, count the actual primes in $[X,x]$. Remove inputs at most $z$. Also remove those for which the mandatory factor $\Phi_j(p)$ has a prime factor $\ell\le z$ other than $E$. Over any collection of disjoint assigned classes the total number removed is at most

$$
                  z+10^6 z^{3/2} \tag{9}
$$

by (1), since every hit uses a copy of $\ell$. Treat the Euler exception by dropping $E$ altogether as a sieve modulus. All remaining inputs avoid the $\nu(\ell)$ classes modulo every sieving prime $\ell\le z$ other than $E$. In the progression $42k+r$ the same number are forbidden since the step is invertible.

Apply [Fletcher, Nielsen and Ochem, Proposition 1](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf). The count remaining per class is at most

$$
         1+\frac{(x-X)/42+z^2}{F^*(\log z)}
          \le1+1.004\,\frac{(x-X)/42+z^2}{F(\log z)}, \tag{10}
$$

where the star means omitting $E$. The initial 1 pays for rounding the interval length. The last inequality uses $1+f(E)\le1+7/(2000-7)<1.004$.

Integrate the count of primes through $x$ against $dx/x^2$ from $X$ to infinity to get their reciprocal sum. Equation (9) costs, in total,

$$
        \frac{2}{\sqrt{1680 X}}+\frac{4\cdot10^6}{1680^{3/4} X^{1/4}}
                        <0.000086\quad(T\ge76). \tag{11}
$$

For $T=76$ put $h=(T-\log1680)/2+B$. Substitution $v=\log z+B$ and (6) bound the integral of (10) by

$$
 \frac1X+1.004\,\frac{4C}{42}\left(
  \frac{1.025}{h}-\frac{1-1/h}{2h^2}
       +\frac{1.025}{60+B}\frac{0.004}{0.996}\right). \tag{12}
$$

Indeed the integrand after extracting the constant is at most
$(1.025-e^{-2(v-h)})v^{-2}\max(1,(v/(60+B))^{0.004})$.
For the subtracted term use $\int_0^\infty e^{-2u}(h+u)^{-2}\,du\ge(1-1/h)/(2h^2)$ from the tangent at zero. For the positive term integrate the additional power above $60+B$.

The bound in (12) is below 0.040127 for $T_3$ and the five bounds for $T_7$ sum to less than 0.225425. Thus the contribution of (10) is below **0.26556**. Endpoints counted twice between ranges only enlarge upper bounds.

For $T=2899$ use (10) on the classes of $U$. Here $h>60+B$, and the analogous bound per class after dropping the subtracted term is

$$
   \frac1X+1.004\,\frac{4C}{42}\frac{1.025}{0.996h}
                \left(\frac h{60+B}\right)^{0.004}.
$$

Three type 3 classes and five type 7 classes together, including (11) evaluated at this $X$, contribute less than **0.0098**.

## 7. Consequences of the reciprocal bounds

The logarithm of the abundancy at a prime $p$ is less than $1/p+1/(p(p-1))$. The sum of the second terms is at most 0.001, and $1/E<0.0005$. Therefore

$$
 \sum_{p\in U}1/p>
  0.69314-0.0015-0.1035-0.31250-0.26556-0.000086>0.0099 .
$$

By the preceding section some member of $U$ lies below $e^{2899}$. When $Y>10^5$ the corresponding estimate over the whole range improves to

$$
 \sum_{p\in U}1/p>
  0.69314-0.00002-0.03806-0.02191-0.31250-0.26556-0.000086>0.0549 .
 \tag{13}
$$

If all ordinary lengths have only factors 3 and 7, a target in an ordinary output has order dividing one of these lengths. Order one would require the target to divide the length, which is impossible since $Y>1000$. Thus every member of $U$ receives its whole exponent from the Euler row.

Use $K=E^{m/w_E}$. By the maximum principle for [the weights](Weights.md), $\log p\le (w_p/m)\log K$ for every prime of the support. In the Euler row the sum of the resulting nonnegative differences, with multiplicity, is $\log2-\log(\sigma(E^\alpha)/E^\alpha)<\log2$. In particular every $p\in U$ satisfies $p>K/\sqrt2$. Thus $\log K<2900$ and $\log P<2900 W/m$.

For completeness, bounded $P$ yields finiteness even if the individual exponents are not bounded in the hypotheses. If $a_p+1\ge3$, the [primitive divisor theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html) gives a prime of order $a_p+1$ in $\sigma(p^{a_p})$, since $p$ is odd and the exceptions do not apply. Thus $a_p+1<P$. This proves Theorem 2 and the growth assertion of Theorem 1.

## 8. The weight ratio in the square and sixth-power case

Suppose now every ordinary exponent is 2 or 6 and $W<2m$. We use only the arithmetic and finite parts of [the earlier weight ratio argument](Span.md), Sections 1–3. They give $Y>10^5$, and only square bases can supply $E$. These facts use no zero hypothesis. In brief, $(E+1)/2$ must be a single sixth-power base by the weight budget, whence $E\not\equiv1\bmod7$. The finite least-prime argument uses the four outgoing copies at a smallest sixth-power base. Its [verifier](source/Span-source/verify.mjs) covers the single survivor by a second divisor.

Put $d=w_E/m$, so $1\le d<2$ and $E=K^d$. Each square base supplying $E$ is less than $K^2\le E^2$ and lies in one of two classes modulo $6E$, being 5 modulo 6 and a root of $x^2+x+1$ modulo $E$. At most two such bases supply multiple copies by unique lifting to $E^2$. None gives more than three since $(E^2-1)^2+(E^2-1)+1<E^4$.

Use an elementary Selberg upper bound in each progression. At primes $5\le\ell\le70$ exclude the zeros of $x(x^2+x+1)$, allowed as sieve restrictions because $Y>10^5$. Put $\rho(\ell)=1+2[\ell\equiv1\bmod3]$, $f(\ell)=\rho(\ell)/(\ell-\rho(\ell))$ and use multiplicative extension on squarefree indices from these primes. Define

$$
          G=\sum_{k\le70} f(k),\qquad
          C_0=\sum_{k\le70}f(k)\prod_{\ell\mid k}(1+\ell).
$$

The bound per progression is $K^2/(6EG)+(C_0/G)^2$. Indeed the sieve-square identity [Supply, (2)](Supply.md) is elementary. Use it with $h_\ell=\rho(\ell)/\ell$, $\eta_\ell=\rho(\ell)$ and cutoff 70. The counting error on each intersection has absolute value at most the product of the two residue counts, giving the indicated square. This keeps the absolute values of the actual sieve coefficients in the error.

The verifier gives $G>3.47$ and $C_0/G<16.91$. Allowing the four extra copies,

$$
                \alpha\le K^{2-d}/(3\cdot3.47)+576.
$$

The Euler row has weight $\alpha w_E$ and supplies at least two copies of every member of $U$. Thus $|U|\le\alpha d/2$. It also gives $\sum_{p\in U}\log^+(K/p)<(\log2)/2$, so $\sum_{p\in U}(K/p-1)_+<1$ by expanding a product. For $Z=\max(K,10^5)$ we obtain

$$
 \sum_{p\in U}1/p\le\frac{\alpha d/2+1}{Z}
 \le\frac1{6\cdot3.47}+\frac{577}{10^5}<0.05381 .
$$

Here $K>\sqrt{10^5}$ gives $dK^{1-d}\le1$. When $K<10^5$ the initial bound just uses $p>10^5$. This contradicts (13), completing Theorem 1. $\square$

## 9. The number of different weights

An elementary observation for general exponent sets helps distinguish bounds on the number of weights from bounds on their ratio.

**Proposition 3.** If there are $t$ distinct weights and the ordinary exponents are at most $A$, then

$$
      w_E\le A^{t-1},\qquad
      W\le A^{t-1}\max(1,\alpha/A).
$$

**Proof.** Identify vertices of equal weight, retaining all possible arrows between classes. This is a strongly connected graph by [the original connectivity argument](Weights.md). Choose one class as root. From each other class choose an actual row with an arrow decreasing the distance to the root. For each chosen row, group its outgoing multiplicities by the class of their target. The resulting weight equations have the class weights as a positive solution.

Move the root column to the right and write $B$ for the remaining square matrix with the exponents on the diagonal before subtraction of the multiplicities. Divide each row by its exponent. Conjugate by the diagonal of the nonroot weights, multiplying column $j$ by its weight and dividing row $i$ by its weight. This gives $I-Q$ with $Q$ nonnegative and substochastic. Each state has a positive-probability path to the omitted class, so some power has every row sum less than 1. Thus the spectral radius is below 1 and

$$
              0<\det(I-Q)=\exp\left(-\sum_{k\ge1}
                    \operatorname{tr}(Q^k)/k\right)\le1 .
$$

Cramer's rule implies that the root weight divides $\det B$ times every class weight. By primitivity it divides $\det B$, which is at most the product of the chosen row exponents. Rooting first at the Euler class and then at the largest weight proves the bounds. If $t=1$ the sole primitive entry is 1. $\square$

For $\{2,6\}$, bounded $t$ and bounded $\alpha$ therefore imply finiteness by Theorem 1. In an unbounded family with bounded $t$ the Euler exponent would tend to infinity. In that case [the Euler-row estimate](Weights.md) gives $\log_2 E < w_E\le6^{t-1}$ once $\alpha>1$, so the Euler prime would belong to a fixed finite set. These conclusions do not bound the largest weight for fixed $t$ and unbounded $\alpha$.

## 10. Verification notes

The [verifier](source/Finite-source/verify.mjs) uses standard JavaScript integer operations and BigInt. Run it with Node.js. It checks the prime tables in Section 2, the small Selberg sums in Section 8, the numerical application of (2) and the denominator estimates. It does not repeat Platt's computation or that of Ramaré and Rumely.

* The Selberg sums multiply in one prime at a time in descending index order. The scale is $10^{20}$. The denominator terms round down and the weighted terms round up.
* In the activation sum the same scale is used. Reduce a logarithm to $[1,2]$ by powers of 2. The first 30 terms of $2\sum_{k\ge0} u^{2k+1}/(2k+1)$ for $u=(x-1)/(x+1)$ give a lower bound after rounding down. Adding 32 scale units per logarithm covers both rounding and the tail since $0\le u\le1/3$. Negative principal terms use lower bounds on logarithms. A lower Taylor sum bounds $\exp(a/2)$ from below.
* For the denominator computation bracket $\exp(1/4096)$ by its degree-ten series rounded down at scale $10^{26}$ and the same integer plus 20 units. Iterating with directed rounding verifies all integer floors through $\exp(16)$. The prime table uses a mesh of $1/4096$ to round the logarithms down in $M$ and the argument up for the gap test. The upper mesh index for each prime puts its contribution into the corresponding $1/64$ bin for (8). The initial squarefree sums and prime contributions round down at scale $10^{12}$. In these divisions the integer numerators are below $2^{53}$, so a nonintegral quotient cannot round up across an integer boundary. Indeed the gap from the next integer is at least the reciprocal of the divisor, whereas the relative rounding error is at most $2^{-53}$.
* For (8) use left sums for $I$, and round $\log\ell$ upwards in the argument of $F(t-\log\ell)$. The positive recurrence and all subsequent comparison tests use BigInt. Printed floating-point summaries of those exact comparisons are for readability.

The results concern restricted exponent families. The proof does not give a universal upper bound on the weight ratio or establish nonexistence. This draft has not been peer reviewed or verified in a proof assistant.
