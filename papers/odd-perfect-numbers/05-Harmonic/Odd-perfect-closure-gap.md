# A gap around 2 for prime sets closed under the third cyclotomic polynomial

Research note · 20 December 2026 · Computer-assisted proof draft for review

Write $f(p)=p^2+p+1$, $I(m)=\sigma(m)/m$, $H(m)=m/\operatorname{rad}(m)$ and $D(m)=m/\gcd(m,\sigma(m))$. The numerator of $I(m)$ in lowest terms is $U(m)$. All arrows $p\to q$ mean that $q$ is a prime other than 3 dividing $f(p)$. Such $q$ is 1 modulo 3 by the order of $p$ modulo $q$.

## Main conclusions

Let $S$ be a nonempty finite set of primes 1 modulo 3. Call it closed if all arrows starting in $S$ end in $S$. For any positive integer $m$ whose prime divisors are exactly a closed $S$, the proposed unconditional bounds are

$$
7\notin S\implies I(m)<1.954,\qquad 7\in S\implies I(m)>2.18.
$$

There is no restriction on prime exponents or on how many factors of the various $f(p)$ can coincide. No nonempty finite closed set is exhibited. A quantitative version permits primes outside $S$ and gives a denominator bound below.

**Direct odd perfect number consequence.** From every prime $p\mid N$ with $p\equiv1\pmod3$ and $p\le10^6$ in a hypothetical odd perfect $N$, there is an arrow path of length at most 21 inside $N$ to a prime $r$ with $3\nmid v_r(N)+1$. A path of length zero is allowed. This part requires only the finite path checks. In particular, exponents 8, 14 and 20 cannot by themselves stop the argument.

**Conditional consequence for Ore's conjecture.** Suppose $n>1$ is odd and harmonic with $\tau(n)$ a power of 3. If $7\nmid n$, it has a deficient harmonic divisor $m$ with $H(m)>10^{26}D(m)^7$. If $7\mid n$, then $I(n)>2.18$ and $v_7(n)\ge2186$. Thus even the weaker proposed uniform bound $H(m)\le10^{20}D(m)^7$ for odd deficient $m$ with $4\nmid\sigma(m)$ would force the second alternative. Whether nonexistence of odd perfect numbers alone would imply Ore’s conjecture remains unresolved here.

The calculations below are finite certificates used in mathematical arguments. No formal verification, independent review or novelty claim is made. Neither the denominator conjecture nor either existence question is settled.

## 1. Paths, abundance and the 21-step bound

The checker chain.py verifies paths from all 39,231 prime starts 1 modulo 3 up to a million to 7 in at most 15 arrows. It uses the earlier finite paths and replaces the terminal instructions by explicit paths to 7, then measures the complete distances. Primality is proved by a sieve through a million and multiplicative-order certificates using complete factorizations of each candidate minus one. Each arrow is tested by division.

From 7 the supplied tree in reach7.txt has 4,290 distinct vertices including 7, all at most $10^{12}$. The checker uses trial division through the square root, verifies each parent before its child and tests the two integer statements
$$
100\prod_{p\in T}(p+1)>218\prod_{p\in T}p,\qquad
\sum_{p\in T} v_7(f(p))=1559.
$$
Every closed set containing 7 contains $T$. This proves the abundant branch even with all exponents one. The tree is a subset of forced primes. Its construction need not enumerate all arrows.

For the shorter argument put
$$
L=(7,19,127,5419,313,181,139,13),\qquad R=L\cup\{31,79\},
$$
where the list is treated as a set in $R$. Consecutive entries are arrows, as are $5419\to31$ and $181\to79$. The checker proves $13\prod_{p\in R}(p+1)>18\prod_{p\in R}p$.

Call a prime dividing $N$ active if $3\mid v_p(N)+1$. Then $f(p)\mid\sigma(p^{v_p(N)})$ by geometric summation, so every arrow leads to a prime of $N$ since $\sigma(N)=2N$. Follow the certified path to 7 until encountering an inactive prime. If 7 is reached, the first seven entries of $L$ cannot all be active. Otherwise every prime in $R$ divides $N$ and $3^7\mid N$ since the seven separate sums each contain 3. Even the divisor $3^2\prod_{p\in R}p$ is abundant, contradicting monotonicity of $I$ under divisibility. The last possible failure is at 139, six steps after 7. This proves $15+6=21$. From any prime of $N$ at most 1,000 one gets 22 steps, since if active it has an arrow to a prime at most a million ($p\le997$). The result does not exclude the starting prime.

**Without a cutoff.** Start at any prime $p\equiv1\pmod3$ of $N$. If no reachable prime is inactive, the finite reachable set $S$ is closed. It omits 7 by the argument above, so the product of full components on $S$ has abundancy below 1.954 by section 2, without any bound on the exponents of the receiving primes. Also $3^{|S|}\mid N$. This conclusion leaves room for the remaining components to supply the missing abundancy.

## 2. A quantitative version when 7 is absent

For arbitrary finite $S$ of primes 1 modulo 3 let $E$ be the distinct endpoints outside $S$ of arrows from $S$. Suppose all primes of $S\cup E$ exceed $10^6$. Let $\epsilon$ bound $\sum_{r\in E}1/r$. Sections 3–5 establish the following upper bounds.

| $\epsilon$ | Upper bound on $\sum_{p\in S}1/(p-1)$ | Strict upper bound on $I(m)$ for support contained in $S$ |
|---:|---:|---:|
| 0 | 0.66956 | 1.954 |
| 0.010 | 0.68768 | 1.990 |
| 0.012 | 0.69140 | 1.997 |

The last column uses $\log I(m)\le\sum_{p\in S}1/(p-1)$. If $S$ is closed and omits 7 then section 1 ensures the size hypothesis and $E$ is empty. This proves the other half of the gap.

**Application to cancellation.** Suppose $m$ has support exactly $S$ under this size hypothesis and $a_p=v_p(m)\equiv2\pmod3$ on $S$. Assume $1.99\le I(m)<2$. Then $\sum_E1/r>0.01$, giving at least 10,001 distinct outside primes. Every such prime divides $U(m)$ because it divides a full component sum and is absent from $m$. With $h=\sum_{p\in S}v_3(a_p+1)$, lifting the exponent gives $v_3(U(m))=h$. Consequently
$$
D(m)=U(m)/I(m)>3^h\,10^{60006}/2.
$$
For $1.997\le I(m)<2$ replace 10,001 by 12,001 and 60006 by 72006. The extra factor beyond $3^h$ matters here. These absolute bounds do not compare $D$ to unbounded $H$. They require the lower cutoff on outside primes as well as on $S$.

## 3. The basic sieve sum and its ratio at two scales

Use the interval large sieve [1]. For primes $r$ forbid zero and roots of $f$ except at 3 where the allowed residue is 1. The forbidden counts are $\rho(3)=2$, $\rho(r)=3$ for $r\equiv1\pmod3$, and 1 otherwise. Let $g$ be multiplicative on squarefree indices with $g(r)=\rho(r)/(r-\rho(r))$, zero on nonsquarefree indices, $g(1)=1$. Put $G(u)=\sum_{j\le u}g(j)$, $J(v)=\int_0^vG(e^t)dt$, $b=3.283$, $\delta=1.995$, $X=4\cdot10^6$.

The numerical inputs for $t\ge1$ are
$$
B(t)=\sum_{r\le t}\rho(r)\log r/r\ge\delta\log t-b,\qquad
B^+(t)=\sum_{r\le t}g(r)\log r\le2.005\log t+1.
$$
Through $X$, tail.py checks left limits at primes for the first and right values for the second, with extra slack 0.010 and 0.011 respectively at $X$. Beyond $X$ the weighted theta function $\theta(t)+2\theta(t;3,1)+\log3$ differs from $2t$ by at most $0.005t$ by [2]. Through $10^{10}$ use $(2.052818+2\cdot1.798158)/2000+1.1/X<0.005$. Above that use $0.000213+0.004560+1.1/X<0.005$. Partial summation gives an endpoint loss at most 0.010 in either direction, with log slopes $2\pm0.005$. The increment of $B^+-B$ after $X$ is bounded by $\sum_{n>X}50\log n/n^2<0.001$ by integration.

Following the integral approach in [3], expand $\log j$ over prime factors. In the resulting sum $\sum_r g(r)\log r\,G^{(r)}(u/r)$ the superscript excludes multiples of $r$. Since $G/(1+g(r))\le G^{(r)}\le G$, for $v=\log u$ one has
$$
\sum_{j\le u}g(j)B(u/j)\le vG(u)-J(v)\le\sum_{j\le u}g(j)B^+(u/j).
$$
Hence $(v+b)G(e^v)\ge2.995J(v)$ and $(v-1)G(e^v)\le3.005J(v)$. The first gives $J(w)/J(v)\le((w+b)/(v+b))^{2.995}$ for $0<w\le v$ by integrating the logarithmic derivative. Using $J(\log X)\ge646.38$ and $\log X<15.20181$ proves
$$
G(u)\ge0.311(v+b)^\delta\quad (u\ge X).
$$
The code extends this down to 12,032 by checking each interval of length 64 with the smaller $G$ and larger log.

For $0\le w\le v$ and $e^v\ge12032$ we also get
$$
\frac{G(e^w)}{G(e^v)}\le1.004\left(\frac{w+b+4}{v+b}\right)^\delta.
$$
For $w\ge8$ combine the upper inequality for $G(e^w)$ with the lower one for $G(e^v)$ and the ratio of integrals. Use $3.005/2.995<1.004$ and $(w+b)/(w-1)\le(1+4/(w+b))^\delta$ by Bernoulli's inequality, checking the worst case at 8. For $w<8$ use the separate check $G(n)\le0.310(\log n+b+4)^\delta$ through 3,000, at every integer jump.

## 4. Allowing unrestricted repetitions

At $r\in S\cup E$ remove the two forbidden roots and keep zero. Call the new sieve sum $G^*$. For a single such change the loss factor (old sum divided by new sum) is at most $(r-1)/(r-3)\le e^{2.001/r}$. Indeed each sum has the form $C+g(r)C'$ with $0\le C'\le C$ and the new weight is $1/(r-1)$. Thus for changes on $S$ alone one bound is
$$
P_1=\exp\left(2.001\sum_{r\in S,\ r\le u}1/r\right).
$$

Another bound uses the additive decrease, at most $2rG(u/r)/((r-3)(r-1))$ per prime, by using the original unrestricted sum for the other factors. Divide by $G(u)$ and apply section 3. For $r\in S$, $r\le u$, write $z_r=(v-\log r+b+4)/(v+b)$. It lies in $(0,1)$ and $z_r^\delta\le z_r(1+199z_r)/200$ by the tangent line to $z^{0.995}$ at 1. The total relative decrease is at most
$$
L=2.01\sum_{r\in S,\ r\le u}\frac{z_r(1+199z_r)}{200r}.
$$
Use $P=\min(P_1,1/(1-L))$ if $L<1$, and $P=P_1$ otherwise. Finally change the weights for $E$ by the first method. Thus $G(u)/G^*(u)\le Pe^{2.001\epsilon}$. This controls every occurrence of each allowed prime at once.

## 5. Recursion, integration and infinite tail

For $Y=10^{10}$, low.py sieves $p\equiv1\pmod6$ in $(10^6,Y]$ by zero and both roots where present at every prime from 5 to a million. Trial residues suffice since $\sqrt Y<10^6$. There are 28,195,323 survivors. Summing $1/(p-1)$ rounded up individually in units of $10^{-12}$ gives 0.030953035807, below 0.031.

Set $x_0=23.025$, $Y_0=e^{x_0}<Y-1$, $T=e^x\ge Y_0$, $u=e^{-2}\sqrt T$, $v=x/2-2$. Let $P_S(T)$ count members of $S$ in $(Y,T]$. Only primes up to $u$ can hit the zero restriction. All other forbidden residues are avoided by construction. The interval large sieve with level tending to $u$ from above yields
$$
P_S(T)\le u+\frac{AT-Y_0}{G^*(u)}
\le u+\frac{KPe^{2.001\epsilon}(AT-Y_0)}{(x+h_0)^\delta},
$$
where $A=1.018316>1+e^{-4}$, $h_0=2b-4=2.566$, $K=12.8175>2^\delta/0.311$. For $T<Y$ the count is zero and the right side positive. Use the upper bound on the whole quotient before splitting its numerator.

For a finite endpoint $t$ the mass $\sum_{Y<p\le t,\ p\in S}1/p$ equals $P_S(t)/t+\int_{Y_0}^t P_S(T)dT/T^2$. The $u$ terms cost at most $3/(7\cdot99000)<0.000005$. Use grid points 13.810 and $x_0$, with initial cumulative upper bounds 0 and 0.031 for $\sum_{p\in S,p\le e^x}1/p$. This initial allowance also covers primes through $Y$ when bounding the later sums. From $x_0$ on, each right endpoint is 1.01 times the left, rounded up to 0.001. At each interval $[a,c]$ use $v=c/2-2<a$ to bound both loss estimates for the whole interval.

To bound a sum over $r\le e^v$, include all bins through the first grid point strictly above $v$. Evaluate the decreasing kernel at each bin's left endpoint and multiply by the **difference of consecutive cumulative upper bounds**. This bounds the whole weighted sum by summation by parts, because each difference of consecutive kernel values is nonnegative. No individual bin mass is inferred from subtracting upper bounds. Both kernels are nondecreasing with $v$ including the cutoff.

With $C=KAPe^{2.001\epsilon}$ using these upper losses, accumulate positive areas
$$
C\frac{(a+h_0)^{-0.995}-(c+h_0)^{-0.995}}{0.995}
$$
starting at 0.031. After reaching $x_0+3$, subtract 0.016 once from the accumulated quantity. In fact the negative integral over those first three log units has magnitude at least
$$
K\int_0^3\frac{e^{-s}}{(x_0+h_0+s)^\delta}\,ds
\ge\frac{K}{d^2}(0.95-2/d)>0.016,\qquad d=x_0+h_0,
$$
using $e^3>20$ and the tangent bound for $(d+s)^{-2}$. For each cumulative upper bound add $C/(c+h_0)^\delta$ and 0.000005 temporarily, and take the maximum with the preceding bound. Endpoint terms never enter the accumulated integral.

The 842 intervals end at $x_*=100390.737$. Beyond this use the first possible prime crossing 0.70 in the cumulative reciprocal sum. Until and including that prime, $u<T$ ensures that the loss uses only earlier primes, so $C_*=KAe^{2.001(0.70+\epsilon)}$ suffices. Bound all remaining area and the endpoint by
$$
C_* (x_*+h_0)^{-0.995}/0.995.
$$
Indeed the integral from any prospective crossing to infinity dominates its endpoint term. The resulting upper bound is below 0.70 for every row, excluding such a crossing. Finally $\sum_{p\in S}(1/(p-1)-1/p)\le10^{-6}$ by telescoping. Including this allowance gives the table in section 2.

## 6. Odd harmonic numbers whose divisor count is a power of three

Let $n>1$ be odd and harmonic, so $U(n)\mid\tau(n)$ by reducing $n\tau(n)/\sigma(n)$. If $\tau(n)$ is a power of 3, write $a_p=3^{e_p}-1$ with $e_p\ge1$. Every non-3 prime in $\sigma(p^{a_p})$ belongs to $n$ and is 1 modulo 3. Its order divides $3^{e_p}$ and order one would force it to divide $3^{e_p}$. Thus the set $S$ of primes 1 modulo 3 dividing $n$ is nonempty and closed. The full component product $m$ on $S$ is itself harmonic. Indeed every non-3 factor of $\sigma(m)$ divides $m$ to sufficient multiplicity, while $v_3(\sigma(m))=h=\sum_{p\in S}e_p$ and $3\nmid m$. Hence $U(m)=3^h=\tau(m)$.

If 7 occurs then $v_7(n)\ge1559$ by section 1 and $U(n)\mid\tau(n)$. The next allowed exponent is $3^7-1=2186$. If 7 is absent then $I(m)<1.954$ and $D(m)<3^h$. Thus
$$
\frac{H(m)}{D(m)^7}>\prod_{p\in S}\frac{p^{3^{e_p}-2}}{3^{7e_p}}.
$$
Each factor exceeds one and increases with $e_p$. A single $e_p\ge2$ gives a factor exceeding $10^{42}/3^{14}>10^{35}$. If all $e_p=1$, take $P=\max S$. No $p<P$ in $S$ gives $P^2\mid f(p)$ since $f(p)<P^2$. Two distinct such suppliers would imply $P\mid p+r+1$ by subtraction. The sum is a multiple of 3 smaller than $3P$, impossible. Also $P\nmid f(P)$. Thus $P\mid D(m)$, giving $3^h>P>10^6$ and $h\ge13$. The product then exceeds $(10^6/3^7)^{13}>10^{26}$. Since $m$ is an odd square its divisor sum is odd. This supplies the claimed conditional violation in both cases.

## 7. A further necessary condition on repeated factors

This section uses the separate joint sieve draft and its checks, included in the ZIP. Suppose 7 is absent in section 6. Then 3 is absent since $f(3)=13$, and all primes in $V$ (those 2 modulo 3 in $n$) exceed 1,000. If $I(n)\ge2$, set
$$
k_q=\#\{p\mid n:q\mid f(p)\},\qquad
B(k)=\begin{cases}0&k\le2,\\
\min\{k-2,\ 3.9\sum_{j=1}^{\lfloor(k-1)/2\rfloor}1/j\}&k\ge3.
\end{cases}
$$
Then
$$
\boxed{\sum_{q\in S}\frac{B(k_q)}q>0.07.}
$$
In particular there are more than 70,000 distinct source-target pairs in excess of two sources per target, and $k_q\le v_q(n)$. Repetition of powers in a single source does not suffice.

Here are the changes to sections 2–5 of Odd-perfect-joint-sieve.md. Retain the exceptional squares and the weights there. When $K(p)=f(p)/d$ has at least three prime factors with multiplicity, use only its least prime target, since that one ratio is above 12 and already pays the full lower bound. Otherwise a charged composite has two distinct factors. Trim every weight at $t=(p+1/2)/q$ to at most $3.9/t$. This preserves the lower bound, since any trimmed term alone now supplies $3.9/(p+1/2)$. Thus all charges at a target come from distinct sources.

Every pair of weights at $q$ still has sum at most two by the original pair check. For $k'\ge2$ charges their sum is at most $k'$ by adding all pair inequalities. Alternatively order the ratios increasingly. In each interval of length 2, taken half open, at most two occur, since there are two roots modulo $q$ and only one odd lift of each modulo $2q$. The $i$-th ratio exceeds $2\lfloor(i-1)/2\rfloor$ for $i\ge3$. Bound the first two weights by two together and the rest by the trimmed limits to obtain at most $2+B(k')$. This also holds for zero or one charge. Since $k'\le k_q$, the old target bound increases by at most $B(k_q)/q$.

The enhanced sieve for prime $K(p)$ in that draft needs no multiplicity limit. A forbidden root at a prime $r\le u$ other than 3 would mean $r=K(p)>p$, already covered by $p\le u$. The extra polynomial restriction follows from closure. Thus all prime-output bounds remain valid. In the old inequality (1) the extra cost is divided by two and then by 0.95, yielding
$$
\log I(n)\le\frac{12469736258211}{19000000000000}
+\frac{1}{1.90}\sum_{q\in S}B(k_q)/q.
$$
Since $\log2>0.693147$, the displayed necessity follows. The old leading rational uses the precise checked constants in verify_integral.py.

## 8. Verification and remaining questions

Run chain.py, low.py, tail.py and excess.py with Python 3.9+ and assertions enabled from the extracted directory. For section 7 also reproduce the included joint checks per their README. The logs record the finite computations. The mathematical reductions, the large sieve, the theta estimates, and the real-variable passage from the grid to all sizes remain proof obligations for formalization.

The tail checker encloses logarithms by powers of two and 15 terms of twice the inverse hyperbolic tangent on $[0,1/3]$. At scale $10^{15}$ the discarded tail costs less than one unit and the power rounding error is bounded by the geometric series with ratio $1/9$. The allowance is 100 units per mantissa. The integral for $J$ uses positive lower terms of the same series for $\log(n/(n-1))$. Rational powers used for integration are bracketed by exact integer powers, with floating point used only for an initial guess. For exponentials up to argument 2 the degree-23 term bounds the remaining tail by a geometric series.

**Next questions.** Can an odd harmonic number with $\tau$ a power of 3 actually contain 7? If so its high forced exponent supplies every factor of $\sigma(7^{2186})$, beyond the first polynomial alone. Can the weighted excess in section 7 be bounded using the simultaneous divisibility of higher cyclotomic factors? For the denominator problem, the restriction on small external primes in section 2 is essential to the current calculation. Seek a bound that charges them directly to $U(m)$ instead of excluding them. For the reverse Ore implication, no argument here converts an arbitrary deficient harmonic number into an odd perfect number.

### Analytical inputs

1. [Yamada, Integers 20 (2020), A91, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf).
2. [Ramaré and Rumely, Primes in arithmetic progressions, Theorems 1–2 and Tables 1–2](https://ramare-olivier.github.io/Maths/rumely.pdf).
3. [Odd perfect numbers with restricted exponents have a polynomially bounded least prime factor, Lemma 4.2](https://hexagonmath.org/pdf/2612.00265v2). The needed integral inequalities are derived in section 3 above.
