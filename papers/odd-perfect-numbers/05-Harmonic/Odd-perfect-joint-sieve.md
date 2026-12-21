# Every odd harmonic square with squarefree base would be deficient

Research draft · 20 December 2026 · Computer-assisted argument for independent review

## Result

Let $n=b^2>1$ be odd with $b$ squarefree. Assume that the harmonic mean of the divisors of $n$, namely $n\tau(n)/\sigma(n)$, is an integer. Here $\sigma$ sums the positive divisors and $\tau$ counts them. The proposed bound is

$$
\boxed{\sum_{p\mid b} \frac{1}{p-1}<0.66.}
$$

All indices $p,q,r$ used for factors below are prime. In particular every positive integer $m$ supported on the primes of $b$ satisfies
$$
\frac{\sigma(m)}m\le\prod_{p\mid b}(1-1/p)^{-1}\le \exp\left(\sum_{p\mid b}\frac1{p-1}\right)<1.94<2.
$$

This eliminates the abundant branch of the previous note *Odd-perfect-deficient-divisor.md* if the proof checks out. The previous argument proved deficiency of a divisor. This one covers the entire set of primes, with arbitrary exponents in $m$. It uses no hypothesis about abc, odd perfect numbers or a conjectural denominator inequality. No Lean verification, independent mathematical review or priority claim is made.

The idea is to separate the prime and composite values of a quadratic. Two composite values can share a prime factor only in certain relative positions. A finite table of rational weights exploits that restriction. When the quadratic value is prime, it must itself obey a second quadratic restriction, which strengthens a large sieve estimate.

## 1. The common capacity of the two classes

Put $f(p)=p^2+p+1$. Let $S$ and $V$ denote the prime divisors of $b$ congruent to 1 and 2 modulo 3 respectively. Every prime other than 3 dividing $f(p)$ belongs to the residue class 1 modulo 3 by the order-three argument. Also $v_3(f(p))$ is one for $p\in S$ and zero otherwise. Since the reduced numerator of $\sigma(n)/n$ divides $\tau(n)$, a power of 3, every non-3 prime in $\prod_{p\mid b}f(p)$ lies in $S$ and occurs **at most twice in the whole product**.

Thus, with $W=\prod_{q\in S}q$, we have $\prod_{p\in S}(f(p)/3)\mid W^2$. Each such factor exceeds one. The following elementary obstruction and attached path certificate show $q>10^6$ for all $q\in S$.

An arrow $p\to q$ means $q\ne3$ divides $f(p)$, so presence of $p$ forces $q$. The arrows
$$
7\to19\to127\to5419,\qquad5419\to31\to331,\qquad5419\to1009\to\{37,9181\}
$$
force too many copies of 7, since $7\mid f(331),f(37)$ and $49\mid f(9181)$. All nine vertices lead back to 7. The supplied paths lead every one of the 39,231 primes 1 modulo 3 through a million to these nine vertices. The verifier checks primality by sieve and complete multiplicative-order certificates, and tests every edge. See [5] for prior work on the obstruction at 7.

The prime 3 is impossible because $f(3)=13$. For $p\in V$ we must have $p>1000$, since otherwise $f(p)$ would be less than a million. Use $d=3$ on $S$ and $d=1$ on $V$, and write $K(p)=f(p)/d$. All primes in $K(p)$ belong to $S$. Define
$$
A=\sum_{p\in S}\frac1{p+1/2},\quad B=\sum_{p\in V}\frac1{p+1/2}.
$$
Write $A_0,B_0$ for the respective sums restricted to prime $K(p)$.

## 2. Composite values and shared factors

The goal of this section is
$$
0.95(A+B)\le 1.95(A_0+2\cdot10^{-6})+0.95B_0+10^{-6}. \tag{1}
$$

**Exceptional squares.** Set aside sources with $K(p)=q^2$. For $d=1$ this is impossible since $p^2<f(p)<(p+1)^2$. For $d=3$ set $x=2p+1$, so $x^2=12q^2-3$. The resulting denominators $q$ grow by a factor greater than two. Indeed for $q'>q$, the positive integer $x'q-xq'$ is less than
$$
q'(\sqrt{12}q-x)=\frac{3q'}{\sqrt{12}q+x}<\frac{q'}{2q}.
$$
There is only one $p$ for each $q$ and $p>q$. Thus these terms contribute less than $2\cdot10^{-6}$ to $A$.

**Weights for the other composite values.** For each occurrence of $q$ in such a $K(p)$ assign the nonnegative quantity $w_d(t)/q$, where $t=(p+1/2)/q$. For $t\ge12$ put $w_d(t)=0.33$. Otherwise use row $i=\lfloor240t\rfloor$ of charges.txt, indexed from zero. Divide the first column for $d=3$ or the second for $d=1$ by 100,000. All weights lie in $[0.33,1.67]$. They were found by linear programming. Only the exact inequalities checked by verify_charges.py are needed.

**Upper bound at a target.** Each $q$ receives at most two assigned terms. One term costs less than $2/q$. Two terms with at least one ratio above or equal to 12 cost at most $2/q$. Two copies from the same $p$ require at least three factors in $K(p)$ after the square exception. Then $p+1/2>q\sqrt{10^6-1}$ by $f(p)=(p+1/2)^2+3/4$, so both ratios exceed 12.

For different sources $p,p'$ with ratios $t,t'<12$, the identity
$$
f(p')-f(p)=(p'-p)(p'+p+1)
$$
forces either $t'-t$ to be an even integer (order the sources increasingly), or $t'+t$ to be an odd integer. In each case the integer is congruent to the corresponding numerator $p'-p$ or $p'+p+1$ modulo 3 since $q\equiv1\pmod3$. No ratio lies on a grid boundary, since $q>10^6$ and $q\mid2p+1$ would force $q\mid3$. For $N=240$, a sum $k$ gives $j=kN-1-i$ and a difference $k$ gives $j=i+kN$. The verifier checks the sum of the two weights is at most two in every such pair of cells. Thus the total assigned quantity is at most $2\sum_{q\in S}1/q$.

**Lower bound at a source.** With $c_3=1.95$ and $c_1=0.95$, the desired lower bound is $2c_d/(p+1/2)$. One ratio at least 12 suffices since $12\cdot0.33>3.90$. With three or more factors take the least $q$, so $f(p)\ge q^3$ and this case applies. Otherwise $K(p)=qr$ with distinct primes. The two ratios have product
$$
tt'=d-\frac{3}{4qr}.
$$
For cell indices $i,j$ we therefore have $ij<dN^2$ and $(i+1)(j+1)\ge dN^2$ since $3N^2/(4qr)<1$. In every such pair the verifier checks $i w_d(t)+j w_d(t')\ge2c_d N$. Dividing by $N(p+1/2)$ gives the required lower bound.

Sum the lower and upper bounds, divide by two and use $\sum_{q\in S}(1/q-1/(q+1/2))<10^{-6}$ by telescoping. This proves (1).

## 3. Prime values impose two restrictions

If $K(p)$ is prime, it lies in $S$. Both $f(p)$ and $f(K(p))$ must avoid every prime 1 modulo 3 through a million. For $Y=10^{10}$ sieve each class through $Y$ by removing composite $p$, roots of $f(p)$ modulo those primes, and roots of $f(K(p))$ modulo such primes through 1,000. In this last test the denominators $d$ are units. No survivor is assumed to have prime $K(p)$. Rounding each $1/(p-1)$ up in units of $10^{-12}$ gives

| Class | Candidates through $Y$ | Sum bound |
|---|---:|---:|
| $S$ | 8,786,484 | 0.009661820285 |
| $V$ | 9,894,068 | 0.028806591662 |

For $T\ge Y$ let $P_d(T)$ count the corresponding prime-output sources in $(Y,T]$, and set $u=\sqrt T/7$. At every prime $r\le u$ forbid zero and roots of $f$, except at 3 where we simply forbid the two residues outside the selected class. Thus the basic counts are $\rho(3)=2$, $\rho(r)=3$ for $r\equiv1\pmod3$, and $\rho(r)=1$ otherwise. In addition, for $r\equiv1\pmod3$ through a million forbid roots of $f(f(p)/d)$, ignoring overlaps. Denote the additional count by $m_d(r)$, zero elsewhere.

To compute it, take each of the two roots $z$ of $f$ modulo $r$. The equation $f(p)=dz$ has discriminant $4dz-3$, with zero, one or two roots as checked by Euler's criterion. The two solution sets are disjoint, and neither contains a root of $f$. Subtract one for the overlap at zero exactly when $r\mid d^2+d+1$. The code checks $\rho+m_d<r$.

At most $u$ sources hit zero by primality, and at most $2u$ hit a forbidden root of $f$ by section 1. No source hits a new forbidden residue. By the large sieve [1,2],
$$
P_d(T)\le 3u+\frac{(50/49)T-Y}{G_d(u)}. \tag{2}
$$
Here $G_d(u)$ is the sum through $u$ of the multiplicative weights supported on squarefree integers with local value $(\rho+m_d)/(r-\rho-m_d)$. The weight of 1 is one. The interval contains $\lfloor T\rfloor-Y$ integers. If the sieve theorem uses strict endpoints take its level just above $u$ and pass to the limit.

## 4. Strengthening the sieve denominator

Let $G$ denote the basic sum with $m_d=0$ and let $g$ denote its weights. Write $\delta=1.99$. Section 6 justifies
$$
G(v)\ge 0.31(\log v+b)^\delta,
\qquad b=1\ (v\ge1),\quad 2.3\ (v\ge10),\quad 3\ (v\ge500).
$$
Use the largest applicable $b$.

Define $\lambda$ on squarefree indices by multiplication, with $\lambda(1)=1$ and $\lambda(r)=m_d(r)/(r-\rho(r)-m_d(r))$. Expanding each enhanced local weight as its basic value plus the difference gives
$$
G_d(u)\ge\sum_{a\le u}\lambda(a)G(u/a).
$$
Indeed the term using differences on the primes of $a$ contains a basic sum restricted to indices coprime to $a$. This restricted sum at $v$ is at least $G(v)/\prod_{r\mid a}(1+g(r))$, by splitting off the factors shared with $a$. The local difference divided by $1+g(r)$ is exactly $\lambda(r)$.

Set $h=\log T+2$. Group $a$ by upper bounds $i/10$ on $2\log a$. For each prime use $j=\lceil 20\,\overline{\log r}\rceil$ with a certified upper endpoint for the log. Start with $v_0=1$, other entries zero, and for each such prime add $\lambda(r)v_{i-j}$ to $v_i$ in decreasing index order, rounding each addition down to units of $10^{-12}$. Discard indices above 3000. This produces lower bounds on the total weight in each group. No infinite support is needed since $m_d$ vanishes above a million.

For $z=h-i/10$ define
$$
F(z)=
\begin{cases}
0 & z<6,\\
z-4 & 6\le z<11,\\
z-1.4 & 11\le z<19,\\
z & z\ge19.
\end{cases}
$$
For each retained term $\log(u/a)>(z-6)/2$ because $\log7<2$. Thus at the three thresholds $u/a$ is at least 1, 10 and 500 respectively. We have $2(\log(u/a)+b)\ge F(z)$ whenever $F(z)>0$. Since $0\le F(z)/h\le1$, its square is at most its power $\delta$. Hence
$$
G_d(u)\ge \frac{0.31}{4}h^{1.99}W_d(h),\qquad
W_d(h)=\sum_i v_i\left(\frac{F(h-i/10)}{h}\right)^2.
$$
Use the step function obtained by first rounding the argument $h$ down to the nearest 0.001 in $W_d$ only and then rounding the result down to the nearest $10^{-12}$. This is still a lower bound, since each ratio increases weakly with $h$, including at every change of formula. Below, $W_d$ denotes this rounded function.

## 5. Integration and conclusion

The reciprocal sum of prime-output sources above $Y$ equals $\int_Y^\infty P_d(T)\,dT/T^2$. Replacing the terms $1/p$ by $1/(p-1)$ would add at most $1/Y$. The $3u$ term costs at most $6/(7\sqrt Y)$. We allow both costs.

Substitute the section 4 lower bound into (2) on the **whole positive numerator** before separating its two terms. The positive integral is bounded by
$$
\frac{4(50/49)}{0.31}\int_{25}^{\infty}\frac{dh}{h^{1.99}W_d(h)}
$$
since $\log Y>23$. For $h_i=25(1.01)^i$ use $W_d(h_i)$ on each of the first 550 intervals and $W_d(h_{550})$ on the remaining ray. Without the $W_d$ factor the integral from $h_i$ to infinity, including the prefactor, is at most $0.55 R^i$ where $R=(1.01)^{-0.99}\in(0.99019,0.99020)$. Each finite interval costs at most the corresponding ray bound times $0.00981$, before dividing by its weight. Round the ray bounds up at each step.

The negative term has magnitude at least $0.018/W_d(29)$ just on $[Y,50Y]$. Indeed there $h<29$, and with $s=\log(T/Y)$ and $a=25.1$ we have $h^{-1.99}\ge(a+s)^{-2}\ge a^{-2}(1-2s/a)$. Integration against $e^{-s}$ gives the numerator lower bound $4(49/50-2/a)/(0.31a^2)>0.018$.

| $d$ | $W_d(25)$ | $W_d(29)$ | Positive integral upper bound | Net tail upper bound |
|---|---:|---:|---:|---:|
| 3 | 1.675237136725 | 1.871572852975 | 0.200994105209 | 0.191386526185 |
| 1 | 1.514068690829 | 1.687443740387 | 0.223797218878 | 0.213140196684 |

Combining with section 3 gives $A_0<0.202$ and $B_0<0.243$. Every $p$ exceeds 1,000, so the total difference between $1/(p-1)$ and $1/(p+1/2)$ is at most $1.5/1000$ by telescoping. From (1) the desired sum is at most
$$
\frac{1.95(0.202+2\cdot10^{-6})+0.95\cdot0.243+10^{-6}}{0.95}+0.0015<0.66.
$$
The verifier uses slightly tighter bounds. It also checks $e^{0.66}<1.94$ by summing the series through degree nine and allowing twice its degree-ten term for the remainder.

## 6. The basic sieve estimate

This section uses the integral argument in [4]. Set $X=4,000,000$, $b_0=3.24$ and
$$
B_*(t)=\sum_{r\le t}\rho(r)\log(r)/r,\qquad J(v)=\int_0^v G(e^z)\,dz.
$$
The finite checks give $B_*(t)\ge\delta\log t-b_0$ on $[1,X]$ by left limits at prime jumps, with 0.02 additional slack at $X$. They give $J(\log X)\ge646$, $\log X<15.21$. Below $X$ the stated bounds on $G$ hold even with exponent 2. They are checked at integer endpoints through 500 and on intervals of length four thereafter, using the left endpoint for $G$ and the right for the logarithm.

For $t\ge X$ the weighted theta sum $A_*(t)=\theta(t)+2\theta(t;3,1)+\log 3$ differs from $2t$ by at most $0.01t$ by [3]. Up to $10^{10}$ use $(2.052818+2\cdot1.798158)/\sqrt X+1.1/X<0.01$. Beyond this use $0.000213+0.004560+1.1/X<0.01$. Partial summation yields
$$
B_*(t)-B_*(X)=A_*(t)/t-A_*(X)/X+\int_X^t A_*(y)y^{-2}dy\ge -0.02+\delta\log(t/X).
$$
This proves the same lower bound on $B_*$ everywhere.

Write $G^{(r)}$ for the sum excluding multiples of $r$. For $v=\log u$ we get
$$
vG(u)-J(v)=\sum_{r\le u}g(r)\log r\,G^{(r)}(u/r)
\ge\sum_{j\le u}g(j)B_*(u/j)
\ge\delta J(v)-b_0 G(u).
$$
The equality expands $\log j$ over its distinct prime divisors for squarefree $j$. The first inequality uses $G^{(r)}\ge G/(1+g(r))$. Integrate $J'/J\ge(1+\delta)/(v+b_0)$ almost everywhere from $\log X$, then apply the same pointwise bound on $G$ again. For $u\ge X$ this gives
$$
G(u)\ge\frac{2.99\cdot646}{(15.21+3.24)^{2.99}}(\log u+3.24)^{1.99}
>0.31(\log u+3)^{1.99}.
$$

## 7. Implications and limits

A negative answer to Goto and Shibata's Problem 6 [6] would therefore exclude this class of odd harmonic numbers directly. This result does not show that a deficient harmonic number is impossible.

For an odd perfect $N$, take any set $T$ of its prime bases such that $3\mid v_p(N)+1$ for each $p\in T$. Suppose every non-3 factor of all the $f(p)$ for $p\in T$ is again in $T$ and has exponent exactly two in $N$. Then $\prod_{p\in T}f(p)$ divides $\sigma(N)=2N$, giving the capacity constraint from section 1. The square of the product of $T$ is harmonic, since its reduced numerator is a power of three dividing $3^{|T|}$. Hence the full components supported on $T$ have abundancy below 1.94, regardless of their individual exponents. The complementary part must have abundancy above $100/97$. This is a restricted necessary condition and the hypothesis on receivers is essential to the argument.

The prime-denominator conjecture is still open. If such a harmonic square exists, its subproduct $W^2$ from section 1 is itself harmonic and deficient, with $D(W^2)=3^{|S|}/I(W^2)$, where $I(m)=\sigma(m)/m$. Since $W>10^{6|S|}$, growth of this denominator is far too slow for the earlier proposed uniform upper bounds once $|S|$ is large. Section 5 of the previous note gives the precise violation for a minimal subset. No example is known here.

For future work, the key issue is controlling targets with capacity above two. The present argument counts one or two contributions per target, using both the residue obstruction and the second polynomial. A proof allowing a controlled excess would need error terms for both, including any failure of the initial small-prime exclusions.

## Reproduction and sources

The companion ZIP contains Python 3.9+ checkers with integer or rational arithmetic, the weight table, path certificates, a C++17 cross-check, and logs. The scripts verify the numerical and finite combinatorial claims. They rely on the mathematical reductions above. The external large sieve and progression estimates remain proof obligations for an end-to-end formal verification.

1. [Fletcher, Nielsen and Ochem, Sieve methods for odd perfect numbers, Proposition 1](https://www.lirmm.fr/~ochem/opn/OPNS_Adam_Pace.pdf).
2. [Yamada, Integers 20 (2020), A91, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf).
3. [Ramaré and Rumely, Primes in arithmetic progressions, Theorems 1–2 and Tables 1–2](https://ramare-olivier.github.io/Maths/rumely.pdf).
4. [Odd perfect numbers with restricted exponents have a polynomially bounded least prime factor, Hexagon 2612.00265v2, Lemma 4.2](https://hexagonmath.org/pdf/2612.00265v2).
5. [Yi Yu, aiXiv 2612.01967](https://aixiv.online/abs/2612.01967). The public abstract reports the exclusion of 7 and sparsity bounds. The obstruction is checked directly here.
6. [Goto and Shibata, Mathematics of Computation 73 (2004), Problem 6, p. 483](https://doi.org/10.1090/S0025-5718-03-01554-0).
