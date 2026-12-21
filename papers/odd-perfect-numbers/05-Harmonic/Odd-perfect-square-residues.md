# A divisor congruence on odd squares and the parity question for Ore numbers

Proof draft · 20 December 2026

## Conclusions

Write $H(n)=n\tau(n)/\sigma(n)$ for the harmonic mean of the positive divisors. Here $H$ always denotes the mean. Put $D(n)=n/\gcd(n,\sigma(n))$ and $U(n)=\sigma(n)/\gcd(n,\sigma(n))$. An integer $n$ is harmonic if and only if $H(n)$ is integral, equivalently $U(n)\mid\tau(n)$.

The requested intermediate assertion is

$$
\mathcal P:\quad n\text{ odd and harmonic}\implies \tau(n)\not\equiv2\pmod 4.
$$

1. Section 1 gives an exact reformulation of $\mathcal P$ involving **one residue class of divisors of an integer attached to an odd square**. All special-prime exponents are covered.
2. Section 2 gives a pair of sufficient assertions implied by Ore, one related to a published open problem. There is also a simpler, stronger prime-factor conjecture with no perfect or harmonic integers in its hypotheses. I do not know whether Ore implies that more general conjecture.
3. The relaxed divisibility test has only two solutions for odd squares $1<m\le10^{18}$, allowing every odd multiplier $x>1$. Both give $x=22021=19^2\cdot61$. Neither is a solution to the original parity problem.
4. There are finitely many solutions to the relaxed test at every fixed number of prime divisors of $m$. The proof below gives an explicit bound. A further computer-assisted argument rules out all solutions with $\omega(m)\le2$, with no upper bound on exponents, primes or multipliers.

These are deductions and computations for review. The unrestricted conjectures remain open here. No use is made of abc or Vojta inequalities. No formal verification, independent review, or priority claim is implied.

## 1. Exactly one factor of two in the divisor count

Let $m$ be an odd square and write $H(m)=A/B$ in lowest terms. Both $A$ and $B$ are odd. Choose an odd prime $p$, allowing $p\nmid m$, and set
$$
 h=v_p(m),\quad x=p^{h+1},\quad n=mx .
$$
The exponent of $p$ goes from even $h$ to $2h+1$. Splitting the geometric sum into two halves proves
$$
 \tau(n)=2\tau(m),\qquad \sigma(n)=(1+x)\sigma(m),\qquad
 H(n)=\frac{2x}{x+1}\frac AB. \tag{1}
$$
This works also when $p$ divides $m$. Conversely, $v_2(\tau(n))=1$ means exactly one exponent $e$ is odd and $e\equiv1\pmod4$. Replace that exponent by $h=(e-1)/2$ to recover the unique odd square and marked prime in (1).

Now relax $x$ to **any** odd integer $>1$. Write $d=(x+1)/2$. Since $\gcd(x,d)=\gcd(A,B)=1$,
$$
 K=\frac{xA}{dB}\in\mathbb Z
 \quad\Longleftrightarrow\quad d\mid A\quad\text{and}\quad B\mid 2d-1. \tag{2}
$$
These conditions imply $d$ odd, $x\equiv1\pmod4$ and $K$ odd. Call a solution of (2) a formal completion. It gives the required harmonic integer via (1) exactly when $x=p^{v_p(m)+1}$ for an odd prime $p$. Necessarily $p\equiv1\pmod4$. If $m=1$, $A=1$ has no divisor $d>1$.

**Exact reduction.** $\mathcal P$ is equivalent to excluding these matching prime powers among the numbers $2d-1$ produced by (2). For a general composite $x$, the integer $K$ need not equal $H(mx)$.

**Connection to perfect numbers.** For odd perfect $N$ we have $v_2(\sigma(N))=1$. Every odd exponent contributes an even geometric sum, so there is one such exponent. Factoring the sum as $(p+1)(1+p^2+\cdots+p^{e-1})$ shows $p\equiv e\equiv1\pmod4$. Hence $\mathcal P$ would exclude $N$, since $H(N)=\tau(N)/2$. In (1) this special case has $K=\tau(m)$, equivalently
$$
 \frac{\sigma(m)}m=\frac{2x}{x+1},\qquad 2m-\sigma(m)=\frac{2m}{x+1}\mid m. \tag{3}
$$
Thus $m$ is deficient-perfect, with $U(m)=x$ and $D(m)=(x+1)/2$. The deficient-perfect reduction of an odd perfect number is known. The larger search here drops $K=\tau(m)$ entirely. Conversely an odd deficient-perfect $m>1$ is a square by parity and gives (3) with $x=2m/(2m-\sigma(m))-1$. It yields an actual perfect number by (1) if $x$ has the required prime and exponent. In particular the general conjecture below would force the reduced numerator of every odd deficient-perfect number to have at least two distinct prime divisors.

**Where the rest of Ore lies.** In any odd integer write each exponent plus one as $2^{j_p}u_p$ with $u_p$ odd. Starting from the square with exponents $u_p-1$, repeat the transformation in (1) $j_p$ times at $p$. The geometric-sum identity and the doubling of the divisor count in (1) hold at any nonnegative starting exponent, even after leaving the square case. The multipliers there are $p^{u_p},p^{2u_p},\ldots,p^{2^{j_p-1}u_p}$ when $j_p>0$. The total number of transformations is $v_2(\tau(n))$. The parity assertion handles just one. The cases of zero or at least two remain for Ore. This explains the difference in scope without claiming logical separation.

## 2. Two ways to close the implication

**A route implied by Ore.** Consider the following two assertions.

* (P5-odd) Every odd harmonic number $>1$ has a prime occurring to exponent one. This is the odd part of a negative answer to Goto and Shibata's Problem 5 about powerful harmonic numbers. A powerful integer has no prime occurring just once.
* (S) For an odd square $m$, if its reduced harmonic mean $A/B$ has prime denominator $B$ with $B\nmid m$, then $(B+1)/2\nmid A$.

Ore implies both. For (S), failure makes $mB$ odd harmonic by (1). Conversely, under (P5-odd), any odd harmonic counterexample to $\mathcal P$ has its single odd exponent equal to 1. So $n=mp$ with $m$ a square and $p\nmid m$. By (2), $B=1$ or $p$. The first would make $m>1$ a powerful odd harmonic number, while $m=1$ is impossible. The second violates (S). Therefore
$$
 \text{Ore}\implies\big((\mathrm{P5\! -\! odd})\land(\mathrm S)\big)
 \implies\mathcal P\implies\text{no odd perfect number}. \tag{4}
$$
This middle conjunction still allows odd harmonic integers with two or more odd exponents and at least one exponent one. For the narrower goal of excluding perfect numbers directly one can replace (P5-odd) by the statement that the odd exponent in every odd perfect number is 1 **provided the $B=1$ case is handled too**. In particular one must not assume $B=p$ just from $p\nmid m$.

**A separate general conjecture about divisors.** For every odd square $m>1$, form the coprime odd integers $A,B$ by reducing $m\tau(m)/\sigma(m)$. Conjecture that
$$
 \boxed{d>1,\ d\mid A,\ 2d\equiv1\pmod B
 \implies \omega(2d-1)\ge2.} \tag{5}
$$
Here $\omega$ counts distinct prime factors. This would give $\mathcal P$ immediately, with no need for Problem 5. It asks for more than the exact reduction, since it also excludes prime powers with the wrong exponent relative to $m$. I have no proof of (5) or that it is a consequence of Ore. The prior, narrower route (4) does have the implication from Ore. A counterexample to (5) should be checked for the exponent requirement before drawing further conclusions.

**A rejected shortcut.** The size assertion $U(n)>\tau(n)$ is false even for odd deficient $n$ with $v_2(\tau(n))=v_2(\sigma(n))=1$. Take $n=97\cdot16653^2=26900273673$. The abundancy index is $114/61$, with $\tau(n)=162$ and $H(n)=1647/19$. The obstruction here is divisibility.

## 3. Exhaustive search over multipliers without a multiplier cutoff

Let $s=\sigma(m)$, $t=\tau(m)$, $g=\gcd(mt,s)$, $A=mt/g$ and $B=s/g$. Instead of factoring $A$, put $c=A/d$. Equation (2) is exactly
$$
 c\mid A,\qquad c<A,\qquad c\equiv2A\pmod B.
$$
Indeed $\gcd(c,B)=1$ for a divisor of $A$. Also $cB<2A$ since $2A=c(1+x)$ and $x\ge B$. Thus $c<2H(m)<2t$. Run through just the odd representatives in the interval $0<c<2A/B$, stepping by $2B$, retaining divisors of $A$ with $c<A$. Then $x=2A/c-1$ and $K=(2A-c)/B$. If $B\ge t$ at most one candidate needs testing. A possible value $x$ can be much larger than $m$.

For every odd $r$ from 3 through $10^9$ inclusive with $m=r^2$, the exact sieve produced the following complete table **before** checking $c\mid A$.

| $r$ | $A$ | $B$ | $c$ | $x$ if successful | $K$ |
|---:|---:|---:|---:|---:|---:|
| 7 | 49 | 19 | 3 | — | — |
| 693 | 8,505 | 361 | 43 | — | — |
| 1,001 | 429,429 | 22,021 | 39 | 22,021 | 39 |
| 1,817 | 125,373 | 14,749 | 13 | — | — |
| 3,003 | 891,891 | 22,021 | 81 | 22,021 | 81 |
| 13,167 | 8,505 | 127 | 119 | — | — |

Among 499,999,999 squares, exactly one had $B<t$ and none had $B=1$. There were six candidate values of $c$ in all. The two successes both have $d=11011$ and $x=19^2\cdot61$. The actual harmonic means of $mx$ are $429429/3937$ and $891891/3937$. The second success is the classical Descartes example, with $K=81=t$ and deficiency $819$. The first has $K=39\ne27=t$ and gives an example outside the deficient-perfect equation. Multiplying the first square by $3^2$ explains the two related values, since $H(9)=27/13$ and $39\cdot27/13=81$.

This is a bound on the square in (1), not a claim to increase the published size record for odd harmonic numbers. The code uses a segmented factor sieve. For each odd root $r$ divide out its small primes, accumulating factors for $r^2$. Any residual factor is prime since all primes through the square root of the block maximum have been processed. For $r\le10^9$ there are at most nine distinct odd primes, since the first ten already have product $>10^9$. Thus $s/m<\prod_{j=1}^{9}(1+1/(2j))<10$ by comparison with the telescoping product of $1+1/j$, so $s$ fits in 64 bits. The divisor pairing bound gives $t<2r$. All large products in the sieve fit unsigned 128 bits. In particular $c$ at the final loop test is at most $2t+2B$, hence $cs<(4\cdot10^9+2\cdot10^{19})10^{19}<2^{128}$.

## 4. Finiteness without an a priori bound on the exponents

For a formal completion write $m=\prod_{i=1}^k p_i^{a_i}$, $a_i$ positive even, $t=\tau(m)$ and $M=2k+1$. In this section $\log_2$ always has base two. I obtain the bound
$$
 \boxed{x m\,\operatorname{rad}(m)^2\le(8MK)^{2^M-1}<(16Mt)^{2^M-1}.} \tag{6}
$$
Use the identity
$$
 \frac{2t}{K}=(1+1/x)\prod_{i=1}^k(1-1/p_i)^{-1}(1-1/p_i^{a_i+1}).
$$
Sort the $M$ factors by their respective scales $x,p_i,p_i^{a_i+1}$ in nondecreasing order $d_1,\ldots,d_M$, breaking ties arbitrarily. Let $P_j$ be the prefix product after $j$ factors and $T_j=\prod_{i\le j}d_i$. Empty products are 1. Each prime is either absent from the prefix, represented by $p_i/(p_i-1)$, or represented fully by $\sigma(p_i^{a_i})/p_i^{a_i}$.

For every proper prefix, $P_j\ne2t/K$. The target has 2-adic valuation one. The complete prime factors in the product have valuation zero and each partial prime factor has negative valuation. The factor $1+1/x$ contributes exactly one by (2). Thus equality requires this factor to be present with no partial prime factors. But then every omitted full factor is strictly greater than 1, preventing equality.

The numerator of $P_j$ in lowest terms is at most $2T_j$. Therefore
$$
 \left|\frac{2t}{K P_j}-1\right|\ge\frac1{2KT_j}.
$$
Set $d=d_{j+1}$. Every remaining factor is between $1-1/d$ and $1+2/d$. If $d\ge2M$ the relative error is at most $4M/d$ by the product bound $\exp(2M/d)$ and $e^v-1\le2v$ for $0\le v\le1$. For the lower side use $(1-1/d)^M\ge 1-M/d$. Hence $d\le8MKT_j$, also automatic when $d<2M$. Iterating $T_{j+1}\le8MKT_j^2$ proves (6).

For fixed $k$, $t\le(1+\log_2 m)^k$, so (6) gives an effective upper bound on both $m$ and $x$. The right hand side grows with $k$ and this does not prove global finiteness. The statement applies even to unmatched composite $x$. It is separate from finiteness results for just perfect or deficient-perfect numbers.

## 5. At most two distinct prime factors in the square

This is a computer-assisted exclusion for the entire relaxed condition (2). It does not use the search cutoff in §3.

### One prime

For $m=p^a$ put $X=p^a$. Then $B\ge X/t$ because $p$ does not divide $\sigma(X)$. Write $\rho_p=X/\sigma(X)$. We have
$$
 0<\rho_p-(1-1/p)=\rho_p/(pX)<1/(pX).
$$
Also $K=2t\rho_p x/(x+1)$ with $x\ge B$. Since $K$ is odd, it differs from $2t(1-1/p)$ by at least $1/p$. The two possible errors have opposite signs, with magnitudes bounded by $2t/(pX)$ and $2t^2/X$. Thus $p^{a-1}\le2(a+1)^2$. For $a\ge6$ this fails already at $p=3$ by induction in steps of two. The seven remaining cases at exponents 2 and 4 all fail (2).

### Two primes and a denominator estimate

Let $m=XY$, $X=p^a$, $Y=q^b$, $3\le p<q$ odd primes. Write $S=\sigma(X)$, $U/D=I(m)=\sigma(m)/m$ reduced, $t=(a+1)(b+1)$. Now $B=U/\gcd(U,t)\ge D/t$ and $x\ge B$. Since $1<I(m)<15/8$, $D>1$ and $D\mid m$, so $D\ge p$. As $K=2t\rho_p\rho_q x/(x+1)$ is odd and below $2t$,
$$
 1\le 2t-K <2t(1/p+1/q+1/x)\le2t(t+2)/p. \tag{7}
$$
Coprimality of $X,S$ and of $Y,\sigma(Y)$ gives $D>X/(2Y)$ and $D>Y/(2X)$. The integer
$$
 pqD-(p-1)(q-1)U
 =pqD\left(1-(1-1/(pX))(1-1/(qY))\right)
$$
is positive and less than $D(q/X+p/Y)$. Thus $D>\frac12\min(X/q,Y/p)$. Let $Z=\max(X,Y)$ and $z=\min(X,Y)$. Combining $D>Z/(2z)$ with $D>z/(2\sqrt Z)$ gives $D>Z^{1/4}/2$.

### Interval enumeration

Equation (6) with $M=5$ yields $L=\log_2 m<31\log_2(80(1+L)^2)$. At $L=1024$ the right side is smaller than 1024 and its derivative is below one thereafter. Thus $L<1024$. The exponents are even and at most 646 since $3^{648}>2^{1024}$.

Use intervals indexed by $i=\lfloor\log_2 X\rfloor$, $j=\lfloor\log_2 Y\rfloor$, $P=\lfloor\log_2 p\rfloor$ and $Q=\lfloor\log_2 q\rfloor$. For each exponent every integer base interval is constructed by an exact integer root, with the two endpoint inequalities checked. In particular $P=\lfloor i/a\rfloor$ is constant on its interval. We must have $P\le Q$ and $i+j<1024$. Put $z_0=\lceil\log_2 t\rceil$, computed by the bit length since $t>1$ is odd. From the estimates above $D\ge2^d$ for
$$
d=\max(i-j-2,j-i-2,\min(i-Q-2,j-P-2),\lfloor\max(i,j)/4\rfloor-1).
$$

At $p$ use each of the following approximations to $\rho_p$. The two right columns bound the denominator by $2^c$ and absolute error by $2^{-e}$. Use the same table with $q,j,Q$.

| Approximation | $c$ | $e$ |
|---|---:|---:|
| $1$ | $0$ | $P$ |
| $1-1/p$ | $P+1$ | $P+i$ |
| $X/S$ | $i+2$ | $\infty$ |

Multiply any choice of two approximations by $2t$. The result has even numerator and odd denominator. Its distance to $K$ is at least $2^{-c_p-c_q}$. Each factor lies in $[0,1]$, so by telescoping the error is at most
$$
 2t(2^{-e_p}+2^{-e_q}+2^{z_0-d}).
$$
Reject a box if **any** choice gives $\min(e_p,e_q,d-z_0)\ge z_0+c_p+c_q+3$, since $6<8$. In the code 9999 safely stands for infinity. This leaves 19,227 ordered pairs of intervals from 41,313 individual intervals.

### Exact last step

Use (7) to enumerate the smaller prime $p$ within each interval. If $q\mid S$, test all prime divisors of $S$ in range. The program checks the products of the factorizations and applies the Lucas criterion recursively to the factors above the small trial-division threshold.

Otherwise $\gcd(m,\sigma(m))\le X$, so $D\ge Y$ and $x\ge Y/t$. Put $C=2tX/S$. The odd integer $K$ is strictly less than $C$. For $\delta=1-K/C$,
$$
 \frac1{q+1}\le\delta\le\frac1q+\frac t{q^2}.
$$
Indeed $K/C=\rho_q x/(x+1)$, $\rho_q\le q/(q+1)$ and $\rho_q>1-1/q$. Therefore
$$
 \frac1\delta-1\le q\le\frac1\delta+t .
$$
For the upper bound use $\delta\le(q+t)/q^2$ and $q^2/(q+t)\ge q-t$. Enumerate all odd $K<C$, intersect each resulting interval with the original range for $q$, and test by the exact divisor congruence from §3.

The run gave 25,889 combinations of a smaller prime and a pair of intervals, 707 occurrences of exceptional prime divisors of $S$, 18,581 total candidate occurrences including composites and 8,214 prime cases after trial division. No formal completions were found. This bound concerns the number of prime divisors of $m$, not of $mx$. In particular, it should not be conflated with the published results about odd deficient-perfect numbers with four distinct prime factors.

## 6. Reproduction and references

The archive contains the three source files, the saved run output, and this note. From its extracted directory run

~~~sh
g++ -std=c++17 -Wall -O3 -fopenmp verify_square_residues.cpp -o residues
OMP_NUM_THREADS=5 ./residues 1000000000
python3 -B verify_square_pairs.py
python3 -B check_square_identity.py
~~~

The C++ scan needs a compiler with unsigned 128-bit integers. The two-prime program uses Python 3.10 or later with SymPy and a C++17 compiler. The independent Python check uses only the standard library. It enumerates every divisor of the reduced numerator directly for odd roots up to 30,000 and checks (1) on 2,800 marked squares. The large scan was run twice. These tests do not establish the conjectures.

* [Cohen and Sorli, *Odd harmonic numbers exceed $10^{24}$*, 2010](https://opus.lib.uts.edu.au/bitstream/10453/13014/1/2009008454OK.pdf), especially Lemma 3 on the full components of odd harmonic numbers.
* [Goto and Shibata, *All numbers whose positive divisors have integral harmonic mean up to 300*, 2004](https://doi.org/10.1090/S0025-5718-03-01554-0), §6, Problems 5 and 6. Our use in (4) restricts Problem 5 to odd numbers.
* [Yang and Togbé, *Odd deficient-perfect numbers with four distinct prime factors*, 2023](https://math.colgate.edu/~integers/x5/x5.pdf), Theorem 1. The four-prime square is $3003^2$. Its uniqueness within that theorem concerns (3) only.
* [Holdener and Rachfal, *Perfect and Deficient Perfect Numbers*, 2019](https://doi.org/10.1080/00029890.2019.1584515) and the [earlier discussion of the deficient-perfect divisor obtained from the Euler exponent](https://math.stackexchange.com/questions/3765328/). The derivation of (1) is self-contained.
* [*Integers* 25, A19, 2025](https://math.colgate.edu/~integers/z19/z19.pdf), introduction on the composite factor $22021$ and the Descartes example.

## 7. Remaining proof obligations

1. Review the exact matching condition in (1), especially when the prime already divides $m$. Recheck the finite exclusions in §§3–5 independently.
2. Prove (S) or find an exact violation. For prime $B$ outside $m$, there is only the one divisor $\frac{B+1}{2}$ to test in (S). Separately address the odd powerful branch. Neither assertion in (4) is proved here.
3. For the broader (5), either exclude all prime powers, or exhibit one and test the matching exponent. A stronger observation in the bounded data was that every hit had $x=B$ and $B$ had two distinct prime factors. Neither observation should be extrapolated without proof.
4. The old upper bound on $m/\operatorname{rad}(m)$ in terms of $D^3$ would constrain the perfect subcase (3) when $x$ is small. It does not directly bound arbitrary solutions to (2), for which the square need not be deficient. There is still no proof of the cubic inequality, nonexistence of odd perfect numbers, or the reverse implication to Ore.
