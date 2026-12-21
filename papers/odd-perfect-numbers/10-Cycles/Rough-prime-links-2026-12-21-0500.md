# A necessary concentration of primes with rough second divisor sums

Research • 21 December 2026 UTC

**Status.** Proposed unconditional implications with finite checks, subject to review. Section 1 also states an unproved sufficient conjecture. No formal verification or priority claim. Both the restricted family and general nonexistence remain open.

## 1. Result and a question about primes alone

Assume $N=3^a q^e R^2$ is odd perfect, $a$ positive even, $q$ prime with $q\equiv e\equiv1\pmod4$, and $R$ squarefree and coprime to $3q$. The ordinary primes divide $R$. Let $k$ count the ordinary primes that are split, meaning congruent to 1 modulo 3. The proposed conclusions are

$$a=k+v_3(e+1)\ge k>455\cdot10^{18}.$$

Put $B(x)=x^2+x+1$. For a prime $p>3$, let $d=3$ if split and $d=1$ otherwise. Write $K(p)=B(p)/d$ and $c(p)=C=39/19$ if split, 1 otherwise. Define $\mathcal P$ independently of $N$ by the following tests.

1. $p>10^{17}$ is prime.
2. $r=K(p)$ is prime.
3. Every prime factor of $B(r)/3$ exceeds $p^{3/4}$.

Here $r\equiv1\pmod3$ by order three. Set $Z=125\cdot10^{21}$. Then

$$\sum_{p\in\mathcal P} c(p)\min(1/Z,1/p)>0.00374 \tag{1}$$

would be necessary. More precisely a subset of ordinary sources with **distinct ordinary outputs** $r$ must already exceed this threshold. There are more than $227\cdot10^{18}$ such outputs. Every one exceeds $10^{34}/3$, occurs squared in $N$ and cancels at least once against the divisor sum of a known ordinary component.

**Sufficient conjecture.** The sum in (1) is at most 0.00374. This is an explicit question about two quadratic prime patterns and the least factor of a fourth-degree polynomial after removing 3. No divisor-sum closure or hypothetical perfect number appears in its definition. The series converges by section 3. The quantitative upper bound is open. Proving it would exclude this family, and with [the earlier reduction](Two-obstructions-2026-12-21-0103.md) would force at least two higher even exponents in any odd perfect number. It would not settle general nonexistence.

A separate consequence in section 7 raises the exponent in a sufficient restricted denominator conjecture to 50.

## 2. Inputs and the improved sieve inequality

Use sections 1–3 of [the preceding split sieve](Split-sieve-2026-12-21-0400.md) and its [reproduction bundle](ChatGPT-Split-sieve-2026-12-21-0400.json). I reran the preceding Python verifier against its saved C++ logs, matching its output. The earlier C++ sieves were not regenerated in this run.

In particular $q\ge Q=173917$. Each ordinary target receives at most two copies from the entire product of component sums. All non-3 primes of $B(p)$ for ordinary $p$ are split and belong to $R$ or equal $q$. Put $M=10^6,Y=10^{11}$. The previous weighted estimate bounds $\log I(N/3^a)$, where $I=\sigma/\mathrm{id}$, by the sum of

* $0.00199301607941+0.01895016831740$ covering small terms, conversion errors, the special component, exceptional squares and regular prime outputs through $Y$,
* $c(p)/p$ for $p>M$ with $q\mid B(p)$,
* $c(p)/p$ for ordinary $p>Y$ having regular prime output, i.e. $r=K(p)$ an ordinary prime.

These are upper bounds with overlaps allowed. This uses no previous upper assumption on $k$. The previous endpoint is replaced entirely.

For a set in an interval of $L$ consecutive integers missing $\rho(l)$ residues at each prime $l\le u$, use

$$|A|\le (L+u^2+1)/G(u),\quad G(u)=\sum_{j\le u,\ j\ {\rm squarefree}}\prod_{l\mid j}\frac{\rho(l)}{l-\rho(l)}.$$

Here $u$ is integral. The elementary lower Fourier estimate in [section 3 of the earlier note](Split-mass-2026-12-21-0200.md) gives $|A|^2G(u)$ as a lower bound for the sum of squared Fourier values at the reduced fractions with denominator at most $u$. For completeness, at each modulus use a function equal to 1 on allowed residues and $-(l-\rho)/\rho$ elsewhere. Products over primes dividing a squarefree index have mean square reciprocal to the corresponding weight and Fourier support on primitive frequencies. Sum on $A$ and use Cauchy. Skip zero weights and include the constant at index one.

Here is the sharper upper estimate, a version of the classical large sieve. For these frequencies $x_i$ let $H=u^2$, $A_{ij}=\csc(\pi(x_i-x_j))$ off the diagonal and zero on it, and $D_i=\sum_{j\ne i}\cot(\pi(x_i-x_j))$. In this paragraph $A$ denotes the matrix. Its squared row norms satisfy

$$S_i\le 2\sum_{h=1}^{\lfloor H/2\rfloor}\csc^2(\pi h/H)\le (H^2+2)/3.$$

Indeed spacing on the circle is at least $1/H$. The full sum over $1\le h<H$ is $(H^2-1)/3$ by differentiating the cotangent multiplication identity and taking the limit at zero. The identity follows by logarithmic differentiation of the sine product over shifts by $\pi/H$, itself obtained from the roots of unity.

For $i\ne j$ the addition formula gives
$$(A^2)_{ij}=A_{ij}(D_i-D_j-2\cot(\pi(x_i-x_j))).$$
On a unit eigenvector of the skew-Hermitian matrix $A$, the commutator with the diagonal matrix of $D_i$ has zero quadratic form. The diagonal of $-A^2$ is $S_i$. The remaining off-diagonal absolute row sums are at most $2S_i$ since $|\cot|\le|\csc|$. Thus $\|A\|^2\le H^2+2$ and $\|A\|\le H+1$. The Gram matrix for $L$ consecutive integers has diagonal $L$. Off the diagonal its entries, after removing a phase by diagonal unitary conjugation, are $\sin(\pi L(x_i-x_j))A_{ij}$. Expanding the sine gives the difference of two unitary conjugates divided by $2i$, of norm at most $H+1$. This proves the required upper Fourier bound $(L+H+1)|A|$ for the original set.

## 3. An elementary infinite estimate

Use basic forbidden counts zero at 2 and 3, three at split primes and one at other primes above 3. Denote the corresponding sum by $G_0$. Then

$$G_0(u)\ge (\log u)^2/36.$$

Let $\chi$ be the nonprincipal character modulo 3. For the Dirichlet convolution $F=1*1*\chi$, the partial sums of $\chi(n)/n$ from 1 are at least $1/2$ by pairing consecutive nonzero terms. Consequently

$$\sum_{n\le u}F(n)/n\ge\tfrac12\sum_{ij\le u}1/(ij)\ge\tfrac14(\log u)^2.$$

The last step uses the harmonic sum lower bound and integration of $\log(u/t)/t$. All local coefficients of $F$ are nonnegative. At a split prime the sum of positive local powers is $(1-1/l)^{-3}-1\le3/(l-3)$. At an inert prime the entire factor is $(1-1/l)^{-1}(1-1/l^2)^{-1}$. Remove the square factors at all inert primes at a cost at most $\sum n^{-2}\le2$. Remove the remaining factor at 2 and the factor at 3 at a cost $2(3/2)^2$. The remaining powers grouped by their radical cost at most $G_0(u)$, since every such radical is at most $u$. Thus the upper multiplier is at most 9. Omitting the modulus $q$ retains a fraction at least $(q-3)/q$ by separating its multiples. Hence the reduced sum is at least $(\log u)^2/37$.

This alone proves convergence in (1). In each class modulo 6, for $p\le t$ and prime $K(p)$ discard $p\le\sqrt t$. All larger sources avoid the basic residues through $u=\lfloor\sqrt t\rfloor$ for sufficiently large $t$. Section 2 gives $O(t/\log^2 t)$ candidates. Integrate their counting function against $dt/t^2$.

**All special-prime exceptions.** In each class, $q\mid B(p)$ puts $p$ in at most two progressions modulo $6q$. For $M<p\le Z$ their reciprocal sum per progression is at most $1/M+40/(6Q)$ by spacing. When $r=K(p)$ is an ordinary prime, $q\mid B(r)$ gives at most four progressions by degree. Below $Z$ we need only the capped contribution for these four, at most $1/Z+1/(6Q)$ each, since the integral in section 4 includes these sources.

Above $Z$ apply the basic sieve in any one progression to ordinary $Z<p\le t$. Set $u=\lfloor\sqrt t/10^4\rfloor$. Except at $2,3,q$, the change of variable is invertible. Discard at most $u$ small primes and $2u$ sources hitting roots of $B$ by capacity. Since $u\ge t^{0.3}$, the count is bounded by

$$3\sqrt t/10^4+\frac{37t}{0.09\cdot10^6(\log t)^2},$$

using $1/(6Q)+2/Z+10^{-8}<10^{-6}$. Integrating over $[Z,\infty)$ and using $\log Z>52$ gives a bound per progression of $6/(10^4\sqrt Z)+37/(0.09\cdot10^6\cdot52)$. Counting both sets of progressions with both class weights gives at most **0.0003966408333968** for all the special-prime exceptions specified above. This step is independent of the number of factors of $N$.

## 4. The interval calculation

For regular outputs in each class let $P_d(t)$ count the sources in $(Y,t]$. Integrating through $Z$ accounts for $1/p-1/Z$ when $p\le Z$ and zero otherwise. The remainder is exactly $\min(1/p,1/Z)$.

As in the previous note, for $l>3$ forbid roots of
$$pB(p)(B(p)^2+dB(p)+d^2)\pmod l.$$
At $q$ omit the last factor. Discard at most $2u$ sources per class hitting the last factor elsewhere since $r$ is distinct within each class and each ordinary target can occur only twice. Here $u<Y$ and both $p,r$ exceed $u$. Write $G_d$ for the unmodified sum, omitting 2 and 3. The change at $q$ retains at least $(Q-7)/(Q-3)$. In the variable $(p-b)/6$ for the selected residue $b$, for $x<t\le y$ the bound is

$$P_d(t)\le 2u+\frac{(\lceil(y-Y)/6\rceil+u^2+1)(Q-3)}{G_d(u)(Q-7)}.$$

The [grid program](grid_20261221_0500.cpp) works with $b_0=1.001$. Assign each prime through $10^8$ above 3 to a bin $j$ with $l\le b_0^j$ using a downward rounded recurrence. Local counts follow by solving $B(p)=dz$ at the two roots $z$ of $B$ and correcting overlap at zero. The basic sum is also computed. In each bin sum the local weights rounded down at scale $10^{15}$. Multiply the polynomials $1+w_j X^j$ in descending coefficient order, rounding down and truncating above 26,500. This permits at most one prime per bin and ignores all primes above $10^8$. Every product of index at most $i$ is at most $b_0^i$. Thus cumulative coefficients rigorously bound $G_d$ from below at any level $u\ge b_0^i$, even when $u>10^8$.

The [checker](check_20261221_0500.py) uses upward rounded levels and chooses the last index with $80u^2\le y-Y$. Starting at $Y$ it takes $y=\min(Z,x+\lfloor x/10000\rfloor)$ and rounds the count and then its product with $1/x-1/y$ up. The 278,556 intervals give

| Integral | Upper bound before class weight |
|---|---:|
| $d=1$ | 0.0932495670537290 |
| $d=3$ | 0.0824838267344691 |

## 5. Removing small factors of the second sum

In the capped remainder for regular outputs we have already covered $q\mid B(r)$. For any other non-3 prime $l\mid B(r)$ there are at most two sources per class by capacity and injectivity. If $l\le p^{3/4}$, their individual capped cost is at most $\min(1/Z,l^{-4/3})$. Summing even over all positive integers and comparing with the integral from zero gives total weighted cost at most $8(1+C)Z^{-1/4}$. The checker allows 0.0000410711897377. The remaining regular sources satisfy the roughness condition. Remove all $p\le10^{17}$ for at most $C10^{17}/Z$.

There can be a collision between classes if $B(s)=3B(p)$ with $s$ split. Then $x=2s+1,y=2p+1$ satisfy $x^2-3y^2=6$. For a larger solution with $y'>y$, $xy'-x'y$ is a positive multiple of six by parity and divisibility of $x,x'$ by three. It is less than $6y'/(x+\sqrt3y)<\sqrt3 y'/y$. Thus $y'>3y$. Deleting one source from every collision costs at most $4C/10^{17}$ by geometric summation.

Perfection gives $\log I(N/3^a)>\log(4/3)$. Subtract all the upper bounds from the first ten terms of $\sum_{j\ge1}4^{-j}/j$. The remaining weighted sum exceeds 0.0037410312303207 up to the checker's downward rounding (use 0.00374). This proves (1) for a subset with distinct ordinary outputs and no upper count assumption. Since each contribution is at most $C/Z$, there must be more than $227\cdot10^{18}$ such outputs.

## 6. Counting distinct split primes

For remaining sources $p<10^{32}$ every output $r>10^{34}/3$ lies outside this source range. Each nonsplit source uses one distinct split output for a contribution at most $1/Z$. Each split source uses two distinct split primes, itself and its output, for a contribution at most $C/Z$. Thus these sources together contribute at most $Ck/(2Z)$ since $C/2>1$. Larger sources contribute at most $2Ck/10^{32}$ by capacity. The computed lower bound therefore implies $k>455\cdot10^{18}$.

## 7. Denominator consequence

Let $T=3^{50}$. We lower bound $\log(R/T^k)$ by summing $\log(r/T)$ over split primes in $R$. Each of the distinct outputs in section 5 contributes more than 22. For the negative part, let $P(t)$ count split ordinary primes through $t$. Use the basic sieve at $u=3545720882$ from index 22,000. Its sum is at least 37, hence above 36 after dropping $q$. In class 1 modulo 6, discarding small primes and exceptions as before,

$$P(t)\le 3u+t/216+(u^2+2)/36.$$

Integrating with $dt/t$ from 1 to $T$, using $\log T<56$, bounds the entire negative contribution in magnitude by $3.344\cdot10^{21}$. The positive contribution exceeds $4.994\cdot10^{21}$. Hence $\log(R/T^k)>10^{21}$.

For $m=N/3^a$, we have $m/\operatorname{rad}(m)=Rq^{e-1}$ and $D(m)=\sigma(3^a)<(3/2)3^k(e+1)$ by the previous reduction. Further $(e+1)^{50}\le21^{50}q^{e-1}$ using $e+1\le(5/4)^e$ for $e\ge20$ and $(5/4)^{50}<Q$. Therefore

$$\frac{m}{\operatorname{rad}(m)D(m)^{50}}>\frac{\exp(10^{21})}{(63/2)^{50}}>10^{16}.$$

This is a necessary consequence of the hypothetical family. It is not an actual counterexample. An upper bound even with exponent 50 on the corresponding odd deficient class with $4\nmid\sigma(m)$ would exclude this family. No denominator conjecture or reverse Ore implication is proved.

## Reproduction and open work

Use the previous bundle for the two imported upper bounds and the charge argument. In a fresh directory with these two new sources run

```sh
g++ -O3 -std=c++17 -Wall -ftrapv grid_20261221_0500.cpp -o grid
./grid > grid.log
python3 check_20261221_0500.py
```

The grid uses GNU C++ signed 128-bit intermediates. The verifier uses Python standard-library exact arithmetic. It trusts the generated grid as input. The expected SHA-256 of grid.log is 9a010225849d818db4c5de6e6cedc8fb7c6440d86eb2f616d972bbbba8d004e3. The bundle contains its compressed bytes and the observed checker output. The main review points are the sharp Fourier estimate, the elementary convolution comparison, and the disjoint source and output count. The open analytic problem is to bound (1) numerically with no assumption on the number of terms. Merely proving convergence cannot supply that constant.
