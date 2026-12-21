# A deficient harmonic divisor in every odd harmonic square with squarefree base

Research draft · 20 December 2026 · Computer-assisted argument for review

## Main result

Write $I(n)=\sigma(n)/n$, $D(n)=n/\gcd(n,\sigma(n))$, and let $\tau(n)$ count divisors. Harmonic means $\tau(n)/I(n)$ is an integer. Deficient means $I(n)<2$.

**Proposition.** If $n=b^2>1$ is odd and harmonic and $b$ is squarefree, then it has a harmonic divisor $W^2>1$ with
$$
\log I(W^2)<0.564<\log 2.
$$
Here $W$ is exactly the product of the prime factors of $b$ congruent to 1 modulo 3. One may also choose a possibly smaller harmonic square $w^2>1$ for which $D(w^2)$ is squarefree, divides $w$, and equals the harmonic mean of the divisors of $w^2$.

**Size alternative.** If $n$ itself is abundant, then it has more than $10^{10}$ prime divisors above $10^{10}$ congruent to 2 modulo 3, and more than $4\cdot10^{11}$ prime divisors congruent to 1 modulo 3. In particular $n>10^{4,800,000,000,000}$. This size bound concerns only the abundant branch. Every odd square has odd divisor sum, so the perfect branch is impossible.

**Implication.** A negative answer to Goto and Shibata's Problem 6 about nontrivial deficient harmonic numbers would exclude this whole subclass of counterexamples to Ore's conjecture. In fact, within the subclass the existence problem is equivalent to existence with deficiency and the additional squarefree denominator condition above. Deficiency is proved for a divisor. The full number may have extra prime factors. All of this is compatible with an odd perfect number, which would be a nonsquare.

No unproved denominator bound, abc hypothesis, or assumption about perfect numbers is used. The proof relies on a large sieve theorem, explicit prime distribution estimates, and finite calculations detailed below. It has not been formalized in Lean or independently peer reviewed. No priority claim is made.

## 1. The divisor and the capacity of each prime

Put $f(p)=p^2+p+1$. Each prime $q\ne3$ dividing $f(p)$ is 1 modulo 3, since $p$ has order three modulo $q$. The factor 3 occurs exactly once for $p\equiv1\pmod3$, and otherwise never. Write $S=\{p\mid b:p\equiv1\pmod3\}$, with prime indices understood, $k=|S|$ and $W=\prod_{p\in S}p$.

Harmonicity implies the reduced numerator of $I(n)$ divides $\tau(n)=3^{\omega(b)}$. Thus every prime factor other than 3 of $\prod_{p\mid b} f(p)$ belongs to $S$ and occurs at most twice in that entire product. Since each $f(p)$ has a factor other than 3, $S$ is nonempty. In particular
$$
\left(\prod_{p\in S}\frac{f(p)}{3}\right)\mid W^2.
$$
Call any nonempty finite set of primes 1 modulo 3 satisfying this condition closed. For every closed set, $I(W^2)=3^k/E$, where $E=W^2/\prod_{p\in S}(f(p)/3)$ is coprime to 3. This gives $D(W^2)=E$ and harmonic mean $E$.

Choose a closed subset minimal by inclusion. Each vertex $q$ must receive at least one factor from the product on the left, or one could remove $q$ while preserving closure. A singleton cannot be closed since $f(q)/3>1$ and $q\nmid f(q)$. Thus each exponent in the reduced denominator for this subset is 0 or 1. Deficiency passes to divisors by the prime-power formula for $I$.

## 2. Starting points and small terms

Every closed set omits the primes 1 modulo 3 through $10^6$. Here are the finite proof and its verification procedure, also used in Odd-perfect-harmonic-squares.pdf.

Write $p\to q$ for $q\ne3$ prime dividing $f(p)$. Closure forces all successors. The arrows
$$
7\to19\to127\to5419,\quad 5419\to31\to331,\quad
5419\to1009\to\{37,9181\}
$$
contradict closure at 7 because $7\mid f(331),f(37)$ and $49\mid f(9181)$. Each of these nine vertices leads back to 7. The supplied paths lead all 39,231 eligible starting primes to this set in at most 15 steps. The program checks every edge, all starting primes, and primality by sieving or an exact multiplicative order certificate using the full factorization of the candidate minus one.

It follows that $3\nmid b$ since $f(3)=13$. All remaining bases outside $S$ form a set $V$ of primes 2 modulo 3 greater than 1,000. Indeed, for any such prime below 1,000 its $f(p)$ could have no factor above a million. When $p\in V$ and $p<10^6$, $f(p)$ itself must be prime since it is less than $10^{12}$ and has no prime divisor through $10^6$. Thus $f(p)\in S$ and $f(f(p))$ has no prime divisor 1 modulo 3 up to 1,000.

Set $Y=10^{10}$. In each class sieve $p$ up to $Y$ from the indicated lower bound. Remove multiples of primes through a million except the prime itself. Also remove solutions of $f(p)=0$ modulo primes 1 modulo 3 through a million. For the smaller members of $V$ use the preceding extra test. The surviving candidates need not be members. Since $\log I(p^2)\le1/(p-1)$, the upward rounded sums suffice.

| Class | Surviving candidates | Upper bound on sum of $1/(p-1)$ |
|---|---:|---:|
| $S$ | 28,195,323 | 0.030953035807 |
| $V$ | 28,167,921 | 0.049060845144 |

## 3. Analytic tail estimate

For either class let $P(t)$ count its members in $(Y,t]$ and take $u=\sqrt t/7$. For each prime $r\le u$ forbid zero and the roots of $f$ modulo $r$, with a modification at 3. At 3 forbid the two residues outside the class being counted. Thus $\rho(3)=2$, $\rho(r)=3$ for $r\equiv1\pmod3$, and $\rho(r)=1$ otherwise. At most $u$ members hit a zero residue since they are prime. At most $2u$ hit a forbidden root outside 3, by the capacity of two in section 1. No member hits a forbidden residue at 3.

Define $g$ multiplicatively on squarefree integers by $g(r)=\rho(r)/(r-\rho(r))$, setting $g(1)=1$ and $g=0$ on nonsquarefree integers. Write $G(u)=\sum_{d\le u}g(d)$. The large sieve for an interval of consecutive integers [1,2] gives
$$
P(t)\le 3u+\frac{t-Y+u^2}{G(u)}.
$$
The interval contains $\lfloor t\rfloor-Y$ integers. A strict sieve endpoint may be taken just above $u$ and then decreased to $u$.

Section 4 gives $G(u)\ge0.31(\log u+3)^{1.99}$ for $u\ge4000$. Since $\log7<2$, this implies
$$
P(t)\le 3\sqrt t/7+
\frac{4}{0.31}\frac{(50/49)t-Y}{(\log t+2)^{1.99}}. \tag{1}
$$
We used $2^{1.99}<4$ on the entire positive numerator before splitting it.

The reciprocal sum above $Y$ is $\int_Y^\infty P(t)t^{-2}\,dt$. Replacing $1/p$ by $1/(p-1)$ adds at most $1/Y$ by telescoping. The square-root term costs less than 0.00001 over the entire interval.

* The positive main term integrated from $Z$ to infinity is $T(Z)=4(50/49)/(0.31\cdot0.99)(\log Z+2)^{-0.99}$. Exact comparisons give $T(Y)<0.550$ and $T(50Y)>0.475$.
* Over $[Y,50Y]$ alone the magnitude of the negative term is greater than 0.018. Set $s=\log(t/Y)$ and $a=25.1>\log Y+2$. The inverse power is bounded below by $(a+s)^{-2}\ge a^{-2}(1-2s/a)$. Integration against $e^{-s}$ gives the lower bound $4(49/50-2/a)/(0.31a^2)>0.018$.

For $S$ this gives $\log I(W^2)<0.031+0.550-0.018+0.00001+1/Y<0.564$. This proves the main result.

Suppose at most $Y$ members of $V$ exceed $Y$. For these members use (1) only through $50Y$, and then $P(t)\le Y$, contributing at most $1/50$. Including the small terms gives a bound of $0.050+0.550-0.475-0.018+0.020+0.00001+1/Y$ for the contribution from $V$. Combining the two bounds gives $\log I(n)<0.691<\log2$. Hence abundance requires more than $Y$ such members.

Finally $3\nmid b$ and all prime factors of $\sigma(n)$ are 3 or 1 modulo 3. Thus $\prod_{p\in V}p^2\mid D(n)$ and $3^k=I(n)D(n)>D(n)$. In the abundant branch $3^k>10^{20Y}$, which forces $k>40Y$ as $3^2<10$. Each member of $S$ exceeds $10^6$, giving the stated size bound.

## 4. Proof of the sieve denominator estimate

Let $X=4,000,000$, $\delta=1.99$, $b_0=3.24$, and set
$$
B(t)=\sum_{r\le t}\rho(r)\frac{\log r}{r},\quad
J(v)=\int_0^v G(e^z)\,dz.
$$
The sum defining $B$ is over primes. The attached program certifies the following finite facts.

* $B(t)\ge\delta\log t-b_0$ for $1\le t\le X$, checking left limits at prime jumps. At $X$ the bound holds with an additional 0.02 of slack.
* $J(\log X)\ge646$ and $\log X<15.21$.
* For $4000\le u\le X$, $G(u)\ge0.31(\log u+3)^2$. This uses $G(n-8)$ against the right endpoint $\log n$ on successive intervals of length eight.

For $t\ge X$ the weighted prime sum $A(t)=\sum_{r\le t}\rho(r)\log r$ equals $\theta(t)+2\theta(t;3,1)+\log 3$. Ramaré and Rumely [3] give $|A(t)-2t|\le0.01t$. Up to $10^{10}$ use $(2.052818+2\cdot1.798158)/\sqrt X+1.1/X<0.01$. Beyond it use $0.000213+0.004560+1.1/X<0.01$. Partial summation yields
$$
B(t)-B(X)=A(t)/t-A(X)/X+\int_X^t A(y)y^{-2}\,dy
\ge -0.02+\delta\log(t/X).
$$
This proves the required lower bound for $B$ everywhere.

For completeness the integral argument [4] runs as follows. Write $G^{(r)}$ for the same sum omitting multiples of $r$. Splitting those multiples off gives $G(z)\le (1+g(r))G^{(r)}(z)$. Summing $\log d$ over the prime divisors of squarefree $d$ gives, with $v=\log u$,
$$
vG(u)-J(v)
=\sum_{r\le u}g(r)\log r\,G^{(r)}(u/r)
\ge\sum_{d\le u}g(d)B(u/d)
\ge\delta J(v)-b_0G(u).
$$
The first inequality uses $g(r)/(1+g(r))=\rho(r)/r$. Thus $(v+b_0)G(e^v)\ge(1+\delta)J(v)$. Integrate $J'/J$ from $\log X$ using this inequality almost everywhere, then apply the inequality once more pointwise. For $u\ge X$,
$$
G(u)\ge\frac{2.99\cdot646}{(15.21+3.24)^{2.99}}(\log u+3.24)^{1.99}
>0.31(\log u+3)^{1.99}.
$$
Together with the finite range this proves the input to (1).

## 5. Consequences for large-prime cancellation

**A smaller target.** The minimal square $w^2$ has all primes above a million and $D(w^2)$ squarefree. Write $h=\omega(w)$. Its largest prime $P$ divides the denominator. Indeed $P$ cannot divide $f(P)$, nor can its square divide $f(p)$ for any smaller member. Two distinct suppliers $p,r$ would give $P\mid p+r+1$ by subtraction. This sum is divisible by 3, positive and smaller than $3P$, which is impossible. Thus $10^6<P\le D(w^2)<3^h$, whence $h\ge13$. Therefore
$$
\frac{w^2}{\operatorname{rad}(w^2)D(w^2)^7}
>\left(10^6/3^7\right)^h>10^{26}.
$$
This is a conditional construction of a violation from a hypothetical harmonic square. Unlike the earlier deletion argument, the deficient witness stays harmonic and has a squarefree denominator.

**An all-primes alternative for odd perfect numbers.** In an odd perfect $N$, start at any $p^2\parallel N$ with $p\equiv1\pmod3$. Follow arrows to non-3 prime factors of $f(p)$ while the current exponent is exactly two. Each successor divides $N$, by $\sigma(N)=2N$. Either some path reaches an exponent other than two, or the reachable primes form a closed set because the total multiplicity at every target is at most two. In the latter branch $N$ contains a deficient harmonic square $w^2$ formed from full components, as above. Its complement $M=N/w^2$ satisfies
$$
I(M)=2D(w^2)/3^h,\qquad D(M)=3^h,\qquad 3^h\mid M.
$$
In particular, a negative answer to Problem 6 forces an exit at every starting prime, without a cutoff. This does not show that all exits are impossible. Neither the nonexistence of odd perfect numbers nor its converse implication to Ore's conjecture follows here.

## 6. Reproduction, limitations and sources

The companion archive contains the note and checkers. Run **python3 -B check_deficiency.py** in its extracted directory using Python 3.9 or later with assertions enabled. No network or nonstandard package is needed. The optional C++17 program independently traverses the finite low ranges in blocks of consecutive integers rather than progressions modulo 6. The two implementations share the mathematical tests. Both returned exactly the two counts and scaled sums in section 2. For the optional cross-check run `g++ -O3 -std=c++17 crosscheck.cpp -o crosscheck` and then `./crosscheck`.

For logarithms the Python program brackets a mantissa in a grid of spacing $1/4096$ and uses the first 15 terms of $2\operatorname{atanh} z$ for $0\le z\le 1/3$. The remainder is below $10^{-12}$, so rounding a lower endpoint down and adding two units to the upper endpoint suffices at that scale. The weights and integrals are rounded down. The integral uses the first two positive terms of $\log(n/(n-1))=2\operatorname{atanh}(1/(2n-1))$. Power comparisons use integer exponents after clearing denominators. The numerical bound for $\log(50Y)$ is 26.94, with $\log Y<23.1$ and $\log Y>23$.

For formal verification, isolate the closed-set lemma, the exact path certificate, the coverage of the segmented sieve, the bound of two hits per non-3 target, the integral bound on $G$, and the final partial summation. The large sieve and the two progression estimates are external inputs. The scripts do not prove those inputs or the written deductions.

A next question is whether the extra primes in $V$ can be controlled without a count assumption. The present proof permits an unbounded second reciprocal sum. The bound of two hits is shared between $S$ and $V$, which the two separate applications of (1) exploit only partially.

### References

1. [Fletcher, Nielsen and Ochem, Sieve methods for odd perfect numbers, Proposition 1](https://www.lirmm.fr/~ochem/opn/OPNS_Adam_Pace.pdf).
2. [Yamada, Integers 20 (2020), A91, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf).
3. [Ramaré and Rumely, Primes in arithmetic progressions, Theorems 1–2 and Tables 1–2](https://ramare-olivier.github.io/Maths/rumely.pdf).
4. [Odd perfect numbers with restricted exponents have a polynomially bounded least prime factor, Hexagon 2612.00265v2, Lemma 4.2](https://hexagonmath.org/pdf/2612.00265v2). The integral argument is reproduced above.
5. [Goto and Shibata, Mathematics of Computation 73 (2004), Problem 6, p. 483](https://doi.org/10.1090/S0025-5718-03-01554-0). See also the [MathOverflow discussion](https://mathoverflow.net/questions/516938/is-1-the-only-deficient-ore-harmonic-number/516969).
6. [Yi Yu, aiXiv 2612.01967](https://aixiv.online/abs/2612.01967). The public abstract reports the exclusion of 7 and sparsity bounds. The exclusion used here is verified directly by the included program.
