# Forced components and the cost of cancellation at small primes

Research draft · 20 December 2026

Write $I(m)=\sigma(m)/m=U(m)/D(m)$ in lowest terms and $H(m)=m/\operatorname{rad}(m)$. Harmonic means $m\tau(m)/\sigma(m)$ is an integer, equivalently $U(m)\mid\tau(m)$. The proposed bound is $H(m)\le10^{16}D(m)^3$ for odd deficient $m$ with $4\nmid\sigma(m)$.

## What changed

* A finite certificate starting at 7 forces **147,147 distinct primes** in any prime set containing 7 and closed under taking the non-3 prime divisors of $f(p)=p^2+p+1$. Even the squarefree product left after removing any two of them has abundancy greater than 2.018.
* In an odd harmonic number with divisor count a power of 3, the presence of 7 now forces the exponent of 7 to be at least **177,146**. The earlier 2,186 was a weaker lower bound. This branch cannot be reduced to deficiency by deleting just two full components.
* For a large family of squares, six choices of deficient divisors give a quantitative alternative. Either a divisor violates the proposed denominator bound, or a large part of the divisor sum survives reduction outside 3 or cancels against small primes. This argument applies to arbitrary even exponents, including ones for which the 7 calculation is inapplicable.

These are computer-assisted arguments for review. The implications explicitly assuming the denominator inequality remain conditional. No counterexample to it or to Ore's conjecture was found. Nothing here proves that odd perfect numbers do not exist. No Lean verification or claim of priority is made.

## 1. A finite obstruction at 7

All vertex labels are prime. An arrow $p\to q$ means $q\ne3$ divides $f(p)$, in which case $q\equiv1\pmod3$ by multiplicative order. Start at 7 and repeatedly follow arrows. A tree of 147,146 arrows in tree.txt gives a forced subset $T$ including 7. Every parent is already present when its child is added. No child occurs twice. The calculation does not require all arrows to be listed.

For $T'=T\setminus\{7,13\}$ the exact lower bound is
$$
\prod_{p\in T'}(1+1/p)\ge 2.0183446957222840.
$$
The checker starts at $10^{16}$ and replaces the integer $z$ by $z+\lfloor z/p\rfloor$ for successive primes. Division by $10^{16}$ gives a lower bound by induction. The two smallest primes give the two largest factors. Removing any other two, or fewer, leaves at least this product.

The following values count multiplicity in $\prod_{p\in T} f(p)$. They are lower bounds if more primes are forced.

| Target | 7 | 13 | 19 | 31 | 37 | 43 | 61 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Valuation | 61,302 | 26,067 | 17,602 | 10,512 | 7,705 | 6,866 | 5,162 |

Suppose $n>1$ is odd harmonic and $\tau(n)$ is a power of 3. Then each exponent is $a_p=3^{e_p}-1$ with $e_p\ge1$. Thus $f(p)\mid\sigma(p^{a_p})$. Every prime other than 3 in $\sigma(n)$ must cancel completely into $n$. In particular if $7\mid n$, then $T\subseteq\{p:p\mid n\}$ and $v_7(n)\ge61302$. Since $3^{10}-1=59048$ and $3^{11}-1=177146$, this proves the exponent claim. Even deleting two full prime powers from $n$ leaves an abundant integer by the preceding product and monotonicity of $I$.

For an odd perfect $N$, every $p\mid N$ with $3\mid v_p(N)+1$ forces each successor into $N$. The 7 tree is **not** automatically forced in $N$ since a successor can fail this exponent test. The shorter 21-step obstruction of Odd-perfect-closure-gap.md remains useful there.

## 2. A direct test for an odd perfect number

The following iteration includes the higher powers in the test. For $p\equiv1\pmod3$ let a level $d_p$ represent exponent $3^{d_p}-1$, with zero meaning absent. Start from a single prime $s\equiv1\pmod3$ at level one. At each step form
$$
M=\prod_p p^{3^{d_p}-1},\qquad c_q=v_q(\sigma(M))\quad(q\ne3)
$$
and replace $d_q$ simultaneously by the larger of its old value and the least $d\ge0$ with $3^d-1\ge c_q$. Every target is 1 modulo 3. Indeed the order of the source modulo the target divides a power of 3 and order one would force the target to divide that power of 3. This argument also applies if the source is 3 or is 2 modulo 3.

The iteration is monotone because $d\le d'$ implies $\sigma(p^{3^d-1})\mid\sigma(p^{3^{d'}-1})$. A fixed point is harmonic, since its non-3 factors cancel and $v_3(\sigma(M))=\sum d_p$ by lifting the exponent. Conversely, every odd harmonic number with divisor count a power of 3 containing $s$ bounds this iteration componentwise, by the same divisibility. The bounded iteration stabilizes and gives the least such number in divisibility order.

**Finite support alone suffices for stabilization.** For a fixed target $q\ne3$ let $t=v_3(q-1)$. In the product
$$
\sigma(p^{3^d-1})=\prod_{i=1}^d f(p^{3^{i-1}})
$$
a factor divisible by $q$ requires order exactly $3^i$, hence $i\le t$. For a finite set of sources $P$, the total count at $q$ is bounded independently of all levels by $\sum_{p\in P}v_q(\sigma(p^{3^t-1}))$. Thus if the levels grow without bound, infinitely many distinct primes have to appear. The converse is immediate. In particular the 7 branch is equivalent to **finiteness of the support of this explicit iteration starting at 7**. A long finite tree is insufficient to decide that question.

Now suppose $N$ is odd perfect and $s\mid N$ is active, meaning $b_s=v_3(v_s(N)+1)>0$. Define $b_q$ similarly at all primes, zero for absent primes. While $d_q\le b_q$ for every $q$, we have $M\mid N$ and $\sigma(M)\mid\sigma(N)$ by the geometric sum identity. If a level first exceeds its bound at $q$, then
$$
3^{b_q}-1<c_q\le v_q(N),\qquad 3^{b_q}\mid v_q(N)+1.
$$
This forces $q\mid N$ and $v_q(N)+1$ to be a nontrivial multiple of $3^{b_q}$. At a nonspecial prime the multiplier is odd, coprime to 3 and therefore at least 5. At the unique odd exponent it is at least 2. If no such step occurs, the finite bounds give a harmonic square $M\mid N$ with $\sigma(M)\mid2N$ and $I(M)<2$ since $M$ is a proper divisor. The fixed point cannot contain 7 by section 1.

Using the previously checked paths from all primes 1 modulo 3 through a million to 7, every prime of this fixed point exceeds a million. Here the earlier paths are the only dependency on the previous calculation. In that case $M$ violates even $H(M)\le10^{26}D(M)^7$. Indeed $D(M)<3^{\sum d_p}$ so
$$
H(M)/D(M)^7>\prod_{p\mid M}\frac{p^{3^{d_p}-2}}{3^{7d_p}},
$$
where each factor exceeds one, increases with $d_p$, and exceeds $10^{35}$ if $d_p\ge2$. If every level is one, the largest prime $P$ gets at most one copy from the other $f(p)$. No smaller source has $f(p)\ge P^2$ and two distinct sources $p,r$ would require $P\mid p+r+1$, a multiple of 3 strictly between 0 and $3P$. Thus $P\mid D(M)$ and $3^{\omega(M)}>P>10^6$, giving at least 13 primes and a ratio above $(10^6/3^7)^{13}>10^{26}$.

This gives an all-prime alternative in a hypothetical odd perfect number. A violation of the level condition need not be an inactive prime. It can also occur because many suppliers force an exponent past the part explained by a power of 3.

## 3. Extracting deficient divisors from large squares

Let $Z$ be a square supported on $k\ge147147$ primes 1 modulo 3. Write $a_p=v_p(Z)$, $E=U(Z)/3^{v_3(U(Z))}$, and $w_q=\min(a_q,v_q(\sigma(Z)))$. No harmonicity assumption is used in this section. For each row set $y=10k^\alpha$. Keep all full components with prime above $y$ and any **at most** $j$ full components with prime at most $y$. Denote their product by $m$ and the discarded primes by $B$. Put
$$
G=\gcd(Z/m,\sigma(m)).
$$

| $j$ | $\alpha$ | Upper bound on $\log I(m)$ |
|---:|---:|---:|
| 0 | $1/3$ | 0.688 |
| 1 | $1/2$ | 0.644 |
| 2 | $5/9$ | 0.665 |
| 3 | $3/5$ | 0.680 |
| 4 | $5/8$ | 0.692 |
| 5 | $2/3$ | 0.689 |

The table is justified in section 4. In particular every $m$ qualifies for the denominator problem, since it is odd, deficient and a square.

**Unconditional alternative.** For each such $m$ at least one of the following holds.
$$
H(m)>10^{16}D(m)^3\qquad\text{or}\qquad E G> k^{k/4}.
$$

To prove this, set $h=\sum_{p\mid m}v_3(a_p+1)$. Then $U(m)\mid3^h E G$. At 3 this follows by lifting the exponent. At each retained prime the positive excess of the valuation of $\sigma(m)$ over that in $m$ is at most the old excess for $Z$. At each discarded prime $G$ covers the incoming valuation up to $a_q$ and the old excess covers the rest. All other primes are covered by $E$. Hence $D(m)\le3^h E G$.

For $p\ge7$ and $a\ge2$,
$$
p^{a-1}/3^{3v_3(a+1)}\ge p/27
$$
since $p^{a-2}\ge((a+1)/3)^3$ by induction from 2. The $i$-th prime in the support of $Z$ is at least $6i+1$ and at most $y/6$ primes were discarded. It follows that
$$
\frac{H(m)}{3^{3h}}\ge\frac{6^k k!}{27^k y^{y/6}}>10^{16} k^{3k/4}.
$$
For the strict inequality take logs and use $\log(k!)\ge k\log k-k$, $1+\log(9/2)<2.51$, $\log k>11.8$, $y<k$ and $y/k\le10/k^{1/3}<10/50$. The remaining fraction of $k\log k$ is at least $1-2.51/11.8-10/(6\cdot50)-16\cdot3/(147147\cdot11)>0.75$. Substitution proves the alternative.

**Application to the 7 branch.** Take $Z$ to be the product of the full components on primes 1 modulo 3 of an odd harmonic $n$ with $7\mid n$ and $\tau(n)$ a power of 3. The non-3 factors of $\sigma(Z)$ lie on these primes and divide $Z$ to sufficient multiplicity by harmonicity of $n$, so $E=1$. Section 1 supplies the required $k$. For each row keep the $j$ largest $w_q$ among the small primes, or all if fewer exist. If the denominator bound holds for that divisor, then
$$
\sum_{q\in B}w_q\log q\ge\log G>\tfrac14 k\log k.
$$
Since $\theta(y;3,1)<0.59 y$ by section 4, there must be at least $j+1$ distinct primes $q\le10 k^\alpha$ with
$$
a_q\ge w_q>\frac{k^{1-\alpha}\log k}{24}.
$$
Thus either one of six explicitly selected divisors disproves the bound or all six concentration tests hold. In row zero even the contributions from sources above $10k^{1/3}$ alone exceed this valuation threshold at some small prime. The later rows allow the retained small sources too. These are conditional constraints on cancellation, not evidence of a contradiction.

For an odd perfect $N$, one can instead take $Z$ to consist of the full even-exponent components on primes 1 modulo 3 if there are enough of them. Then $E\mid N/Z$ by $\sigma(Z)\mid 2N$ and oddness. In this application $E=1$ is not guaranteed. The distinction is essential.

## 4. Proof of the deficiency estimates

The only analytic input is [Ramaré and Rumely, Primes in arithmetic progressions, Theorems 1–2 and Tables 1–2](https://ramare-olivier.github.io/Maths/rumely.pdf). With $\theta(u)=\sum_{p\le u,\ p\equiv1\bmod3}\log p$ it gives
$$
|\theta(u)-u/2|\le R(u)=0.00228u+1.8\sqrt u
$$
for $u\ge1$. Use $1.798158\sqrt u$ through $10^{10}$ and $0.004560u/2$ thereafter. In particular $\theta(y)/y<0.59$ for $y\ge500$.

Put $t=\log k$ and $X=k^{7/6}$. Bound $\log I(m)$ by summing $\log(p/(p-1))$. The retained small primes cost at most $c_j$, the log of the product of $p/(p-1)$ for the first $j$ eligible primes. For larger primes replace $1/(p-1)$ by $1/p$, paying at most $1/(y-1)$ in total by telescoping. The primes above $X$ now cost at most $k/X$. For $(y,X]$ apply partial summation to $g(u)=1/(u\log u)$ against $\theta$. The absolute error is bounded by
$$
g(X)R(X)+g(y)R(y)+\int_y^X(-g'(u))R(u)du
=2g(y)R(y)+\int_y^Xg(u)R'(u)du.
$$
The square-root derivative contributes at most $1.8/(\sqrt y\log y)$ in the last integral. Combining terms gives
$$
\log I(m)\le c_j+0.50228\log\frac{7t/6}{\alpha t+\log10}
+\frac{0.00456}{\log y}+\frac{5.4}{\sqrt y\log y}
+\frac1{y-1}+e^{-t/6}.
$$

The log of the ratio increases with $t$. The remaining variable error terms decrease. Split at $t=20$ for row zero and $t=18$ in other rows. Before the split use the ratio at the split, afterward use its limit. Use the error terms at $t=11.8$ before the split and bound $e^{-t/6}$ at the split afterward. In row zero also improve the other errors after the split using $y>7500$. The checker certifies the bounds with rationals. It compares exponentials by summing through degree 100 and bounding the remainder by the last term, valid for the arguments through 24. Both bounds in each row are strictly below the displayed value, which is less than $0.693<\log2$.

## 5. Reproduction and proof obligations

Run `python3 -B verify.py` with assertions enabled in the extracted directory. It needs Python 3.9 or later and no third-party packages. Compare with checks.log. The tree was discovered by exploring factors of $f(p)/3$ in batches, then adding selected large children that force another copy of 7. Only the listed edges are needed. The primality proof in orders.txt lists each candidate $r$, a witness $a$ and the distinct prime factors of $r-1$. The verifier checks complete division by previously proven primes, $a^{r-1}=1$ modulo $r$, and $a^{(r-1)/q}\ne1$ for each prime $q\mid r-1$. Thus the order is $r-1$ and $r$ is prime. The base sieve goes through one million. The older small-prime paths used only at the end of section 2 are included separately under paths. Run `python3 -B paths/check_paths.py` to check their coverage and return arrows to 7.

The scripts check finite certificates and numerical comparisons. The iteration, valuation arguments, divisibility after deleting components, partial summation and progression theorem need separate mathematical or formal verification.

**Next investigations.** Try to rule out the concentration tests using the layer cutoff $i\le v_3(q-1)$ from section 2. In particular, the first row can only receive factors from large sources and low enough layers, even when the sources have arbitrarily large exponents. Another route is to prove that the iteration from 7 visits infinitely many primes. That would exclude this branch of the power-of-three divisor-count problem. The 7-free branch and the reverse implication from the nonexistence of odd perfect numbers to Ore's conjecture would still need separate arguments.
