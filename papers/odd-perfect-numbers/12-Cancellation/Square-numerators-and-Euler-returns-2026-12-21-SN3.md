# Square numerators and reciprocal transfers through the Euler prime

21 December 2026 · SN3 · Research draft for independent review

**Status.** Sections 1–4 give elementary deductions. Section 5 records two finite scans and their limits. The square-numerator conjecture and nonexistence of odd perfect numbers remain open. There is no assumption about abc, a height inequality, proof complexity, or a classification of perfect powers. No claim of priority or Lean verification.

The two main results address different obstructions. Only one prime can remove excess from a square's reduced numerator. Also, for any regular component and the Euler component, the product of the two fractions of exponent demand they supply to each other is strictly less than $1/3$. This gives a bound for simultaneous returns with arbitrary branching in Section 4.

## 1. What survives adding the Euler component

Use the [LP2 conjecture, Section 5](Linked-primes-and-deletions-2026-12-21-LP2.md). Write $s=t^2$, with $t$ odd and divisible by at least two distinct primes. Let $Q$ be prime, $Q\equiv\alpha\equiv1\bmod 4$, $Q\nmid t$, and $m=Q^\alpha s$ deficient. Set

$$
b=\min_{p^a\parallel s}p^a,\qquad S=\sigma(s),\qquad
S/s=B/C,\qquad \sigma(m)/m=2A/D
$$

in lowest terms. Throughout, $p^a\parallel s$ uses a prime base and positive exact exponent. The conjecture is that square $A$ implies $A\ge b$. In a hypothetical odd perfect number $N$, removing the smallest regular component $X$ gives $A=X$, $D=\sigma(X)$ by multiplicativity and coprimality. Thus even the case of an external prime power $A$ would suffice for a contradiction.

Put $H=\sigma(Q^\alpha)/2$, $g=\gcd(B,Q^\alpha)$ and $d_0=\gcd(H,C)$. Since $\gcd(B,C)=\gcd(H,Q)=\gcd(Q,C)=1$, the exact formulas are

$$
A=\frac B g\,\frac H{d_0},\qquad D=\frac C{d_0}\,\frac{Q^\alpha}{g}. \tag{1}
$$

Write $\mathrm{sf}(z)$ for the product of primes occurring to odd exponent in $z$, and $W(z)=z\,\mathrm{sf}(z)$. Thus $W(z)$ is the least square divisible by $z$ and divides every such square. Put $R=B/Q^{v_Q(B)}$.

**One common prime.** For a square counterexample,

$$
W(R)=\frac{W(B)}{Q^{2\lceil v_Q(B)/2\rceil}}\mid A,\qquad W(R)<b. \tag{2}
$$

Indeed $R\mid B/g\mid A$. If $W(B)\ge b$, the prime must divide $B$. If $W(B)\ge b^{1+1/j}$ for an integer $j\ge1$, at most $j$ distinct $Q$ can survive (2), irrespective of their exponents. Otherwise $j+1$ disjoint prime-power factors of $W(B)$ each exceed $W(B)/b$, giving a product greater than $W(B)$. In particular $W(B)\ge b^2$ leaves at most one prime.

**Exact recovery when $\alpha=1$ and $Q\mid B$.** If $A$ is square, then $Q$ is the largest prime occurring to odd exponent in $B$. Indeed $H=(Q+1)/2<Q$. No prime at least $Q$ occurs in $H/d_0$. Thus $v_Q(B)$ is odd and every larger prime has even exponent in $B$. Furthermore

$$
\mathrm{sf}(B/Q)\mid H/d_0,\qquad
A=W(B/Q)\,v^2
$$

for some positive odd integer $v$, by parity at every prime. This gives a unique candidate for this branch even without a size test. It need not give a counterexample. For $t=13\cdot61$, $B=9\cdot97$, $C=793$, the recovered $Q=97$ gives $H=49$. Although $W(B/Q)=9<169$, $A=441>169$ is square. For $Q\nmid B$, (1) still forces $W(B)\mid A$ if $A$ is square. No universal bound $B\ge b$ is assumed.

The earlier nonsquare exception $t=13^2\cdot191$, $Q=30941$, illustrates the value of the square test. Here $B=7\cdot31\cdot30941$. Even deleting the full $Q$ part leaves $W(7\cdot31)=47089>28561=b$. Thus this regular part cannot give a square counterexample with this $Q$ at **any** exponent.

## 2. A bound for overlapping groups of sources

It is possible to apply (2) before assembling all the factorizations. Here is an explicit rule for retaining the common prime and allowing overlapping groups. This is the transfer of the fractional covering idea in draft 26 to an integer problem. The direction of the weights is packing because we want a lower bound.

For a target prime $r$, put $c_r=v_r(s)$, also allowing $c_r=0$. Let $e_r(U)$ be the sum of $v_r(\sigma(p^a))$ from a subset $U$ of the regular components. Let $E_r=e_r(\mathrm{all})$ and define

$$
w_c(e)=2\left\lceil\frac{\max(0,e-c)}2\right\rceil.
$$

Choose nonnegative rational weights $\lambda_U$ with $\sum_{U\ni i}\lambda_U\le1$ for each source $i$. For a square numerator define

$$
z_r=\frac{c_r+1}{c_r+2}\sum_U\lambda_U w_{c_r}(e_r(U)).
$$

Then $z_r\le w_{c_r}(E_r)$ for every $r$. Consequently

$$
\boxed{\log A\ \ge\ \sum_r z_r\log r-
\max_{r\equiv1\bmod4,\ r\nmid t} z_r\log r.} \tag{3}
$$

The maximum is over primes with positive weight, or zero if empty. At most one prime is omitted **after** combining the groups. The stronger bound with $w_{c_r}(E_r)$ holds if totals are known. The right side of (3) is computable with exact rational exponents, so clearing denominators avoids any rounding of logarithms in a threshold test. This is a sufficient exclusion test. No size lower bound on its right side is known for general $s$.

**Proof.** Fix $c$, $E=E_r>0$. The sum of the weighted supplies is at most $E$. For $0<e\le E$,

$$
\frac{w_c(e)}e\ \le\ \frac{c+2}{c+1}\frac{w_c(E)}E. \tag{4}
$$

When $E\le c$ both sides vanish. For $c=0$ use $w_0(e)\le2e$ and $w_0(E)\ge E$. For $c\ge1$ restrict to $e>c$. If $E-c$ is odd, $w_c(e)/e\le1-(c-1)/e\le w_c(E)/E$. If $E-c$ is positive even and $e<E$, the ratio is at most $1-(c-1)/(E-1)=w_c(E)/(E-1)$. Now $E/(E-1)\le(c+2)/(c+1)$. The case $e=E$ is immediate. Multiply (4) by the weighted supplies and sum. At $r\ne Q$, square $A$ requires $v_r(A)\ge w_{c_r}(E_r)$ by (1). This proves (3).

**Sharp correction for this information.** Take $E=c+2$ unit suppliers, all subsets of size $E-1$, each weighted $1/(E-1)$. The weighted rounded sum is $2E/(E-1)$ while the true rounded total is 2. This attains the factor in (4) for arbitrary $c$. For example $3^2,29^2,61^2$ each send exactly one 13. At capacity one, each pair suggests two surplus copies after rounding. Weighting each pair by a half predicts three copies before the correction, whereas all three rows together require just two. This local example makes no claim about other primes.

**One actual incompatibility.** For $t=53\cdot151$, the two regular outputs are $7\cdot409$ and $3\cdot7\cdot1093$. Each singleton can separately pass the small-square test by deleting its own large prime, leaving $49$ and $441$, both below $b=2809$. These choices disagree. With weight one per singleton, (3) gives $A\ge 3\cdot7^2\cdot409=60123$ for square $A$, after dropping 1093. This holds for every Euler exponent. The shared 7 is charged twice in total, not four times.

**Representation cost.** Given the factorizations, an exact recursive merge on disjoint source lists adds whole valuation counts per target. Only after that merge should a count be rounded. The square test for an external target already has a parity obstruction. On each side of a cut allow one or zero copies independently at each of $h$ such primes. Even total at every prime has the $2^h$ by $2^h$ identity matrix, over any field. Individual slot permutations leave the profiles unchanged. For a fixed input, counts up to $E_r$ take $\lceil\log_2(E_r+1)\rceil$ bits per active target. A table of unknown profiles can grow exponentially. Formula (3) uses only one list of aggregate lower bounds and the largest eligible loss. It may lose force and does not assert small rank of the exact relation. A listed family of groups also incurs its actual incidence cost.

## 3. A strict one-third bound for reciprocal transfers

**Theorem.** Let $p,Q$ be distinct odd primes, $a>0$ even, $Q\equiv\alpha\equiv1\bmod4$, $\alpha>0$. Define

$$
k=\min(a,v_p(\sigma(Q^\alpha))),\qquad
\ell=\min(\alpha,v_Q(\sigma(p^a))).
$$

Then

$$
\boxed{3k\ell<a\alpha.} \tag{5}
$$

The truncations are at the actual exponent capacities. There is no assumption of perfection, deficiency, or a common exponent. For example, if one regular component supplies all copies of the Euler prime, it gets back **strictly less than one third** of its own exponent. The statement controls the product, so neither direction separately has to be below a third in general.

**Proof.** Suppose $3k\ell\ge a\alpha$. Both $k,\ell$ are positive. Put

$$
n=a+1,\quad d=(\alpha+1)/2,\quad T=p^k,\quad R=Q^d,\quad L=Q^\ell .
$$

Here $R$ is local to this proof. We have $L\mid p^n-1$ and $L\le\sigma(p^a)<(3/2)p^a$. Factor

$$
\frac{\sigma(Q^\alpha)}2=
\frac{Q^d-1}{Q-1}\,\frac{Q^d+1}{2}.
$$

The two factors are odd and coprime since $d$ is odd and the first divides $Q^d-1$. Hence $R=hT+\epsilon$, with $\epsilon=\pm1$ and $h$ a positive even integer. When $\alpha=1$, necessarily $\epsilon=-1$.

If $d\ge3$, then $T\le R/3$. For the first factor this follows from $Q-1\ge4$. For the second, if $p\nmid Q+1$ then $T\le(R+1)/(Q+1)$. If $p\mid Q+1$, then $v_p(Q^d+1)=v_p(Q+1)+v_p(d)$, obtained by expanding at $-1$ in steps of odd prime length. In detail, for an odd prime $u$, $(-1+p^j z)^u+1$ with $p\nmid z$ has valuation $j$ for $u\ne p$ and $j+1$ for $u=p$, since $p$ is odd. Thus $T\le d(Q+1)/2\le Q^d/3$ for $Q\ge5,d\ge3$ (start at 3 and increase $d$).

We will use both congruences below with $M=Q^{\min(d,\ell)}$. Modulo $M$ we have $hT\equiv-\epsilon$ and $p^n\equiv1$. Keeping the **same** cofactor $h$ gives

$$
\begin{aligned}
M&\mid p^{n-k}+\epsilon h,\\
M&\mid h^2-p^{n-2k} &&\text{if }2k\le n .
\end{aligned} \tag{6}
$$

Neither integer is zero by parity. Using $Q^\ell$ without the minimum in (6) would be invalid when $\ell>d$.

### Case 1. $2k>n$

Then $n-k\le a/2$ and $p^{n-k}\le T/p$. If $\ell\ge d$, then $M=R$. But $h\le(R+1)/3$ and $T/p\le(R+1)/6$. Their sum is below $R$, contradicting (6).

If $\ell<d$, necessarily $\alpha\ge5$, $\ell\ge\alpha/3$ and $\ell\ge2$. From $3k\ell\ge a\alpha$ and the upper bound on $L$,

$$
T>(2/3)^{\alpha/(3\ell)}Q^{\alpha/3}\ge (2/3)Q^{\alpha/3}.
$$

Therefore

$$
\frac{h}{L}<\frac{126}{125}\frac32 Q^{d-\ell-\alpha/3}<\frac59.
$$

Indeed $R\ge125$ and $d-\ell-\alpha/3\le-2/3$ for $\alpha=5,\ell\ge2$ and at most $-1$ for $\alpha\ge9$. Also

$$
\frac{p^{n-k}}{L}\le\frac{T^{3\ell/(2\alpha)}}{Q^\ell}
\le 3^{-1/2}Q^{-\ell(\alpha-3)/(4\alpha)}<\frac49,
$$

using $T\le R/3$ and $\ell(\alpha-3)/(4\alpha)\ge1/5$. Again the first integer in (6) has absolute value strictly between zero and $M=L$.

### Case 2. $2k<n$

The parity of $n$ excludes equality. Now $k\le a/2$ gives $\ell\ge2\alpha/3$, hence $\ell\ge d$ (including $\alpha=1$), and $M=R$. Since $k\ge a/3$, put $r=n-2k$ with $1\le r\le k+1$.

First $p^r<R$. This is immediate for $r\le k$. If $r=k+1$ then $a=3k$, so $k$ is even and at least two. If $pT\ge R$, then $h\le p-1$ by parity and $T\ge p^2$. The second congruence gives a positive integer

$$
j=(pT-h^2)/R<p.
$$

As $R=hT+\epsilon$, this implies $(p-jh)T=h^2+\epsilon j$. The right side has absolute value less than $p^2\le T$. Equality to zero would force $\epsilon=-1$, $j=h^2$, $p=h^3$, impossible. This proves the assertion.

The second congruence now implies $h^2\ge R+p^r$. Since $R=hT+\epsilon$ and $p^r\ge3$, we have $h>T$, in particular $R>T^2$. For $\alpha\ge5$ this yields

$$
Q^\ell < (3/2) p^a < (3/2) Q^{da/(2k)},\qquad
\ell-\frac{da}{2k}\ge\frac{\ell(\alpha-3)}{4\alpha}\ge\frac25.
$$

This contradicts $5^{2/5}>3/2$.

It remains to take $\alpha=1$, $Q=hT-1$. The positive integer $v=\sigma(p^a)/Q$ satisfies

$$
v\equiv-\frac{T-1}{p-1}\pmod T,\qquad
v\ge T-\frac{T-1}{p-1}\ge\frac{T+1}{2}.
$$

If $a<3k$, we get $\sigma(p^a)<T^3/(p-1)\le T^3/2$, contradicting $Q>T^2$. In the boundary case $a=3k$, we have $T\ge p^2$ and $Q<3T^3/(T+1)<3T^2-1$, so $h<3T$. The positive integer $j=(h^2-pT)/Q$ is less than 3 because $h^2<3hT$ and $pT>3$. Then

$$
h(h-jT)=pT-j,\qquad 0<c:=h-jT<p,\qquad
(p-jc)T=c^2+j.
$$

Here $0<c^2+j\le(p-1)^2+2<p^2\le T$, a final contradiction. This proves (5).

## 4. Consequences for all suppliers at once

**A second necessary test for the square problem.** For each $p^a\parallel s$ take $\ell_p=\min(\alpha,v_Q(\sigma(p^a)))$ and let

$$
K_p=\begin{cases}
a &\ell_p=0,\\
\min(a,\lfloor(a\alpha-1)/(3\ell_p)\rfloor)&\ell_p>0 .
\end{cases}
$$

By (5) the following integer divides $D$ and must be below $2b$ for any counterexample, since $A<D<2A$:

$$
D_0=Q^{(\alpha-v_Q(B))_+}
\prod_{p^a\parallel s}p^{(a-v_p(S)-K_p)_+},\qquad u_+=\max(u,0).
$$

Indeed the $p$-valuation remaining in the denominator is $(a-v_p(S)-v_p(H))_+$. Truncating $v_p(H)$ at $a$ preserves it. This jointly charges the residual exponent deficits, with the product over different targets representing disjoint valuations. It is an exclusion criterion, not a proof that a large deficit always exists.

**Deletion twice.** In a hypothetical odd perfect $N$ remove $p^a$ and $Q^\alpha$ together, leaving $s'$. The reduced numerator of $\sigma(s')/s'$ equals

$$
B'=p^{a-k}Q^{\alpha-\ell}.
$$

This follows by reducing $2p^a Q^\alpha/(\sigma(p^a)\sigma(Q^\alpha))$. As $k/a+\ell/\alpha\le 1+(k/a)(\ell/\alpha)<4/3$,

$$
B'>\min(p^a,Q^\alpha)^{2/3}.
$$

In particular if $Q$ disappears from $B'$ entirely then $B'>(p^a)^{2/3}$, supported on $p$ alone. If $p$ disappears, the symmetric lower bound holds on $Q$. This makes the extent of a hidden prime quantitative without searching the rest of the factorization.

**Repeated two-step returns.** Under exact odd-perfect balance write $f_p=\ell_p/\alpha$ and $g_p=k_p/a$ for every regular prime. Then $\sum_p f_p=1$. These are transition probabilities in the walk from a recipient to a supplier, sampling uniformly among exponent positions. A two-step return from $Q$ through $p$ has weight $u_p=f_pg_p$. By (5),

$$
\boxed{\sum_p u_p^2<\tfrac13\sum_p u_p\le\tfrac13.} \tag{7}
$$

There is no bound on the number of branches in this estimate and no product of shared primes. Two independent walks that must both return every two steps through the same intermediate prime have probability $(\sum_p u_p^2)^j<3^{-j}$ for $j$ such rounds, since the start is reset to $Q$. This is a bound on coincident routes. It cannot bound the ordinary total return away from one by itself.

**Reapply the test to the failure.** In the relaxed exponent ledger take $\alpha=12j+1$, four supply counts $(4j,4j,4j,1)$, each neighbor with $g_p=1$. Every product is strictly below a third. The sum of return weights is one and their sum of squares tends to a third. These are integer capacities, with no accompanying prime-power equations. Thus the local product inequality and the simplex constraint cannot yield a first-moment gap alone. In an actual odd perfect number, if the suppliers together with $Q$ form a proper subset, exact total return one is already impossible. Indeed all those suppliers would then receive everything from $Q$, making the subset's abundancy an integer multiple of 2. The relaxed example supplies no arithmetic counterexample and says nothing about proximity to one in actual networks.

## 5. Finite check up to a billion

Two implementations in this run agreed on the following inclusive range. They use different factor sieves, different choices of candidate divisors and different final arithmetic. They share the underlying mathematical reduction, so agreement cannot rule out an error in that reduction.

| Quantity | Count |
|---|---:|
| Odd $t\le10^9$ with at least two distinct prime divisors | 449,148,805 |
| Such $t$ with $s=t^2$ deficient | 441,195,922 |
| Deficient bases with $B<b$ | 0 |
| Pairs $(t,Q)$ with $Q\mid B$, $Q\equiv1\bmod4$, $Q\nmid t$ and $R<b$ | 2,450 |
| Of these, $W(R)<b$ (recorded by the first implementation) | 116 |
| Prime powers inspected before final size and deficiency filters (first implementation) | 2,474 |
| Deficient $m$ with $A<b$ | 1 |
| Deficient $m$ with square $A<b$ | 0 |

The only small numerator was again $t=32279$, $Q^\alpha=30941$, $A=17577=3^4\cdot7\cdot31$, $D=32279$, $b=28561$. There is no independent upper cutoff on $Q^\alpha$.

**Why the search covers all exponents.** Deficiency of $m$ implies deficiency of $s$. Both programs flag every $B<b$ and fail the range check if there is one. Given $B\ge b$, any $A<b$ needs $Q$ to divide every divisor $Y\mid B$ with $Y\ge b$, since otherwise $Y\mid A$. In particular $Q\mid B$ and $R<b$. Put $P=Q^{v_Q(B)}$. By (1), $Q^\alpha\mid P D$, so $Q^\alpha<2bP$. Both programs keep the nonsquare cases too. They consider every $Q,Q^5,Q^9,\ldots$ below this strict bound, even if (2) already fails.

The first program cancels regular denominators against the sorted rows and chooses a product $Y$ of residual factors. If the part of $B/Y$ coprime to $Y$ is at least $b$, no candidate can work. Otherwise it tries every prime factor of $Y$, and uses (1). The second program draws factors directly from $B$ by repeated gcd with successive divisor sums, forming $Y$. If $B/Y\ge b$, a candidate must divide $\gcd(Y,B/Y)$. The final check constructs $m,\sigma(m)$ with arbitrary-precision integers and reduces directly.

**Arithmetic bounds.** For $t\le10^9$, there are fewer than ten distinct odd primes in $t$ by multiplying the first ten. The abundancy of $s$ is bounded by $\prod_{i=1}^{10}(2i+1)/(2i)<4$. Hence $S<4\cdot10^{18}$, and on deficient bases $B<2t^2$. Trial division to $2t$ suffices. Sieve marking primes are below 44722. Since $b\le t$, $2bP<4\cdot10^{27}$. The first implementation uses unsigned 128-bit integers for this bound, $Q^\alpha$ and $H$, guarding each multiplication before exponentiation can exceed the limit. It multiplies the two factors of $A$ only when both are below $b$. The cast of a reported Euler component to 64 bits is asserted lossless. Both implementations require assertions enabled.

The [Python checks](verify_square_20261221_SN3.py) independently reduce 81,480 smaller Euler extensions, test (4), check the arithmetic examples and compare mixed return products for $p,Q\le5000$, even $2\le a\le100$ and allowed $\alpha\le61$. There were 3,558 mutually linked cases. None had $\alpha>1$ and $\ell\ge d$, so finite sampling gives no coverage of that proof branch. The earlier [LP2 checker](verify_linked_deletions_20261221_LP2.py) was also rerun and its output matched the saved log. The new range extends the former $t$ cutoff by a factor of 4,000.

### Reproduction

Use a 64-bit Linux system with GNU C++17, OpenMP, GMP C++ development files and Python 3.9+. The main scan uses several GB at the full limit. The argument 250000 gives a quick cross-check. The [log](square_checks_20261221_SN3.log) includes the additional argument 100000000. The programs are [main scan](scan_square_20261221_SN3.cpp) and [GMP audit](audit_square_20261221_SN3.cpp).

~~~sh
g++ -O3 -std=c++17 -fopenmp scan_square_20261221_SN3.cpp -o scan_sn3
g++ -O3 -std=c++17 -fopenmp audit_square_20261221_SN3.cpp -lgmpxx -lgmp -o audit_sn3
for n in 250000 100000000 1000000000
do
    ./scan_sn3 "$n"
done
for n in 250000 100000000 1000000000
do
    ./audit_sn3 "$n"
done
python3 -B verify_square_20261221_SN3.py
~~~

## 6. Research log and proof obligations

* The current obstruction is (1) with $W(R)<b$. The next useful step is to force the extra factor from $H/d_0$ to be large enough despite simultaneous absorption by $C$, or to exhibit a counterexample. The $t=793$ example shows why discarding $H$ will not work. At $\alpha=1$ and $Q\mid B$, one can test the single recovered $Q$ directly. At higher exponents, $H$ can introduce primes larger than $Q$, so the same recovery rule is unjustified. There is also no proof of $B\ge b$ beyond the scan. A failure of the broad conjecture would still leave the external prime-power case and the required identity $D=\sigma(A)$.
* The [cofactor pressure note](Full-transfer-cofactor-pressure-2026-12-21.md), [joint returns](Joint-returns-2026-12-21-JR40.md), [shared suppliers](Shared-supply-2026-12-21-SF5.md), and [LP2](Linked-primes-and-deletions-2026-12-21-LP2.md) supply the earlier questions. I revisited the original Odd-perfect-prime-overlap.pdf, reran verify_overlap.py successfully in default mode, and consulted Majority-cycles.pdf on strict majorities. The reciprocal argument in (6) uses the same cofactor twice, including the boundary $a=3k$. It does not use any global height input.
* Checked both proof-complexity branches through drafts 23–26, Counting witness orbits, A quadratic barrier for vtree rotations, A counterexample to the vtree product bound, and Transitive witness groups. The four accompanying finite test suites reproduced their expected outputs here. These are working inputs. Their general claims were not audited in full. Slot permutations eliminate labels, but different prime counts survive any such symmetry. Section 2 transfers the fractional-cover idea, tests the uncorrected rule, then corrects it at the level of each target. No field reduction of actual valuations is used. The identity submatrix explains why a tree rotation or a uniform rank bound cannot be assumed. The collision test in (7) retains a shared label across two copies of the walk. Repetition controls these copies without a growing exponent in the bound. The four-neighbor example rules out treating this as nilpotence of ordinary exchange.
* The inequality $D<2b$ implies $\sum_{p^a\parallel s}v_p(D)/a<1+\log_b2$. This still permits two half deficits. A bound involving the logarithm of the largest root still depends on an uncontrolled parameter.
