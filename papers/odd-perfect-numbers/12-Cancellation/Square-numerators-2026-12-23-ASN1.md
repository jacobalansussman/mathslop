# How large must the higher exponents be if a square numerator is too small?

23 December 2026 · ASN1 · MathSlop odd perfect numbers · AI-assisted research draft for independent review

[Checker](verify_ASN1_20261223.py) · [Recorded output](Square-numerators-2026-12-23-ASN1.log) · [Series](README.md)

## The question and the result

Use the [square-numerator problem of LP2 and SN3](Square-numerators-and-Euler-returns-2026-12-21-SN3.md). Let $m=Q^\alpha s$ be odd, $Q$ prime, $Q\equiv\alpha\equiv1\bmod4$, $\gcd(Q,s)=1$, and $s$ a square with at least two distinct prime factors. Call its exact prime powers regular. Write

$$
I(m)=\frac{\sigma(m)}m=\frac{2A}{D}<2,\qquad
\gcd(2A,D)=1,\qquad b=\min_{p^a\parallel s}p^a.
$$

Here $A$ is odd. The conjecture predicts $A\ge b$ whenever $A$ is a square. We work on the range $I(m)>4/3$, which contains all deletions of a regular component of an odd perfect number. Put

$$
V=\prod_{\substack{p^a\parallel s\\a\ge4}}p^a,\qquad
E=\Omega(V)=\sum_{\substack{p^a\parallel s\\a\ge4}} a.
$$

$\Omega$ counts prime factors with multiplicity. The Euler exponent is excluded. No coprimality of $A$ with $m$ is required for the main result.

**Theorem 1 (computer-assisted).** If $4/3<I(m)<2$ and $A=L^2<b$, then

$$
\boxed{E\ge 10,\qquad A<13^E,\qquad \log m<2^{18E}.}
$$

In particular the square-numerator conjecture holds throughout this abundancy range, at every size, when the regular part consists of any number of exact squares together with either at most two fourth powers or one sixth or eighth power. The proof of $A<13^E$ for $E\ge8$ does not use the branch computation.

**Theorem 2 (deletion).** Delete the smallest regular component $A=r^{2j}$ of a hypothetical odd perfect number $N$ and call the retained integer $m$. If $r\ge5$, then $A<3^E$. The prime 3 deletion is covered by Theorem 1.

**Status.** These statements bound a family of possible failures for every fixed $E$. They leave the unrestricted $10^{1333}$ cutoff, general finiteness and odd-perfect-number existence open. The proofs combine classical theorems, elementary arguments and the finite certificate here. No Lean verification or priority claim is made.

## 1. Why the target is meaningful

Multiplicativity gives $I(m)=2A/\sigma(A)$ for the deletion in Theorem 2, in lowest terms. Indeed $\sigma(A)$ is odd and prime to $r$. Thus $A<b$, and $I(A)<r/(r-1)\le3/2$ gives $I(m)>4/3$. By [Nielsen's ten-prime theorem](https://mathdept.byu.edu/~pace/BestBound_web.pdf), at least eight regular components remain, so $m>A^8$ and $N<m^{9/8}$. By [Ochem and Rao](https://www.lirmm.fr/~ochem/opn/opn.pdf), $N>10^{1500}$. It follows that

$$
m>10^{4000/3}>10^{1333}.
$$

Consequently a square-numerator proof just for these large $m$ in the stated abundancy range would suffice. The size of $m$ gives no such lower bound on $A$ by this argument.

## 2. Counting square components without an Euler exponent

Let $W_i$ be the primes $p$ with $p^2\parallel m$ and $p\equiv i\bmod3$ for $i=1,2$. In a failure, $A<D<3A/2$, so $L\ge3$. Every such $p$ exceeds $L$ and $3^2$ cannot occur. Write $k=|W_1|$, $j_2=|W_2|$, $w=k+j_2$ and $\Omega_1(x)=\sum_{q\equiv1\bmod3}v_q(x)$ over primes.

**Lemma.** For every failure,

$$
k\le v_3(AV),\qquad
j_2\le 2k+\Omega_1(AV)+1,\qquad
w\le 3\log_3 A+3E+1. \tag{1}
$$

For every odd prime $z$ we have the exact accounting identity

$$
v_z(D)+\sum_{p^a\parallel m}v_z(\sigma(p^a))=v_z(A)+v_z(m). \tag{2}
$$

Set $F(x)=x^2+x+1$. Each $W_1$ row contains exactly one 3. For $p\in W_2$ each prime factor of $F(p)$ is 1 modulo 3, by multiplicative order. Unless $F(p)$ is a power of $Q$, select one factor different from $Q$. Those selections have to fit simultaneously in the $2k$ copies at $W_1$ and the $\Omega_1(AV)$ copies elsewhere. In particular, coincident choices at a prime consume separate copies.

There is at most one uncharged row. The [Nagell–Ljunggren theorem, Theorem NL(ii)](https://journals.msp.org/mscand/article/download/659/658) for length 3 excludes $F(p)=Q^d$ with $d>1$ because its sole positive base $>1$ is 18. For $d=1$, strict increase permits only one $p$. This proves the first two inequalities. The last follows by counting each factor of $A$ or $V$ with weight at most three. When $3\nmid V$ it improves to

$$
w\le 3\log_3 A+E+1. \tag{3}
$$

The saving over charging $Q^\alpha$ by size is that the entire unrestricted Euler column costs one row. The argument also works with a composite square $A$. It allows a prime to occur on both sides of (2).

## 3. The logarithmic bound

Suppose $E\ge8$ and $A\ge13^E$. For a high regular component put $t_p=a_p/E$. These fractions sum to one. Since $p^{a_p}>A$, we have $p>13^{1/t_p}$ and $p\ge17$. Thus $3\nmid V$.

For $0<t\le5/6$ the function $13^{-1/t}/t$ increases and its endpoint is below $1/17$ by $13^6\cdot5^5>102^5$. If every $t_p\le5/6$, sum $1/p<t_p/17$. Otherwise one base contributes at most $1/17$ and the rest have $t_p<1/6$. Applying the same increasing ratio at $1/6$ gives

$$
\sum_{p\mid V}\frac1p\le\frac1{17}+13^{-6}.
$$

By (3) the exact squares contribute at most

$$
\frac{6\log_3 L+2\log_{13} L+1}{L}<\frac{80}{13^4},
$$

since $L\ge13^4$, $13^4<3^{10}$ and the expression decreases. The sum of the two bounds is less than $1/16$. Now $\prod(1-1/p)\ge1-\sum 1/p$ and $Q\ge5$ give $I(m)<(5/4)(16/15)=4/3$, a contradiction. This proves the logarithmic assertion for the entire unbounded range of $E$.

## 4. Small exponents, including the two fourth powers

It remains to exclude regular exponents in $\{2,e\}$ with at most $h$ copies of $e$, for $(e,h)=(4,2),(6,1),(8,1)$. These include every possibility with $E<10$.

**Infinite tail.** For the first two families and $L\ge8000$ we have $3\nmid V$ and $w\le6\log_3 L+9$. Thus $w/L\le63/8000$ by monotonicity. The product of the high abundancies is at most $21/20$. In the sixth-power case the base exceeds 20. In the fourth-power case each base exceeds $\sqrt{8000}$ and $(89/88)^2<21/20$. Even after including the Euler factor, the upper bound is

$$
\frac54\frac{21}{20}\frac{8000}{8000-63}<\frac43 .
$$

For a single eighth power, Section 3 with $E=8$ gives $L<13^4=28561$. The no-higher-power case is already included in the first family.

**Finite part.** The accompanying checker handles every odd $3\le L<8000$ for the first two families and $3\le L<28561$ for the third. It never enumerates a range of $m$ or assumes a maximal Euler exponent. Its coverage proof follows.

1. Bound $k$ by $K=v_3(A)+e\,\mathbf1_{3^e>A}$. Bound $j_2$ by $J=2K+\Omega_1(A)+he+1$ using (1). A regular abundancy upper bound multiplies $p/(p-1)$ over the first $h$ odd primes with $p^e>A$ and the first $K,J$ primes above $L$ in the appropriate residue classes. Duplicating a prime in these independent bounds is safe because it only enlarges the product.
2. $(Q+1)/2$ divides $\sigma(Q^\alpha)/2$ and is coprime to $Q$. Every prime $p$ in this half with $p^e\le A$ must divide $A$. This gives a lower bound $q_0$ by taking the first prime $1\bmod4$ passing this test. For $Q\ne5$ use $Q\ge\max(q_0,13)$.
3. If $Q-1$ is a power of two then any regular row supplying $Q$ must have base $1\bmod Q$, since the row length is odd. Lifting gives valuation $v_Q(a+1)$. Among lengths 3, 5, 7, 9 and $Q\ge5$ of this type, only length 5 at $Q=5$ can contribute, once per fourth power. Write $c=h$ for $e=4$, zero otherwise. Hence $\alpha+v_Q(A)\le v_Q(D)+c$. In particular $Q=5$ cannot divide $A$ since $A$ is square, $c\le2$ and $D$ is coprime to $A$. If $Q=5$, split $\alpha=1$ and $\alpha\ge5$, using $6/5,5/4$ as upper bounds and requiring $5^{\max(0,1-c)}$ or $5^{5-c}$ to divide $D$, respectively.
4. For each resulting total upper bound $U$, take every odd $D$ coprime to $A$ with $A<D<3A/2$ and $2A\le DU$, subject to the divisibility just described. The extra filter below applies before taking the union in the eighth-power family. The union can forget which case introduced $D$. This enlarges the search.
5. Start the input count $u$ with $D$. For each assigned regular prime or fully specified Euler prime add known odd factors of its divisor sum, with verified multiplicities. For an Euler prime of unresolved exponent add only factors of $(Q+1)/2$. For primes with $Q-1$ a power of two enumerate all allowable exponents using step 3. A partial factorization only weakens this forward test. In (2), $u_p>v_p(A)$ forces $p$ into $m$. Reject an overrun at a specified exponent. Otherwise pick a forced unassigned prime with fewest available roles and try every viable role. Respect the exponent limits, the remaining slots and $p^a>A$ for regular components. A prime can receive only one role. At 3 tighten the remaining $W_1$ count to $v_3(A)$ plus the assigned or still possible exponent of 3 minus $u_3$. No missing row can undo an overrun.
6. Divide the target $2A/D$ by all fully assigned abundancies to form the remaining ratio. Reapply the bounds of steps 1–3 to available slots. A fixed Euler prime of unknown exponent contributes between $(Q+1)/Q$ and $Q/(Q-1)$. When the only open rows are exact squares, no new row can send a factor $2\bmod3$. For an assigned prime in that class recompute (2) using complete divisor sums and reject any mismatch.
7. If no unassigned prime is forced, divide the remaining ratio by the upper bound of an already assigned unresolved Euler component, if present. Call the result $g$. Every such branch reaching this test has $g>1$, asserted in the code. If at most $n$ further bases are available, the least one $p$ satisfies $p\le ng/(g-1)$. Indeed for $p>n$, their product of abundancies is at most $1/(1-n/p)$, and for $p\le n$ the bound is automatic. Try all eligible least primes and their roles, recording a strict lower bound for further unassigned primes. When the Euler prime is unassigned it also obeys the current lower bound. The code checks that the prime table covers every such interval. A failed assertion would leave the proof incomplete.

**Extra eighth-power filter.** For $e=8$ both possible regular lengths are powers of 3. Thus all prime divisors of regular sums are 3 or 1 modulo 3. If $Q=5$, then $5^\alpha\mid D$. With $H=\sigma(5^\alpha)/2$, equation (2) forces each regular component based at a prime $2\bmod 3$ to divide

$$
H\frac{D}{5^\alpha}=\frac{A}{I(s)}<A.
$$

This contradicts the minimum condition, so in that case no such regular bases are allowed. For each possible eighth-power base $p$ with $p^8>A$, a prime $r\le L$ occurring in $\sigma(p^8)$ beyond $v_r(A)$ must belong to $m$. It cannot be a square base, and the sole higher slot is already at $p$, which does not divide its own sum. Hence $r$ must be $Q$. At most one such prime is possible, with the correct congruence and lower bound. When $Q=5$ none is possible. The checker tests the first 40 odd primes for this necessary condition. If none passes, the 41st is a valid lower bound. The resulting upper bound on the higher abundancy also covers the absence of an eighth power. Neither the excluded primes nor the restriction on $W_2$ is imposed on other families.

Every extension consumes a role. A true solution would preserve at least one branch at every step. No branch survives. Counts refer to the runs as distributed. A denominator represents an $(L,D)$ pair, and the three runs overlap.

| Allowed higher powers | Values of $L$ entering recursion | Denominators | Visited states | Closed leaves |
|---|---:|---:|---:|---:|
| Up to two fourth powers | 207 | 94,962 | 436,767 | 254,871 |
| Up to one sixth power | 556 | 108,639 | 347,033 | 168,016 |
| Up to one eighth power | 105 | 65,022 | 165,311 | 87,204 |

The largest floor of the step 7 bound was 439. The checker uses exact integers and rational numbers. SymPy primality decisions are confined to its [deterministic range below $2^{64}$](https://docs.sympy.org/latest/modules/ntheory.html#sympy.ntheory.primetest.isprime). Large unverified residual factors are ignored. No probability estimate or numerical approximation enters the exclusions.

## 5. Bounding the whole integer at fixed $E$

The distinction between $A$ and $m$ matters. To transfer the bound, expose prime powers in increasing order, using the limit of the Euler factor as in the [fixed-slack argument](Fixed-slack-finiteness-2026-12-22-FS27.md). Here only one component has unbounded exponent at fixed $E$.

Give every regular base $p$ a mark at $p$ of weight $a_p$. Give $Q$ two marks of weight one, at $Q$ and $Q^\alpha$, in that order in case of a tie. Let $k_0$ be the number of marks. Maintain the product $M$ of exposed marks raised to their weights, initially 1. The approximate abundancy $P$ omits unexposed bases, takes exact exposed regular factors, and uses $Q/(Q-1)$ between the Euler marks. After the second mark use the exact Euler factor.

Before each next mark $x$, the denominator of $P$ is at most $M$. A product without a limit factor is strictly below $I(m)$ while a base remains unexposed. With the limit factor, $v_2(P)<0$ because each regular factor is odd over odd, whereas $v_2(I(m))=1$. Consequently

$$
\frac1{DM}\le |I(m)-P|\le \frac{4k_0}{x}.
$$

Indeed deleting any unexposed base $p\ge x$ from the true product costs at most $2/(p-1)\le3/x$. Replacing the Euler factor by its limit adds at most $2/(Q^\alpha(Q-1))\le1/x$ when that mark is pending. Thus $x\le4k_0DM$. Setting $C=4k_0D$, exposing a mark of weight $a$ replaces $CM$ by at most $(CM)^{a+1}$. At completion $M=Qm$. It follows that

$$
m\le (4k_0D)^{4\prod_{p^a\parallel s}(a+1)}. \tag{4}
$$

By (1) and $A<13^E$, $w\le 11E+1$ and $3^w\le3(39^3)^E$. Therefore $k_0\le w+E/4+2\le12E$. Since $a+1\le(3/2)^a$ for $a\ge4$, (4) gives

$$
\log m< 48 E\left(\frac32\,39^3\right)^E < 2^{18E}.
$$

Here $\log(96E\,13^E)<4E$ for $E\ge8$. For the last comparison $(3/2)39^3<(7/10)2^{17}$ and $48E(7/10)^E<2^E$ at 8 and thereafter by ratios. This proves Theorem 1. In particular any sequence of distinct failures in the stated range must have $E\to\infty$, regardless of the behavior of $L$.

## 6. The sharper deletion bound away from 3

In Theorem 2, $I(m)>8/5$ since $r\ge5$. Suppose $A\ge3^E$. A regular component at 3 would be at most $3^E$ if high, or 9 if an exact square. Both contradict $b>A$. Thus $3\nmid mA$, so $W_1$ is empty. Also $Q\ne5$, since $(5+1)/2$ would send 3. Hence $Q\ge13$. By (1),

$$
w\le E+2j+1\le4\log_3 L+1.
$$

For each high base use $a_p\log p>E\log3$ and the decrease of $(\log p)/p$ for $p\ge5$ to obtain

$$
\sum_{p\mid V}\frac1p \le \frac{\log 5}{5\log 3}<\frac{22}{75}.
$$

The final strict inequality follows from $5^{15}<3^{22}$. For $L\ge1000$, $w/L\le27/1000$. Since $22/75+27/1000<1-(13/12)/(8/5)$, the total abundancy would be below $8/5$.

For smaller $L$, $E\ge8$ and $L^2\ge3^E$ imply $81\le L<1000$ and $E\le12$. The routine `extra_check` takes all odd prime powers $L=r^j$ in this range with $r\ge5$ and all partitions of such $E$ into even parts at least 4. At each part $a$ use $p/(p-1)$ for the least odd prime with $p^a>L^2$. Allow repeated choices. For the square rows take the first $E+2j+1$ primes above $L$ that are 2 modulo 3. Include $13/12$ for the Euler factor. All 720 bounds are below $1.4727$, proving Theorem 2. In fact the calculation requires only the same shape of $A$ and $I(m)>8/5$.

## 7. Recursion with unbounded exponents and cyclotomic symmetry

The count in (1) treats a target of exponent $a$ as $a$ available copies. We can instead count how many sources can use the same small set of primes, independently of their exponents. The following result applies to mixed lengths, and does not require a square numerator or the computer search.

Fix an odd prime $\ell$ and let $\mathcal R_\ell$ contain the regular bases $p$ with $\ell\mid a_p+1$. Every such row contains the factor $\Phi_\ell(p)=1+\cdots+p^{\ell-1}$. Its possible primes other than $\ell$ belong to

$$
T=\{q:q\mid Am,\quad q\equiv1\bmod\ell\}.
$$

Put $c_q=v_q(Am)-v_q(D)$, using (2). For any $B\subseteq T$, $t=|B|$, the following bound holds simultaneously for all choices of $B$:

$$
\boxed{|\mathcal R_\ell|\le \sum_{q\in T\setminus B} c_q+C_\ell(t)},\qquad
C_\ell(t)=(\ell-1)^t\,2^{8(t+(\ell-3)/2+2)}. \tag{5}
$$

Each row using a prime of $T\setminus B$ consumes at least one of those copies. Consider all remaining $p$. Put $\zeta=\exp(2\pi i/\ell)$, $K=\mathbb Q(\zeta)$ and

$$
x_p=\frac{p-\zeta}{\bar\zeta-\zeta},\qquad x_p+\bar x_p=1.
$$

The norm of $p-\zeta$ is $\Phi_\ell(p)$. The denominator is supported only at the unique prime above $\ell$, since it is a unit times $1-\zeta^2$. For each $q\in B$, $q$ splits completely in $K$. At most one prime above $q$ divides $p-\zeta$ because the $\ell-1$ primitive roots modulo $q$ are distinct. Choose that prime, arbitrarily if unused. There are at most $(\ell-1)^t$ joint choices. This is where the symmetry of the conjugate roots matters. We need just one selected prime per rational target per choice.

For each choice the elements $x_p$ are units outside at most $t+1$ finite primes. By the unit theorem the rank is at most $(\ell-3)/2+t+1$ (the ordinary unit rank plus one for each allowed finite place). The map $x\mapsto(x,\bar x)$ is a group homomorphism, so the pair has the same rank bound, with no doubling for the second coordinate. By [Beukers and Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf), the number of pairs adding to one is bounded by $2^{8(\mathrm{rank}+1)}$. Distinct $p$ give distinct pairs. This proves (5).

**Reapplying the count.** Let $b_\ell$ count the regular bases outside $\mathcal R_\ell$ and let $\omega_\ell(A)$ count distinct primes of $A$ congruent to 1 modulo $\ell$. If a target $q\in T$ is itself in $\mathcal R_\ell$, then its own row contains $\Phi_\ell(q)$ divisible by $\ell$. Apply (2) at $\ell$ to get

$$
|T|\le b_\ell+1+\omega_\ell(A)+c_\ell.
$$

Here the 1 allows the Euler base. Taking $B=T$ in (5) bounds the entire support by a function of these counts and $\ell$. In a perfect number one takes $A=1,D=1$ in (2). For any fixed $\ell$, bounding $b_\ell+v_\ell(N)$ therefore suffices for finiteness by [Dickson's theorem](https://www2.math.ethz.ch/EMIS/journals/INTEGERS/papers/d14/d14.pdf). In an infinite sequence of distinct odd perfect numbers this sum must tend to infinity for every fixed odd prime $\ell$. The numerical constant is very large. The special one-column estimate of Section 2 is much stronger where it applies.

**Connection to recursive ATG.** In the project's terminology the first representation is the integer matrix of supplier valuations. Regrouping source blocks adds columns exactly, with no discount for permuting equal copies. The second representation keeps the choice of a prime ideal over each selected rational prime and ties the two coordinates by conjugation. The last step treats the selected targets as sources and applies the incoming constraint a second time. These operations explain the choice of inequalities. Their validity comes from the integer identities and the cited theorems.

## 8. The remaining obstruction

The cutoff is a bound on $m$. Even the effective inequality in (4) is enormous, and the current argument permits $E$ to increase. The first remaining exponent total is 10. Its two possible partitions are a single tenth power or one fourth and one sixth power. Already at this level the bound $A<13^{10}$ allows many values of $L$. A large integer can also retain a fixed small numerator while higher exponents change.

A concrete next target is the following inequality for the deletion with its exact denominator $D=\sigma(A)$. Find a uniform upper bound on $E$ for these deletions, or force a contradiction on a sequence with $E\to\infty$. Theorem 1 would turn the former into finiteness. Getting below the desired cutoff still requires a sufficiently sharp size bound or a separate exclusion of the bounded cases. The inequalities above supply necessary tests and do not by themselves give that bound.

### Reproduction

Use Python 3.11 or later with SymPy 1.14 and assertions enabled. From this directory run

~~~sh
python3 -B verify_ASN1_20261223.py
~~~

Compare standard output with the linked log. The program checks the finite branches, the small external prime-power range and selected rational constants. It does not verify the imported theorems or the general proofs. The results are a draft for independent checking.
