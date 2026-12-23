# One-way prime links and a sieve for reciprocal returns

23 December 2026 · FM50 · AI-assisted research draft for Jacob A. Sussman's MathSlop project

[Cancellation series](README.md) · [FM49](One-way-links-2026-12-23-FM49.md) · [Checker](verify_FM50_20261223.py) · [Run log](One-arrow-sieve-2026-12-23-FM50.log)

## Main results

Let $N$ be odd with $\sigma(N)=2N$. Write $p^{a_p}\parallel N$, $n_p=a_p+1$ and $S_p=G_{n_p}(p)$, where $G_n(T)=1+T+\cdots+T^{n-1}$. Draw $p\to q$ for each odd prime $q\mid S_p$. Write $r$ for the number of directed links without a reverse, allowing **all** reciprocal links at every vertex. Write $Q^\alpha$ for the Euler component and $k=(\alpha+1)/2$. All logarithms are natural unless marked otherwise.

* **Exactly one one-way link.** For $\alpha>1$, a short interval of residues modulo $Q^2$ and a simultaneous order test exclude every $Q\le10^8$. For $\alpha=1$, the tests through $Q\le10^6$ leave just $6361,271177,287257,318841,679033,747673,949513,978217$. These are finite exclusions. None of the eight is asserted to extend to a solution.
* **A bound at every fixed $r$.** Across all possible numbers with $r\le R$, the distinct possible Euler primes have convergent reciprocal sum. The same is true of the union of regular bases $p$ for which $a_p+1$ has a prime factor at most $(\log p)^a$, for any fixed $0<a<1/2$. Section 4 gives uniform estimates even when the labels change with the base. The underlying sieved sets are defined without assuming any perfect numbers exist.
* **A joint capacity bound without fixing $r$.** Outside a single set of primes of convergent reciprocal sum, each regular row with a prime factor of $a_p+1$ at most $(\log p)^{1/8}$ forces many one-way links to much smaller primes. In a dyadic interval these rows compete for the **same** small-prime exponent capacities. See (10)–(12).

The arguments use no abc conjecture. Section 4 uses classical quartic reciprocity and Siegel–Walfisz. There is no claim of priority or formal verification. Even the case $r=1$ remains open. Finiteness of a reciprocal sum is weaker than finiteness of the set.

## 1. The one-link alternative

The exact integer equations are

$$
\sum_p v_q(S_p)=a_q\quad(q\text{ odd}),\qquad \sum_p v_2(S_p)=1.
$$

Odd exponents give even rows, so exactly one exponent is odd. Pairing consecutive terms in that row gives $Q\equiv\alpha\equiv1\bmod4$. All other primes are called regular. If a regular $x$ supplies $y$, then $\operatorname{ord}_y(x)$ divides the odd length $n_x$.

Here are the parts of [FM49, §§2–4](One-way-links-2026-12-23-FM49.md) used below, with the argument recalled. Let $Y$ be the odd prime divisors of $Q^k+1$, so each $y\in Y$ receives from $Q$ and $\operatorname{ord}_y(Q)$ has 2-part exactly two. Either $y$ fails to supply $Q$, costing $Q\to y$, or it returns. On a return, consider the factors $\Phi_m(y)$ for $m>1$ dividing $n_y$. Each is 1 modulo $y$. If a factor contains an odd valuation at $Q$, another prime $z$ in that factor has even order modulo $y$, since products of odd-order units have odd order. Thus $y\to z$ cannot return. Different $y$ tested this way force distinct links.

Call a return silent when every such valuation at $Q$ is even. For $e=\operatorname{ord}_Q(y)>1$, the first occurrence is at $m=e$, with valuation $v_Q(y^e-1)$. Later occurrences at $eQ^j$ each have valuation one. If $e=1$, only the latter indices occur in the sum. These facts follow by lifting the exponent in $y^{e b}-1$ and differencing over divisors. In particular silence requires $v_Q(S_y)\ge2$ and $y^{Q-1}\equiv1\bmod Q^2$.

For $u$ prime to $Q$ use the additive observation
$$
 f(u)=\frac{u^{Q-1}-1}{Q}\pmod Q,\qquad f(uv)=f(u)+f(v).
$$
It vanishes on silent returns. For every prime $\ell\mid k$,
$$
 C_\ell=G_\ell(-Q)\mid Q^k+1,\qquad C_\ell\equiv1-Q\bmod Q^2,\qquad f(C_\ell)=1.
$$
The $C_\ell$ for distinct prime indices are coprime. A common prime would give order one for $-Q$ and would then have to divide both indices. Thus at $r=1$ either $k=1$ or $k=\ell^j$ with $\ell$ odd prime and $j\ge1$.

### The branch $k>1$

Exactly one $y_*$ in $Y$ is nonsilent or fails to return. It divides $C_\ell$ and all others return silently. Put $U=(Q+1)/2$. Any prime shared by $U$ and $C_\ell$ must be $\ell$, with valuation one in $C_\ell$, by lifting at $-Q\equiv1\bmod\ell$. Hence every prime of $U$ has odd order modulo $Q$. Indeed this holds on every return, and if $y_*=\ell\mid U$ it follows from $C_\ell\equiv1\bmod Q$ and the odd orders of all other factors of $C_\ell$. Consequently $2$ has odd order modulo $Q$ by $2U\equiv1\bmod Q$, and $Q\equiv1\bmod8$ by the quadratic supplement for 2.

If $y_*$ lies outside $U$ then $f(U)=0$. Otherwise $f(\ell)=1$ by $f(C_\ell)=1$, and $f(U)=v_\ell(U)$. Since $f(1+Q)=-1$, we obtain the simultaneous test
$$
\boxed{\operatorname{ord}_Q(2)\text{ odd},\qquad
 2^{Q-1}\equiv 1-bQ\bmod Q^2,\qquad
 b\in\{1\}\cup\{1+v_\ell(U):\ell\mid U,\ \ell\text{ prime}\}.} \tag{1}
$$

No bound on the remaining factorization is needed. Even enlarging the interval to $1\le b\le\lfloor\log_2 Q\rfloor+1$ leaves no hits through $10^8$ after the odd-order test. Of 1,439,970 primes $1\bmod8$ in range, 239,953 passed the order test. This finite assertion uses a sieve of Eratosthenes and ordinary modular powering.

### The branch $k=1$

Now $S_Q=Q+1$. No return can be silent because the column at $Q$ has capacity one. Thus $U=y^s$ for a single odd prime $y$. If $y$ failed to return, another prime would have to supply $Q$ without a reverse. This would cost a second link. Therefore

$$
Q=2y^s-1,\quad s\ge1,\quad d=\operatorname{ord}_Q(y)>1,\quad
d\mid n_y,\quad v_Q(y^d-1)=1. \tag{2}
$$
The order of 2 modulo $Q$ is odd since $2y^s\equiv1\bmod Q$. Thus $Q\equiv1\bmod8$. Quadratic reciprocity gives $1=(y/Q)=(Q/y)=(-1/y)$ and $y\equiv1\bmod4$. The exponent $s$ cannot simply be discarded. For example $Q=337=2\cdot13^2-1$ gives $d=21$.

The one exceptional arrow is $y\to z$ with $z\ne Q$ and $\operatorname{ord}_y(z)$ even. For $h$ the 2-part of that order, the exact layer constraints are
$$
v_z(\Phi_m(y))\equiv
\begin{cases}h/2&m=d,\\0&m\ne d\end{cases}
\pmod h \qquad(1<m\mid n_y). \tag{3}
$$
Indeed the projection to the 2-primary part of the units modulo $y$ kills every regular returning target. It sends $Q\equiv-1\bmod y$ to the involution. This prime occurs once, in layer $d$. In particular, an even-order target found in a smaller layer cannot be dismissed as the sole exception without checking both layers.

## 2. A forced collision at $Q=184153$

Here is a small certificate in terms of the number of primes it uses. Put
$$
 y=92077,\quad u=250107389249,\quad d=7673.
$$
All four numbers including $Q$ are prime. The four orders
$$
 \operatorname{ord}_Q(y)=\operatorname{ord}_u(y)=
 \operatorname{ord}_y(u)=\operatorname{ord}_Q(u)=d \tag{4}
$$
are checked by trial division for primality and by modular powers. The column at $Q$ forces $d\mid n_y$ by (2). Thus $y$ supplies both $Q$ and $u$. Since $\operatorname{ord}_y(u)$ is odd, $u$ cannot be the exceptional target in (3). It must return, forcing $d\mid n_u$. Now $u$ also supplies $Q$. The two rows demand at least two copies of $Q$ against capacity one.

In particular the necessary divisibility tests on the two rows can each hold on their own. Choosing $n_y=n_u=d$ even passes the three individual requirements $y\to Q$, $y\to u$, $u\to y$. It is precisely the requirement at the common target that fails. This illustrates why the division of a prime's remaining exponent between blocks must be retained across recursion.

**Finite search.** For every $Q\le10^6$ the checker starts from (2), including prime powers. In a row with known length multiple $M\mid n_x$ it tests $q\mid G_M(x)$ using the exact congruence, with the separate case $x\equiv1\bmod q$. Such divisibility persists because $G_M\mid G_{n_x}$. For the required reverse $q\to x$ it records
$$
 n_q\equiv0\pmod{\operatorname{ord}_x(q)}
 \quad\text{if }q\not\equiv1\bmod x,\qquad
 n_q\equiv0\bmod x\quad\text{otherwise}. \tag{5}
$$
The second case follows directly by summing ones. All required divisors of one length are merged by lcm. A second supplier at $Q$ is fatal. An even order at a regular source other than $y$ is fatal. At $y$, only one such target besides $Q$ is allowed and (3) must hold on the tested layers. To check it, put $e=\operatorname{ord}_z(y)$. We need $d=e z^j$ with $j\ge0$. If $j\ge2$, the preceding positive lift has valuation one outside $d$, impossible. For $j=1$ one needs $h=2$ and the initial layer, if $e>1$, must have valuation divisible by $h$. For $j=0$ the initial layer must contribute $h/2\bmod h$.

The program uses the odd primes through 20,000, a short explicit list of larger witnesses, and $Q,y$ and the prime factors of $d$ for each case. The large witnesses were sought among divisors of geometric sums, in particular by testing candidates $1+2jm$ for an odd order $m$. All witnesses in the final list are checked for primality directly. The verification does not depend on reproducing the discovery search. Four rounds of implications are attempted, with a cutoff on requeuing large length divisors. Stopping or omitting a witness can only leave a case open. No bare failure of a factorization or search rejects a case.

Of 368 cases after the initial tests, 321 fail a layer or order constraint, 7 exhibit two exceptions, 25 fail at a later even order and 7 overpay $Q$ in the indicated processing order. The eight remaining triples $(Q,y,d)$ all have $s=1$ and prime $d$ in this range only.

| $Q$ | $y$ | $d$ |
|---:|---:|---:|
| 6361 | 3181 | 53 |
| 271177 | 135589 | 11299 |
| 287257 | 143629 | 11969 |
| 318841 | 159421 | 2657 |
| 679033 | 339517 | 9431 |
| 747673 | 373837 | 31153 |
| 949513 | 474757 | 39563 |
| 978217 | 489109 | 40759 |

For example $53\mid G_{53}(3181)$, and $\operatorname{ord}_{3181}(53)=1590$ has 2-part two. This spends the exception at once. Every prime $u$ of $G_{53}(3181)/(53\cdot6361)$ must return to 3181. If $53\mid\operatorname{ord}_{3181}(u)$, then $u\equiv1\bmod53$ and $53\mid n_u$, forcing $u\to53$ and hence $53\to u$. At least one such $u$ must occur. The cofactor is $60\bmod3181$ because $3181=60\cdot53+1$, $6361\equiv-1\bmod3181$ and $G_{53}(3181)\equiv1\bmod3181$. The order of 60 is 795, a multiple of 53. If all the individual orders were prime to 53, the product would have order prime to 53.

Reapply the forced-return test at 53 itself. If $53\mid n_{53}$ then $53\to107$ since $\operatorname{ord}_{107}(53)=53$. Its reverse requires $53\mid n_{107}$ since $107\equiv1\bmod53$. Now $107\to791291$ by order 53, but $\operatorname{ord}_{107}(791291)=106$. This would be a second one-way link. Therefore $53\nmid n_{53}$. In particular, at least one prime $u$ of the indicated cofactor must satisfy all of
$$
 \operatorname{ord}_u(3181)=53,\qquad
 53\mid\operatorname{ord}_{3181}(u),\qquad
 \gcd(106,\operatorname{ord}_u(53))=1 .
$$
Here $u\ne53,6361$ by the two exact valuations in $G_{53}(3181)$. The proof forces an additional joint constraint even without a complete factorization of that cofactor.

## 3. A sieve independent of the number of neighbors

Call an odd prime $q\ne p$ a witness at index $m>1$ for $p$ if
$$
 \operatorname{ord}_q(p)=m,\qquad \operatorname{ord}_p(q)\text{ is even}. \tag{6}
$$
If $m\mid n_p$, each witness divides $S_p$. Unless $q=Q$, the edge cannot return. Thus for a regular $p$ at most one witness can avoid a one-way charge, across **all** indices. At $p=Q$ there is no such exception. Different indices never count the same witness.

We use a subset of (6) detected by quadratic and quartic characters. At a fixed odd prime $q$ the first condition picks exactly $\varphi(m)$ residues if $q\equiv1\bmod m$, and none otherwise. In the following counts we restrict to those $q$.

**Regular $p\equiv3\bmod4$, odd $m$.** Use $q\equiv3\bmod4$ only. As $p$ has odd order modulo $q$, it is a square there. Quadratic reciprocity gives $(q/p)=-1$. The proportion of witness classes modulo $q$ is $\varphi(m)/q$ at these $q$. The ordinary primality sieve also removes the zero class.

**$p\equiv1\bmod4$.** Write $p=\pi\bar\pi$ with $\pi=A+iB$ primary, so $A$ is odd, $B$ is even and $A-B\equiv1\bmod4$. We count integer pairs in a box. Fix the class modulo 4 of the pair, which also fixes $p\bmod8$. The primality sieve removes the zero-norm classes modulo $q$. Their number is $2q-1$ if $q\equiv1\bmod4$ and one otherwise.

For a nonzero square norm residue $t=p\bmod q$, exactly half the pairs of norm $t$ make $q$ a quadratic residue but a quartic nonresidue modulo $p$. This means $q^{(p-1)/4}\equiv-1\bmod p$, enough to force even order. Here is the local calculation using the Gaussian quartic symbol $[\cdot/\cdot]_4$ and classical quartic reciprocity [1]. For a primary rational integer $b$ prime to $\pi$ we have $[b/\pi]_4=[\pi/b]_4$.

* At $q\equiv1\bmod4$, reduce $\pi$ in the two factors of $\mathbb Z[i]/q$, with coordinates $u=A+jB,v=A-jB$, $j^2=-1$ in $\mathbb F_q$. Then $uv=t$. The two identifications of $i$ are opposite, so $[\pi/q]_4$ is represented by $(u/v)^{(q-1)/4}$. As $u$ varies, this equals $u^{(q-1)/2}t^{-(q-1)/4}$, with each sign occurring $(q-1)/2$ times.
* At $q\equiv3\bmod4$, use the primary integer $-q$. The residue ring is $\mathbb F_{q^2}$. We obtain the value of $[q/\pi]_4$ by multiplying $\pi^{(q^2-1)/4}$ in this field by the fixed sign $(-1)^{(p-1)/4}$. The fourth roots can be identified through $i$ in each field. Since the norm $t$ is square, only the signs occur. The norm kernel is generated by $g^{q-1}$ for a generator $g$ of the field units. Its quartic character is $-1$ because $q-1\equiv2\bmod4$. Hence the two signs split the fiber of size $q+1$ equally.

For an odd index all order-$m$ residues are squares. For $m=2d$, $d$ odd, as can occur in the Euler row, they are squares at $q\equiv1\bmod4$. At $q\equiv3\bmod4$ they are nonsquares, and *every* pair on such a fiber gives a witness by ordinary quadratic reciprocity.

In summary the pair sieve detects
$$
 \frac{\varphi(m)}{q}\big(c_q+O(1/q)\big)
$$
of all pairs for $q\equiv1\bmod m$, where $c_q=1/2$ except that it is 1 for $m$ even and $q\equiv3\bmod4$. All these classes are disjoint from zero norm. Keeping the Gaussian coordinate is necessary for this particular test. For instance at $q=7$ and norm 2 of order three, the two coordinates of the pair together distinguish two equal parts of a fiber that the norm alone cannot separate.

The coefficient of the witness density after summing over $q$ is therefore
$$
 \lambda(m)=
 \begin{cases}
 1/2 & m>1\text{ odd},\\
 3/4 & m=2d,\ d\text{ odd, for the Euler row}.
 \end{cases} \tag{7}
$$
For the one-dimensional regular case this uses half the progression primes. For the two-dimensional case it uses the equal split between the two odd classes modulo 4 in the progression. The following proof specifies the uniformity behind this statement.

## 4. Uniform counting lemma

Let $X$ tend to infinity, $L=\log\log X$, $Z=X^{1/(2000L)}$. Use a bounded number of distinct compatible indices $m\le(\log X)^A$ for fixed $A$, either odd indices for regular primes or divisors of twice an odd number for Euler primes. Put $\Lambda=\sum_m\lambda(m)$. For any fixed $0<w<1$, $b\ge0$, the number of primes $X<p\le2X$ in the relevant class with at most $b L+O(1)$ witnesses (6) up to $Z$ at those indices is at most
$$
 \boxed{X(\log X)^{-1-(1-w)\Lambda+b\log(1/w)+o(1)}.} \tag{8}
$$
Here and below a bound with $o(1)$ in a log exponent allows an arbitrary fixed positive loss with a corresponding implied constant. The cutoff 2000 is sufficient for all applications below. For the general bounded-index-count statement we explain why the same cutoff works by using a smaller subrange.

**Prime sums.** Fix $0<\eta<1$. Sieve at $Y<q\le Z'$, where $Y=\exp((\log X)^\eta)$, $Z'=X^{1/(D L)}$ and $D\ge2000$ is a fixed constant chosen below. For any one of the progressions needed modulo $h\le4(\log X)^A$ with reduced residue $c$, partial summation of Siegel–Walfisz [2] gives
$$
 \sum_{\substack{Y<q\le Z'\\ q\equiv c\bmod h}}\frac1q
 =\frac{\log\log Z'-\log\log Y}{\varphi(h)}+o((\log X)^{-A-2}).
$$
Indeed throughout the interval $h\le(\log q)^{(A+2)/\eta}$, and the integrated error decays faster than any inverse power of $\log X$. The main numerator is $(1-\eta)L+o(L)$. Combining with §3 gives total local witness proportion $\Lambda(1-\eta)L+o(L)$. The sum of all local primality proportions is $(1-\eta)L+o(L)$, since in the Gaussian case the split primes cost $2/q+O(1/q^2)$ and the inert primes cost $1/q^2$. Terms $O((\log X)^A/q^2)$ are negligible. No distribution theorem for Gaussian primes is needed.

**Counting with weights.** At each prime give weight zero on the primality exclusions, $w$ on the detected witnesses and one otherwise. Write the weight as $1-F_q$ with $0\le F_q\le1$, and let $\delta_q$ be the average of $F_q$ over the residues. The sum of these averages is
$$
 T=\big(1+(1-w)\Lambda\big)(1-\eta)L+o(L).
$$
For the one-dimensional case take an interval of integers in the required class modulo 4. For the other case use the box $|A|,|B|\le\sqrt{2X}$ in each required class modulo 4, counting all pairs, even those not representing primes. Every prime under consideration is represented. It has no primality exclusion and its weight is at least $w^{bL+O(1)}$.

Bound the product of local weights from above by inclusion-exclusion through an even degree $H$ just above $100(1+\Lambda)L$. This Bonferroni bound holds for fractional $F_q$ by treating them as probabilities of independent events at the given point. For a subset with product $d$ of primes, CRT gives joint mean $\prod_{q\mid d}\delta_q$. The sum over the box equals this mean times the size of the box in its class, with error $O(\sqrt X\,d+d^2)$ by counting each residue pair modulo $d$ separately. In one dimension the error is $O(d)$. Choose $D=2000(1+\Lambda)$. Then $d\le (Z')^H\le X^{0.06}$ for large $X$. Distinct subsets have distinct products, so the total error is $O(X^{0.63})$.

The truncated alternating mean differs from $\prod_q(1-\delta_q)$ by at most $T^{H+1}/(H+1)!$ using the adjacent Bonferroni bound. This is $o(e^{-T})$ since $H\ge 50T$ eventually. The full product is at most $e^{-T}$. Dividing by the lower weight bound for each counted prime and allowing $\eta$ arbitrarily small proves (8). For the literal threshold $Z$, bounding the count with the smaller range suffices. Only the uniformity for fixed parameters is asserted. This argument gives no useful numerical cutoff.

## 5. From counted rows to a global restriction

**Fixed arrow count.** Fix $R$. There are at most $R$ witnesses at the Euler row and $R+1$ at any regular row. Taking $b=0$ and allowing $w$ arbitrarily small in (8) gives the following bounds for distinct possible bases in $(X,2X]$ across all odd perfect numbers with $r\le R$.

| Set of bases | Upper bound |
|---|---|
| Euler primes, index 2 | $X/(\log X)^{7/4-o(1)}$ |
| Euler primes with some prime $\ell\mid k$ at most $(\log Q)^a$ | $X/(\log X)^{3-a-o(1)}$ |
| Regular primes with some prime $\ell\mid n_p$ at most $(\log p)^a$ | $X/(\log X)^{3/2-a-o(1)}$ |

The second line uses indices $2,\ell,2\ell$ together. Both variable-index bounds take a union over at most $(\log(2X))^a$ possible labels, a cost that cannot be dropped. For $0<a<1/2$ all three imply convergent sums of reciprocals by dyadic summation. More generally, for fixed $0<a<1/2$ the third line gives a tail
$$
 \sum_{\substack{p>T\\p\ \mathrm{in\ that\ union}}}\frac1p
 \ \ll_{R,a,\epsilon}\ (\log T)^{-1/2+a+\epsilon} . \tag{9}
$$
Here the union counts each prime only once, even if different numbers give it different exponents. The first line gives exponent $-3/4+\epsilon$ for the Euler tail.

**Counting actual links simultaneously.** Let $\mathcal B$ be the regular bases in one number with some prime divisor of $n_p$ at most $(\log p)^{1/8}$. At each such prime choose the least divisor of this kind. Use (8) with $w=1/4$, $b=1/8$, $\Lambda=1/2$. After charging the union over labels, the saving beyond exponent one is
$$
 \frac38-\frac{\log4}{8}-\frac18>\frac1{16}.
$$
Thus a fixed exceptional set $\mathcal E$ of primes, independent of $N$, contains at most $O(X/(\log X)^{1+1/16})$ elements on each sufficiently large dyadic interval $(X,2X]$. Outside it each $p\in\mathcal B$ there has more than $L/8$ witnesses up to $Z$. Discarding the possible Euler target leaves at least $L/10$ one-way arrows for sufficiently large $X$.

Let $r_X$ count one-way arrows from these regular bases in the interval to primes at most $Z$, with the Euler target excluded. Distinct sources give distinct arrows. At any one target $q$ the actual integer charges sum to at most $a_q$. Consequently
$$
 \boxed{\frac L{10}\#\big((\mathcal B\setminus\mathcal E)\cap(X,2X]\big)
 \ \le r_X\le\min\left(r,\sum_{\substack{q\mid N\\q\le Z}} a_q\right).} \tag{10}
$$
The same argument adds across disjoint source intervals using a **single** target budget at the largest cutoff. In particular $\sum_X r_X\le r$ over dyadic intervals. The stronger integer test counts $v_q(S_p)$ at each such edge instead of one. No product of freely varying shared primes occurs.

Summing the exceptional part dyadically and charging the other part to its actual arrows gives, uniformly in $N$,
$$
 \boxed{\sum_{\substack{p\mid N,\ p\in\mathcal B\\ p>T}}\frac1p
 \ \ll\ (\log T)^{-1/16}+\frac{r}{T\log\log T}.} \tag{11}
$$
For a partial dyadic interval start with the entire containing interval. There is also a geometric reading. If $p$ sends to any odd prime $q\le(\log p)^{1/8}$ then $p\in\mathcal B$ for regular $p$. Indeed either $q\mid n_p$ or a nontrivial divisor of $q-1$ divides $n_p$. Therefore (11) covers the large ends of reciprocal pairs with this size separation as well.

**A consequence when the least prime grows.** Let $P$ be the least prime of $N$ and let $B$ count regular bases outside $\mathcal B$. Along any sequence with $P\to\infty$,
$$
 \boxed{B+\frac r{\log\log P}\ \ge\ P^{2-o(1)}.} \tag{12}
$$
To prove this, remove the Euler prime and the exceptional primes. Their reciprocal mass is $o(1)$ by the exceptional-set bound. Each other base belongs to the $B$ primes or accounts for at least a constant times $\log\log P$ one-way links. Their cardinality is at most $B+O(r/\log\log P)$. Their reciprocal mass must be at least $\log2-o(1)$ because
$$
 \log 2 = \sum_{p\mid N}\log(S_p/p^{a_p})
 \le\sum_{p\mid N}1/p+O(1/P).
$$
If the cardinality were at most $P^{2-\delta}$ for some fixed $0<\delta<1$, the part above $P^{2-\delta/2}$ would cost at most $P^{-\delta/2}$. The rest costs at most $\log(2-\delta/2)+o(1)$ by the prime reciprocal estimate, contradicting the lower bound. Absorb constant factors by shrinking $\delta$. This proves (12).

## 6. Limits, transfer and reproduction

The exact test (4) retains one shared column when two rows are composed. The sieve uses the same idea on a different representation. A rational norm can conceal the sign deciding the reverse order. Keep both coordinates until the simultaneous tests are imposed, then count weighted intersections by CRT. Only the return obstruction is read in the finite fields. The implication back to $N$ uses actual integer divisibility, and all uses of a target are added before weakening the count to (10). The inclusion-exclusion truncation bounds intermediate moduli and total counting error. It supplies no polynomial proof-complexity conclusion. The order of combining exact length divisors makes no difference to their lcm, although a bounded number of search rounds can depend on processing order. The transfers were motivated by the [common-lift and recursive proof work](../../recursive-atg/README.md) and [proof observables](../../analytic-geometry-of-proofs/README.md).

The gap is concrete. There is no control here over primes for which **every** prime factor of $a_p+1$ exceeds the moving threshold. At bounded $r$ and growing $P$, almost all the reciprocal mass must move to such lengths, by (11). When $P$ stays bounded, an infinite support limit with a convergent reciprocal sum also needs to be excluded. A lower bound on arrows in a typical prime row does not exclude a number built entirely of exceptional rows. Neither unrestricted finiteness nor finiteness at bounded positive $r$ follows. Finiteness of the even family would additionally require finiteness of Mersenne primes.

Run `python3 -B verify_FM50_20261223.py` with assertions enabled in Python 3.9 or later. Compare with the [log](One-arrow-sieve-2026-12-23-FM50.log). The checker verifies (4), tests (3) against direct cyclotomic values, checks the two branches in their stated ranges, enumerates small norm fibers and compares quartic signs with ordinary modular powers. These finite tests do not verify the analytic estimates. The note is a draft for independent checking.

### Classical inputs

1. S. Haag, C. Kertzer, J. Rickards and K. E. Stange, [The local-global conjecture for Apollonian circle packings is false](https://arxiv.org/pdf/2307.02749), §5.1, especially Propositions 5.3–5.4, for conventions and Gaussian quartic reciprocity. Only the classical reciprocity laws are used.
2. H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Corollary 11.21, in the [Siegel–Walfisz formulation](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html). Prime reciprocal asymptotics used here also follow by partial summation with modulus one.
