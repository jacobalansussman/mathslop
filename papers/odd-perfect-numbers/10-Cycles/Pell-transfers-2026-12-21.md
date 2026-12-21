# Repeated factors across two divisor sums

Research draft · 21 December 2026

**Status.** The arguments below are for independent review. Sections 1 and 5 use a bounded-degree height inequality as an input. Section 4 needs just rational abc. Sections 2 and 3 and the finite accounting in Section 5 are elementary. No Lean verification of these deductions or priority claim. Neither the cubic denominator conjecture nor the nonexistence of odd perfect numbers follows here.

Let $F(x)=x^2+x+1$, $R(v)=\operatorname{rad}(v)$, $K(v)=\prod_{\ell:\ v_\ell(v)\text{ odd}}\ell$, and $s(v)=\prod_{\ell:\ v_\ell(v)=1}\ell$. Write $J(v)=v/R(v)$. Thus $K$ keeps one copy from an odd valuation, $s$ only from a simple one, and $J$ keeps all but the first copy of each prime.

**Local result for review.** For any positive integers $x,y,c$ with $F(x)=cy^2$, the height input below implies, for every $\epsilon>0$,
$$
\boxed{J(F(y))\ll_\epsilon x^\epsilon K(c)^2 c^2.} \tag{1}
$$
This controls the entire repeated part of the next output, including any number of distinct square divisors with coprime bases. No primality or comparable-size restriction is imposed. When $c=x^{o(1)}$, the repeated part is $x^{o(1)}$. Section 2 proves that the factor $x^\epsilon$ cannot simply be dropped for unrestricted integers, even with $c=3$ and both inputs odd.

**Global result for review.** Let $n>1$ be odd with $\sigma(n)\le2n$, $4\nmid\sigma(n)$ and $U/D=\sigma(n)/n$ reduced. Define $Q$ in Section 3 and $E$ in Section 5. Both measure factors of $G=\gcd(n,\sigma(n))$, with $(QE)^2\mid G$. The first counts a restricted set of pairs of suppliers at common targets. The second counts children other than the largest at each branching square source. The proposed bound is
$$
\boxed{\log n\le680\log(2DQ)+10\log E+o(\log n).} \tag{2}
$$
For perfect $N$ the coefficient 680 can be replaced by 438 and $D=1$. In particular, for all sufficiently large odd perfect $N$,
$$
Q(N)E(N)>N^{1/439}.
$$
Indeed $438/439<1$ and $10<438$. No explicit cutoff is obtained. The essential restriction on the paired product compared with the earlier draft is that **a pair of exact-square suppliers at a target of exponent at least four is never needed**, even at 3. Section 4 controls the total size of components other than exact squares using the reduced product $Q$ under rational abc alone.

## 1. Two one-variable height inequalities

**Input H8.** Use the bounded-degree truncated inequality on the projective line over $\mathbb Q$ with boundary $0,1,\infty$. In the form needed, for $[L:\mathbb Q]\le 8$ and $\theta\in L\setminus\{0,1\}$,
$$
(1-\eta)h(\theta)\le
 \frac{\log|\operatorname{Disc} L|}{[L:\mathbb Q]}+
 \frac{\sum_{\mathfrak P\ \mathrm{contact}}\log N\mathfrak P}{[L:\mathbb Q]}+O_\eta(1)
$$
for $0<\eta<1$. A finite prime is in contact if the reduction is one of the three boundary points. Here $h$ is the absolute logarithmic height. The constant must be uniform in the field. The log canonical degree is one. A proper exceptional locus on a line is finite, so its nonboundary points can be absorbed into the constant. This is the specialization used from [OpenAI, Vojta's conjecture and strong Bombieri–Lang, Theorem A](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026). Compare the [release scope](https://github.com/openai/math/blob/main/lean/docs/383.md) and [statement of the truncated height inequality](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/TruncatedVojta.lean), which quantifies over fields of definition. The comparator statement is a challenge specification. I have not audited or run the underlying proof. H8 implies the usual rational abc estimate by taking rational points. The general tensor framework is motivation. H8 is the actual external input.

Let $\zeta$ be a primitive cube root of unity. Put
$$
k=\mathbb Q(\zeta),\quad \Delta=4c\zeta^2-3,\quad L=k(\sqrt c,\sqrt\Delta),\quad
X=2x+1,\quad u=X+2\sqrt c\,y,\quad
\alpha_\pm=2\sqrt c\,\zeta\pm\sqrt\Delta .
$$
Both $u$ and $\alpha_\pm$ are algebraic integers and units away from 3. In fact
$$
u^2-4\sqrt c\, y u+3=0,\quad \alpha_+\alpha_-=3,\quad
(u-\alpha_+)(u-\alpha_-)=4\sqrt c\,u(y-\zeta).
$$
In particular $\theta_\pm=u/\alpha_\pm$ avoid the boundary. The sum of their heights is at least $h(u^2/3)\ge 2h(u)-\log3\ge\log x-O(1)$. For the final inequality use the embedding with positive square root and $u>2x$, and $[\mathbb Q(u):\mathbb Q]\le2$. The conjugate has norm relation $(X+2\sqrt c\,y)(X-2\sqrt c\,y)=-3$.

**Local accounting.** At a prime $\mathfrak p$ of $k$ away from 2 and 3, let $m=v_{\mathfrak p}(c)$, $b=v_{\mathfrak p}(\Delta)$ and $f=1_{\mathfrak p\mid y-\zeta}$. We have $mb=0$. The extension $L/k$ is multiquadratic, unramified here if both valuations are even and tamely ramified with index $e=2$ otherwise. Indeed square roots of units at odd residue characteristic give at most an unramified quadratic extension, and an odd valuation adds one ramified quadratic factor. At each prime above $\mathfrak p$, let $r$ count how many of the two ratios reduce to 1. Their two discriminant charges plus the contacts are bounded in units of $\log N\mathfrak p/[k:\mathbb Q]$, after weighted averaging, by
$$
2(1-1/e)+r/e\le f+1_{m>0}+\tfrac12 1_{m\ \mathrm{odd}}+1_{b>0}. \tag{3}
$$
For the normalization, the tame different exponent is $e-1$ at each prime upstairs. Weight by $e$ times residue degree divided by $[L:k]$ and sum. The fixed base discriminant contributes a constant.

* If $m>0$, the two roots remain distinct modulo the prime, so $r\le1$. The cost is at most $1$ or $3/2$ according to parity.
* If $m=0$ and $b=0$, then $r\le f$ by the product identity and distinctness.
* If $b>0$ then $r\le 2f$. When $f=0$ the discriminants alone cost at most one. When $f=1$ the combined cost is at most two even when the roots collide.

The places over 2 and 3 cost $O(1)$ uniformly. For example there are finitely many square classes in each of the fixed local fields of $k$ there, so the local extensions and discriminant exponents range over finite sets.

Outside 2 and 3, a prime dividing $F(y)$ contributes to $y-\zeta$ at just one of the two conjugate primes, by subtraction from $y-\zeta^2$. Similarly a prime dividing
$$
B(c)=N_{k/\mathbb Q}\Delta=16c^2+12c+9
$$
divides only one conjugate factor, since a common divisor would divide $4c(\zeta-\zeta^2)$ and could not divide $c$ away from 3. Thus their normalized radical contributions are bounded respectively by $\frac12\log R(F(y))$ and $\frac12\log R(B(c))$. The two terms involving $m$ give at most $\log R(c)+\frac12\log K(c)$.

Adding H8 for the two ratios and doubling yields
$$
2(1-\eta)\log x\le\log R(F(y))+2\log R(c)+\log K(c)+\log R(B(c))+O_\eta(1).
$$
Use $F(y)\ll x^2/c$ and set $\eta$ sufficiently small to obtain the sharper form
$$
J(F(y))\ll_\epsilon x^\epsilon\,\frac{R(c)^2 K(c)}{c}\,R(B(c)).
$$
Now $R(c)^2\le cK(c)$ and $B(c)\le37c^2$, giving (1). In particular if $p\to q\to r$ are successive prime-square transfers, then $r\mid J(F(q))$. Even the product of all distinct such $r$ is bounded by (1). For $q=p^{1-o(1)}$ that product must be $p^{o(1)}$. This replaces an exceptional-curve analysis for near-equal transfers and gives a numerical exponent for the loss.

## 2. An unconditional obstruction to removing the height loss

Set
$$
\binom{X_j}{y_j}=M^j\binom31,\qquad M=\begin{pmatrix}7&24\\2&7\end{pmatrix},\qquad x_j=(X_j-1)/2.
$$
The matrix preserves $X^2-12y^2=-3$. Therefore $F(x_j)=3y_j^2$. Every $y_j$ is odd and $x_j$ is odd for even $j$ by reduction modulo 4. At $j=10$ the state is $(24,5)$ modulo 31, so $31\mid F(y_j)$. Direct powering gives
$$
M^{16}\equiv I+31\begin{pmatrix}0&12\cdot23\\23&0\end{pmatrix}\pmod{31^2}.
$$
By the binomial theorem $M^{16\cdot31^{k-1}}$ has the same expansion with $31$ replaced by $31^k$ modulo $31^{k+1}$. If $j\equiv10\bmod16$ is a solution modulo $31^k$, shifting $j$ by $16t31^{k-1}$ changes $F(y_j)/31^k$ by $t(2\cdot5+1)23\cdot24\equiv27t\bmod31$. Exactly one of $t=0,\ldots,30$ lifts the solution. Thus $J(F(y_j))\ge31^{k-1}$ at arbitrarily high levels with $c$ fixed. There is no claim that these $x_j,y_j$ are primes. This disproves an epsilon-free version of (1) over odd integers and says nothing against the original denominator conjecture.

## 3. Counting fewer pairs

Write $a_p=v_p(n)$ and $f_p=\sigma(p^{a_p})$ for $p\mid n$. There is at most one odd exponent, since each contributes a factor 2 to $\sigma(n)$. Write $\lambda$ for its base, or 1 if absent. Exponent 3 is impossible because $1+p+p^2+p^3$ is divisible by 4. Call an exponent 2 an exact square and let $T$ consist of bases of all remaining components, including any exponent one. For every prime $q$ put
$$
h_q=\#\{p:v_q(f_p)\text{ odd}\},\qquad
t_q=\#\{p\in T:v_q(f_p)=1\},\qquad
j_q=\min(\lfloor a_q/2\rfloor,\lfloor h_q/2\rfloor).
$$
Use $a_q=0$ outside $n$. The previous paired product was $P=\prod q^{j_q}$. Define
$$
Q=\prod q^{b_q},\qquad b_q=
\begin{cases}
j_q & a_q=2,\\
\min(j_q,t_q)& a_q\ne2.
\end{cases}
$$
At a higher target each retained pair can use a distinct simple hit from $T$ and a different odd hit. Indeed select $b_q$ such simple hits and then any $b_q$ of the remaining odd ones. At a square target one pair of arbitrary odd hits suffices. No source needs to be used twice at a single target. We have
$$
Q\mid P,\quad P^2\mid G,\qquad \boxed{\prod_{p\in T}s(f_p)\mid U D Q^2\lambda.} \tag{4}
$$
For the last assertion let $v=v_q(\sigma(n))$. Then $t_q\le h_q\le v$ and $h_q\equiv v\bmod2$. The excess $h_q-2j_q$ is bounded by $|v-a_q|+(a_q\bmod2)$, by considering $h_q\le a_q$ and $h_q>a_q$. If the extra cap binds, $t_q\le2b_q$ already. This proves (4), including primes outside $n$.

For example, $n=7^4(11\cdot23\cdot37\cdot53)^2$ has $P=49$ and $Q=1$. Each square supplies 7 once. The reduced ratio is $345631380909/246147953689<2$. This demonstrates a strict change in what is counted.

## 4. Bounding all components except exact squares

Put $L_n=\log n$, $C=\log(2DQ)$, $A=\sum_{p\in T} a_p\log p$. Under rational abc alone,
$$
A\le60C+o(L_n),\qquad A\le38C+o(L_n)\quad\text{if }n\text{ is perfect}. \tag{5}
$$
In fact the errors can be taken as $\delta C+O_\delta(1)$ for each $\delta>0$. Here and below no numerical threshold is asserted.

For $X=p^a$, rational abc applied to $1+(pX-1)=pX$ gives
$$
\log X\le2\log p+\log s(f_p)+O(\eta\log X)+O_\eta(1), \tag{6}
$$
using $pX-1=(p-1)f_p$ and $R(v)^2\le v s(v)$. To see the first estimate, $(pX)^{1-\eta}\ll_\eta p^2R(f_p)$ and $f_p\le3X/2$. Thus when $a\ge4$, $\log X\le2\log s(f_p)$ up to the same kind of error. When summed over $T$, all these errors can be made at most $\delta A+O_\delta(1)$ for arbitrary fixed $\delta>0$. Indeed the number of distinct bases in $T$ is $o(A)$ as $A\to\infty$ by the factorial bound on their product. We denote such an error by $o_*(A)$, allowing bounded errors for bounded $A$. The same convention applies to any fixed number of uses of abc with arguments of log size $O(A)$.

From (4), $\sum_{p\in T}\log s(f_p)\le2C+\log\lambda$. If the odd exponent is absent or at least five, $A\le4C+2A/5+o_*(A)$. If it is one and $\lambda\le2DQ$, then $A\le7C+o_*(A)$. Only the case $\lambda\parallel n$ and $\lambda>2DQ$ remains.

Then $\lambda\nmid UD$ since $U\le2D$. There is a unique supplier $p^a$ with $f_p=d\lambda$ and $\lambda\nmid d$. Its exponent is even. Let $A_0$ be the log product of components indexed by $T\setminus\{p,\lambda\}$. Let $k_0$ be the sum of their $\log s(f_r)$, $k_*$ the maximum of these logs or zero, $k_\lambda=\log s(\lambda+1)$, and $k_d=\log s(d)$ if $a\ge4$, zero if $a=2$. We have
$$
k_0+k_d+k_\lambda\le 2C,\qquad A_0\le2k_0+o_*(A). \tag{7}
$$
When $a\ge4$, cancel the single factor $\lambda$ in (4). When $a=2$, $\lambda$ divides none of the left side and can again be removed. In the perfect case every remaining simple product individually divides $2R(Q)$ since it is squarefree, so $k_*\le C$.

**The cutoff.** Let $B$ be the largest component contributing to $A_0$, or 1. Put
$$
T_0=\max(2DQ,\ \lfloor\sqrt{2B}\rfloor+1,\ 2(a+2)).
$$
We claim $p\le 2T_0^2$. Suppose the opposite and take all full components of bases above $T_0$. The only possible high exponent there is at $p$, since every other high component is at most $B$ and its base is at most $B^{1/4}$. No base at or below the cutoff can send a factor to this set.

* The supplier of $\lambda$ is already above the cutoff.
* The target $p$ itself exceeds $2T_0^2$. Every smaller-side divisor sum is at most $2T_0^2$, by the bounds for $B$, an exact square and the possible exponent one. This is where a single hit from a square at a high target ceases to be a problem.
* Every other target $q$ above the cutoff is an exact square, has total incoming valuation two since $q\nmid UD$, and cannot have two distinct single suppliers since $q\nmid Q$. One supplier must provide $q^2$. A smaller-side square base $r<q$ cannot do this because $F(r)<(r+1)^2\le q^2$. The high sums are at most $3B/2<T_0^2$, and an exponent-one sum is at most $T_0+1<T_0^2$.

The product $w$ of the components above the cutoff must divide $\sigma(w)$ since its primes do not divide $D$ and nothing arrives from outside. A nontrivial proper divisor of $n$ has abundancy strictly below two. Thus $w=n$ and $n$ is perfect. Now $3\nmid n$, so every exact-square base $r$ must be $2\bmod3$ or else $3\mid F(r)$. Every prime divisor of $F(r)$ other than 3 is $1\bmod3$ by order three. Consequently it cannot be another exact-square base. It cannot be $\lambda$, whose unique supplier is $p$. Only $p$ is left, so at most $a$ such squares other than $p$ can occur. There are at most $a+2$ components. Their total log abundancy is less than $(a+2)/T_0\le1/2<\log 2$, a contradiction.

By (6) and the cutoff, with $b=\log p$,
$$
b\le 2\max(C,k_*)+o_*(A). \tag{8}
$$
Indeed $\tfrac12\log B\le k_*+o_*(A)$ and $\log(a+2)=o_*(A)$, including when $a=2$. For $a=2$ use $\lambda\le F(p)$, hence $A=A_0+\log\lambda\le 2k_0+2b+o_*(A)$ and (5) follows.

**When $a\ge4$.** Equation (6) gives $\log d\le2b+k_d+o_*(A)$. To handle the size of $\lambda$ itself set $t=v_p(\lambda+1)$ and use
$$
u=p^{a+1-t},\qquad v=((p-1)d-1)/p^t,\qquad
w=(p-1)d(\lambda+1)/p^t .
$$
Here $u+v=w$, $t\le a$ since $\lambda+1\le f_p+1<p^{a+1}$, $v$ is a positive integer and $p\nmid w$. Thus the triple is primitive. Its radical is at most $p^2v\sqrt{d\,s(d)(\lambda+1)s(\lambda+1)}$. Since $w/v>\lambda+1$, abc gives
$$
\log\lambda\le4b+\log d+k_d+k_\lambda+o_*(A)
\le6b+2k_d+k_\lambda+o_*(A).
$$
As $p^a<d\lambda$, this yields
$$
A\le14b+5k_d+2k_\lambda+2k_0+o_*(A).
$$
If $k_*\le C$ the bound is $38C+o_*(A)$. Otherwise use $k_*\le k_0$ and (7) to obtain $30k_0+5k_d+2k_\lambda\le60C$. Absorbing the errors proves (5) with the stated refinement.

## 5. Summing the two-step bound, including branches

Use the exact-square bases as vertices. Leave any $q\mid DQ$ as a root. Every other vertex has incoming valuation at least two with at most one odd hit, so some component supplies at least two copies. Choose such a supplier, preferring sources in $T$ and then the largest base within the preferred kind available. Leave $q$ as a root if that supplier lies in $T$. Otherwise draw an edge $p\to q$ from its square supplier. This is a forest since $q^2\mid F(p)$ implies $q<p$, and the parent is unique. At perfection the choices are forced for $q\nmid Q$.

For each vertex $p$ let $C_p$ be the product of all its child bases, using 1 for a leaf. Then $C_p^2\mid F(p)$, so $C_p\le p$. Let $E$ be the product of all children other than the largest child at each parent. Then $(QE)^2\mid G$, since $E$ counts distinct bases coprime to $Q$, each with two copies in $G$. Write $R_0$ for the product of root bases and $V$ for the product of all vertices. We have
$$
R_0^2\mid (DQ)^2\prod_{p\in T} f_p,\qquad R_0^2\le2(DQ)^2e^A,\qquad
\prod_p C_p=V/R_0,\qquad\prod_p(p/C_p)=R_0.
$$
The last two products range over vertices. The factor 2 follows from $\prod_{p\in T} f_p/p^{a_p}\le2$.

At each nonleaf $p$ write $q$ for its largest child and put
$$
\delta_p=\max\left(1,\frac{C_q q^4 C_p^4}{p^8}\right),\qquad \mathcal D=\prod_{p\text{ nonleaf}}\delta_p.
$$
These are rational numbers. The following estimate is unconditional.
$$
\boxed{V\le R_0^{10} E^5\mathcal D.} \tag{9}
$$
Indeed $C_q\le\delta_p(p/C_p)^8(C_p/q)^4$. Over all chosen edges the left sides multiply to at most $\mathcal D R_0^8 E^4$. The omitted $C_q$ at roots and other children multiply to at most $R_0 E$ by $C_q\le q$. This bounds $V/R_0$ as required.

Set $c=F(p)/q^2$ on a chosen edge. Then
$$
C_q\mid J(F(q)),\quad K(c)=K(F(p))\le F(p)/C_p^2,\quad c\le2(p/q)^2 .
$$
By (1), $C_q\ll_\epsilon p^\epsilon(p/C_p)^4(p/q)^4$, so $\delta_p\ll_\epsilon p^\epsilon$. Only one such expense per parent occurs. Since the number of distinct primes in $n$ is $o(L_n)$, taking a limit with fixed $\epsilon$ and then letting it decrease gives $\log\mathcal D=o(L_n)$. Thus
$$
L_n=A+2\log V\le 20 C+11 A+10\log E+o(L_n).
$$
Apply (5) to get $20+11\cdot60=680$ and $20+11\cdot38=438$ respectively. This proves the deduction (2).

**Transfer to the previous draft.** Since $P/Q$ is supported only at targets of exponent at least four, $\log P\le\log Q+A/2$. Consequently the earlier conditional estimate $\log n=o(\log(2DP)\log(2+\log R(2UDP)))$ from *Odd-perfect-collective-overlap.md*, if accepted with its additional product and curve inputs, implies
$$
\log n=o\big(\log(2DQ)\log(2+\log(2DQ))\big).
$$
Use the strengthened error statement in (5), $U\le2D$ and $R(2UDP)\le2UDP$. In particular for every fixed $b>0$ this would give $Q(N)>N^{b/\log\log N}$ for sufficiently large perfect $N$. This transfer depends on the earlier argument and is not used in (1) or (2).

## 6. What is missing

For $H=n/R(n)$, $W=G/R(G)$ and $B_0=R(n)/R(G)$ we have $H=DW/B_0$. The target is $W\le10^{16}B_0D^2$ in the deficient domain. The estimates above are necessary lower bounds on particular ways the common part can be large. They do not bound $W$ from above. In particular $F(\prod q_i)$ has no established comparison of its repeated factors with those of $\prod F(q_i)$. Applying (1) to the product alone cannot close the branching case.

A next test is whether the sum of the logs of smaller children can be bounded by a constant times the log product of roots and $Q$, or whether many levels of balanced splits defeat that. A separate target is an upper bound on pairs at square targets and those involving a simple hit from an exponent other than two.

For example, on minimum-component deletions $m=N/x$ of an unbounded family of perfect numbers, $\log D(m)=o(\log m)$ since $D(m)\le3x/2$, $x\le N^{1/\omega(N)}$ and $\omega(N)$ must grow. For the last fact, on a bounded-length subsequence each base stabilizes or diverges and exponents on stable bases stabilize or diverge after further extraction. A stable base with divergent exponent contributes $p/(p-1)$ to the limiting abundancy. Even one such factor leaves the product with 2-adic valuation at most zero because the finite stable components together contribute at most one factor 2. With none, the finite stable part would itself be perfect and a proper divisor. Both are impossible. Thus an upper bound $680\log Q(m)+10\log E(m)\le(1-\xi)\log m$ for some fixed $\xi>0$ on such deletions would preclude an unbounded family under H8. An effective threshold and treatment of small cases would still be necessary. No reverse implication for Ore's conjecture is obtained.

## 7. Independent check of the 07:25 Gemini input

The [Gemini handoff](../11-Results/0725.md) reports staged work on the six-prime lower bound. I have not compiled the Lean modules or reproduced the enumeration. Its local test for odd prime $d$ is sound. For $p\equiv1\bmod d$, expansion of $\sum_{i=0}^{d-1}p^i$ gives $d\bmod d^2$, since $d$ is odd. For $r\ne d$ with $r\mid\Phi_d(p)$, testing $p^d\not\equiv1\bmod r^2$ suffices to exclude the square.

The Fermat-prime observation extends without a size ordering. An odd perfect number must have **at least two prime bases $r$ with $r-1$ not a power of two**. Call the other bases Fermat primes. If $t$ is the sole non-Fermat base and an odd prime $d$ divides $v_t(N)+1$, every prime factor of $\Phi_d(t)$ has to be a Fermat prime. Such a factor cannot support order $d$ and therefore must be $d$ itself with $t\equiv1\bmod d$. The expansion just given would imply $\Phi_d(t)=d<t$, impossible. Hence $v_t(N)+1$ is a power of two and $v_t(N)=1$ because the odd exponent is 1 modulo 4 by factoring the even-length divisor sum. Every Fermat base $p$ now has even exponent $a$, and no Fermat prime $r$ can divide $\sigma(p^a)$. Indeed an order dividing $a+1$ and $r-1$ would be 1, forcing $r\mid p-1$ which is impossible. Thus each Fermat base supplies $t$ and there can be at most one. Two odd primes have abundancy less than $(3/2)(5/4)<2$. If all bases are Fermat primes, any even exponent gives the same contradiction and a single prime cannot be perfect. This is related elementary feedback, with no novelty claim.

## 8. Reproduction

Use Python 3.10 or later with no dependencies and compare stdout with [the saved log](pell_checks_20261221.log).

~~~sh
python3 verify_pell_20261221.py
~~~

The [checker](verify_pell_20261221.py) tested (3) in 155 local configurations, 4,092 contacts over split residue fields, 9,225 valuation patterns and 64 lifting stages modulo powers of 31. The integer scan included all $2\le x\le50000$ and $y>1$ with $y^2\mid F(x)$, totaling 3,423 transfers and 381 prime pairs. It prints a diagnostic maximum ratio only. The two exponent grids, which may overlap, had 4,600 eligible entries, 748 with $P>Q$, 932 with arrows and 202 with branching. They check (4), the root divisibility, the cutoff in applicable cases and (9). Four separate examples include a three-edge chain and a branching source.

The computation does not verify H8, any asymptotic estimate or the general proofs. Priority review points are the normalization in (3), the cutoff when $p$ is itself a high target, and the distinction between counting children once and counting every supplied prime power.

