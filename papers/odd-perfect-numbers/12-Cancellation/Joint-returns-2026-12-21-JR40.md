# Joint congruences for returns through the Euler prime

21 December 2026 · JR40 · Research draft for independent review

## Scope and notation

Let $S_j(x)=1+x+\cdots+x^j$. Use a hypothetical odd perfect number with Euler prime $q$ of exponent one. Its other primes have even exponents. Because $\sigma(N)=2N$, exactly one regular source $p^A$, $A=2a\ge2$, supplies $q$. Write

$$
S_A(p)=Bq,\qquad M=(q+1)/2,\qquad N=q p^A D .
$$

Here $B$ is odd, $q\equiv1\bmod 4$, and $D$ is the product of the other components. Each regular $u\mid D$ has exact exponent $b_u$. A full transfer from $q$ to $u$ means $v_u(M)=b_u$. A return from $u$ is called pure here if $S_{b_u}(u)=p^{e_u}$ for some $e_u\ge1$. A simple return has $e_u=1$. In the count $t$ below we require both a full transfer from $q$ and a simple return to $p$.

The special case $B=1$, $M=D$, $\sigma(M)=p^A$ is the rigid three-cycle. It may have many intermediate primes $u$. Our proofs address the displayed arithmetic conditions directly. No Markov-chain equivalence or staged Lean module is assumed.

**Main conclusions.** For $B=1$ the simple returns just defined contribute at most $A/40$ units of the $p$-valuation. In the rigid case at least two distinct prime bases would have to give nontrivial perfect powers of the same prime, together accounting with all other such bases for at least $39A/40$ units. These necessary conditions are elementary. The positive Nagell–Ljunggren classification stated in a 14 December preprint rules out the entire rigid case if accepted. We treat that classification as external input. The argument leaves general odd perfection open.

## 1. Preserve the joint residue across a split

Assume $B=1$. Then $M\equiv1\bmod p$. Take any collection $U$ of regular primes fully supplied by $q$ with $p\mid S_{b_u}(u)$. Split returns to other primes are allowed. Put

$$
X=M/\prod_{u\in U}u^{b_u},\qquad R=\prod_{u\in U}u.
$$

Since $u^{b_u+1}=1+(u-1)S_{b_u}(u)$, we have $u^{b_u}\equiv u^{-1}\bmod p$. Consequently

$$
X\equiv R \pmod p. \tag{1}
$$

For general $B$ the same argument gives $2BX\equiv(B+1)R\bmod p$ because $Bq\equiv1\bmod p$. These equations use the exact $b_u$ even when they vary. A partial transfer cannot be substituted without retaining its actual multiplicity in $X$.

For any partition of $U$, each block can send its product of residues and the sum of its exact $p$-valuations. Merge by multiplication modulo $p$ and addition in the integers, respectively. Assign each source once. An attempted sum exceeding $A$ is rejected. Two disjoint lists of prime occurrences are required when combining claims about the same target. The modular test supplements the integer accounting. It never certifies the factorization or permits a capacity to be spent twice.

### The order constraint

For a pure return, $h_u=b_u+1$ is an odd prime and $\operatorname{ord}_p(u)=h_u$. Indeed, if $h_u=cd$ with $c,d>1$, both $S_{c-1}(u)$ and $S_{d-1}(u^c)$ are positive powers of $p$. Then $u^c\equiv1\bmod p$, so $p\mid d$. But $S_{p-1}(u^c)$ divides the second factor, is larger than $p$, and has exact $p$-valuation one. The last assertion follows by expanding at $u^c=1+kp$ modulo $p^2$ for odd $p$. This contradicts purity. For prime $h_u$, the case $u\equiv1\bmod p$ likewise forces $h_u=p$ and the same contradiction. This proves the order claim.

When all members of $U$ are pure, group them by $h_u=h$ and write $R_h$ for each group product. The orders of the $R_h$ divide distinct primes. By (1), each nonidentity $R_h$ forces $h\mid\operatorname{ord}_p(X)$. Indeed, multiplying commuting elements of pairwise coprime orders gives order equal to their product. In particular, if $X=1$, every group has product one modulo $p$. No singleton group survives. Each group contains at most one simple return by strict increase of $S_{h-1}(x)$ in $x$.

If some fully supplied members also send to other targets, first place just the pure ones in $U$. Then $X$ carries every remaining factor. This identifies exactly where the joint condition can be absorbed.

## 2. Recovering a full exponent from one congruence

Suppose $u$ is counted by $t$. Then $p=S_b(u)$ with $b=b_u$ positive even. Set $F(X)=S_A(X)+B$. We have $u\nmid B$ since $B$ divides the odd part of $\sigma(p^A)$ and $q$ already supplies all $b$ copies of $u$. Hence $v_u(F(p))=v_u(B(q+1))=b$.

Now $(1-u)p=1-u^{b+1}$, so $p\equiv(1-u)^{-1}\bmod u^{b+1}$. Substitution into $F$ is valid to this precision. Multiplying by the unit $(1-u)^A$ and then by $u$ gives

$$
\boxed{b=v_u\!\left(1+((B+1)u-1)(u-1)^A\right)-1.} \tag{2}
$$

Indeed $u(1-u)^A F((1-u)^{-1})=1+((B+1)u-1)(1-u)^A$, and $A$ is even. Congruence modulo $u^{b+1}$ before the final multiplication suffices to detect exact valuation $b$. In particular $u\mid A+B+1$ since $p\equiv1\bmod u$. For fixed $A,B$ this gives a finite list of $u$, at most one $b$ per $u$, and then at most one $p=S_b(u)$ per $u$. There is no cutoff on prime size.

### A uniform bound when $B=1$

Each such $u$ divides $a+1$. For $1\le a<40$, (2) leaves these cases with $b\ge2$ before checking its parity. One may reproduce the table by testing the odd prime divisors of $a+1$ and dividing the integer in (2) repeatedly by $u$.

| $a$ | $u$ | $b$ | Check |
|---:|---:|---:|---|
|2|3|3|odd exponent|
|9|5|4|$p=781=11\cdot71$|
|11|3|2|$p=13$, $S_{22}(13)\equiv3\bmod4$|
|20|3|2|retained|
|20|7|2|$p=57$|
|29|3|4|$p=121$|
|34|5|2|retained|
|38|3|2|retained|

The retained cases are only necessary filters. Primality of $q$ is unnecessary in this table. Thus $20t\le a$ here. For $a\ge40$ this is immediate for $t\le2$. For $t\ge3$, distinct odd primes dividing $a+1$ give

$$
a+1\ge 5\cdot7\cdot3^{t-2}\ge 20t+1
$$

by induction starting at $t=3$. Altogether

$$
\boxed{40t\le A.} \tag{3}
$$

This is a bound for one specified type of return, uniform in the number, sizes and exponents of all primes. It does not bound the sum of *all* return weights. No optimality is asserted.

## 3. The rigid branch would require at least two exceptional bases

Assume $B=1$, $M=D$ and $\sigma(M)=p^A$. Every $u\mid M$ is fully supplied and gives a pure return. Write $E=\{u:e_u\ge2\}$. Exact capacity and (3) give

$$
\sum_{u\in E}e_u=A-t\ge 39A/40. \tag{4}
$$

Thus $E$ is nonempty. In fact $|E|\ge2$. Suppose there were only one such source. Apply (1) with all sources and $X=1$. Each order group needs at least two members and at most one is simple. Hence there is one group with exactly two members, one of each kind. The simple one gives $p\ge S_2(3)=13$. The two bases cannot be $3,5$ since their product must be one modulo $p$, forcing $p\mid14$. For any remaining pair of distinct odd primes,

$$
\frac{\sigma(M)}M < \frac32\frac76=\frac74.
$$

On the other hand, $M=(p^{A+1}+p-2)/(2(p-1))$ implies

$$
\frac{\sigma(M)}M
=\frac{2(1-1/p)}{1+(p-2)/p^{A+1}}
>\frac{24/13}{1+1/169}>\frac74.
$$

This contradiction proves the claim. The argument does not assert that the two exceptional bases have the same length or different output exponents.

**A sufficient independent statement.** For a fixed odd prime $p$, at most one odd prime base $u$ gives $S_b(u)=p^e$ for any positive even $b$ and $e\ge2$. Even this restricted multiplicity assertion would exclude the rigid case for every $A$.

**External implication.** The positive Nagell–Ljunggren corollary in [OpenAI, Beal's conjecture and primes of order three, 14 December 2026, source lines 3189–3203](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3189-L3203) lists $(x,y,n,k)=(3,11,5,2),(7,20,4,2),(18,7,3,3)$ for $S_{n-1}(x)=y^k$, $x,y>1,n>2,k\ge2$. Only the first has odd prime base and odd length. It already cannot occur on a return with $B=1$: $p=11$ gives $S_A(11)+1\equiv2\bmod3$ for even $A$. In particular, accepting the corollary excludes the rigid branch at all exponents. It also makes (3) apply to the entire class of pure, fully supplied returns for $B=1$.

The classification is used here as a reported preprint result. I checked the statement and its substitution. I have not audited its proof or compiled Lean. The [release's Lean guide](https://github.com/openai/math/blob/main/lean/docs/385.md) lists Beal and Fermat comparator targets. It does not establish Lean verification of this corollary.

### A separate short check on the conditional exclusion

If all returns are simple, each $u$ divides $p-1$. The product $R$ of the distinct bases divides $p-1$ and is strictly greater than one. Equation (1) with $X=1$ is impossible. Alternatively $A=t$ contradicts (3). Neither shortcut needs the small-exponent claims.

## 4. A bound for general pure returns without the classification

Continue allowing $B\ge1$. Suppose a set of distinct regular primes is fully supplied from $q$ and each sends its entire divisor sum to $p$, possibly with different $e_u$. Their total exponent contribution is at most $A$.

All $u$ with $p\equiv1\bmod u$ divide $A+B+1$. For every other $u$, $p^{e_u}\equiv1\bmod u$ and $u\mid F(p)$. Put

$$
D_e=\left|\prod_{\zeta^e=1,\ \zeta\ne1} F(\zeta)\right|,\qquad
1\le D_e\le \frac{[2(B+1)]^{e-1}}e .
$$

This is the absolute determinant of multiplication by $F$ modulo the monic polynomial $S_{e-1}$. A common root modulo $u$ makes that determinant zero modulo $u$ by evaluating in the residue field. Hence each such $u$ divides $D_{e_u}$. To prove the bounds, use $(1-z)F(z)=B+1-Bz-z^{A+1}$. The right side cannot vanish for $|z|\le1$ except at $1$, and $F(1)>0$. The upper bound follows by the triangle inequality and $\prod_{\zeta\ne1}|1-\zeta|=e$ over these roots.

For any integer $K\ge1$, the entire product of the distinct bases with $e_u\le K$ divides $(A+B+1)\prod_{e=2}^K D_e$. Count each prime only once, even if it divides several determinants. If $m$ bases are under consideration altogether, then

$$
m\le \frac{A}{K+1}+\log_3(A+B+1)
+\frac{K(K-1)}{2}\log_3(2(B+1)). \tag{5}
$$

For $B=1$ the choice $K=\lceil A^{1/3}\rceil$ yields $m=O(A^{2/3})$ with an absolute constant. Using the product lower bound $(j+1)!$ for $j$ distinct odd primes instead of $3^j$ improves this to $O(A^{2/3}/(\log A)^{1/3})$ for $A\ge3$. Indeed take $K=\lceil(A\log A)^{1/3}\rceil$. If $j\ge\sqrt A$, the largest half of the factorial factors give $\log((j+1)!)\gg j\log A$ for large $A$. Smaller $j$ already meet the bound. These estimates bound the **number** of bases. The exponent sum may still be concentrated on a few of them.

The lift can also be bounded without knowing $p$. At a fully supplied pure return,

$$
u^b\ \mid\ \operatorname{Res}_Z\big(F(Z),(1-u)Z^e-1\big).
$$

Both polynomials vanish at $p$ modulo $u^b$. Use the integral polynomial Bézout identity for the resultant to get divisibility even over this nonfield. The second polynomial has all roots strictly inside the unit circle, so the resultant is nonzero. Thus for fixed $A,B$ there are finitely many candidates for $u$ via the first determinants, then for $b$ by this second resultant, and finally for $p$ from $p^e=S_b(u)$. No claim of practical efficiency follows. Dependence on $B$ is explicit and uncontrolled in general.

## 5. What follows from classical results alone

[Bugeaud and Mihăilescu, On the Nagell–Ljunggren equation, Math. Scand. 101 (2007), Theorem NL and Theorem 1](https://journals.msp.org/mscand/article/download/659/658) give the square classification and the lower bound 29 on the least prime divisor of the length outside the three classical solutions. These results suffice for the following two statements independently of the December preprint.

**Every intermediate exponent in the rigid branch is at least 28.** The only classical perfect power with odd prime base and odd length is excluded by the calculation modulo 3 in Section 3. Every order group in the rigid branch contains a member with $e_u\ge2$. Theorem 1 applied to that member gives $h\ge29$. The length is shared by the entire group, including its possible simple member. Thus for every $u\mid M$, $b_u=h_u-1\ge28$ and $p-1$ has a prime divisor at least 29. This covers all intermediate bases regardless of their number. The square classification also forces every $e_u$ to be odd.

**Joint bound for arbitrary mixed layers.** Here allow Euler exponent $\alpha$ arbitrary. Let $T$ be all regular primes and $a_r=v_r(N)$. For any $J\subseteq T$, let $L$ consist of the prime divisors of the numbers $a_j+1$ for $j\in J$. Define $H$ to consist of the Euler prime together with the regular primes receiving positive supply from at least two different sources. For $r\mid N$ put $c_r=a_r-v_r(\sigma(q^\alpha))$. Then

$$
|J|-\mathbf 1_{\{3\in J,\ a_3=4\}}
\ \le\!
\sum_{\substack{r\in H\\\exists\,\ell\in L:\ r=\ell\ \text{or}\ \ell\mid r-1}} c_r . \tag{6}
$$

Indeed, apart from $3^4$, each regular divisor sum is nonsquare by the classical square theorem. Select one prime occurring to odd multiplicity in each such sum. A regular target receiving all of its even capacity from a single source cannot be selected. For a selected $r$, either the base is one modulo $r$, forcing $r\mid a_j+1$, or its order modulo $r$ is a nontrivial common divisor of $a_j+1$ and $r-1$. The number of selections of $r$ is bounded by $c_r$ after removing Euler supply. Hence (6). It counts each eligible recipient only once even when many labels could use it. In particular it applies simultaneously to any union of layers with $a_j+1$ prime, and to arbitrary unions of power-of-two exponent layers. The remaining sum of recipient capacities is unbounded.

## 6. A direct test of the proof-space idea

The operator-selection drafts suggest asking whether the summaries retained at a cut lose the joint condition. The following example and rank statements have independent elementary proofs. The field here is $\mathbb F_{31}$, then $\mathbb F_p$. The arithmetic application is one way: a failed necessary modular condition rules out the original integer configuration. A passing assignment need not extend to it.

### Five independent binary choices

Each block chooses one prime base from its own pair, with exponent two. Use the following five pairs in order.

$$
(5,149),\ (67,211),\ (191,397),\ (563,769),\ (811,1327).
$$

All ten are distinct primes. The first entries are $5\bmod31$, the second $25\bmod31$, and each contributes exactly one 31 to its divisor sum. This is a local test with fixed total supply five. No parity or OPN completion is presumed. Write $x_i=1$ for the second choice and $k=\sum x_i$. Since $5$ has order three, the selected product is $5^{5+k}\bmod31$. The test $R=1$ passes exactly for $k=1,4$.

Take two sets of assignments, those passing and those failing. With the augmented features $(1,x_1,\ldots,x_5)$, both sets span all six dimensions modulo 31. For the failing side use the zero assignment and all unit vectors. For the passing side the unit vectors span the augmented slice $k=1$, and any weight-four assignment adds the missing dimension. Neither side can send a nonzero affine equation valid throughout its set. Repeating this restricted operation cannot start a refutation.

A single additional quadratic feature $(k-1)(k-4)$ vanishes on every passing assignment and on no failing assignment. One message separates the two sets. This is a concrete transfer of the common-span and collective enlargement ideas. It concerns exactly the specified affine language. A richer local representation can change the result.

### A rank distinction that survives arbitrary recursion

For a cut with block products $R_L,R_R$ and fixed residual $X$, the matrix of the equation $R_LR_R-X$ has rank at most two over $\mathbb F_p$. This is the difference of two outer products. The matrix of the indicator $[R_LR_R=X]$ can have unbounded rank even on genuine local prime choices.

Take any odd prime $h$ and a prime $p\mid2^h-1$, so the order of 2 modulo $p$ is $h$. Use all $h-1$ nonidentity $h$th roots as residues on each side. For each residue choose two distinct odd prime representatives with $v_p(S_{h-1}(u))=1$, one on either side. Such choices exist by the simple-root lift and Dirichlet argument in [the order-lift note](Order-lift-obstruction-2026-12-21.md). In detail, each root is simple since $p\nmid h$. Avoid the unique lift modulo $p^2$ which is still a root, then take primes in the chosen coprime progression. For $X=1$ the indicator is the inverse permutation matrix of rank $h-1$. Every pair supplies exactly two units to $p$. The unbounded rank holds without varying the target's two-unit demand.

Thus the unevaluated congruence has uniform cut rank even when the exact table of passing pairs does not. Multiplying residues at a merge costs operations on $O(\log p)$-bit values. For fixed exponent demand $A$, the exact integer counter requires $O(\log(A+1))$ bits with a separate overflow flag. No bound on the joint rank of all prime tests, the size of the surviving model set, or the cost of finding compatible choices follows. This is why a change of proof tree or a crossing bound applied just to the separate equations cannot finish the proof.

## 7. Checks, dependencies and next obligation

Run `python3 -B verify_joint_returns_20261221_JR40.py` with Python 3.9+ and assertions enabled. See [the run log](joint_returns_20261221_JR40.log). The finite checks cover the small table, exact valuations by a separate recurrence, the two spans, sample cut ranks and 280 quotient-ring determinants. They do not verify an external theorem, the existence of an odd perfect number or a Lean proof.

This analysis resumed the [cofactor bound](Full-transfer-cofactor-pressure-2026-12-21.md), [cut accounting](Euler-free-cut-duality-2026-12-21.md) and [order-label obstruction](Exponent-spectrum-escape-2026-12-21.md). I reviewed the overlap note and its checker, reran the previous cofactor checker, and used the common-span and product-enlargement ideas from the proof-complexity drafts 17–19. The prior pressure checker's displayed radii and its power comparison use floating point. Only its integer count inequalities and factor checks are exact. This run's checker uses integer and finite-field arithmetic throughout.

I checked the improvement from $k-(A+1)\ell$ to $k-A\ell$ for the entire outgoing cut: each lossy edge already uses at least one slot of its target, so at most $(A-1)\ell$ internal slots remain for the $k-\ell$ full-edge cofactors. A bound for the total cut alone need not localize to a chosen outside set. No Lean compilation was performed.

The next problem is to bind the residual $X$ simultaneously at several primes. A mixed return $S_b(u)=C p^e$ introduces a real cofactor $C>1$. For fixed $(A,B,C,e)$ the same elimination uses $CX^e-1$ as a polynomial in a dummy variable in place of the pure relation. The possible $C$ and $B$ are uncontrolled, as is partial supply by $q$. A useful next test is to identify which of these factors are shared and whether a common set of joint equations survives their recombination without multiplying the ranks. The exclusion of one rigid branch leaves general odd-perfect-number nonexistence open.
