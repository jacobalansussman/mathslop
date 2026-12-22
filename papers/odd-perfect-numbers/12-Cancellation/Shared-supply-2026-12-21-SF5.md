# Shared suppliers must carry a fixed fraction of component size

21 December 2026 · SF5 · Research draft for independent review

## Results and scope

Write $N=\prod_{x\in S}m_x$, $m_x=x^{a_x}$, for a hypothetical odd perfect number. Its Euler prime is $q$, with $q\equiv a_q\equiv1\bmod4$. All other exponents are positive even. Put $n=|S|$. Count a link $x\to r$ once if $e_{xr}=v_r(\sigma(m_x))>0$. Write $d_r$ for the number of suppliers and $H=\{r:d_r\ge2\}$. The exact integer balance is $\sum_x e_{xr}=a_r$. The following bounds are deductions from odd perfection and the classical square theorem. They use no recent perfect-power conjecture.

$$
\boxed{\sum_{r\in H}m_r>\tfrac15\sum_{r\in S}m_r},
\qquad
\boxed{\Delta:=\sum_{r\in H}(d_r-1)\ge\left\lceil(n-2)/2\right\rceil}.
$$

The first estimate holds separately in each tree defined below. For every fixed $s>0$ we also get a uniform positive fraction for the weights $m_r^s$. These are sums of exact prime powers, not fractions of $\log N$, of the number of primes or of the total exponent. The logarithmic case remains open. No claim of novelty, Lean verification or general nonexistence is made.

The input from [Bugeaud and Mihăilescu, Math. Scand. 101 (2007), Theorem NL(i), pp. 177–178](https://journals.msp.org/mscand/article/download/659/658) is that $G_t(y)=1+y+\cdots+y^{t-1}$ for odd $y>1$ and odd $t>1$ is a square only at $(y,t)=(3,5)$. In particular a regular source has an odd valuation somewhere, except for $\sigma(3^4)=11^2$. This is a classical external theorem. I checked its statement, not its proof. This note does not use the December perfect-power preprint.

## 1. Counting incoming links, including the exception

Every odd valuation sent by a regular source goes to $H\cup\{q\}$. A regular recipient with only one supplier must get its entire even valuation from that source. There are at least $n-1$ links into $H\cup\{q\}$ from regular sources alone. To see the exceptional case, if $3^4$ occurs then either 11 has multiple suppliers and the edge from 3 counts, or $m_{11}=11^2$. In the latter case $\sigma(11^2)=7\cdot19$ provides two odd links from 11, compensating for 3. Neither 7 nor 19 can be the Euler prime.

For $k=|H\setminus\{q\}|$ this gives $\Delta\ge n-2-k$, while $\Delta\ge k$. Hence the second boxed bound. Also $\sum_{r\in H}(a_r-1)\ge\Delta$. This gives a proportional lower bound on **total excess**, without a bound on any individual $a_r$. It does not give a proportional count of shared recipients.

If $a_q=2m-1>1$, then $m$ is odd and

$$
\sigma(q^{a_q})/2=G_m(q)(q^m+1)/2.
$$

The two factors are coprime since the first is odd and divides $q^m-1$. The first is nonsquare because $q\ne3$. This adds at least one more link into $H$ from the Euler source, giving $\Delta\ge\lceil(n-1)/2\rceil$.

## 2. Retaining all single-supplier targets simultaneously

Keep the link to each $r\notin H$ from its unique supplier, oriented supplier to recipient. Write $Y_x$ for the children of $x$. Each kept link spends all $a_r$ units. Define

$$
I_x=\sigma(m_x)/m_x,\qquad C_x=\sigma(m_x)/\prod_{y\in Y_x}m_y
=2^{[x=q]}\prod_{r\in H}r^{e_{xr}}.
$$

All omitted partial payments, including multiple payments to a single prime, are still in $C_x$. The exponent ledger is over the integers. No assumption of independent cofactors is made.

There are no kept cycles. On a simple cycle the product of $I_x$ is an integer by cancellation along the cycle. It exceeds one and is strictly below two for every proper subset of $S$, since all $I_x>1$ and $\prod I_x=2$. A spanning cycle would have $H$ empty, contrary to Section 1 for $n\ge3$. Indeed $n\ge3$ since $I(N)<(3/2)(5/4)<2$ with at most two odd primes. Thus we have a forest rooted at $H$. This excludes the Hamiltonian case using the classical square classification. It does not answer the request for a proof avoiding that input.

For $x=q$ we have $C_x\ge2$. For a regular $x$, $C_x\ge3$ unless one of the following holds.

* $m_x=3^4$. If it has a child, that child is $11^2$ and has no kept children. Both 7 and 19 must be shared.
* $q$ has a unique supplier and $x$ is that supplier. Call this possible vertex $p_*$. There is at most one in the entire forest.

Indeed all other regular sources would give a square if $C_x=1$. We allow $p_*$ even if its actual $C_x$ is larger. The two exceptions cannot coincide.

For the descendant subtree $T_x$ including $x$, cancellation gives the useful exact identity

$$
Z_x:=\prod_{v\in T_x} C_v=m_x\prod_{v\in T_x}I_v,
\qquad m_x<Z_x\le2m_x,\qquad
Z_x=C_x\prod_{y\in Y_x}Z_y. \tag{1}
$$

This confines every cofactor of a whole subtree to one controlled number. In particular $\prod_{r\in H}Z_r=2\prod_{r\in H}m_r$. Each payment to a shared prime enters once at the original source. Across nested cuts (1) must be used recursively, never by charging the same subtree product again.

## 3. Uniform first moment with an explicit constant

Let $w_{xy}=m_y/\sigma(m_x)$ on kept links. The row sum is at most $1/C_x$ since the sum of nonempty child sizes is at most their product (all are at least three). Empty sums are zero. Let $T(x)$ be the sum of products of edge weights over all downward paths from $x$, including the empty path. Then

$$
T(x)=1+\sum_{y\in Y_x}w_{xy}T(y).
$$

In a subtree without $p_*$ we have $T(x)\le2$ by induction. Ordinary rows have sum at most $1/3$, the Euler row at most $1/2$, and the exceptional $3^4$ row has at most one child, a terminal vertex. At $p_*$ the row sum is at most one and the children have $T\le2$, so $T(p_*)\le3$. At ancestors the bound three is preserved by the same row estimates. In a subtree with neither exception and without $q$ the stronger bound $3/2$ holds.

For a nonempty path from $r$ down to $v$, its weight times $\prod I_x$ over the path's sources equals $m_v/m_r$. These sources are distinct and omit $v$, so that product is strictly less than two. Adding over all descendants gives

$$
\frac{\sum_{v\in T_r} m_v}{m_r}\le 1+2(T(r)-1)\le5.
$$

The bound by five is strict, including for a singleton. It improves to a strict bound by three in trees without $p_*$, and by two if $q$ and $3^4$ are also absent. Summing over roots proves the first box. Branching costs one row sum per parent. The estimate does not multiply a loss by the number of branches.

## 4. Repeating the argument on the obstruction to summing powers

For $s>0$, $\sum_y m_y^s\le(\prod_y m_y)^s$ can fail at small $s$. Subtract the constant **before** combining children. The inequality $\sum_i(t_i-1)\le\prod_i t_i-1$ for $t_i\ge1$ follows from expanding the product. Use (1) with $t_i=Z_y^s$. At each vertex

$$
(Z_x^s-1)-\sum_{y\in Y_x}(Z_y^s-1)
\ge (1-C_x^{-s}) Z_x^s .
$$

Sum over a tree rooted at $r$. The left side telescopes to $Z_r^s-1$. Except for at most two vertices, $C_x\ge2$. Each exception has $Z_x\le Z_r$ since it is a subproduct of positive integers. Hence

$$
\boxed{\sum_{x\in T_r}m_x^s<
2^s\left(2+\frac1{1-2^{-s}}\right)m_r^s.} \tag{2}
$$

This controls every fixed positive moment independently of prime sizes, exponents and tree size. The constant diverges at zero. A companion log estimate follows with $L_x=\log Z_x$. Since $\sum_y L_y=L_x-\log C_x$,

$$
L_x^2-\sum_y L_y^2\ge L_x\log C_x,\qquad
\sum_{x\in T_r}\log m_x\le {(\log(2m_r))^2\over\log2}+2\log(2m_r).
$$

The extra logarithm is real for this relaxation. A chain with normalized subtree products $Z_i=9^i$ ($i=1,\ldots,h$ from leaf to root), all $C_i=9$, has root log share $2/(h+1)$. This example tests only the multiplicative recurrence. It omits prime identities and simultaneous balances. It is no arithmetic counterexample. Equivalently (1) gives the exact obstruction

$$
\sum_{x\in T_r}\log m_x=\sum_{v\in T_r}(1+\mathrm{depth}_r(v))(\log C_v-\log I_v).
$$

Can the orders and exact repeated valuations of payments to the same roots bound this depth-weighted sum linearly in $\log(2m_r)$, at least after summing across roots? A logarithmic bound would be another step, not by itself a contradiction.

## 5. More than one distinct odd payment from mixed lengths

Here is a refinement of the one-payment argument. For a regular source $x$, put $t=a_x+1$. For each prime power $\ell^s\parallel t$ in **decreasing prime order**, take $s$ successive factors of length $\ell$ in $G_t(x)$ via $G_{ab}(x)=G_a(x)G_b(x^a)$. If $\ell\mid x-1$, group its stages into consecutive pairs, with an initial singleton when $s$ is odd. Otherwise leave all stages single. Then the number of distinct primes occurring to odd valuation in the whole output is at least

$$
b_x=\sum_{\ell^s\parallel t,\ \ell\nmid x-1}s+
\sum_{\ell^s\parallel t,\ \ell\mid x-1}\lceil s/2\rceil
-[x=3\text{ and the largest prime divisor of }t\text{ is }5]. \tag{3}
$$

One may take the maximum with $1-[m_x=3^4]$ by applying the square theorem to the whole output.

**Proof.** At stage $i$ for $\ell$, the base is $y=x^{D\ell^{i-1}}$ with $D$ made of larger primes. A prime $r\ne\ell$ of $G_\ell(y)$ has $\operatorname{ord}_r(y)=\ell$, hence $2\ell^i\mid r-1$. It cannot have occurred earlier since it does not divide $y-1$. It cannot occur later because it then divides the new base minus one, and every remaining prime length is at most $\ell<r$. This uniqueness is why the order of stages matters.

The prime $\ell$ itself occurs precisely when $x\equiv1\bmod\ell$ since $D\ell^{i-1}$ is coprime to $\ell-1$. Then it occurs exactly once per stage by the binomial expansion at $1\bmod\ell$, and nowhere in other groups. In a pair it contributes valuation two. Each pair is $G_{\ell^2}(y)$ and is nonsquare by the classical theorem, so some other prime survives to odd valuation. A leftover singleton uses $\ell$ itself, whose total multiplicity is odd. In the nonramified case each singleton is nonsquare except possibly $G_5(3)$ at the first stage, explaining the subtraction. All selected primes are distinct for this source. A pair starting at $i$ still gives $2\ell^i\mid r-1$.

As a check on the need to group, $G_9(7)=3^2\cdot19\cdot37\cdot1063$. Choosing the factor 3 twice would spend two units but give no odd link.

Let $k_r$ count actual odd incoming valuations. Then $k_r\equiv a_r\bmod2$, $k_r\le d_r$, and $k_r\le 2(d_r-1)+[r=q]$. It follows that

$$
2\Delta+1\ge \sum_{x\ne q} b_x+[a_q>1].
$$

For a set of stage demands whose possible recipients lie in $U$, their number is at most $2\sum_{r\in U}(d_r-1)+[q\in U]$. Count each target once even when several lengths use it. If $s_r$ distinct sources have selected an odd payment at $r$, then $d_r-1\ge\max(0,s_r-1+[s_r\not\equiv a_r\bmod 2])$. Odd-link tests do not replace $e_{xr}$ by one in the actual budget.

## 6. Transfer from the witness-orbit drafts

Fix candidate sources and visible choices. At a recipient $r$, think of its $a_r$ positions as interchangeable. The assignments of these positions to suppliers with fixed integer multiplicities form one permutation orbit. A representative puts the suppliers in fixed order. This is an elementary multicolor adaptation of the sorting idea in drafts 20–22. We do not need their binary tensor theorems as black boxes.

At a cut, the retained profile is the **vector** of used counts at crossing recipients. At merge, add exact coordinates on disjoint source lists and reject excess. The joined witnesses can be sorted again because no position has intrinsic identity. A fixed choice needs only $\sum_r\lceil\log_2(a_r+1)\rceil$ count bits plus overflow control and source bookkeeping. Repeated target labels are not independent new positions. For unknown choices there may still be $\prod_r(a_r+1)$ profiles. The sorted orbit removes internal permutations but cannot remove distinct feasible count vectors.

For a concrete two-target obstruction use capacities $(4,4)$ at $(7,13)$. On the left take one base from $(107,7604977)$ with exponent two. On the right take one from $(6841,69143)$ with exponent eight. Their exact pairs of valuations are respectively

$$
L=\{(1,1),(3,3)\},\qquad R=\{(3,1),(1,3)\}.
$$

Every separate target admits a match and all parity tests pass. No pair sums to $(4,4)$. The single joint feature $(v_7-2)(v_{13}-2)$ is invariant under taking the required complement. It equals $+1$ on the left and $-1$ on the right. This test uses integer arithmetic. It would disappear in characteristic two. This example is local, with no assertion of completion to an odd perfect number.

With $d$ abstract targets and profiles $\{1,3\}^d$ on both sides, exact completion to fours is a permutation matrix of rank $2^d$ over any field, even though each compatible fixed pair has only one orbit of slot allocations. A single-orbit hypothesis alone cannot guarantee small starting width. The geometric bound in Sections 2–4 instead sums over all branches without forming this table. A change of tree, repeated exchange or a nilpotence argument has no supplied uniform depth bound. The chain following (2) shows why such a bound needs additional arithmetic. No complexity-class equality is assumed.

## 7. Research log and verification boundary

* Resumed [JR40](Joint-returns-2026-12-21-JR40.md), [cofactor pressure](Full-transfer-cofactor-pressure-2026-12-21.md), the [cut identities](Euler-free-cut-duality-2026-12-21.md) and the overlap note and checker. Reran JR40 and matched its substantive output. The original overlap certificates are not used in the proof.
* Read the latest saved proof-complexity drafts 20–22 (Eliminating witnesses, Two witness orbits, Selecting orbit representatives). Ran all three accompanying test suites successfully. Their finite checks do not verify the asymptotic claims. Earlier exchange, common-span and guarded-weakening methods inform the choice of retained counts and the integer product test.

* Reproduce with Python 3.9+ and assertions enabled using `python3 -B verify_shared_supply_20261221_SF5.py`. See [checker](verify_shared_supply_20261221_SF5.py) and [run log](shared_supply_20261221_SF5.log). Finite tests check the factor order, paired stages, integer budgets, example, and induction envelopes. They do not instantiate an odd perfect number or certify the proofs.
