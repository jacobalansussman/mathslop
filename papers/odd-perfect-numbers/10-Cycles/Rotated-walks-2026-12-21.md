# Closing a prime cycle and summing overlapping returns

Research draft · 21 December 2026 · For independent review

## Results

Let $m>1$ be odd with $\sigma(m)\le 2m$ and $4\nmid\sigma(m)$. This includes any hypothetical odd perfect number and all its nonempty subproducts of exact prime powers. Write $x_i=p_i^{a_i}$ for the exact components, $S_i=\sigma(x_i)$, $h_i=\log x_i$, $s=\omega(m)$ and
$$
 M=\frac m{\gcd(m,\operatorname{lcm}_i S_i)},\qquad
 L=\log_3 M,\qquad \alpha=\log_3 2.
$$
The following arguments give two different restrictions.

* **Whole integer.** $M\ge3$ and $\log_3 m<198 M^\alpha L^2$. At perfection $M$ counts precisely the product of the prime copies supplied beyond the largest single supply at each prime. In particular $M>(\log m)^{c}$ for all sufficiently large such $m$ for each fixed $c<\log_2 3$. There is no extra product of shared primes on the right.
* **Single-walk returns.** For every fixed $k\ge2$, the probability of returning to the starting base at exactly step $k$ (earlier returns allowed) has a uniform upper bound below one for the log-weighted start. At three steps it is at most $30/31$, including all overlapping routes and full supplies. The sharper triangle exponent uses a small exhaustive integer check in Section 4. There is a weaker fully analytic estimate too.

These statements do not settle odd perfection. In particular $M$ differs from the denominator $D=m/\gcd(m,\sigma(m))$. The proofs are elementary apart from the classical square-repunit theorem used below. No formal verification or priority claim is made.

## 1. Directed allocations

Select nonnegative integers $e_{ji}\le v_{p_i}(S_j)$ with $\sum_j e_{ji}\le a_i$. Use the backward walk $P_{ij}=e_{ji}/a_i$, choosing a fresh slot at each step and stopping on any missing mass. The diagonal is zero. At perfection take the actual full valuations. Generally $h^T P$ in coordinate $j$ is at most $\log S_j$. We have
$$
 h^T P\le(5/4)h^T. \tag{1}
$$
Indeed $S_j/x_j<p_j/(p_j-1)$. For $p_j\ge5$ this is below $x_j^{1/4}$, and for $p_j=3$ we have $a_j\ge2$ since $\sigma(3)=4$.

For a directed simple cycle read the indices cyclically, $t_i=e_{i+1,i}>0$. Set
$$
 d_i=p_i^{a_i-t_i},\quad b_{i+1}=S_{i+1}/p_i^{t_i},\quad
 B=\prod d_i,\quad C=\prod b_i,\quad X=\max x_i,\quad Y=\min x_i
$$
on the cycle only. Thus $C/B$ is the abundancy of the cycle, $B<C\le2B$, $B$ odd and $4\nmid C$. Along a path on this cycle $x_{i+1}<b_{i+1}x_i$, so $X<CY$ by following the path from minimum to maximum. A link with $t_i=a_i$ is full. Let $f$ count full links.

**Why $B\ge3$.** If $B=1$, the cycle has integer abundancy 2 and must be the entire integer since a further component would increase it. All $b_i$ are 1 except one 2. Exactly one component has odd exponent, as its sum supplies this 2. The geometric bound $15/8$ rules out two bases. With at least three, two consecutive even exponents force a square divisor sum $S_{i+1}=x_i$. By [Bugeaud and Mihăilescu, Theorem NL(i), p. 177](https://journals.msp.org/mscand/article/download/659/658), the only square repunit of odd length greater than one with base greater than one is $\sigma(3^4)=11^2$. But the row at $11^2$ has output $133=7\cdot19$, impossible on this cycle. For strictly deficient inputs the integer-abundancy argument alone suffices here.

## 2. A one-sided calculation eliminating the full-link product

The [previous bound](Immediate-reversals-2026-12-21.md) retained the product of the full bases. The useful change is to include the partial bases first, then to test the full bases one by one in increasing order. The relevant observation is just the sign of a rational comparison. This is motivated by the one-sided approach of the separate project draft *Recursive-rank-and-safety.pdf*, pp. 9–10. No tensor theorem is required.

For a nonempty set $T$ of included bases put $R=\prod_T p_i$, $V=\prod_T(p_i-1)$, $Z=R/V$ and $J=C/B$. Equality $Z=J$ is impossible because $RB$ is odd and $VC$ is even. Two outcomes suffice.

* If $Z>J$, then $1/(BR)\le 1-J/Z\le 1-\prod_T(1-1/(p_i x_i))\le\sum_T1/(p_i x_i)<1/Y$. Indeed $\sum 1/p_i<1$ follows by expanding the cycle abundancy, at most 2. Thus $Y<BR$ and **$X<CBR$**.
* If $Z<J$ and $u$ bases remain, the smallest remaining prime $q$ satisfies
$$
 \frac{CV-BR}{CV}=1-Z/J
 <1-\prod_{i\notin T}(1-1/p_i)\le u/q.
$$
Hence **$q<uCV/(CV-BR)\le 2uBR$**. Include it and continue. With all bases included $Z>J$, so this process must end.

Start with all partial bases. There is at least one and their product divides $B$. Initially $BR\le B^2$. Each extension sends $BR$ to less than $2u(BR)^2$. Consequently for any $K\ge\max(1,f)$,
$$
 X<2B(2K)^{2^f-1}B^{2\cdot 2^f}. \tag{2}
$$
This eliminates unrestricted primes even when a component is supplied in full. The dependence on $f$ matters.

## 3. A bound with no support parameter

First $M>1$. Otherwise every base is fully supplied by a single row and the resulting graph, choosing one supplier per base, contains a cycle with $B=1$. For each base take
$t_i=\min(a_i,\max_j v_{p_i}(S_j))$ and choose one maximizing supplier if $t_i>0$. Set $d_i=p_i^{a_i-t_i}$ now on the entire graph. By construction $\prod_i d_i=M$. Removing the selected factors simultaneously leaves a product of residual row factors at most $2M$. Different selected targets at a common donor use different primes.

**Counting rows.** At least $s-2$ outputs are odd nonsquares, by the square-repunit theorem and the at most one odd exponent. At most $L$ targets are partial including those lacking any supply. They account for at most $L$ selected factors with odd exponent. The full targets account for at most one more. Every remaining odd nonsquare row must have residual factor at least 3. The number of such rows is at most $\log_3(2M)$. Therefore $s\le2L+3+\log_3 2<6L$ for $L\ge1$.

**Counting full links on a cycle.** On each cycle $B\le M$. If a full link has $b_{i+1}=1$, either its target has odd exponent or the supplying row is the exceptional square output at $3^4$. There are at most two such links. At most one $b_{i+1}$ equals 2. All other full links cost at least 3. If a 2 occurs among full links this gives $2\cdot3^{f-3}\le C\le2M$. Otherwise $3^{f-2}\le2M$. Either way $f\le L+3$.

Use $K=L+3$ in (2). Since $2K\le8L\le M^2$ and $2M\le M^2$, we get
$$
 X<M^{4\cdot 2^f}\le M^{32M^\alpha}.
$$
Every vertex either reaches a cycle or ends at a vertex without a supplier. On a simple path leading to a cycle, $x_i\le d_i S_{i+1}$, with the product of the encountered abundancy ratios at most 2. Thus the starting component is at most $2M$ times the cycle maximum. On a path ending without a supplier use $x_{\rm end}=d_{\rm end}$ to get at most $2M$ directly. All components are below $M^{33M^\alpha}$ because $M^\alpha\ge2$. Multiplication and $s<6L$ prove
$$
 \boxed{\log_3 m<198\,M^\alpha(\log_3 M)^2.} \tag{3}
$$

For an odd perfect $N$, all odd output valuations sum to their exact demands. Hence $M=N/\operatorname{lcm}_j(\operatorname{oddpart}S_j)$, the multiplicity from the earlier *Prime-networks-and-shared-residues.pdf*. For general inputs $M=D\prod_i p_i^{\min(a_i,\sum_j v_{p_i}(S_j))-t_i}$. This formula shows exactly why (3) cannot simply be substituted into the cubic denominator question.

## 4. Triangles with full links

For three vertices the claim is $X<B^8$. With at most one full link (2) gives $X<4B^5$ or better. For two full links the unique partial base $p$ satisfies $B=p^d$, $d\ge1$. Write the two full bases as $q<r$ and start the comparison at $T=\{p\}$. If it stops there $X<CBp$. Otherwise
$$
 g=C(p-1)-Bp>0,\qquad q<2C(p-1)/g<8B
$$
since $g\equiv-1\bmod(p-1)$ and hence $g\ge p-2$. If it stops at $\{p,q\}$ we get $X<CBpq<16B^4$. Otherwise
$$
 h=C(p-1)(q-1)-Bpq>0,\qquad r<C(p-1)(q-1)/h<16B^3.
$$
At the last comparison $X<CBpqr<256B^7$, enough when $B\ge256$.

The remaining finite reduction in [the checker](verify_rotated_walks_20261221.py) uses odd prime powers $3\le B<256$, $B<C\le2B$, $4\nmid C$ and all odd primes $q\ne p$ below the two bounds. With $r_0=\lfloor C(p-1)(q-1)/h\rfloor$, retain only $r_0>q$ and $CBpqr_0>B^8$. Rounding allows an extra endpoint. Only four tuples survive.

| $B$ | $C$ | $p$ | $q$ | $r_0$ | $CBpqr_0$ |
|---:|---:|---:|---:|---:|---:|
|3|5|3|11|100|49500|
|3|5|3|13|40|23400|
|3|5|3|17|22|16830|
|3|5|3|19|20|17100|

If $X\ge B^8$, then all three components are strictly between $B^8/C$ and $CBpqr_0$. For every possible prime $q<r\le r_0$ the program enumerates all prime powers of the three bases in this larger box, ignoring the original exponent and link restrictions. None of 140 triples has the required abundancy $C/B$. This proves the claimed exponent with a finite check.

## 5. Rotation gives a single-walk bound over competing routes

For $k\ge2$ put
$$
 A_k=\frac{\sum_i h_i(P^k)_{ii}}{\log m}.
$$
This is an ordinary return probability for the initial distribution $h_i/\log m$. Missing slots stop the walk. Unlike the earlier matching-copy estimate, the following bound counts each path once with its actual probability and charges no discount for full supplies.

Suppose $X<B^{D_k}$ for every simple cycle of length at most $k$. By (2) we can use
$$
 D_k=2+2^k+(2^{k-1}-1)\log_3(2(k-1)).
$$
For $k=3$ take $D_3=8$ by Section 4 and (2) for pairs. On a simple cycle of length $b\le k$,
$$
 \sum_{i\to j} h_i(1-P_{ij})=\log B
 >\frac{\log X}{D_k}\ge\frac{1}{kD_k}\sum_{i\to j}h_i. \tag{4}
$$
In particular its route probability is below $\exp(-1/D_k)$ by $-\log u\ge1-u$. Decomposing any closed walk of length $k$ into simple cycles by removing subloops proves (4) for it too, counting all edges with multiplicity.

Now sum over rooted closed walks $w=(i_0,\ldots,i_{k-1},i_0)$ with weight $p(w)=\prod P_{i_j i_{j+1}}$. Rotation by one step permutes the rooted tuples preserving this product, even for periodic walks. Thus
$$
 \frac{A_k\log m}{kD_k}\le
 \sum_w p(w) h_{i_0}(1-P_{i_0 i_1}) .
$$
The right side divided by $\log m$ is exactly the probability of $X_k=X_0$ and $X_{k+1}\ne X_1$ for the walk (with exit counted as a mismatch). Here $X_t$ denotes the state at step $t$. The event is contained in the event that a first transition occurs and the next $k$ steps fail to return to that first destination. By (1) its unnormalized mass is at most
$$
 \sum_j (h^T P)_j(1-(P^k)_{jj})
 \le\tfrac54\log m\,(1-A_k).
$$
Consequently
$$
 \boxed{A_k\le\frac{5kD_k}{4+5kD_k},\qquad A_3\le\frac{30}{31}.} \tag{5}
$$

The crucial averaging is over starting positions on each closed walk, not over an assumed stationary distribution. No estimate on the number of routes enters. Even without the finite triangle reduction, (2) and (5) give $D_3<14$ and $A_3\le105/107$.

## 6. Scope and reproduction

The constants are uniform in the number and sizes of the bases **at each fixed time**. They deteriorate as $k$ grows. A failure to return at step $k$ may just mean a different prime is occupied. In particular the estimate cannot be summed as a first-return or stopping estimate. For a warning, the abstract stochastic walk on three vertices with equal transitions to the two others has diagonal return probabilities $(1+2(-1/2)^k)/3$ at every vertex, yet never stops. This follows by diagonalizing the constant and sum-zero subspaces. The matrix is not presented as a divisor-sum realization.

The next open step is to control the cost of changing routes, for instance by showing that the mass of mismatches in Section 5 has a forced chance of reaching a missing slot after deleting a component. Another direction is to replace the doubling of the exponent in Section 2 by charging several successive full bases together. No tensor-rank argument can turn a failure to repeat into an exit without an arithmetic input.

Run [verify_rotated_walks_20261221.py](verify_rotated_walks_20261221.py) with unoptimized Python 3.10+ and compare with the [log](rotated_walks_checks_20261221.log). The [UTF-8 bundle](ChatGPT-Rotated-walks-2026-12-21.json) preserves the note, code and log and their SHA-256 hashes. The finite portion in Section 4 is part of the numerical proof of $30/31$. The separate four examples test rotation and the probability formulas for lengths 2–6. These tests are not a substitute for (4) or (5). The earlier defect-observer checker matched its log, and the original overlap checker passed in direct mode, including its 1,603,800 pair checks.

No formal verification, independent referee check, novelty claim or general contradiction is asserted.


### Elementary variant for the three-step bound

For (5) at $k=3$ one can avoid the square-repunit theorem. Only $B=1$ for a spanning triangle could require it. By the geometric bound the three odd bases would have to be $3,5,r$ with $r<16$ (omitting 3 or 5 gives a product below 2, and $(3/2)(5/4)r/(r-1)>2$ requires $r<16$). At 3 the exponent $a$ is even, since an odd exponent gives a divisor sum divisible by 4. Its sole supplier would have to give $3^a$ or $2\cdot3^a$. An even exponent $b$ at another prime $q$ cannot give $3^a$. This would require $q\equiv1\bmod3$ by the geometric sum, hence $v_3(\sigma(q^b))=v_3(b+1)$ by odd-prime lifting, impossible since $\sigma(q^b)>b+1$. With odd exponent $b$, $q+1$ divides $2\cdot3^a$, so $q\equiv-1\bmod3$ since $q\ge5$. Write $b+1=2u$. The complementary factor $\sum_{i=0}^{u-1}q^{2i}$ is a power of 3 with valuation $v_3(u)$ by the same lifting identity. It exceeds $u$ unless $u=1$. Thus $q=2\cdot3^a-1\ge17$, impossible. The lifting identity here follows by expanding a power of a number congruent to 1 modulo 3. A cubing adds one to the valuation of the difference from 1 and an exponent coprime to 3 leaves it unchanged.
