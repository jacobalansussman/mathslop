# Relations between branches of the prime divisor graph

**Jacob Sussman** · 29 December 2026 · Conditional proof draft for review

In an odd perfect number, every prime must receive all its required copies from divisor sums at other primes. Can the different branches supplying a prime be algebraically independent? Under a truncated height inequality, independence forces the logarithms at the two ends of an arrow to become equal in ratio, and every arrow to carry just one copy, in a precise limiting sense. For several exponent sets this forces a contradiction. The argument allows algebraic relations within each branch and between a target and its suppliers.

## 1. A finite consequence

Write $S_a(x)=1+x+\cdots+x^a$. For an odd perfect $N$ write $a_p=v_p(N)$ at its prime divisors, $L=\log N$ and $W_p=a_p\log p$. Draw an arrow $p\to q$ for $e_{pq}=v_q(S_{a_p}(p))>0$. The column sums of $e$ are $a_q$. We use a bound $A$ on **all** exponents including the unique odd one. The latter is unique since $v_2(\sigma(N))=1$. Call the other vertices ordinary.

Fix a finite set $\mathcal M$ of odd lengths $m\ge3$ allowed at ordinary vertices, so $a_p+1\in\mathcal M$. For $m\in\mathcal M$ define

$$
 D_m=\{d>1:\ d\mid b\text{ for some } b\in\mathcal M,\ b\le m,\ \gcd(d,m)=1\}.
$$

Let $b_m$ be the dimension over $\mathbb Q$ of the span of 1 and the primitive $d$th roots of unity for $d\in D_m$. We will use the condition

$$
                        b_m<m-1\quad(m\in\mathcal M). \tag{1}
$$

For example this holds for $\{3,5,7\}$, any two distinct odd primes, and $\{3,\ell,r\}$ for primes $3<\ell<r$. Indeed for distinct prime orders the dimension is at most $1+\sum_{d\in D_m}(d-2)$ by summing the nontrivial roots. For the last example $b_r\le\ell<r-1$. It also holds when the allowed lengths are powers of the same odd prime, since $D_m$ is empty.

A branch at $q$ starts at a distinct direct supplier $p$ and continues backwards following incoming arrows. A label at depth at most $d_0$ in that branch is a prime at the start of a directed walk of length between 1 and $d_0$ ending with $p\to q$. Labels used in different branches have separate variable slots, so the same prime reached twice can witness a relation. A relation of degree at most $d_0$ means a nonzero integer polynomial of total degree at most $d_0$ vanishing on the indicated labels. Its coefficient size is the largest absolute coefficient.

**Theorem 1.** Assume (V) below and (1). For every fixed $B_0>1$ there exist an integer $d_0\ge1$ and $\delta>0$ with the following property for every sufficiently large $N$ as above. Targets $q$ of total $W_q$ at least $\delta L$ have a witness of the following kind.

* Choose labels in at least two distinct branches, at depth at most $d_0$, at most $d_0$ labels in all. There is a number $c\in[1/d_0,1]$.
* Together the chosen labels have a relation of degree at most $d_0$ and coefficient size below $q^{c/B_0}$.
* Within each individual chosen branch there is no relation on its chosen labels of degree at most **the degree of the joint relation** and coefficient size at most $q^c$.

One can require in addition that **either** the witness uses just two branches **or** it is a linear relation on direct suppliers alone. In particular one need not search for nonlinear relations of large depth involving three or more branches.

The constants are qualitative. The theorem forces a relation involving more than one branch, with a prescribed separation in coefficient heights. It does not exclude such relations. A common ancestor is a simple way they can arise.

## 2. The height assumption

We assume the rational-point case of the truncated Vojta inequality. For each fixed smooth projective integral variety $X$ over $\mathbb Q$, reduced simple normal crossings divisor $\Delta$, ample divisor $H_0$ and rational $\epsilon>0$, off a proper closed set,

$$
 h_{K_X+\Delta}\le N^{(1)}(\Delta)+\epsilon h_{H_0}+O(1). \tag{V}
$$

The truncated count charges $\log p$ just once at a finite prime meeting the boundary, even at a crossing. The statement is a specialization of [Theorem A in the December 11 preprint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). It is used here as a hypothesis. No uniformity in the variety, dimension or error parameter is assumed.

We first give the local limit and then the height argument. The latter relies on the nonnegativity of a difference between a truncated count and a divisor height. Keeping this difference on an entire model lets us adjoin a target even when the target is algebraic over the labels already present.

## 3. A stationary limit

Take any sequence of these $N$ tending to infinity. At a vertex put $H_p=\log p$. Root the graph with probability $W_p/L$. A directed edge has weight $e_{pq}H_q/L$. Its target law is exactly the root law. Its source law differs in total variation by $O(1/L)$, since

$$
 \sum_p\left|\sum_q e_{pq} H_q-W_p\right|\le 2\log 2.
$$

Indeed the positive logarithmic corrections $\log(S_{a_p}(p)/p^{a_p})$ sum to $\log 2$, and deleting the output at 2 costs $\log 2$. The root prime tends to infinity in probability by the exponent bound. On an edge put $Z=\log(H_q/H_p)$. We have $Z\le\log(A+1)$ and $\mathbb E Z=o(1)$ by the two marginals and $\log H_p=O(1+\log L)$. Thus the negative parts have bounded expectations, uniformly along the sequence.

Here are details on taking limits. Retain first the edges with $Z\ge-k$ for each integer $k\ge1$, remembering the nested levels of retention. Indegree is at most $A$ and outdegree at level $k$ at most $(A+1)e^k$. On fixed finite balls in these undirected neighborhoods take subsequential limits of the rooted ordered graphs, exponents, multiplicities and the ratios $H_i/H_{\rm root}$. One can order neighbors by their actual primes. Keep the levels as marks even if a ratio tends to a threshold. Keep also the identifications of vertices under inclusions of balls. Equivalently one can use finite lists of walks at each level and record equality of endpoints. Take the union over all levels and radii, within the component of the root. Write $h_i$ for limiting logarithms in root units. These are positive and finite at every such vertex.

We include countably many additional marks in this extraction, as described in Section 4. For an explicit compactness convention, use compact intervals for bounded marks, compactified real lines for unbounded marks and separate flags for undefined expressions. The countable product of this data has subsequential weak limits, supported on realizable limits of graphs with $N$ tending to infinity. Indeed every neighborhood of a point in the support has positive limiting probability, so one can take successively later representatives in shrinking neighborhoods. All assertions about a realized point below can be read along such a diagonal sequence.

The edge mass omitted at level $k$ is $O(1/k)$. At a fixed level all local sums over retained neighbors pass to the limit, including those with bounded continuous functions of the graph rerooted at an endpoint. To see this for cylinder functions, enlarge the level and radius to include the edge and the finitely many required neighborhoods, transforming every normalized height by the root ratio. Then let $k$ increase. The resulting edge law has both marginals equal to the root law. In particular almost surely

$$
 \sum_i e_{ij}=a_j,\qquad \sum_j e_{ij}h_j=a_i h_i. \tag{2}
$$

Both sums at the root are bounded above by their stated values before taking expectations in the limit, with vanishing row error in root units. Equality follows from full retained mass. The conditional probabilities are $e_{ij}/a_j$ backwards and $e_{ij} h_j/(a_i h_i)$ forwards. Every edge has positive conditional probability in each direction. Thus almost sure vertex statements hold simultaneously throughout the countable component by finite walks. Truncating $Z$ from below before passing to the limit gives

$$
            \mathbb E Z\ge0,\qquad Z=\log(h_j/h_i)
                  \quad\text{on }i\to j. \tag{3}
$$

Indeed the truncation only increases each finite expectation, and the common upper bound permits the decreasing limit. In particular $Z$ is integrable. This is where bounding the odd exponent as well as the even ones is useful.

## 4. Fields, models and marks

Fix a realized limit and let $H$ be the logarithm of its root prime along the realizing sequence. Include $1/H$ among the marks, so $H\to\infty$ almost surely. A label $x_i$ denotes the sequence of primes at vertex $i$. Use the following countable convention to retain information about small coefficients.

For each nonempty finite ordered tuple of labels and each positive degree bound, include the integer coefficients of a relation of **minimum coefficient size** up to that degree, with a fixed deterministic tie rule. Such a relation exists by using a linear polynomial at one label. Each of these integers has logarithmic height $O(H)$ by that same choice. Include zero and denominator flags and the limits of heights divided by $H$ for every fixed rational expression in finitely many labels and auxiliary integers. These are marks of the tuples, available in every ball containing them. We also include the normalized heights of fixed divisor presentations used on such tuples, taken on the open sets where defined, and the truncated prime counts of the marked functions. All choices here can be indexed by finite descriptions over $\mathbb Q$. In particular these marks are countable and do not require a choice of an arbitrary infinite sequence of coefficients.

The eventually defined rational expressions modulo eventual equality form a field $K$, with subfield $F$ of elements of logarithmic height $o(H)$. The flags make every fixed nonzero expression eventually nonzero. The usual polynomial root height bound shows that $F$ is relatively algebraically closed in $K$. Every finite subextension generated by labels over $F$ is therefore regular. A tuple independent over $F$ admits no polynomial relation of any fixed degree with integer coefficients of log size $o(H)$, even on a subsequence. Otherwise the marked minimum-size relation gives one over $F$. Conversely a relation over $F$ can be cleared to integer coefficients of log size $o(H)$ since its list of rational coefficients is fixed.

For a finite tuple $T$ of vertices consider smooth projective models of $F(x_i:i\in T)$ over $F$ on which $x_i$ and $S_{a_i}(x_i)$ are morphisms to the line and the reduced union $\Delta$ of their zeros and poles has simple normal crossings. Use resolution in characteristic zero. Denote a divisor height divided by $H$ in the limit by $\lambda$. Define the model's difference

$$
 C(X,T)=n(T)-\lambda(K_X+\Delta),\qquad
 n(T)=\lim H^{-1}\log\operatorname{rad}
                    \left(\prod_{i\in T} x_i S_{a_i}(x_i)\right),
 \tag{4}
$$

where the radical in the limit is taken on the actual positive integers.

Here are the details allowing (V) over the small field, as also used in [Concentration in divisor sums of odd integers](Transfers.pdf), page 3. For each fixed calculation descend all the varieties, equations, maps and finitely many witnesses of relations to a finitely generated subfield $F_0\subset F$. One may include generators of the ideals of relations of the tuples over $F$ and the coefficients of the birational descriptions. The tuples are generic on the descended loci. Geometric integrality and the needed equalities can be checked after extension to $F$. Spread the data over a projective model of $F_0$ over $\mathbb Q$, and resolve the total model and the boundary, preserving the smooth generic fibre with its normal crossings. The absolute canonical class restricts to the relative one up to a base factor. Heights of fixed base data are $o(H)$, since the base coordinates are rational expressions of negligible height. Effective vertical divisors have negligible height in these units, by domination by pullbacks of effective divisors on the base. This gives consistent heights under extensions of the small coefficient field. Every fixed ample height on the total model is $O(H)$ by rational evaluation on the generic locus.

Outside the good spread, the log sum of primes to discard in a truncated count is $o(H)$, by clearing the small coefficients and excluding the complement of the open set on the base. At good primes contact with the union is exactly a zero or pole of one of the marked functions. This follows by using the full inverse images of zero and infinity as divisors and spreading their equalities over that open set. The count is therefore $n(T)$ in normalized units. The realizing points avoid each fixed proper exceptional set eventually by the flags and genericity. Apply (V) and then let its error parameter decrease. We get

$$
                             C(X,T)\ge0. \tag{5}
$$

We also use that a fixed effective divisor has nonnegative normalized height and pays at least its good finite contacts. These follow from the effective divisor height bound on a fixed spread, with vertical changes negligible as above. The construction uses only fixed finite calculations before taking a limit. Conditions such as regularity of the field generated by a tuple, or the validity of a finite model description, are measurable in the marked data. They involve polynomial identities or countable combinations of tests over the countable field of expressions. Divisor presentations on the spread use the same convention. In particular the infima below are measurable. Changing the root rescales every normalized height and count by the same positive factor without changing $F$.

## 5. Adjoining a target and combining branches

Let $P_i$ be the set consisting of $i$ and every vertex with a directed path to $i$. Define

$$
 r_i=\inf_{i\in T\subseteq P_i,\ T\ {\rm finite},\ X} C(X,T).
$$

The single line with coordinate $x_i$ and marks at zero, infinity and the $a_i$ simple roots of $S_{a_i}$ has log canonical degree $a_i$. A repeated prime in the output costs only one copy in the count. Thus

$$
 0\le r_i\le h_i-\sum_{i\to j}(e_{ij}-1)h_j\le h_i . \tag{6}
$$

For an infinite sum first use any finite list of repeated primes. The leading bound for the count is $h_i+a_i h_i$, by the sizes of the two integers, and $x_i$ is transcendental over $F$ by positive height.

**Adjoining a target.** Suppose $T$ contains an immediate supplier of $j$. We can add $j$ to $T$ without increasing the difference (4). If already present there is nothing to do. If $x_j$ is transcendental over the tuple, take the product with its marked line. The log canonical height increases by $a_j h_j$, and the new count by at most that much, since the prime $x_j$ was already counted in the supplier's output.

Otherwise take a smooth model $Y$ for the algebraic extension mapping generically finitely to $X$, resolving the new functions as well. Write $\pi$ for the map and $\Delta'$ for the reduced inverse image of the old boundary. The logarithmic Jacobian gives an effective difference

$$
 K_Y+\Delta'-\pi^*(K_X+\Delta)
$$

up to linear equivalence. Indeed pullbacks of logarithmic differentials have at most logarithmic poles in the reduced inverse image, and their top exterior power is nonzero by separability. The remaining components $D$ of the new reduced boundary add their full height $\lambda(D)$ to the log canonical height. New primes in the truncated count must meet $D$ at good places and so add at most $\lambda(D)$. This proves the assertion also for algebraic extensions, including birational changes. In particular,

$$
                            r_j\le r_i\quad(i\to j). \tag{7}
$$

**Combining branches.** For a vertex $j$ let $I_j$ be the set of distinct immediate suppliers and $n_j=|I_j|$. Say the branches at $j$ are independent if the fields $F(x_v:v\in P_i)$ for $i\in I_j$ have additive transcendence degrees on all finite subtuples. In other words independent tuples chosen separately from their label sets remain independent on concatenation. With one supplier this holds automatically.

If the branches at $j$ are independent, then

$$
                r_j\le \sum_{i\in I_j}r_i-(n_j-1)h_j. \tag{8}
$$

Indeed take models approximating the separate infima and use their product over $F$. It is a model of the joint tuple since the factors are geometrically integral and the joint tuple has full dimension. The sum of the factor boundaries pulled back to the product has simple normal crossings and gives additive log canonical heights. The prime $x_j$ occurs in every count before taking the union, so at least $(n_j-1)h_j$ is saved. Add $j$ by the preceding argument, then take the infima. It is essential to count **distinct suppliers** in (8). Repeated copies enter separately through (6). The identical proof works for a nonempty independent subset $J\subseteq I_j$, with $J$ and $|J|$ replacing $I_j$ and $n_j$. In particular one independent pair $i,i'$ gives $r_j\le r_i+r_{i'}-h_j$.

## 6. What independence would force

**Theorem 2.** In the stationary limit of Section 3, assume (V) and almost sure **pairwise** independence of the branches at the root. Condition (1) is not needed here. Almost surely all vertices are ordinary, every arrow is simple in multiplicity, and $h_i=h_j$ on every arrow.

**Proof.** Pairwise independence holds throughout the component. There can be no directed cycle. Indeed, if a vertex on the cycle had a second supplier, the branch through the cycle and the branch through this supplier would share its transcendental label. Hence at each cycle vertex the preceding vertex supplies all copies by (2). This would hold in the realizing integers eventually, since all multiplicities are discrete and bounded. The product of the full powers on this finite cycle would divide its own divisor sum. Its abundancy is strictly bigger than 1 and tends to 1 because each of the finitely many bases grows. This is impossible.

A stationary forward walk therefore visits distinct vertices. Any property occurring at only a uniformly bounded number of vertices in the finite graphs, and recorded by local flags, occurs with probability zero at the root. Indeed in a limit component it still occurs at most that many times by finite observation. The expected number of visits in $k$ positions is $k$ times its root probability. We apply this first to the unique odd exponent. Also, for a fixed prime $\ell$ there are at most $A$ vertices $p$ with $\ell\mid S_{a_p}(p)$ when $\ell$ is odd, by $\sigma(N)=2N$. Keep these flags, and the congruence flags modulo each fixed integer, in the extraction. In particular there is almost surely no square vertex $p$ with $p\equiv1\bmod3$.

Let $U_i=r_i/h_i\in[0,1]$. This definition does not depend on which vertex is used as root. By (7), $U_i=0$ implies $U_j=0$ along an edge. Stationarity makes the two zero events equal almost surely. On that part all suppliers have zero $r$, so the pair version of (8) forces $n_j=1$. For its sole supplier $i$ we obtain from (6)

$$
                       h_i\ge(a_j-1)h_j\ge h_j .
$$

Hence $Z\le0$ there. On the positive part, (7) gives

$$
                Z\le D=\log U_i-\log U_j .
$$

The conditional marginals of $U$ on this part agree. The negative part of $D$ is integrable by (3), and $\mathbb E[D\mid U_i>0]=0$ whenever this event has positive probability. To see it, truncate both logarithms below at $-M$. The truncated difference has expectation zero and its positive and negative parts separately increase to the respective parts of $D$. This proves the assertion without assuming logarithmic integrability of the individual $U$'s.

Equation (3) now forces equality in both estimates. On the zero part we would have $h_i=h_j$ and $a_j=2$ almost surely, hence both endpoints square vertices. A growing prime receiving from a square must be 1 modulo 3, since its order for the supplying base is three. This was excluded above. Thus $r$ is positive and constant along edges, by equality $Z=D$.

If $n_j\ge2$, the pair version of (8) with this common $r$ gives $h_j=r$. If $h_j>r$, the unique supplier has $h_i\ge r+(a_j-1)h_j>h_j$ by (6). Hence the event $h_j/r>1$ propagates backwards. By stationarity it agrees almost surely at both ends. Strict decrease of $h/r$ on a positive mass of such edges contradicts the equal conditional marginals, for instance by applying the bounded strictly increasing function $t/(1+t)$. Thus $h_j=r$ throughout. Equation (6) excludes all repeated copies. $\square$

## 7. Roots of unity and the finite conclusion

Assume (1) as well as the hypotheses of Theorem 2. Take the largest ordinary length $m$ of positive root probability. Larger lengths are absent throughout almost every component. At a target of length $m$ there are exactly $m-1$ distinct suppliers, with prime labels $u_i$, and the target label is $q$. All logarithms divided by $\log q$ tend to 1.

The order $d_i$ of $u_i$ modulo $q$ is a divisor greater than 1 of the supplier length for large indices. Order one would require $q$ to divide the bounded length. Pass to a subsequence to fix these orders. If some prime $\ell$ divides $d_i$ and $m$, then $q\equiv1\bmod\ell$ and $\ell\mid S_{m-1}(q)$, one of the bounded-occurrence events already excluded. Hence $d_i\in D_m$. If $D_m$ is empty we already have a contradiction.

Put $l=\operatorname{lcm}_i d_i$. Choose a primitive $l$th root modulo each $q$ and, after a subsequence, represent the $u_i$ modulo $q$ by fixed powers of this root. Denote the corresponding complex roots by $\xi_i$. Every rational linear relation on $1,\xi_1,\ldots,\xi_{m-1}$, cleared of denominators, reduces to the corresponding relation modulo $q$ by the cyclotomic polynomial. By (1) the $m$ entries have at least two linearly independent integer relations. For each of these,

$$
                   c_0+\sum_i c_i u_i=k q
$$

with $k$ integral on the chosen subsequence and of logarithmic height $o(\log q)$ there by equality of the limiting heights. The two multipliers are rational expressions in the labels. Their normalized heights have limits on the full realizing sequence by Section 4, so both belong to $F$. Eliminating $q$ gives a nonzero linear relation over $F$ on 1 and the suppliers. Indeed if either multiplier is zero use its own relation, and otherwise the two coefficient vectors stay independent over $F$. This is a linear relation on direct suppliers, each of which separately is transcendental over $F$.

**Proof of Theorem 1.** If it failed for a fixed $B_0$, take a sequence tending to infinity with witness probability below $1/n$ for $d_0=n$. Use only witnesses satisfying the additional alternative. The witness events are increasing with $d_0$, because the internal degree test uses the degree of the actual relation. Take the marked limit of Sections 3 and 4. If a pair of branches at a root fails independence, choose finitely many labels from those two branches, each branch's tuple independent over $F$ but their union dependent. This is possible by taking transcendence bases from finite generating tuples.

For each tuple and fixed degree $D$, the logarithm of the minimum coefficient size divided by $\log q$ is among the marks. At some fixed $D$ this is zero for the combined tuple and strictly positive for each individual tuple by Section 4. Choose a positive rational $c<1$ smaller than all the latter values. The event that the combined mark is strictly below $c/B_0$ and the individual marks strictly above $c$, with these finite walks visible at some finite level, is open in the marked coordinates. It implies a finite witness once $n$ exceeds the depths, the tuple size, $D$ and $1/c$. Its limiting probability is zero by the open-set bound for weak convergence. Taking a countable union over all these choices gives almost sure pairwise branch independence. Apply the identical open-set argument with $D=1$ and one label in each of any number of branches at depth one. Each singleton is transcendental, so it excludes almost surely any linear relation over $F$ among the direct suppliers and 1. This contradicts the preceding root-of-unity argument on a set of positive probability and proves Theorem 1, including its additional alternative. $\square$

## 8. Limits of the conclusion

The height inequality pays for a repeated target in a product of independent models. Algebraic relations across the models can prevent that product from representing the actual points. The result identifies a necessary failure of independence, and gives a finite formulation involving coefficient size. It neither forces a particular relation nor excludes all of them. Large exponents also require control beyond the bounded positive log increment used in (3). No general finiteness or nonexistence assertion, or proof of the restricted Ore conjecture, is made here.

The use of (V) is conditional. The cited preprint has not been independently verified in this work. This mathematical draft has not been peer reviewed or formally verified.
