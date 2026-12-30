# Rank loss at small rows of a sparse divisor graph

**Conditional argument for review · Jacob Sussman · AI-assisted**

This is a separately derived mathematical argument. The learning experiment did not supply its proof. We assume the logarithmic frame inequality **(F)** and the indicated consequences used in the project drafts. No proof of (F) has been audited here. All graph assertions below count *distinct* directed edges unless multiplicity is explicitly mentioned.

The idea is to order divisor sums by their logarithmic sizes and follow the **span of their outside valuations** as rows enter. This distinguishes a low-dimensional family whose whole support occurs already among small rows from one where a new direction appears at the largest scale. The latter is the possible escape.

## Statement

Use distinct odd primes $x_i$ with arbitrary even exponents $a_i\ge2$. Put

$$
 S_a(x)=1+x+\cdots+x^a,\quad S_{a_i}(x_i)=D_i\prod_j x_j^{M_{ij}},
 \qquad \sum_i M_{ij}\le a_j,
$$

with $D_i$ positive integers coprime to all internal labels. Assume **$3\nmid D_i$ for every row**. Neither strong connectivity nor a predecessor at every prime is required. Let $m$ be the number of rows, $e$ the number of positive entries of $M$, and $r$ an upper bound on the rational rank of the matrix of prime valuations of the $D_i$. Let

$$
 W_i=a_i\log x_i,\qquad W=\max_i W_i,\qquad R=\log\operatorname{rad}\prod_i D_i.
$$

**Proposition, under (F).** Fix $B,r\ge0$ and suppose $e\le m+B$.

1. $W\ll_{B,r} 1+R$.
2. For each fixed $\epsilon>0$ the number of rows with $W_i\ge\epsilon W$ is bounded in terms of $B,r,\epsilon$ alone.
3. For some $\epsilon=\epsilon(B,r)>0$ and all sufficiently large $W$, the rows with $W_i<\epsilon W$ have strictly smaller exterior rank than the full matrix. In fact their combined outside support misses a prime.

**Odd perfect number consequence.** Delete a set of at most $r$ prime divisors, including the Euler prime and excluding 3, from an odd perfect number. Suppose the smallest deleted logarithm is at least a fixed positive fraction of the largest deleted logarithm. On any such sequence tending to infinity, the number of surviving edges minus the number of surviving vertices tends to $+\infty$. This includes deletion of just the Euler prime as in [Circuits, Theorem 3](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/05-Harmonic/Circuits.md). The result is ineffective.

For arbitrary deleted log sizes under the same count and exclusion of 3, a bounded edge excess in an unbounded family requires both boundedly many suppliers at the largest outside scale and unboundedly many suppliers at smaller scales, after passing to a subsequence. The argument does not exclude this scenario.

## Two inputs and a rank observation

We use (4) in Section 3 of the linked Circuits draft. For fixed $s$ and integer sequences $Y_1,\ldots,Y_s>1$ of log height $O(J)$, algebraically independent over $\mathbb Q$ in the sequence field at scale $J\to\infty$, (F) gives

$$
 \sum_{k=1}^s\log Y_k\le
 \log\operatorname{rad}\prod_{k=1}^sY_k(Y_k-1)+o(J).
 \tag{1}
$$

We also use [Jets, Lemma 4](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/05-Harmonic/Jets.md), which bounds the sum of weights of any fixed number $b$ of rows by $O_b(1+\log\operatorname{rad}(\text{exterior product}))$. Here exterior includes all primes outside *those* rows. The column capacities are its only graph requirement.

If arbitrarily many distinct $Y$ are available in each selected instance, one may take any fixed $s$ of them algebraically independently along a subsequence. Enumerate nonzero rational polynomials in $s$ variables. At step $n$, avoid the product of the first $n$ and the pairwise differences. This is possible on a Cartesian power once the set size exceeds each individual degree, by univariate interpolation in turn. Take a nonprincipal ultrafilter on this subsequence. Our choices $Y_i=x_i^{a_i+1}$ are distinct.

**Rank observation.** The support of any set of valuation rows is the union of the supports of a row basis. Indeed a column vanishing on the basis vanishes everywhere in its span. Thus $R\le r(W+\log 2)$ since $S_a(x)<2x^a$. This also works on an initial segment sorted by weight.

## Uniform control of incoming edges

First, any family of complete divisor sums whose valuation vectors have rank at most a fixed $k$ contains only boundedly many rows under (F). List the rows in order of weight and split into at most $k$ intervals, starting a new interval whenever the span increases. On an interval beginning at weight $J$, all output primes are covered by at most $k$ basis rows of weight at most $J$. Their combined log radical is at most $k(J+\log2)$.

If an interval has unbounded size, its starting weight must tend to infinity along a subsequence. Otherwise the output support is bounded and Jets, Lemma 4 with one row bounds all its weights, allowing only finitely many labels. The same lemma gives $W_i=O_k(J)$ throughout the interval as $J$ tends to infinity. Choose $s>2k$ independent $Y_i$ there and use (1) with $Y_i-1=(x_i-1)S_{a_i}(x_i)$. Counting each output prime just once yields

$$
 sJ/2\le \sum_i(a_i-1)\log x_i
 \le k(J+\log2)+o(J),
$$

a contradiction. This proves the assertion, including for each subfamily.

Apply it first to vertices of outdegree zero with $k=r$. Their number is bounded. Hence the sum of positive outdegrees in excess of one is bounded by $B$ plus this number. In particular only boundedly many vertices have outdegree different from one, and outdegrees are bounded. For any target $y$, all one-successor rows pointing to $y$ have complete valuation rank at most $r+1$, since only the column at $y$ is added. The same assertion bounds their number uniformly. Including the branching rows, indegrees are bounded too.

## The maximum scale

Suppose $W\to\infty$ and $R=o(W)$. Use scale $W$ and a nonprincipal ultrafilter as in Circuits. From a vertex with weight $W$, follow all edges to vertices with positive limiting $W_i/W$, using vertices represented by sequences of indices. Bounded outdegree makes the resulting graph finitely branching. Any fixed finite set of different vertices is simultaneously distinct on the filter.

For a positive-weight vertex with a unique internal successor $y$ use (1) on $Y=x^{a+1}$. Its only output primes are $y$ and outside primes. Thus

$$
 \log y\ge (a-1)\log x-o(W)\ge W_i/2-o(W).
 \tag{2}
$$

If the forward closure is finite, all internal factor occurrences it sends outside that closure have combined log size $o(W)$. Indeed there are boundedly many edges in its rows and even a repeated edge to a zero-weight vertex has log size at most the target weight by capacity. The original outside log radical is $o(W)$ too. Jets, Lemma 4 on this finite closure contradicts the maximizing weight.

An infinite closure contains an infinite simple directed path by finite branching. After the boundedly many branching vertices, each row has one successor. Along this tail (2) makes the limiting weights nondecreasing and multiplies them by at least $3/2$ whenever $a\ge4$, since the successor exponent is at least two. All sufficiently late exponents must therefore equal two. This is impossible. For three consecutive large labels $x,y,z$, the first arrow gives $y\mid x^2+x+1$, hence $y\equiv1\bmod3$ by multiplicative order. Then $3\mid y^2+y+1$, forcing either $z=3$ or an outside factor 3, both excluded. This proves part 1.

## The number of large rows

For each fixed $\eta>0$, all but boundedly many rows with one internal successor satisfy

$$
 \log y\ge(a-1)\log x-\eta W.
 \tag{3}
$$

Otherwise choose $s>r/\eta$ independent $Y_i$ among the failures at scale $W$, which tends to infinity by distinct labels. Applying (1) and allowing the selected successors their full log sizes gives

$$
 s\eta W<\sum_i\big((a_i-1)\log x_i-\log y_i\big)
 \le R+o(W)\le r(W+\log2)+o(W),
$$

a contradiction.

If the number of rows of weight at least $\epsilon W$ is unbounded, take walks of length $n$ starting there and avoiding all rows of outdegree different from one and all failures of (3) for $\eta=1/n$. For each fixed $n$ the number of forbidden starts is bounded, since indegrees are bounded. Choose successively larger instances and let $n$ tend to infinity. Repeated vertices along a walk are harmless. At every fixed position the limiting weight is at least $\epsilon$ by (3). The nondecrease, factor $3/2$ and two consecutive quadratic rows argument from (2) again gives a contradiction. This proves part 2.

If the low rows cover the entire outside support, they contain at most $r$ basis rows covering that support. Then $R\le r(\epsilon W+\log 2)$, which contradicts part 1 for sufficiently small fixed $\epsilon$ and sufficiently large $W$. When $r=0$, part 1 already bounds $W$. This proves part 3.

## Returning to perfection

Use the surviving primes as internal vertices. Their capacities follow from the exact divisor-sum balance and their exponents are even. Outside valuations have at most $r$ columns and exclude 3. For fixed $B$, if $W$ stays bounded, the surviving labels are bounded in number. Thus the total number of branching ordinary rows in the entire number is bounded, including any deleted ordinary primes. This is impossible in an unbounded family by [Ends, Theorem 2](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/05-Harmonic/Ends.md) under ordinary integer $abc$, which follows from (F) as in Circuits, Section 9. This also covers an empty surviving set.

Pass to $W\to\infty$. Part 1 forces the largest deleted log to be $\gg_{B,r}W$, since $R$ is at most $r$ times this log. Under comparability every row meeting a deleted prime has weight $\gg W$ because $S_a(x)<2x^a$. Part 2 bounds their number. Every branching ordinary row either is deleted, meets a deleted prime or has surviving outdegree at least two. All three counts are bounded, again contradicting Ends.

Even without comparability, among the deleted primes actually supplied by surviving rows, the largest log is $\gg W$ and each such log is at most $W+\log2$. Pass to a subsequence with all their ratios to $W$ convergent. The positive-limit group is nonempty and has only boundedly many suppliers by part 2. The zero-limit group must have unboundedly many suppliers, or the same Ends argument applies. This is the remaining two-scale obstruction.

[Check the finite rank decomposition](check.py) with Python 3. The code does not check (F), any asymptotic estimate or the upstream drafts.

## Comparison with a concurrent argument

The [Forks draft](https://github.com/jacobalansussman/mathslop/blob/94af5efedb81aeb6f8bc81564c25f7f9cbaab06c/papers/odd-perfect-numbers/05-Harmonic/Forks.md) appeared after the source snapshot used above. Under (F) its Theorem 1 implies a stronger deletion conclusion when combined with just the zero-outdegree argument here.

Indeed for **any** fixed number of deleted vertices including the Euler prime, that theorem forces unboundedly many disjoint branching triples in the surviving graph along an unbounded family. Otherwise delete a bounded maximal collection as well. Every surviving row would then have at most one surviving target, so the sum of secondary log factors in Forks would vanish. On the other hand, zero-outdegree rows have complete divisor-sum rank bounded by the number deleted, hence are bounded in number by the rank argument above. That argument never used the exclusion of 3. The excess of edges over vertices is at least the number of branching rows minus the number of zero-outdegree rows. It therefore diverges with **no comparability condition and even when 3 is deleted**, assuming Forks and the same frame input. The two-scale case is a limitation of the standalone argument. The abstract fixed-rank statement above has different hypotheses.
