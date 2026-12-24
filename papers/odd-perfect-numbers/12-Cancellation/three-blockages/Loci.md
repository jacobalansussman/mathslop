# Testing an exceptional locus with integral quotients

[Overview](README.md) · [Product-height background](../../06-Overlap/Odd-perfect-Vojta-denominator.md)

A product-height estimate may place prime tuples on a proper algebraic locus. Here is a further test **on** that locus, in any dimension. It gives necessary conditions, including a cyclotomic field test for the components of a zero fiber. It does not prove that every remaining component fails.

## 1. Keep the quotients

Fix any finite directed pattern of distinct prime bases $p_i$, fixed lengths $j_i\in\{3,5,7\}$ and nonnegative internal multiplicities $e_{iv}$ such that
$$
 y_i=\frac{\Phi_{j_i}(p_i)}{\prod_v p_v^{e_{iv}}}\in\mathbb Z.
$$
The same argument works for any fixed prime lengths. A component stated in coordinates $p_i^{j_i}$ is first pulled back under these power maps. Pass to an irreducible locus with a Zariski-dense set of tuples, freezing any constant coordinates. We discuss the remaining varying coordinates. Absorb constant targets into fixed denominators and discard arrows out of constant sources, which cannot have varying targets.

Take the closure of the graph of the functions $y_i$ on this locus, and a smooth projective resolution $X$ over $\mathbb Q$ on which the coordinate maps $f_i$ (the bases) and $g_i$ (the quotients) are morphisms to $\mathbb P^1$. One can take a log resolution of their zero and pole divisors at the same time. Work over the dense open where this construction is an isomorphism. We may take the locus geometrically integral because rational points on distinct conjugate components lie in the intersections. Write $Z_v=f_v^*(0)$ with multiplicities, and let $B$ be the reduced union of the pole divisors of all $f_i,g_i$.

**Proposition 1.** After restricting to a dense subset there is, for each varying $v$, a prime divisor $D_v$ **over $\mathbb Q$** in $Z_v$ with all the following properties.

1. Its multiplicity in $Z_v$ is one. It belongs neither to $B$ nor to any other zero fiber $Z_w$ of a base.
2. On $D_v$, every incoming $f_i$ is a primitive $j_i$-th root of unity in $\mathbb Q(D_v)$. In particular this field contains $\mathbb Q(\zeta_{m_v})$, where $m_v$ is the product of the **distinct** incoming prime lengths, with empty product 1. A geometrically integral $D_v$ is impossible at a target with any incoming arrow.
3. For $M=\sum_v(Z_v-D_v)$, the height $h_M$ is bounded on this subset. Consequently $M$ cannot be big. With the truncated Vojta input below, $K_X+B+\operatorname{Supp}M$ cannot be big either, taking the boundary reduced if needed.

**Proof.** Spread out the variety, maps and the finitely many divisor decompositions over $\mathbb Z[1/S]$ for a finite set of bad primes. Remove tuples with any varying base in $S$, a finite union of proper closed fibers. Properness extends each remaining point over every good local ring. The section meets the zero fiber $Z_v$ at exactly one good rational prime $p_v$, to order exactly one, since its image is the integer prime $p_v$. All component orders are nonnegative integers and add with multiplicities. This picks a unique component of multiplicity one. The section misses every pole at finite good primes by integrality of both the bases and the quotients. At $p_v$ it misses every other base zero fiber by distinctness. The finitely many component choices give a finite partition, one part of which is dense by irreducibility. This proves property 1.

At the generic point of the selected component all maps are finite-valued, so the defining quotient identity forces $\Phi_{j_i}(f_i)=0$ there for every arrow into $v$. The compositum of the indicated cyclotomic fields gives property 2. Geometric integrality would make $\mathbb Q$ algebraically closed in its function field.

All missed components have zero local contact at every good finite prime. At the finitely many bad places and at infinity their local heights are bounded above, since each is part of a base zero fiber, and the local height of that fiber is bounded by functoriality for integer primes outside $S$. At infinity the bases are at least 2, and at bad finite places they are units. Local heights of effective divisors on a projective variety are bounded below off the support at these fixed places. Thus $h_M=O(1)$. A big divisor has a positive multiple linearly equivalent to an ample divisor plus an effective one. Off the latter's support this contradicts Northcott finiteness for a dense set of rational points of bounded height.

Finally the points are integral outside $S$ for the reduced boundary $B\cup\operatorname{Supp}M$. If its log canonical divisor is big, the [truncated height inequality](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026) bounds its height by an arbitrarily small positive multiple of an ample height plus a constant off a proper closed set. The truncated count outside $S$ is zero and the rational discriminant term vanishes. Apply the same ample-plus-effective comparison, choosing the multiple small enough. This contradicts density. This last step alone uses that external input. $\square$

**Why the graph matters.** For bare coordinates $x,z$ on the plane, $z=0$ is geometrically integral. It would be wrong to use that fact alone to exclude $z\mid x^2+x+1$. On the quotient graph $zy=x^2+x+1$, the affine fiber $z=0$ has function field $\mathbb Q(\sqrt{-3})(y)$, exactly what the test requires. Omitting the added coordinate would give a spurious contradiction.

## 2. Curves of any tuple length

**Corollary 2.** On a curve carrying infinitely many tuples with all bases varying, put $d_v=\deg(f_v)$. Then

* The smooth completion has genus zero and the bases and quotients together have at most two geometric poles in total.
* Each $Z_v$ is a **single reduced closed point** of degree $d_v$, disjoint from all poles and other base zeros. In particular $\varphi(m_v)\mid d_v$. Incoming lengths 3 and 5 require a multiple of 8, lengths 3 and 7 a multiple of 12, and all three a multiple of 48.
* If $e_v=\sum_i e_{iv}$, a positive fixed relative excess $\sum_v(e_v-1)\log p_v\ge c\sum_v\log p_v$ with $c>0$ requires
$$
 \sum_v(e_v-1)d_v\ge c\sum_v d_v.
$$
Moreover $\sum_v e_{iv}d_v\le(j_i-1)d_i$ at every source.

**Proof.** Apply [Siegel's integral point theorem](https://arxiv.org/abs/0907.2097) to the affine graph with its quotient coordinates. By Proposition 1 no nonzero effective $M$ is possible on a curve, since positive degree is big. The residue field of its selected closed point therefore has degree $d_v$ and contains the indicated cyclotomic field. A genus-zero curve with a rational point is a projective line. For a parameter $t$, functoriality gives $\log p_v=d_v h(t)+O(1)$. Divide by $h(t)$ along an unbounded sequence to obtain the inequality. The source bound follows either from the row sizes or by adding degrees of their zero divisors. $\square$

In the one-pole case move the pole to infinity. All base and quotient functions are polynomials in one parameter. Every varying base polynomial is irreducible over $\mathbb Q$ up to a constant, and every prescribed row divisibility is an actual polynomial divisibility over $\mathbb Q$. For instance a curve with target degree 6 receiving lengths 3 and 5 is ruled out without estimating any heights. Two conjugate poles need separate treatment, and irreducibility of the one-pole polynomials does not imply simultaneous primality.

## 3. Remaining issue

These are tests on a specified variety. They neither supply a bounded pattern witnessing positive excess in every candidate nor prove that every passing variety can be removed. In higher dimension a missed divisor can fail to be big, and the selected components can acquire cyclotomic constants on the resolution. Any lower-dimensional locus produced by one test has to be analyzed on its own quotient graph. There is no uniform effective cutoff here.
