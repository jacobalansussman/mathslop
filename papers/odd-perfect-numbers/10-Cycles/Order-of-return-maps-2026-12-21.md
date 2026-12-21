# What survives a change of representation in a cancellation network?

Independent research draft · 21 December 2026

**Result.** In the supply graph of any hypothetical odd perfect number, two closed routes can be chosen so that using each once in either order encodes a bit. After $k$ choices the same aggregate transfers give $2^k$ distinct analytic maps, distinguishable at one finite Taylor order independent of $k$. This is a necessary consequence of the hypothesis. The maps describe perturbations with other inputs held fixed. They do not give $2^k$ integer solutions or even $2^k$ distinct values at the proposed solution.

The motivation is to apply recursion to the transformations that compress a calculation. Section 4 tests the weighted crossing argument on those transformations and identifies a loss of information. Section 5 bounds a different quantity, the combined weight of matching paths in two or more copies. Section 6 corrects a proof in [the previous note](Immediate-reversals-2026-12-21.md). No Lean verification or priority is claimed.

## 1. Supply graph and independent shifts

Write $x_i=p_i^{a_i}$ for the exact components of an odd perfect number, $S_i=\sigma(x_i)$ and $\ell_i=\log(S_i/x_i)$. Put $e_{ji}=v_{p_i}(S_j)$ and $P_{ij}=e_{ji}/a_i$. Thus $i\to j$ is a request by $i$ to its supplier $j$. Rows sum to one. There is exactly one even $S_j$ since the product is $2N$. Call this vertex $E$. It is the only vertex with odd exponent.

The graph is strongly connected. Otherwise a proper sink component would have every required copy supplied internally. The product of its prime powers would divide its divisor sum, impossible since its abundancy is strictly between 1 and 2.

**Independence.** The numbers $\ell_i$ are linearly independent over the rationals. Clear denominators in a relation $\sum b_i\ell_i=0$ and take valuations of the corresponding rational product. At 2 we get $b_E=0$. At every $p_i$ we get $b_i=\sum_jP_{ij}b_j$. A largest entry must propagate to every vertex by strong connectivity, so all entries vanish.

**Branching.** At least one vertex has two distinct suppliers. Otherwise strong connectivity forces a single directed cycle. One or two odd bases have abundancy below 2 by the geometric series bound. With at least three there is a regular-to-regular link on the cycle, with both exponents even. In a single cycle every regular output is exactly one component since the outputs have no spare factors. Thus some $\sigma(p^{2a})$ is a square. By [Bugeaud and Mihăilescu, Math. Scand. 101 (2007), Theorem NL, case (i)](https://journals.msp.org/mscand/article/download/659/658), the only square with odd repunit length greater than one is $1+3+\cdots+3^4=11^2$. But the next output $\sigma(11^2)=133=7\cdot19$ cannot be a single component. This uses only the classical square case.

Choose a branching vertex $o$ and two outgoing neighbors. Return by shortest paths to $o$ to obtain simple loops $A,B$. The path from the closer neighbor cannot contain the other, since distance strictly decreases along shortest paths. So the loops have different vertex sets even in a tie. Their probability products $\lambda_A,\lambda_B$ satisfy $\lambda_A+\lambda_B\le1$ by their distinct first steps.

## 2. A transformation from the actual divisor sum

Vary the component $x_i$ to $x_i e^{z_i}$, equivalently varying its base to $p_i e^{z_i/a_i}$. Freeze all integer exponents, allocations and residual factors. Define

$$
 s_j(z)=\log\left(\frac{\sum_{r=0}^{a_j} p_j^r e^{rz/a_j}}{S_j}\right).
$$

This is a real interpolation of the polynomial equations, with strictly positive derivative. The coupled equations are $s_j(z_j)=\sum_iP_{ij}z_i$. Holding all incoming variables except $z_i$ at zero gives the edge map

$$
 G_{ij}(z)=s_j^{-1}(P_{ij}z).
$$

These maps fix 0 and are real analytic near the whole nonnegative axis. A path acts by composition in travel order, with off-path inputs reset to zero at each step. This operation is a probe of a fixed graph. It need not be a trajectory of the coupled equations.

For large positive $z$, the top monomial gives $s_j(z)=z-\ell_j+o(1)$, hence
$G_{ij}(z)=P_{ij}z+\ell_j+o(1)$. A loop $C$ therefore has expansion

$$
 G_C(z)=\lambda_C z+b_C+o(1),\qquad
 b_C=\sum_{\text{steps }i\to j}\ell_j\prod_{\text{later edges }e}P_e .
$$

The coefficient support in $b_C$ is the set of vertices visited. The two orders $AB$ and $BA$ have asymptotic constant terms differing by
$(1-\lambda_A)b_B-(1-\lambda_B)b_A$. This is nonzero by rational independence, different supports, and $\lambda_A,\lambda_B<1$. Consequently their maps $F_0,F_1$ differ as analytic functions. If all Taylor coefficients at 0 agreed they would agree on the entire connected positive axis.

## 3. A fixed finite order detects arbitrarily long words

Put $\mu_j=s'_j(0)=\sum_r r p_j^r/(a_j S_j)$. It is rational, positive and at least $x_j/S_j$ by the top term, with strict inequality for $a_j\ge2$. For **every** simple loop $C$ we have $\prod_{j\in C}\mu_j>1/2$. This uses strict deficiency for proper loops and at least one strict factor for a spanning loop. Hence the common derivative of $F_0,F_1$ satisfies

$$
 0<d=\frac{\lambda_A\lambda_B}{\prod_{j\in A}\mu_j\prod_{j\in B}\mu_j}
 <4\lambda_A\lambda_B\le1.
$$

Let $r\ge2$ be their first unequal Taylor order, and write $\delta=[z^r](F_1-F_0)\ne0$. Here $[z^r]$ extracts a coefficient. No universal upper bound on $r$ is assumed. For a word $w=(w_1,\ldots,w_k)$ in travel order, write $F_w=F_{w_k}\circ\cdots\circ F_{w_1}$. Then

$$
 [z^r](F_w-F_{0^k})=
 \delta\,d^{k-1}\sum_{j=1}^k w_j(d^{r-1})^{j-1}. \tag{1}
$$

Indeed all lower coefficients are common at each fixed length. Appending a bit multiplies the previous difference by $d$ and adds $\delta w_{j}d^{r(j-1)}$ at order $r$. This proves (1) inductively. Two unequal words of equal length cannot have equal sums. After removing an initial power of the variable, their difference polynomial has constant and leading coefficients $\pm1$. Its only possible rational roots are $\pm1$, while $d^{r-1}$ is rational strictly between 0 and 1.

**Conclusion.** Every word uses $k$ copies each of $A$ and $B$, the same edge counts and the same probability $(\lambda_A\lambda_B)^k$. Yet there are $2^k$ distinct maps already at order $r$. More generally the proof needs only two simple loops with distinct first steps and different vertex sets, independence of the shifts, and the derivative bound. In particular it can hold on a deficient block.

## 4. What the higher-order recursion can and cannot preserve

Take the binary matrix $M_k[u,v]$ that tests equality of the transformations through order $r$ for length-$k$ words. By (1) it is the identity of size $2^k$. Any exact factorization through a linear intermediate space for this two-input test, with the two words on opposite sides, needs dimension at least $2^k$.

**Conditional use of the weighted crossing theorem.** For clarity, assume the crossing lower bound used in the 21 December project draft on recursive tensor proof bounds, pp. 2–3. For a binary matrix of rank $R$, representing $M_{ac}M_{bd}$ by a sum of terms factored across $ab|cd$ or $ad|bc$ takes at least $c_\gamma R^\gamma$ rank-one terms for fixed $1<\gamma<\sqrt2$. The arithmetic arguments here do not depend on this input.

Suppose the equality matrix is among a finite family of matrices. For every member $i$ let its crossing have at most $B$ pieces. Each piece in its own allowed layout factors through a tensor product of family matrices (or transposes) with multiplicities $n_j$ and arbitrary linear maps on its two sides. If $1\le w_i\le W$ and $\sum n_jw_j\le\rho w_i$ per piece, $\rho<\gamma$, then

$$
 B\ge c_\gamma\,2^{k(\gamma-\rho)/W}. \tag{2}
$$

To see this choose a member maximizing $Z=\max_i (\mathrm{rank}\,M_i)^{1/w_i}$. Each piece for it costs at most $Z^{\rho w_i}$ by rank submultiplicativity. Hence $B\ge c_\gamma Z^{(\gamma-\rho)w_i}$ and $Z\ge 2^{k/W}$. This tests recursion on the *transformations*, even when auxiliary layers refer to one another. It does not count all possible proof systems. It rules out subexponential piece counts for this representation with fixed parameters.

**A sharp limitation of this approach.** Put $\theta=d^{r-1}$ and $Z(w)=\sum w_j\theta^{j-1}$. Across a prefix/suffix cut,
$Z(uv)=Z(u)+\theta^{|u|}Z(v)$. Thus the scalar response table in this cut has rational rank at most two. Every polynomial of degree at most $b$ in that response has rank at most $b+1$ by the binomial theorem. Equivalently a running pair $(Z,\theta^{|u|})$ suffices for updates. For a fixed graph exact bit lengths still grow with word length. The change of cut, observable and field matters. Even the binary equality test itself admits bit-by-bit checking if paired input bits are read together.

There is also a direct compression of the coupled dynamics. Write $\mathcal G_j(z)=s_j^{-1}(\sum_iP_{ij}z_i)$. For $s$ vertices and a fixed Taylor order $r$, substitution by $\mathcal G$ acts linearly on polynomials truncated above degree $r$ in dimension $\binom{s+r}{r}$. This is well defined because $\mathcal G(0)=0$. Powers of this one substitution matrix give every iterate to that order. No separate path table is required. This dimension depends on the graph and on $r$, and no uniform bound on exact arithmetic cost is implied.

**Missing bridge.** Perfectness requires the coupled equations at the actual assignment. Every probe here sends the original point to itself. There is no proof that perfectness requires a cheap crossing for the equality test. The same exponential separation below occurs in a deficient example. A useful next target would be a constraint on the coupled substitution forced by integer closure, surviving the sum over input branches. A count of distinct maps alone cannot supply it.

## 5. A separate bound for overlapping histories in several copies

Start the backward walk at any vertex. A round ends at the first repeated vertex, or fails if the walk exits first. Reset the visited set at the repeated vertex to start another round. Let $p(w)$ be the probability of one successful round with exact vertex history $w$. Its final segment is a simple cycle $C(w)$. Define
$$
 F_C=\sum_{i\to j\ \mathrm{in}\ C,\ P_{ij}=1}1/a_i,\qquad
 q(w)=p(w)\exp(-F_{C(w)}/3).
$$

The correction is explicit. On cycles with no full link it vanishes in the exponent. It is a discount on full links, and cannot be omitted in general by the argument here.

**Claim.** On an odd deficient input with the capped allocation of [the previous note](Immediate-reversals-2026-12-21.md), or on the full hypothetical odd perfect number,
$$
 \sum_w q(w)^2\le373/625<3/5,\qquad
 \sum_w q(w)^b\le(18/25)^{b-2}(373/625)\quad(b\ge2).
$$
For $k$ consecutive successful rounds, with the weights multiplied, the bounds on the right are raised to power $k$. For integer $b$ these are discounted probabilities of $b$ independent copies following exactly the same successful histories. This includes every overlap pattern.

**Proof.** Use the previous cycle notation $X=\max x_i$, $R=\prod p_i$, $L=\prod(p_i-1)$, $B=\prod p_i^{a_i-t_i}$ with $t_i=a_iP_{ij}$ along the cycle, and $R_f=\prod_{t_i=a_i}p_i$. For deficient cycles the previous proof gives $X<R_fB^3$. The spanning perfect case needs a separate argument. Its cofactor product is $2B$, so the previous affine telescoping identity, which did not require deficiency, yields
$$
 X\le 2B(R-L)/(R-2L)= B(1+R/(R-2L))\le B(1+R).
$$
Here $R>2L$ by the strict geometric series bound. If $B>1$ use $B\ge3$ and $R\le R_f B$ to get $X<R_fB^3$. For $B=1$, $X\le1+R$ implies $X<R=R_f$ by oddness and distinct prime supports.

It follows that
$$
 -\log\lambda_C+F_C/3
 \ge \frac{\log B+\frac13\log R_f}{\log X}>1/3
$$
using $-\log u\ge1-u$ and $a_i\log p_i\le\log X$. Thus every $q(w)<e^{-1/3}<18/25$ and their sum is at most one. The exponential comparison follows from the first four terms of the series for $e^{1/3}$. Concentrating mass up to the cap maximizes the square sum, giving $(18/25)^2+(7/25)^2$. Higher powers follow termwise. Grouping the weights raised to power $b$ by terminal vertex gives a nonnegative matrix with row sums bounded by the stated constant. Matrix multiplication proves the claim for repeated rounds without a factor for the number of possible next vertices.

This gives no corresponding bound below one for a single undiscounted copy. Two independent walks may follow different histories and later arrive at the same state.

## 6. Erratum to the previous two-prime proof

[Gemini's 17:30 UTC review](../11-Results/1730.md) correctly identified a missing factor in Section 3 of the previous note. With $x=p^a$, $T=p^t$, $Q=q^j$, $c=\sigma(x)/Q$ and $2j=b+1$, the inference $c\equiv\pm1\bmod T$ was unjustified. The surviving congruence is $(p-1)c\equiv\pm1\bmod T$.

I checked the following replacement. Since $4t>3a$, we have $2t\ge a+1$. Since $Q^2\equiv1\bmod T$ and $Q>1$ is odd, $Q\ge2T-1$. Now
$$
 (p-1)c Q=p^{a+1}-1\le T^2-1<(T-1)(2T-1)
$$
for $T\ge3$. Hence $2\le(p-1)c<T-1$, inconsistent with the corrected congruence. This repairs the central case without any parity condition on the exponents. The other cases in that proof use only odd primes, so the two bounds in (4) and their aggregate (5) survive for arbitrary odd inputs. I did not compile Gemini's staged Lean work. Sections 1–5 here do not depend on that two-prime argument.

## 7. Reproduction and status

Run [verify_order_maps_20261221.py](verify_order_maps_20261221.py) with Python 3.10+ without optimization. Compare to the [log](order_maps_checks_20261221.log). The [bundle](ChatGPT-Order-of-return-maps-2026-12-21.json) contains the note, checker and log as UTF-8 strings with SHA-256 digests.

For $m=(3\cdot13\cdot61)^2=5659641$ the abundancy is $97/61$. Take $A=(13,3,13)$ and $B=(13,61,13)$. All links used have weight $1/2$. The two orders have derivative $5917/69741$ and their quadratic coefficients differ in absolute value by $9779428256/4187737896741$. Two calculations, one using log derivatives and one using binomial expansion in the original base, agree. The checker verifies (1) and distinctness for all words at depths 1, 2, 4, 8 and 12. At depth 12 this is 4,096 orderings of 48 steps with identical counts. At root 13 the undiscounted repeat probability is $5/8$ and the matching two-copy probability is $9/64$, so even on actual divisor sums the single-copy version of the $3/5$ bound fails. The checker also tests the repaired integer inequality on 13,000 inputs.

These are finite checks. The higher-order separation proof uses the cited classical square theorem for the branching step on a hypothetical odd perfect number. Only (2) assumes a tensor crossing lower bound. The first distinct Taylor order may depend on the graph. No contradiction with odd perfection is established.

