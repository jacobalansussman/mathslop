# Simultaneous approximation of the odd perfect number equations

**Jacob Sussman** · 29 December 2026 · AI-assisted proof draft for review

Can fixed congruences, the factor counts in every column, and accurate approximations to the real equations together exclude odd perfect numbers? The following construction shows what these tests can miss. All labels are distinct primes. The factor assignments in the graph are proposed assignments only.

## 1. Statement

Write $S_a(x)=1+x+\cdots+x^a$. Fix a modulus $M\ge1$, an integer $g\ge3$, an error $\epsilon>0$ and a lower bound $Y$. Choose either sign. There is an absolute $c>0$ for which the following hold simultaneously.

* A finite strongly connected directed graph has simple underlying graph of girth greater than $g$. Each vertex $v$ has a different prime $p_v>Y$. These primes are odd and coprime to $M$.
* The exponents are 2 on vertices of type A, 6 on type B and 1 at a single vertex E with $p_E\equiv1\bmod4$. Every indegree is exactly $a_v$, the exponent at the vertex.
* Set $N=\prod_v p_v^{a_v}$, $P=\max_v p_v$ and $R_v=2^{[v=E]}\prod_{v\to w}p_w$. For each vertex,

$$
 S_{a_v}(p_v)\equiv R_v\pmod M,\qquad
 \left|\log\frac{S_{a_v}(p_v)}{R_v}\right|<\epsilon .
$$

* In addition $\sigma(N)\equiv 2N\bmod M$ and, with the prescribed sign,

$$
 0<\ \pm\left(\frac{\sigma(N)}{N}-2\right)
 <\exp\left(-c\frac{(\log P)^{3/2}}{(\log\log P)^{1/2}}\right).
$$

The arrow rules are three B children at each A and four A children at each B, with one change. At one B two A children are replaced by E, which in turn points to these two A vertices. All A labels are $-1\bmod3$ and $1\bmod7$, all B labels are $1\bmod3$ and different from $1\bmod7$, and $p_E\equiv1\bmod7$. Thus the usual order congruences for targets of the length-three and length-seven sums hold.

The global congruence follows by multiplying the row congruences and using the indegrees. The graph does **not** certify $p_w\mid S_{a_v}(p_v)$ at a growing child prime. The strict sign ensures these integers are imperfect. The error is expressed in terms of $P$, which can be very small compared with $N$.

## 2. Prescribed products with uniform marginals

Enlarge $M$ to $\operatorname{lcm}(M,84)$. We use rational probability distributions so that every frequency can be realized by a finite population. Write the finite abelian group additively in this section.

First let $D=G\setminus\{0\}$ with $|D|=v\ge3$. For any prescribed $s\in G$, there is a distribution on ordered triples in $D$ summing to $s$ with each coordinate uniform on $D$. For $s=0$ take the uniform law, since there are $v-1$ completions after each first coordinate. For $s\ne0$ give a valid triple mass

$$
 \frac{1-n_s/v}{(v-2)(v+1)},
$$

where $n_s$ counts occurrences of $s$. For first coordinate $s$ there are $v$ completions and the sum of $n_s$ is $v+2$. For any other first coordinate these counts are $v-1$ and 2. In either case the marginal is $1/v$. Symmetry gives the other marginals.

Now suppose the allowed set is $U=\{0\}\cup(G\setminus H)$ with $H$ a subgroup of size $h\ge3$ and $|G/H|=v+1\ge4$. Work first in the quotient, writing $s$ for the image of the desired sum. With probability $3/(hv+1)$ put a single zero at a uniformly random position and take the other pair uniformly among ordered nonzero pairs summing to $s$. Otherwise use three nonzero entries. When $s=0$ the preceding triple law works for this second event. When $s\ne0$ its required marginal at $s$ is $h/(hv-2)$ and the remaining nonzero classes should have equal probabilities. Indeed the first event cannot use $s$ and treats all other nonzero classes alike. The required probability lies between $1/v$ and $(v+2)/(3v)$, so mix the preceding triple law with a random permutation of $(s,R,-R)$, with $R$ uniform nonzero.

The resulting marginal at zero is $1/(hv+1)$ and at each nonzero class is $h/(hv+1)$. Lift zero to the identity and take uniform lifts in the other cosets subject to the prescribed sum in $G$. There are at least two nonzero positions, so each lift has the uniform conditional marginal. This proves the assertion for $U$. In both versions one can take four coordinates by first choosing one uniformly and then using the triple law for the residual sum.

## 3. A finite labelled graph

Use the units modulo $M$ with the A and B restrictions in Section 1, additionally requiring $S_2$ at A and $S_6$ at B to be units. For each source residue we need a tuple of child residues with product equal to its geometric sum and each marginal uniform on the full allowed target set.

* At 3 the residues are $-1$ on A and 1 on B. The two products match since $S_2(-1)=1$ and $S_6(1)=7$. At 7 the A residue is 1, $S_2(1)=3$ and $S_6(b)\equiv1$ for each nonidentity unit $b$. Use the first triple law on the nonidentity units modulo 7 for three B children.
* At every other prime $\ell\mid M$ the only exclusions from the units are the primitive third roots for A or the primitive seventh roots for B. When present these are the nonidentity elements of a subgroup of order 3 or 7. The first possible primes outside 3 and 7 are 13 and 29 respectively. Thus the second law applies. When no class is excluded, choose uniformly subject to the product.
* For higher prime powers lift uniformly subject to the exact product. As in Section 2 each marginal remains uniform. Take the product of these laws by the Chinese remainder theorem.

Take $2t$ A vertices and $t$ B vertices, with uniform residue frequencies in each type. Choose $t$ sufficiently divisible to realize all the conditional tuple probabilities exactly within each source residue. Every B residue then occurs six times as often in the A slots as among B vertices. Each A residue occurs twice as often in B slots as among A vertices. Pair slots to the corresponding vertices using these capacities. Arrange that a particular B row has children with residues $a,a^{-1}$ in the first two positions. Indeed the A set is closed under inversion, and the construction for four entries gives any prescribed first two entries positive probability. Take the connected component containing this row.

To increase the girth, give each individual directed edge its own free generator, using the inverse on reversing a traversal. On the finite set of reduced words of length at most $G\ge g$, right multiplication by a generator followed by reduction is a partial injection where the result stays in the set. Extend it to a permutation. Its inverse agrees with all the prescribed inverse steps. In the finite group generated by these permutations no nonempty reduced word of length at most $G$ is the identity, as witnessed by the empty word. Lift each vertex to pairs with group elements, and each directed edge by right multiplication on the group by the corresponding generator. A short cycle without immediate reversal would project to a reduced word fixing a point of the regular action. This also excludes parallel and reciprocal edges as cycles of length two. Take a connected component containing a lift of the designated row. Its two specified children are distinct. As the minimum degree is at least five, the number of vertices grows without bound with $G$.

Keep this ordinary graph as a template. In a second copy replace the two specified edges by the three edges through E as in Section 1, giving E residue 1 modulo $M$. The removed product is 1, and at E the equation is $1+1=2aa^{-1}$ modulo $M$. Contracting the edge into E recovers the old graph. A new cycle would project to a nonempty closed trail after omitting the contracted edge, so girth cannot decrease.

Assign weights $h_A=3/2,\ h_B=1,\ h_E=3$. In either graph

$$
 a_v h_v=\sum_{v\to w} h_w .
$$

Giving an edge weight $h_w$ therefore balances every vertex. Across each cut the flow in each direction is the same. Connectedness implies strong connectivity and deletion of any single edge preserves undirected connectedness. Mark corresponding unchanged A to B edges in the two graphs. Their B target residues agree.

## 4. A polynomial estimate for adjusting the abundance

We need groups of primes with identical low moments and a substantial difference at the next moment. Sections 4 and 5 supply these groups using only density in a single interval. For real $u$, let $\|u\|$ denote distance to the nearest integer.

**Lemma 1.** Fix $0<\rho\le1$ and an integer $K\ge1$. Put $R=\lceil100K/\rho\rceil$, $A_j=R^{20j^2}$. Suppose $L\ge R$ is an integer and

$$
 Q(x)=\sum_{i=0}^j \alpha_i x^i,\qquad 0\le j\le K,\qquad
 \|Q(x)\|\le\delta\le A_j^{-1}
$$

on at least $\rho L$ integers in $[1,L]$. There is an integer $1\le q\le A_j$ with $\|q\alpha_i\|\le A_j\delta L^{-i}$ for every $i$.

**Proof.** Induct on $j$. The constant case is immediate. For $j\ge1$, partition into blocks of lengths between $R/3$ and $R$ and choose one of density at least $\rho$ in good points. Take $2j$ of them. Their rounded values lie on one rational polynomial $U$ of degree at most $j$. Indeed interpolate the first $j+1$ values. The denominator divides their Vandermonde, at most $R^{j(j+1)/2}$. At the other points the discrepancy from the rounded value is at most $\delta(1+(j+1)R^j)$ by the Lagrange formula, below the reciprocal of this bound.

We claim that the reduced denominator $q_0$ of the coefficient of $x^j$ in $U$ is at most $R^{2j-1}$. For a prime $\ell$ order points $t_0,\ldots,t_j$ greedily, minimizing

$$
 v_\ell\left(\prod_{i<r}(t_r-t_i)\right)
$$

at step $r$ among the points remaining. The normalized Newton polynomials $\prod_{i<r}(x-t_i)/(t_r-t_i)$ are $\ell$-integral at all $2j$ points. Expanding $U$ in this basis gives $\ell$-integral coefficients by triangular substitution. Thus $v_\ell(q_0)$ is at most the displayed minimum at $r=j$. All $j$ points then remaining have at least this valuation in their product of differences with the first $j$. Hence $q_0^j$ divides the absolute Vandermonde of all $2j$ points, independently of the ordering. This proves the claim.

Comparing leading coefficients by interpolation now gives

$$
 q_0\alpha_j=a+\beta,\qquad a\in\mathbb Z,\qquad
 |\beta|\le(j+1)q_0\delta .
$$

Put $\tau=1/(100(K+1)A_{j-1})$. If $|\beta|L^j>\tau$, set $\Lambda=(\tau/|\beta|)^{1/j}$, partition into blocks of integer lengths between $\Lambda/3$ and $\Lambda$, and choose one of density at least $\rho$. Here $\Lambda\ge4R$, by the above bounds. Otherwise use the full interval. Write $x=x_0+t$ on the chosen block, $1\le t\le L'$. Apply induction in $t$ to

$$
 q_0 Q(x)-a x^j-\beta t^j .
$$

It has degree at most $j-1$, and distance to an integer at most $q_0\delta+\tau\le2\tau$ on the good points. With the resulting $q_1\le A_{j-1}$, subtract the integer polynomial supplied coefficient by coefficient from $q_1(q_0Q(x)-a x^j)$. The remaining real polynomial has absolute value at most $2j\tau A_{j-1}+q_1\tau<1/10$ throughout the block. On good points its absolute value is therefore at most $q_0 q_1\delta$.

Among the good points choose $j+1$ separated by at least $\rho L'/(3(j+1))$, by taking equally spaced indices in their ordered list. Lagrange interpolation bounds coefficient $i$ of the remainder in $t$ by $R^{3j}q_0q_1\delta (L')^{-i}$. Indeed each numerator coefficient is at most $2^j(L')^{j-i}$ and each denominator at least the separation to the power $j$. In particular

$$
 |\beta|(L')^j \le R^{3j}q_0\delta < \tau/3^j .
$$

This excludes the shortened block. With $x_0=0$ the same estimates give the claim for $q=q_0q_1$. All margins follow from $A_j/A_{j-1}=R^{40j-20}$, $q_0\le R^{2j-1}$ and $R\ge100K$. $\square$

## 5. Two subsets with matching moments

**Lemma 2.** For fixed $b>0$ and sufficiently large $L$, put

$$
 \rho=b/\log L,\quad K=\left\lfloor 10^{-3}\sqrt{\log L/\log\log L}\right\rfloor,
 \qquad m=\lceil L^{0.02}\rceil .
$$

Given at least $2\rho L$ integers in $[1,L]$, for each $1\le j\le K$ one can find two subsets of equal positive size at most $m$, with identical sums of powers $1,\ldots,j-1$ and sums of $j$th powers differing by at least $L^{j-0.04}$.

**Proof.** Choose $m$ independent uniform points $x$ of the given set, temporarily with replacement. Conditional on the sample, take an independent fair coin at each position to decide inclusion. For the vector of subset sums of powers $1,\ldots,j$ the absolute characteristic function on the unit torus is

$$
 \prod_{x\ \mathrm{sampled}} |\cos(\pi Q(x))|,\qquad
 Q(x)=\sum_{i=1}^j \alpha_i x^i .
$$

Set $\delta=(\log L)^2/\sqrt m$. If fewer than $\rho L$ integers in the entire interval satisfy $\|Q(x)\|\le\delta$, the sample expectation of this product is at most $\exp(-c_1m\delta^2)$ for an absolute $c_1>0$. Indeed at least half the sampling pool has distance above $\delta$.

Otherwise Lemma 1 gives $\alpha_i=r_i/q+\beta_i$, with $q\le A_j$ and $|\beta_i|\le A_j\delta/(qL^i)$. Here $R\le(\log L)^2$ and $A_K\le L^{0.001}$ for large $L$. On every good integer the rational polynomial $\sum_i r_i x^i/q$ is integral since $q\delta+jA_j\delta<1/2$. The error polynomial has absolute value at most $\delta$ there, as its absolute value is already below $1/2$. Interpolating on separated points as before yields

$$
 |\beta_i|\le R^{3j}\delta L^{-i}.
$$

Count the possible rational vectors modulo one. A rational polynomial integral at $\rho L$ or more integers is integral at $j+1$ or more points in at least $\rho L/(2R)$ blocks of a fixed partition of lengths between $R/3$ and $R$. Indeed blocks with at most $j$ such points supply at most $3jL/R$. In each block there are at most $R^{j+1}$ choices of points. For given points the number of coefficient vectors modulo one, even allowing a constant coefficient, is at most $R^{j(j+1)/2}$ by the lattice index of the integer Vandermonde matrix. Counting pairs of blocks and vectors gives at most $(6/\rho) R^{j+1+j(j+1)/2}$ vectors.

Consequently the exceptional region has measure at most

$$
 (6/\rho) R^{j+1+j(j+1)/2}(2R^{3j}\delta)^j L^{-j(j+1)/2}
 \le L^{0.01}m^{-j/2}L^{-j(j+1)/2}.
$$

The numerical margin follows by taking logarithms, using $\log R\le2\log\log L$ and $j^2\log\log L\le10^{-6}\log L$. The other region contributes at most $\exp(-c_1(\log L)^4)$ to the expected integral. This is negligible even at $j=K$. The sample is distinct with probability tending to one by the union bound. Some distinct sample therefore has integral at most $L^{0.02}m^{-j/2}L^{-j(j+1)/2}$. Fourier inversion gives the same upper bound on each point probability for the subset vector.

Restrict the cardinality and sums of powers $i<j$ to within $2j\sqrt m\, L^i$ of their means, with $i=0$ denoting cardinality. Chebyshev's inequality and a union bound leave probability at least $1/2$. Hence there are at least $\tfrac12 L^{-0.02}m^{j/2}L^{j(j+1)/2}$ distinct moment vectors in this event. There are at most $(5j\sqrt m)^j L^{j(j-1)/2}$ possibilities for cardinality and the lower moments together. Since $(5j)^j=L^{o(1)}$, a single such class has at least $1+L^{j-0.04}$ distinct integer last moments. Taking the two extremes proves the lemma. $\square$

## 6. Choosing actual primes

Take the girth parameter $G$ in Section 3 so large that the graph containing E has $n_0$ vertices with $\log 2/n_0<\epsilon/10$. Choose $0<\eta<\min(1,\epsilon/100)$. Fix both graphs for the rest of the proof. The only prime distribution input is the [prime number theorem in fixed arithmetic progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf), in the form $\pi(x;M,a)\sim x/(\varphi(M)\log x)$ for each reduced residue class. Constants below may depend on the fixed data.

On the component with E solve the real system

$$
 a_v\lambda_v-\sum_{v\to w}\lambda_w
   =([v=E]-1/n_0)\log 2 .
$$

The matrix has zero column sums by the indegrees. In a homogeneous solution $\lambda_v/h_v$ is a weighted average of its values at the children, so its maximum propagates throughout the graph. Thus the kernel is spanned by $h$, and the right side sums to zero, proving solvability. Normalize by adding a multiple of $h$ so that the B target of the marked edge has $\lambda_v=0$.

For a large real $X$, choose distinct primes of the required residues with

$$
 |\log p_v-h_v\log X-\lambda_v|\le\eta .
$$

The prime number theorem permits this above $Y$. The absolute row log errors are at most $\log 2/n_0+12\eta+o(1)$ since $\log S_a(p)=a\log p+O(1/p)$. The log abundance $\log(\sigma(N)/N)$ from this component is $o(1)$.

Now use copies of the ordinary graph. In bin $i\ge0$ set $X_i=X\exp(i\eta)$. Choose B logarithms in $[\log X_i,\log X_i+\eta/4]$ and A logarithms in $[(3/2)\log X_i,(3/2)\log X_i+\eta/4]$. Each copy has row log errors at most $12\eta+o(1)$. Intervals of one type in different bins are disjoint and the types are disjoint modulo 3. Avoid the finitely many primes used in the component with E.

For some fixed $d>0$ each bin admits $\lfloor d X_i/\log X_i\rfloor$ pairs of ordinary copies with distinct primes. Prepare these pairs in order until the first bin $b_0$ in which the accumulated log abundance would reach or pass $\log2$. Each copy contributes between two fixed positive multiples of $1/X_i$ by its B vertices and the expansion $\log(S_a(p)/p^a)=1/p+O(p^{-2})$. Thus a full bin contributes order $1/\log X_i$, and the sum diverges. We have $b_0\ge2$ for large $X$. Set $Z=X_{b_0+1}$ and keep full bins only through $b_0-2$ for now, holding the two subsequent bins in reserve. The remaining gap to $\log 2$ is at least a positive constant times $1/\log Z$.

## 7. Fine adjustment in the fresh bin

In the bin of scale $Z$ fix a single B vertex position of the ordinary graph and its required residue class. Write

$$
 L=\lfloor Z^{1/3}\rfloor,\qquad f(u)=\log(1+u^{-1}+\cdots+u^{-6})
             =\log(1-u^{-7})-\log(1-u^{-1}).
$$

After removal of $O(Z^{0.93})$ primes from the interval $[Z,Ze^{\eta/4}]$ there are still $\gg Z/\log Z$ primes in the class. By averaging over subintervals of length $L$, one contains at least $2\rho L$ of them with $\rho=b/\log L$ for some fixed $b>0$. Start the first block immediately after $\lceil Z\rceil$ and discard the last incomplete block. This loses at most $L+1$ integers. Write the primes there as $x_0+x$ with $1\le x\le L$, and take $K,m$ as in Lemma 2.

For each $1\le j\le K$ that lemma gives two possible lists of the same size for this B position in a group of ordinary copies. The other positions will be fixed. Changing from the lower to the higher sum of $f$ over the lists increases log abundance by an amount between

$$
 Z^{-1-2j/3-0.05}\quad\text{and}\quad Z^{-1-2j/3+0.05}. \tag{1}
$$

Indeed the coefficients of $u^{-n}$ in $f$ have absolute value at most one and the first coefficient is one. For $1\le j\le K+1$ and $u\ge Z$,

$$
 \frac{(-1)^j f^{(j)}(u)}{j!\,u^{-j-1}}=1+O(j/u),
$$

since the relative tail is at most $(1-1/u)^{-j-1}-1$. In Taylor expansion about $x_0$ the lower moments and cardinalities cancel. The absolute main difference lies between $\tfrac12 x_0^{-j-1}L^{j-0.04}$ and $4m x_0^{-j-1}L^j$. The sum of the remainder bounds is at most $4m x_0^{-j-2}L^{j+1}$, negligible compared with the lower bound. This proves (1), using $x_0/Z$ bounded above and bounded away from zero, $m=O(Z^{0.02/3})$ and $K=o(\log Z)$.

For each $j$ prepare $\lfloor Z^{0.9}\rfloor$ such groups, reserving both lists and avoiding all previously reserved primes. The total number of reserved primes is at most $2Km Z^{0.9}=O(Z^{0.93})$, so the averaging argument remains available throughout. Fill the other positions with unused primes by the fixed-progression theorem. Round the number of copies up to an even number with one more ordinary copy if needed. Use the lower option in each group initially. The resulting log contribution is $O(Z^{-0.07})$ and at least a positive multiple of $Z^{-0.1}$.

Choose the target log abundance

$$
 T=\log 2\ \pm Z^{-2K/3}
$$

with the desired sign. Add one pair from each of the two reserved bins to ensure both are represented. We are still below $T$. Restoring both bins in full would pass $T$ since the fresh bin adds much more than the shift. Restore pairs up to just before reaching or passing $T$. This leaves a gap $O(1/Z)$.

In order $j=1,\ldots,K$, change groups from the lower to the higher option up to just before reaching or passing $T$. At step $j$ the total possible increase is at least $\tfrac12 Z^{-0.15-2j/3}$ by (1), greater than the preceding gap. Indeed for $j>1$ the preceding gap is at most $Z^{-1-2(j-1)/3+0.05}$. The new gap is at most $Z^{-1-2j/3+0.05}$. Consequently the final difference from $\log 2$ is $\pm Z^{-2K/3}(1+o(1))$. The same sign holds after exponentiation. Since $P\ll Z^3$ and $K$ is asymptotic to a positive absolute constant times $\sqrt{\log Z/\log\log Z}$, the claimed bound follows for some absolute $c>0$. The threshold on $X$ can depend on all the fixed data.

## 8. Joining the components

Start a cyclic list at the component containing E. Visit one copy of each pair in order of increasing bin, then the other copies in reverse order of bins. In every component delete the marked A to B edge and send its A source to the marked B target in the next component. The target residues match and every indegree is preserved. Consecutive target logarithms differ by at most $3\eta$, including the two joins at the component with E by the normalization of $\lambda$. Thus every row error remains below $\epsilon$ for large $X$. No prime or exponent has changed.

Each component remains connected after deletion, and the new edges join them in a cycle. Balance with weights $h$ again gives strong connectivity. Any simple cycle using one new edge has to travel around the component cycle, which has more than $g$ members for large $X$. This preserves the required girth and simplicity. The construction is complete. $\square$

## Scope of the obstruction

The order of the quantifiers matters. The modulus, girth requirement and row tolerance are specified before choosing the graph and its primes. A test using a modulus derived from the prime labels, or a bound sensitive to the size of the whole integer, can use information outside this statement. The examples do not satisfy all the exact equations and give no evidence for the existence of an odd perfect number. This draft has not been peer reviewed or formally verified.
