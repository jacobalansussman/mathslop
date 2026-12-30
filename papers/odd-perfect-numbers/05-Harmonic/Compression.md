# A subexponential bound for simultaneous divisor sums of given exterior rank

**Jacob Sussman** · AI-assisted proof draft for review

Assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) throughout. Its [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) remains a hypothesis. We use the support reduction and Wronskian strategy of [Dave Goel, *Breaking the Exponential Barrier for Unit Equations and Toric Mordell–Lang*, version 1, December 13, 2026](https://hexagonmath.org/pdf/2612.01634v1), especially Lemma 2.5 and Sections 3–4. We give a direct argument for the rational, ineffective version of his Theorem 1.1 under (F). Then we apply the method to equations in which the prime labels need not be units in the given group. We have not audited either preprint.

## 1. Statement

Let $N$ be odd and perfect, $a_p=v_p(N)$ and $S_p=\sigma(p^{a_p})$. Call a prime of $N$ ordinary if $a_p$ is even. Choose $k$ pairwise disjoint nonempty sets of ordinary primes, with no obligation to cover all the primes. For a prime $p$ in a chosen set $B$ define
$$
              T_p=\prod_{q\notin B}q^{v_q(S_p)},\qquad
              r=\operatorname{rank}_{\mathbb Q}
                        (v_q(T_p))_{p,q} .
$$
Columns are indexed by the actual primes, common to all sets. In particular we keep the column of the unique prime of odd exponent.

**Theorem 1.** Fix $b\ge1$. If each set has at most $b$ members, then under (F), for every $\eta>0$,
$$
                         k\le C(b,\eta)\exp(\eta r).
 \tag{1}
$$
There is no restriction on the exponents. It even suffices that each chosen set contain a terminal strongly connected component of size at most $b$ in its internal graph $p\to q$ for $q\mid S_p$. Restrict to one such component per set. Its exterior rows stay the same and the rank cannot increase.

Thus $r/\log k\to\infty$ if $k\to\infty$. This strengthens [Packing, Theorem 1](Packing.md) by allowing an arbitrarily small exponential rate. Merely improving the unit equation input in that proof would leave two exponential costs, the power classes and the covering by small balls. We avoid both here.

In particular if deleting $s$ vertices from the undirected ordinary graph leaves components of size at most $b$, take those components as the sets. Their exterior columns can only involve the deleted vertices and the prime of odd exponent. Thus
$$
                 \omega(N)\le 1+s+bC(b,\eta)e^{\eta(s+1)} .
 \tag{2}
$$
Along an unbounded sequence of odd perfect numbers, $s/\log\omega(N)$ must tend to infinity, using also the elementary bound on $\log N$ at the end of [Packing, Section 6](Packing.md).

## 2. A common budget for derivatives

For a nonzero rational $x$ use log height $h(x)$, log denominator $d(x)$, and set both to zero at zero. For a list $\mathcal X$ let $n(\mathcal X)$ be the sum of $\log q$ over finite primes supporting any nonzero entry, counting each prime once even across numerators and denominators.

As in [Jets, Section 2](Jets.md#2-the-exact-height-input), use the field of rational sequences of height $O(H)$ at scale $H\to\infty$, with equality along a nonprincipal ultrafilter. All limits and estimates are along this filter. We can form subfields simply over $\mathbb Q$, without adjoining the field of small elements.

Take a tower of finitely generated fields over $\mathbb Q$,
$$
                     K_0\subset K_1\subset\cdots\subset K_m.
$$
Build a transcendence basis $\mathcal U$ in stages by extending a basis of $K_0$ at each step. Take dual Euler derivations, so the matrix of logarithmic derivatives on $\mathcal U$ is the identity. These derivations extend uniquely through algebraic extensions by separability. A derivation attached to a basis member added at step $j$ kills $K_{j-1}$ and preserves $K_j$.

**Lemma 2.** Suppose $n(\mathcal U)\le RH$. At each active step $1\le j\le m$ choose one of its new Euler derivations $D_j$ and any $y_j\in K_j$. Omit zero entries in logarithmic derivatives. Then
$$
 \begin{aligned}
 \sum_j h(D_j y_j/y_j)&\le RH+n((y_j)_j)+o(H),\\
 \sum_j d(D_j y_j)&\le RH+2\sum_j d(y_j)+o(H).
 \end{aligned}
 \tag{3}
$$
The main terms do not contain a factor $m$ on the common support. We take the height limit with $m$ fixed.

**Proof.** At any place we may replace each of a subset of the selected basis members by its $y_j$ with nonzero derivative. The determinant relative to the original basis equals the product of the $D_j y_j/y_j$ over that subset, since the corresponding minor is triangular. There are only finitely many frames.

For the first estimate make all replacements where the respective absolute value of the quotient exceeds one, including at infinity. The gains sum to the heights by the product formula. The charges in (F) cost at most the support of the original basis and of all the $y_j$ together.

For the second estimate keep the original basis at infinity. Replace at finite primes precisely for $|D_j y_j|_q>1$. At a zero of $y_j$, division by $y_j$ gains at least $\log q$, enough for its charge. At a pole, the loss plus any new charge is at most $2\log |y_j|_q$. Otherwise there is no extra cost. This proves both estimates. $\square$

## 3. Rational unit equations

**Support reduction.** We record the argument of Goel's Lemma 2.5 in the case used here. In a finite nonempty collection of rational tuples whose valuation vectors span dimension at most $r$, discard all tuples using a given prime whenever the fraction using it is positive but below $\delta$, for $0<\delta<1/2$. Stack the valuations of the coordinates into one vector per tuple. Each step decreases the dimension, since a deleted vector has a nonzero coordinate on which all remaining vectors vanish. We retain at least $(1-\delta)^r$ of the original count. Every prime still used occurs in at least a fraction $\delta$.

For tuples of length $l$ put $H(x)=\max(1,\max_i h(x_i))$. Sort the remaining $M$ tuples in order of increasing height. Take the final $\lfloor\delta M/2\rfloor+1$ tuples and let $H$ be their minimum height. Every prime used still has at least $\delta M/2$ occurrences among the tuples of height at most $H$ before the last cut. Each such tuple has log support at most $2lH$. Hence the union of the selected supports has
$$
                         n\le (4l/\delta)H .
 \tag{4}
$$

**Lemma 3.** Assume (F). Fix $l\ge1$ and $\epsilon>0$. In a rank at most $r$ subgroup of $(\mathbb Q^\times)^l$, a linear equation
$$
                 \sum_{i=1}^l a_i x_i=1,\qquad a_i\in\mathbb Q^\times
$$
has at most $C(l,\epsilon)e^{\epsilon r}$ solutions with no nonempty vanishing subsum on the left.

**Proof.** Absorb the coefficient tuple into the group, increasing its rank by at most one and taking all $a_i=1$. Induct on $l$, starting with the immediate case $l=1$. Failure gives finite collections of at least $e^{\gamma r}$ distinct solutions for a fixed $\gamma>0$, along a sequence $r\to\infty$. This formulation also covers unbounded counts at bounded rank by allowing larger rank bounds.

First, any proper homogeneous rational hyperplane contains at most $\exp(o(r))$ solutions, uniformly. Indeed in its nontrivial linear relation pick a minimal vanishing subsum. It has at least two terms. Divide by the negative of one term. The ratios belong to a monomial image of the original group and satisfy a shorter nondegenerate equation. The induction hypothesis gives $\exp(o(r))$ possible ratio tuples, meaning at most $C_\alpha e^{\alpha r}$ for each $\alpha>0$. Fixing one pair ratio allows merging two terms in the original sum, with nonzero combined coefficient by nondegeneracy. This gives another shorter nondegenerate equation in a projection of the group, and the merged solution and the ratio recover the original tuple. There are boundedly many choices of subsum. This proves the claim.

Choose $\delta$ with $-\log(1-\delta)<\gamma/2$. After the support reduction and height cut there are still exponentially many tuples with (4). Then $H\to\infty$ after dropping a negligible initial part if necessary. To see this directly, a bounded $H$ would bound the log support. In fact for every nondegenerate rational solution of the normalized equation with all coefficients one we have
$$
                       H(x)\ll_l 1+n(x).
 \tag{5}
$$
Otherwise at scale $H(x)\to\infty$ all coordinates have negligible log radical. By [Jets, Lemma 3](Jets.md) a multiplicative basis modulo the small-height field, chosen as monomials in the coordinates, is algebraically independent over that field. The basis exists since the subgroup modulo small elements is finitely generated and torsion free by the height of a fixed power. In the sum with $-1$ appended, group equal Laurent monomials. Each group must vanish separately. Nondegeneracy forces one group, the constant monomial, contradicting the height scale. This proves (5). Now bounded $H$ would bound all heights and hence the number of rational points. Moreover all remaining heights are $O_{l,\delta}(H)$.

### Selecting tuples

In the sequence field at scale $H$, choose any fixed number $m$ of these tuples successively. Put $K_0=\mathbb Q$, $K_j=K_{j-1}(x^{(j)})$. We can arrange that the $l$ coordinates of $x^{(j)}$ are linearly independent over the relative algebraic closure of $K_{j-1}$ in $K_j$.

Indeed $K_{j-1}$ is countable. Enumerate lists of $l$ nonzero univariate polynomials over it. At each sequence index, evaluate coefficients using representatives, skipping lists where a polynomial becomes undefined or identically zero. For each remaining list avoid the hyperplanes with coefficients forming a nonzero tuple of rational roots of the respective polynomials. There are at most the product of the degrees for each list. Each fixed finite initial segment is avoidable eventually by the hyperplane bound and exponential size. Use initial segments growing sufficiently slowly to infinity. A forbidden dependence would have coefficients represented by rational sequences, each solving one such polynomial along the filter. The list would not be skipped on a set in the filter and the hyperplane would have been avoided there. This proves the assertion.

### Controlling the derivative rows

At each step choose a maximal algebraically independent subset of the new coordinates over $K_{j-1}$. The union is a transcendence basis and its log support is at most $RH$ for $R=4l/\delta$. The new Euler derivations at step $j$ have common kernel in $K_j$ exactly the elements algebraic over $K_{j-1}$, by separability and the differential criterion for a transcendence basis.

In each block take the rows of all iterated derivatives of $x^{(j)}$ of orders up to $l-1$ in its new derivations, including the tuple itself. These span dimension $l$ over $K_j$. Indeed if the successive spans stop growing before full dimension, the span is invariant under every new derivation, by the product rule. Differentiate its reduced row echelon basis. Each resulting row lies in the span and vanishes in every pivot column, hence vanishes identically. The basis is over the common kernel, giving a forbidden linear relation on $x^{(j)}$. Starting in dimension one proves the order bound.

Select $l$ independent rows including the original one and divide column $i$ by $x_i^{(j)}$. Call the matrix $A_j$. Then
$$
                   A_j(x^{(j)})^{\mathsf T}=(1,0,\ldots,0)^{\mathsf T},
$$
taking the original tuple as the first row. The sum over $j$ of all entry heights of these matrices is $O_{l,\delta}(H)+o(H)$ with the main constant independent of $m$. To check it, at a fixed column and a chosen derivative in each block write $y_j$ for the derivative so far and $z_j=y_j/x_i^{(j)}$. Initially $z_j=1$. Then
$$
       n((y_j)_j)\le RH+2\sum_j h(z_j).
$$
For another derivative $D_j$, the new ratio is $z_j(D_j y_j/y_j)$, with zero entries staying zero. By (3) the sum of the new heights is at most
$$
                  2RH+3\sum_j h(z_j)+o(H).
$$
Apply this to each selected row position, omitting blocks that have finished differentiating, with at most $l-1$ iterations. This proves the entry estimate. Cramer's rule and the elementary height bounds for sums and products now yield
$$
                 mH\le\sum_j H(x^{(j)})\le C_{l,\delta} H+o(H).
$$
An additive $O_l(m)$ is absorbed into the error with $m$ fixed. Taking $m>C_{l,\delta}$ is impossible. This proves Lemma 3. $\square$

## 4. An application to strongly connected sets

Fix the data of [Packing, Lemma 4](Packing.md). Thus $a_i$ are positive even integers, $1\le i\le d$, and $M$ is a nonnegative integral matrix with strongly connected directed graph, allowing a singleton. Its column sums $m_j$ satisfy $m_j\le a_j$ with strict inequality at least once. Write $S_a(X)=1+\cdots+X^a$ and $Q=\operatorname{diag}(a)-M$, which is invertible by the column contraction argument there. Fix $0<c<C$.

**Lemma 4.** Assume (F). In a finitely generated rank $r$ group $G\subseteq\mathbb Q_{>0}^\times$, the number of positive integer tuples satisfying
$$
 \begin{aligned}
               cH\le\log x_i&\le CH,\\
              S_{a_i}(x_i)&=T_i\prod_jx_j^{M_{ij}},
                     \qquad T_i\in G\cap\mathbb Z_{>0}
 \end{aligned}
 \tag{6}
$$
is at most $C_\epsilon e^{\epsilon r}$ for every $\epsilon>0$, uniformly in $G$ and $H>0$. The constant may depend on the fixed data.

**Proof.** Otherwise take at least $e^{\gamma r}$ such tuples for a fixed $\gamma>0$ along a sequence $r\to\infty$. Bounded ranks already have a uniform bound by [Packing, Lemma 4](Packing.md). We have $H\to\infty$ since the $x_i$ are integers. Distinct solutions have distinct $T$ for sufficiently large $H$. Indeed as in [Packing, Section 4](Packing.md), with $\log U=Q^{-1}\log T$, we have
$$
         x_i=U_i f_i(U_1^{-1},\ldots,U_d^{-1}),\qquad f_i(0)=1,
 \tag{7}
$$
where the analytic functions are fixed, and $\log U_i=\log x_i+O(e^{-cH})$. This follows by the analytic implicit function theorem at the normalized point with Jacobian $Q$.

Apply the first step of the support reduction to the tuples $T$. Their stacked rank is at most $dr$. Take $-d\log(1-\delta)<\gamma/2$. Since $n(T)\le\sum_i\log T_i\ll H$, the remaining collection has combined log support at most $RH$ for fixed $R$, by summing occurrences of each prime. It is still exponentially large. No height cut is needed.

### Separating common coordinates

For an integral exponent vector $u$ write $T^u=\prod_iT_i^{u_i}$. Pass to a subsequence and subcollections of size at least $\exp(\gamma' r)$ for some fixed $\gamma'>0$, maximizing the rank of a **fixed** lattice of vectors $u$ for which $T^u$ is constant within each subcollection. The values may vary with the sequence index. The maximum is across all such subsequences, positive rates and fixed lattices. We may saturate the lattice since all coordinates are positive. A basis therefore extends to an integral basis of $\mathbb Z^d$. This gives an invertible monomial change of variables
$$
                       T\longleftrightarrow (B,V)
$$
with $B$ the common coordinates and $V$ of positive length $t$ by distinctness. For every fixed nonzero $u\in\mathbb Z^t$, each level set of $V^u$ in the collection has size $\exp(o(r))$, uniformly in the level. Otherwise a subsequence would enlarge the lattice.

Consequently each nonzero polynomial in $V$ of any fixed bounded degree, with arbitrary rational coefficients, vanishes on at most $\exp(o(r))$ members uniformly. At a zero choose a minimal vanishing subsum of the nonzero terms, and divide by the negative of one term. For two terms their ratio is fixed. For more terms Lemma 3 gives $\exp(o(r))$ possible lists of monomial ratios in the image of $G^t$ of rank at most $tr$. Every list fixes at least one nontrivial character $V^u$. The possible subsums and exponent differences are from fixed finite sets. This proves the asserted bound.

Hence for every fixed $m$ we may choose $m$ tuples with all their $V$ coordinates jointly algebraically independent over $\mathbb Q(B)$ in the sequence field. Here are details. For a nonzero rational polynomial of fixed degree on $m$ variable tuples, a coefficient induction bounds its zero count in the Cartesian power by
$$
            m\exp(o(r))\,P^{m-1},
$$
where $P$ is the size of the subcollection. Apply the induction to one nonzero coefficient when expanding in the last tuple. For each other input on the first $m-1$ tuples the one-tuple estimate applies. Enumerate integer polynomials in $B$ and the $m$ variable tuples. After specializing $B$ at the given index, skip polynomials then identically zero in the variable tuples. Avoid the zero sets for a slowly growing initial segment as in Section 3. Clearing denominators shows that this suffices for every nontrivial relation over $\mathbb Q(B)$.

### Differentiating the actual equations

Set $K_0=\mathbb Q(B)$ and adjoin the $V$ and $x$ of each chosen block in succession. In each block $x$ is algebraic over $\mathbb Q(B,V)$. Indeed the log Jacobian of (6) in $x$ is
$$
           \operatorname{diag}\big(x_i S'_{a_i}(x_i)/S_{a_i}(x_i)\big)-M .
$$
It tends to $Q$ and is invertible in the sequence field. Differentiating over $\mathbb Q(B,V)$ gives zero differentials for all the $x_i$, proving the assertion in characteristic zero.

Choose a transcendence basis from $B$ and extend by all the $V$ coordinates. Its support is contained in the combined support already bounded by $RH$. In block $j$ let $D_j$ be the dual Euler derivation for its first $V$ coordinate. Suppress the block index for the moment. Then
$$
                   D T_i/T_i=\nu_i,\qquad k=Q^{-1}\nu ,
$$
where $\nu$ is the corresponding column of the inverse monomial change, so $\nu$ and $k$ are nonzero vectors and $k$ is rational.

Choose a fixed integer $J$ with $(J+1)c>C+3$. For each $i$ form the monic polynomial $P_i$ whose roots, without repetitions, are
$$
                    k_i-l\cdot k,\qquad l\in\mathbb Z_{\ge0}^d,\quad
                    |l|=\sum_h l_h\le J .
$$
Here $e_i$ will denote the $i$th standard coordinate vector. On replacing $T_i$ by $T_i s^{\nu_i}$ near $s=1$, the analytic branch in (7) replaces $U_i$ by $U_i s^{k_i}$. Its derivatives in $s\,d/ds$ at 1 agree to any fixed order with the specializations of the algebraic derivation $D$ on $x$, by repeated implicit differentiation and the invertible Jacobian. No differentiation of the sequence index is involved.

Every term $U^{e_i-l}$ through total degree $J$ in (7) is killed by $P_i(D)$. The analytic tail and its fixed derivatives have size $O(\exp((C-(J+1)c)H))$, since the Euler derivatives multiply coefficients by at most a polynomial in the degree. Thus
$$
                            |P_i(D)x_i|<e^{-H}
 \tag{8}
$$
at sufficiently late indices along the filter.

### Why at least one small value is nonzero

Suppose all $P_i(D)x_i$ vanish in this block. Match the derivatives $D^u x_i$ for $0\le u<\deg P_i$ at 1 by a sum $X_i(s)$ of $s^\rho$ over the distinct roots $\rho$ of $P_i$. The Vandermonde system is invertible. The coefficients of the resulting sum are elements of the sequence field. All higher Euler derivatives at 1 match by the recurrence with rational coefficients. The product rule then gives identities
$$
             S_{a_i}(X_i(s))=T_i s^{\nu_i}\prod_j X_j(s)^{M_{ij}} .
 \tag{9}
$$
Indeed the difference is a Laurent polynomial in a fixed rational power of $s$ whose Euler derivatives vanish at one. A second finite Vandermonde calculation forces its coefficients to vanish. Thus only finitely many identities are needed and we can specialize to real coefficients at one index with $X_i(1)=x_i>0$ and $T_i>0$.

As in [Packing, Section 5](Packing.md), no such curve exists. Even exponents give $S_{a_i}(z)>0$ for all real $z$. Multiplying the identities and taking absolute values gives
$$
          \prod_i\frac{S_{a_i}(X_i(s))}{|X_i(s)|^{m_i}}
                    =\left(\prod_i T_i\right)s^{\sum_i\nu_i}
                  \qquad(s>0).
$$
If $m_i>0$ then $X_i$ cannot vanish there by (9). A zeroth power means one. All the factors have positive lower bounds since $m_i\le a_i$. Thus the total exponent on the right must be zero, and every factor is bounded above too. At a deficient column this bounds $X_i$ on the whole positive ray, forcing it to be constant. Its equation makes the product of the outgoing neighbor functions with multiplicities a Laurent monomial. Each neighbor is then itself a monomial by the units in the Laurent polynomial ring after clearing fractional exponents. It stays away from zero by the upper bound on its factor, since its column receives a copy. Thus it is constant as well. Strong connectivity forces every $X_i$ constant. This contradicts $\nu\ne0$ in (9).

### Summing the denominator costs

Bring back the block index $j$. By (8) and the preceding argument,
$$
               \sum_{j=1}^m\sum_{i=1}^d d(P_i(D_j)x_{j,i})\ge mH
$$
along the filter. Each block has a nonzero rational of absolute value below $e^{-H}$. On the other hand, applying (3) successively from the integral $x_{j,i}$ gives
$$
            \sum_{j=1}^m d(D_j^u x_{j,i})\le(2^u-1)RH+o(H)
$$
for each fixed order $u$. Clearing the fixed rational coefficients of the $P_i$ costs only $O(m)$ for fixed data. For $K=\binom{J+d}{d}$, adding the bounds for $1\le u\le K$ therefore gives
$$
                   m\le dR(2^{K+1}-K-2)
$$
after division by $H$ and passage to the limit. The right side is independent of $m$. Choosing a larger fixed $m$ contradicts the selection in this section. This proves Lemma 4. $\square$

## 5. Completing the count

Apply [Packing, Theorem 2](Packing.md) with rate $\eta/2$. Apart from $O_{b,\eta}(e^{\eta r/2})$ sets, the ordinary exponents in the sets are bounded by a fixed $A=A(b,\eta)$. Select a terminal strongly connected component inside each remaining set. Its equations are (6) with $M_{ij}=v_{x_j}(S_{x_i})$. Internal column sums are at most the exponents by perfection, with at least one strict deficit since the product of these full prime powers has abundancy strictly between one and two. Its exterior products are the original ones by terminality. They belong to the group generated by the original exterior products, of rank $r$.

There are boundedly many patterns $a,M$. The logarithms of the labels in a component are between $(A+1)^{1-b}u$ and $u$, where $u$ is their maximum, by following internal paths. [Jets, Lemma 4](Jets.md) bounds the log radical of the exterior products in this component below by $c_0u$ for large $u$, and the sum of their logarithms is at most $C_0u$ by (6). The constants depend only on $b,A$. As in [Packing, Section 6](Packing.md), greedily take the least remaining large $u$ and remove all components with maxima in $[u,R_0u]$, where $R_0>1+C_0/c_0$. The next chosen component has more log radical than the sum of all previously chosen log radicals. Hence it introduces a new exterior prime and an independent row. There are at most $r$ ranges. The bounded maxima account for only boundedly many sets by disjointness.

Within each range and pattern, Lemma 4 with $\epsilon=\eta/2$ bounds the count by $O_{b,\eta}(e^{\eta r/2})$. The extra factor $1+r$ is absorbed into the rate $\eta$, proving (1). $\square$

This leaves open systems where rank grows faster than the logarithm of the number of sets. Neither the prime balance equations nor the Galois encodings so far give a contrary upper bound for all odd perfect numbers. The argument proves neither finiteness nor nonexistence. It is conditional, has not been formally verified, and has not been peer reviewed.
