# All ancestors of the largest prime after deleting one supplier

**Jacob Sussman** · AI-assisted proof draft for review

In the regime of [SplitOne](SplitOne.md), we extend the size bound from two generations to **every prime with a path to the largest prime after deleting the supplier of growing exponent**. There is no bound on path length in the hypothesis. The resulting group must send substantial output in at least two linearly independent directions. We use the two real ends argument of [Escape, pages 12–16](Escape.pdf) on a polynomial system. This part permits varying directions of the columns of the arithmetic valuation matrix.

The conclusion is conditional. It does not show that the two required directions are impossible. Even when the group is bounded, the rest of the divisor graph can be arbitrarily large as far as these arguments show.

## 1. The statement

Let $N$ be odd, $4\nmid\sigma(N)$, $D_N=N/\gcd(N,\sigma(N))$, $a_p=v_p(N)$ and $n_p=a_p+1$. Put $S_a(z)=1+\cdots+z^a$. The directed graph has vertices the primes dividing $N$ and an arrow $p\to s$ when
$$
                        m_{ps}=v_s(S_{a_p}(p))>0 .
$$
We assume the rational frame inequality [(F)](Jets.md#2-the-exact-height-input) and the prior arguments used in [SplitOne, Section 7](SplitOne.md#7-uniform-bounds-for-both-constructions), including [OrderTransfer](OrderTransfer.md#2-how-the-polynomial-identities-arise), [Branches](Branches.md#1-the-result) and [Local](Local.md). The [external height input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) and the whole chain of drafts have not been independently established here.

**Conditional theorem.** There is an absolute $\gamma>0$ such that for every $\epsilon>0$ there are $K,N_0,\delta,\eta>0$ with the following property. Suppose $N>N_0$, $D_N<N^\delta$, the largest prime $q\mid N$ satisfies $q\ge N^\epsilon$ and $a_q>1$, and $r\to q$ with $n_r>K$. Delete $r$ and all its incident arrows. Let $A$ consist of $q$ and every vertex with a directed path to $q$ in the remaining graph. Write $M_A=\prod_{p\in A}p^{a_p}$.

1. Every $p\in A$ satisfies $p\ge q^\gamma$. Thus $\sum_{p\in A}a_p\le1/(\epsilon\gamma)$. In particular a prime below $q^\gamma$ cannot reach $q$ without passing through $r$.
2. The set $A$ contains a directed cycle. The only incoming arrows to $A$ from outside are from $r$, of multiplicity one. We have
$$
 \frac{M_A}{\gcd(M_A,\sigma(M_A))}
       =\prod_{\substack{p\in A\\ r\to p}}p,\qquad
                      v_r(\sigma(M_A))\le K .                         \tag{1}
$$
3. Form the matrix $(m_{ps})_{p\in A,\ s\mid N,\ s\notin A\cup\{r\}}$ with prime column indices. Even after deleting any set of columns with $\sum_s\log s\le\eta\log N$, its rank over $\mathbb Q$ is at least two.

For fixed $\epsilon$ there is also a finite list of simultaneous rational polynomial descriptions of all vertices of $A$, with argument $r^{\lfloor P/b\rfloor}$ for a positive integer $b$ from the description and the varying prime $P$ of SplitOne. This list is not computed. Unlike the two-generation list in SplitOne it may depend on $\epsilon$.

## 2. A common variable for any finite part of the ancestry

Use a countersequence with $K,N_0\to\infty$, $\delta,\eta\to0$ and fixed $\epsilon$, on a nonprincipal ultrafilter. Write $H=\log N$ and call a prime large if $\lim(\log p)/H>0$. The numerator of the reduced ratio $\sigma(N)/N$ has log size $o(H)$ since $\sigma(N)/N\le1+H$. Thus every large column fills exactly, and large vertices have fixed exponents. By SplitOne, on this filter,
$$
                n_r=cP,\qquad c=ga\ \text{fixed},\quad
                r\ \text{fixed},\quad P\to\infty\ \text{prime},\qquad
                \log q\sim B P\log r .                                 \tag{2}
$$
The constant $B$ belongs to an **absolute finite set**. In the notation of SplitOne it is $aDt$ in the nonsplit case, $aDt/2$ in the split case, with $t=\varphi(m)$. Also $r-1$ is not a power of two, so $r\ge7$. Fix $0<\gamma<1$ with $\gamma B<1$ for every possibility. If there are no possibilities the assertion is vacuous.

First work only with the large vertices that reach $q$ by a finite path through large vertices, including $q$. Call their set $A_0$. We will prove it is finite before identifying it with the full arithmetic set $A$.

By the positive-weight argument in [OrderTransfer, Section 2](OrderTransfer.md#2-how-the-polynomial-identities-arise), each such vertex is reachable by a finite path of large vertices from some row with $n_s\to\infty$ and $a_s\log s\asymp H$. For clarity, positions ordered by decreasing $a_p\log p$ with positive limiting share form a countable list of total limiting weight at most one. Every supplier of a given large vertex occurs in a fixed finite prefix, by size. Unreachable large vertices receive their entire weight from within that set. Summing the nonnegative weights shows that they send no positive weight out of it. Since $q$ is reachable, none can reach $q$.

Start with the direct path from $r$ to $q$, whose output is taken to be $r^{n_r}-1$. If a path to a target is already known to start at $r$ with field algebraic over the small-height field adjoined $r^{n_r}$, compare it at that target with the output of any large predecessor reached by a simple path from a growing row. [Branches, Theorem 1(2)–(3)](Branches.md#1-the-result) forces the same starting row $r$ and the same relative algebraic closure. The predecessor and the path reaching it are therefore also algebraic over the stated field. Another growing predecessor is excluded by the same comparison with its empty chain. This induction uses separate simple paths to the predecessors, with their divisor sums as last outputs, so the single possible odd exponent is used at most once per chain. It covers every fixed finite distance and shows that each large ancestor is reachable from $r$ within $\{r\}\cup A_0$.

For any finite selection of such paths, include the integer cofactors of the divisions. Use [Local](Local.md) as in OrderTransfer to put all labels and cofactors in one variable
$$
 T_0=r^{\lfloor P/b\rfloor},\qquad u=P\bmod b,\qquad
 Z(T)=r^u T^b,\qquad Z(T_0)=r^P.                                       \tag{3}
$$
Indeed the sparse parameter is $Z(T_0)^c$. Choose $b$ divisible by all denominators of the rational exponents from Local and fix $u$ on the filter. We have $(u,b)=1$ since $P$ is a growing prime, including $b=1,u=0$. The terms have nonnegative exponents by the negligible-denominator conclusion there. Since $\log T_0\asymp H$, the variable is transcendental over the field of sequences of height $o(H)$. The divisions are polynomial identities. Specialize the coefficients to rationals of log height $o(H)$, preserving degrees and the finitely many identities.

Write $Y_i(T)$ for a label with prime value $i$ at $T_0$. A **first vertex** means $r\to i$. First labels divide $Z^c-1$, and for any chosen arrow $i\to j$ between large vertices we have
$$
                       Y_j\mid S_{a_i}(Y_i).
$$
The labels have positive leading coefficients and are irreducible over $\mathbb Q$ at the specializations by the prime-value argument in [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers). Every label on these paths is positive for real $T>r^{-u/b}$, first by the roots of $Z^c-1$, then by induction using positivity of $S_a$ on positive inputs.

## 3. Following the roots in both directions

Use $v_r(r)=1$ over an algebraic closure of $\mathbb Q_r$. All the labels satisfy $v_r(Y_i(0))=0$ since the actual values are primes different from $r$ and every term of positive degree at $T_0$ has valuation tending to infinity. The latter follows from (3) and negligible coefficient heights. For a root $\theta$ put $w(\theta)=u+bv_r(\theta)$.

First labels have all roots of weight zero. If every root $\alpha$ of a predecessor label $Y_i$ has $w(\alpha)\ge0$, then at any $\theta$ with $w(\theta)<0$ the product
$$
                 Y_i(\theta)=Y_i(0)\prod_\alpha(1-\theta/\alpha)
$$
has absolute value greater than one at $r$. Thus all roots of any successor also have nonnegative weight, since $Y_i$ must take a root-of-unity value there. This proves the nonnegative bound forwards from $r$.

Now propagate backwards from $q$, which is first. If a successor has a root $\theta$ of weight zero and every root of $Y_i$ has strictly positive weight, the same product gives the same contradiction. Thus each ancestor has at least one root with $v_r(\alpha)=-u/b$. Its local field has ramification index divisible by $b$, so
$$
              \deg Y_i\ge b,\qquad
              \log i=\deg Y_i\log T_0+o(H)\ge P\log r+o(H).            \tag{4}
$$
The coordinate $b$ was allowed to depend on the chosen paths. It cancels in (4). By (2), every such vertex exceeds $q^\gamma$ on the filter. Testing any finite collection gives $\sum_{i\in A_0}a_i\le1/(\epsilon\gamma)$, so the full set $A_0$ is finite.

**Returning to the arithmetic graph.** For each vertex of this finite set every actual incoming supplier lies in a fixed finite prefix. Fix the statuses and arrows of that prefix on the filter. A large supplier is again in $A_0$, and the only possible growing supplier is $r$ by the comparison of paths. Therefore no other vertex can enter $A_0$ after deleting $r$. Conversely all the finitely many paths to $q$ exist simultaneously. This proves $A=A_0$ on the filter even if the original paths had no length bound. Every first vertex receives exactly one copy from $r$ by [OrderTransfer, Theorem 1](OrderTransfer.md#1-the-restrictions), applied at its own positive threshold. Exact column balance gives the first identity of (1).

## 4. Fixing the polynomials

Choose a common (3) for the entire finite set, its paths and internal divisions. We first prove that each label has a complex root bounded in modulus along the filter. This holds at $q$. If $\theta$ is a bounded root of a successor and all roots of $Y_i$ escape to infinity, then
$$
                    Y_i(2)/Y_i(\theta)=
                       \prod_\alpha (2-\alpha)/(\theta-\alpha)\to1.
$$
But $Y_i(2)>0$ and $Y_i(\theta)$ is a nonidentity root of unity of bounded order. The finite set of these values has positive distance from the positive real ray. This proves the assertion by backwards induction.

Next, every first label is a positive rational scalar times one of the finitely many primitive integral irreducible factors of the fixed $Z^c-1$, with positive leading coefficient. Fix its primitive part $G$. The numerator of the scalar divides the growing prime value and has negligible height, so is one. Write $Y_i=G/D_i$ with $D_i$ a positive integer. If $i\ne q$, take a bounded root $\theta$ of its next label on a path to $q$. Then $D_i=|G(\theta)|$ is bounded. If $i=q$, its polynomial is already fixed by (2) and the formula for $q$ in SplitOne, taking $b$ even for the split representation if necessary. Thus the first labels can be fixed. The next labels are scalar multiples of primitive factors of fixed outputs. The same argument fixes them and then all labels by induction along the paths from $r$.

Consequently each $S_{a_i}(Y_i)$ has nonzero constant term. Otherwise its value at $T_0$ would have $r$-valuation of order $H$, contrary to [Branches, Theorem 1(1)](Branches.md#1-the-result) applied to the path ending at $i$ and the single prime $r$. The fixed nonzero constant then gives a bounded $r$-valuation. This proves the second assertion of (1).

Distinct labels are coprime over $\mathbb Q$ since a fixed scalar ratio cannot give distinct growing prime values. The multiplicity of $Y_j$ in the polynomial $S_{a_i}(Y_i)$ equals $m_{ij}$ by a fixed Bézout identity after removing the factor, since $j$ tends to infinity. The labels used below are fixed in this sense.

## 5. No arrow between first vertices

We show for every first label that
$$
                    |Y_i(T)|<1\qquad (|T|\le r^{-u/b}).                \tag{5}
$$
Its primitive integral part is a factor of $\Phi_d(Z)$ for $d\mid c$. As $4\nmid c$, the degree calculation of [OrderTransfer, Section 3](OrderTransfer.md#3-transferring-multiplicative-orders) applies with $(h,e)$ there replaced by $(b,d)$. At a root, $T^b=\zeta_d/r^u$. The relative degree over $\mathbb Q(\zeta_d)$ is $b$ unless $b$ is even and $r\zeta_d$ is a square there, when it is $b/2$. Indeed over the union of cyclotomic fields the degree is $b/\gcd(2,b)$ by the real radical argument there. For even $b$ the intermediate square root lies in $\mathbb Q(\zeta_d)$ only if $d$ is odd, $r\mid d$ and $r\equiv1\bmod4$. For even $d$, $r$ has odd exponent in $N$, hence $r\equiv1\bmod4$, and adjoining $\sqrt{-r}$ would ramify at two.

In the full-degree case the primitive part is $\Phi_d(Z)$, including $d=1,2$. At the actual argument it equals
$$
                   \Phi_d(r)\Phi_{dP}(r).
$$
No fixed prime divides the second factor eventually. Indeed for a fixed prime different from $r,P$ the multiplicative order of $r$ modulo that prime would have to be divisible by $P$, even if the prime divides $d$. The factor tends to infinity. The evaluation divided by the fixed $D_i$ is a growing prime, so $D_i=\Phi_d(r)$. On the disk, $|\Phi_d(Z)|\le2^{\varphi(d)}$, whereas $\Phi_d(r)\ge(r-1)^{\varphi(d)}$.

In the half-degree case write $d=m_1D_1$, $m_1=\operatorname{rad}(d)$. The two primitive factors are $A_{m_1,\rho}(Z^{D_1/2})$ for the two signs in [SplitOrders](SplitOrders.md#1-a-polynomial-theorem), where the square root coordinate is $r^{uD_1/2}T^{bD_1/2}$. Their coefficient types make these integral with constant one. The product identity and the degree just computed give irreducibility. At the actual argument, the signed substitution formula gives
$$
       A_{m_1,\rho\chi(P)}(r^{D_1/2})\,A_{m_1P,\rho}(r^{D_1/2}).
$$
The second factor divides $\Phi_{dP}(r)$ and grows, so again $D_i$ is exactly the first factor, fixing $\chi(P)$ on the filter. This time $r\ge13$, hence $D_i\ge(\sqrt r-1)^{\varphi(m_1)}>2^{\varphi(m_1)}$, while the numerator on the disk is at most $2^{\varphi(m_1)}$. This proves (5).

Every first label has all roots on the boundary circle. Thus (5) precludes any arrow from a first vertex to a first vertex. It also makes every first output $S_{a_i}(Y_i)$ squarefree as a polynomial. Indeed every critical point of $Y_i$ is in the closed disk by Gauss–Lucas, so none maps to a root of unity, and $S_{a_i}$ has simple roots. By Section 4 each first vertex supplies at most one copy to each vertex of $A$. This does not assert squarefreeness of its integer output.

Delete from $A$ a first vertex of exponent one if there is one. There is at most one since $4\nmid\sigma(N)$. Write $A'$ for the remaining set, which still contains $q$. Every remaining first vertex receives internally since it needs at least two copies, receives one from $r$, and none from any first vertex. Nonfirst vertices originally received all copies internally. If a deletion took place, each of them has exponent at least two and loses at most one copy. Thus each vertex of $A'$ has an internal predecessor. In particular there is a directed cycle. A deleted vertex received its only copy from $r$, so none of the remaining vertices sends an arrow to it.

## 6. A real polynomial version of the rank obstruction

Here is a standalone lemma using the idea of [Escape, pages 13–14](Escape.pdf).

**Lemma.** Suppose $Y_i$ are nonconstant real polynomials with positive leading coefficients, $a_i$ positive integers and $M=(m_{ij})$ a nonnegative integer matrix. Assume each column sum is between one and $a_j$ inclusive and that travelling backwards along arrows one can reach a deficient column from each vertex. Here column $j$ is deficient if $\sum_i m_{ij}<a_j$. Suppose
$$
            S_{a_i}(Y_i)=W_i\prod_j Y_j^{m_{ij}}                         \tag{6}
$$
with polynomial $W_i$. Then the matrix of multiplicities of the distinct nonconstant monic irreducible factors of the $W_i$ over $\mathbb R$ has rank at least two. For rational polynomials the same holds over $\mathbb Q$.

**Proof.** The matrix $B_0=\operatorname{diag}(a_i)-M$ is invertible. Indeed $M\operatorname{diag}(1/a_j)$ has column sums at most one. A fixed power has all column sums strictly less than one by following a positive-probability backwards path to a deficit and then losing mass. Thus the geometric series converges. Taking degrees in (6), $B_0(\deg Y_i)_i=(\deg W_i)_i$, so some $W_i$ is nonconstant.

Suppose the rank is one. All nonzero columns are positive integral multiples of a primitive integer vector $(t_i)$ by Bézout. Thus $W_i=c_i W^{t_i}$ with constants $c_i>0$ and a single nonconstant monic polynomial $W$.

For clarity we give the elementary polynomial parametrization step. Put $K_0=\mathbb R(W,Y_1,\ldots,Y_s)\subset\mathbb R(T)$ and $l=[\mathbb R(T):K_0]$. The monic minimal polynomial of $T$ over $K_0$ divides $W(X)-W(T)$ in the variable $X$. Its coefficients are integral over $\mathbb R[T]$ since its roots are integral. They belong to $\mathbb R[T]$ by integral closedness. Each has degree at most $l$ in $T$, since every complex root $X$ of $W(X)=W(T)$ has size $O(1+|T|)$ as $T$ grows on the real line. The factor identity can be evaluated there away from finitely many poles. Some coefficient $G$ is nonconstant. Since $[\mathbb R(T):\mathbb R(G)]=\deg G$ by the polynomial degree formula, it follows that $\deg G=l$ and $K_0=\mathbb R(G)$. Take $G$ with positive leading coefficient, changing sign if necessary. Every coordinate is a polynomial in $G$ since a finite pole in $G$ would give a finite pole over the complex numbers after substitution.

Use $G$ as a new real variable. All coordinates $W,Y_i$ are positive for large positive values of that variable. They remain positive on the whole real line. At a first zero coming from the right, all coordinates are nonnegative and a right side of (6) vanishes since every $Y_j$ occurs on some right side and so does $W$. But each left side is at least one. Hence all these nonconstant polynomials tend to positive infinity at both ends of the real line.

For sufficiently large positive coordinates, $W$ uniquely determines the tuple. Indeed put $w_i=\log Y_i$. Then
$$
 B_0 w+g(w)=(\log c_i+t_i\log W)_i,\qquad
 g_i(w)=\log(1+e^{-w_i}+\cdots+e^{-a_i w_i}).
$$
On a convex region where every $w_i$ is sufficiently large, the derivative of $B_0^{-1}g$ has norm below $1/2$. Subtract the equations at two solutions to obtain uniqueness. But arbitrarily large values of $W$ occur at both ends, where this would give two identical coordinate tuples. This is impossible since the variable $G$ is a rational function of the tuple away from finitely many exceptions. This proves the lemma. For rational coefficients, splitting irreducible factors over the reals only repeats columns, so the rank is the same. $\square$

## 7. The two directions survive deletion of small sets

Apply (6) on $A'$ with the internal multiplicities. The quotients $W_i$ are polynomials by Section 4. Each vertex has a path from $r$, so on following such a path backwards we arrive at a column missing at least one internal copy, either at the first vertex or just after a deleted vertex. Thus the lemma applies. Choose two distinct primitive irreducible integer polynomials $G_1,G_2$ among the factors of the $W_i$ whose exponent columns are independent. For each $j=1,2$,
$$
                  \log|G_j(T_0)|\sim (\deg G_j)\log T_0\asymp H.
$$
Remove a fixed finite set of primes containing $2,r$, the divisors of the constant numerators and denominators in the factorizations, and the prime divisors of the nonzero pairwise resultants of the distinct factors and of their resultants with the primitive parts of all labels in $A'$. These last resultants are nonzero by exact multiplicity transfer. For primes outside that set dividing $G_j(T_0)$, the valuations in the outputs of $A'$ form a positive multiple of the $j$-th chosen column. None of these primes can be a vertex of $A'$, and a deleted first vertex receives nothing from $A'$.

For each $j$ these primes have total log radical comparable to $H$. Otherwise by [Branches, Theorem 1(1)](Branches.md#1-the-result) the entire contribution of the prime divisors of $G_j(T_0)$, even including the fixed exceptional set, would have log size $o(H)$ in a row where $G_j$ occurs. This is impossible by its size and the fixed rational coefficients. Among these primes, those outside $N$ have total log radical $o(H)$ by the reduced numerator bound. Hence the two independent directions both survive removal of columns with total log radical $o(H)$. Restoring a deleted row cannot decrease rank. This proves part 3 by the countersequence argument.

To justify the simultaneous finite list, enumerate the countable rational descriptions, including $b$ and the finite graph data. If no finite list suffices with adjusted cutoffs for fixed $\epsilon$, take counterexamples avoiding the first $j$ descriptions as the cutoffs tend to their limits. On a nonprincipal filter the argument above gives one fixed description on a set in the filter, a contradiction. One can impose all conclusions together by taking stricter cutoffs, since a finite union of failure types has one type on a set in the filter. $\square$

## 8. Where the rank-one problem moves

For an odd perfect $N$ put $U=N/(M_A r^{a_r})$. Every exit from the primes of $U$ to another odd prime of $N$ outside $U$ must end at $r$, by the definition of $A$. Moreover
$$
             v_r(\sigma(U))=a_r-v_r(\sigma(M_A))\ge a_r-K.
$$
On a hypothetical sequence satisfying (2) in this argument, the bound from Section 4 is fixed and $a_r\to\infty$, so the valuation on the left is eventually positive. Thus their exit matrix has rank exactly one. For the finite statement, one can also require $n_r>2K$ with the original bound $K$ in (1). Its number of rows cannot be bounded. The rank conclusion of Section 7 concerns the opposite side of this cut.

Here is a more precise explanation of the last assertion. In the setting of (2), all but $o(H)$ in log weight of the demand at $r$ is supplied by primes below $N^\beta$, for every fixed $\beta>0$. There are at most $1/\beta$ larger primes. Each one reachable along a fixed large path from a growing row has negligible output at $r$ by Branches, Theorem 1(1). The others collectively have no limiting weight to spare beyond their own incoming columns, by the positive-weight argument of Section 2. No such row can send positive limiting weight to the small base $r$. As $r^{a_r+1}>q$, the demand is at least $\epsilon H-O(1)$.

Even the contributions to $r$ from primes of exponent above a fixed $J$ have log weight at most
$$
                   (r-1)H/J+\log\tau(N).
$$
Indeed for $p\ne r$ contributing to $r$, lifting at the order of $p$ modulo $r$ gives
$$
        v_r(S_{a_p}(p))\le v_r(p^{r-1}-1)+v_r(n_p).
$$
Use $\sum_{a_p>J}\log p\le H/J$ and $\prod n_p=\tau(N)=N^{o(1)}$. Taking $J$ large enough in terms of $\epsilon$ and the bounded $r$ leaves a positive fraction of $H$ to be supplied by rows of bounded exponent at arbitrarily small positive size thresholds. Each such row at $p<N^\beta$ supplies at most $J\beta H+\log 2$. Letting $\beta$ decrease proves the unbounded row count.

This is why [Escape, Theorem 10](Escape.pdf) cannot simply be applied to $U$. Its bounded-size hypothesis is lost, and internal receipt at every vertex of this complementary set is not given. The valuation demand and the two independent directions on $A$ have not been proved incompatible.

## 9. Reproducible checks

The [plain JavaScript checker](source/Ancestors-source/verify.mjs) can be run with `node verify.mjs`. It tests the following claims on finite samples. The counts below are from V8.

* Evaluate the cyclotomic substitutions and the strict bounds on the first denominators in 240 ordinary and 72 signed examples, using exact integer evaluations. The examples use squarefree underlying indices with optional additional odd powering in the signed evaluations.
* Enumerate internal graphs with two to four vertices, naming vertex zero as the largest prime and choosing a nonempty initial segment as the first vertices. Allow multiplicities up to two, reduced to one for first rows, with no loops or arrows between first vertices. Recover exponents from the columns, including the incoming copy from $r$ at each first vertex. Require positive exponents, exponent above one at vertex zero, at most one odd exponent, reachability from the first vertices and paths to zero. All 30,691 graphs passing these tests retain internal predecessors, paths backwards to deficits and a positive determinant after the possible deletion. The deletion occurs 77 times.
* Verify the lifting inequality on 8,160 positive contributions at seven fixed bases, using direct geometric sums.

These checks do not certify the path or height hypotheses, the analytic limits, or the exclusion of any odd perfect number.
