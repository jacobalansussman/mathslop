# A denominator bound after deleting primes from the divisor graph

**Jacob Sussman** · AI-assisted proof draft for review

Can all the branching in an odd perfect number be accounted for by a fixed number of primes, allowed to be either senders or recipients? Under the logarithmic frame hypothesis (F) the answer is negative along any unbounded family. The estimate below counts only **distinct** remaining targets, and ignores the largest one in every remaining row.

This strengthens the bounded-branching argument of [Denominator](Denominator.pdf) in the direction of [Circuits](Circuits.md). We use the rational [frame inequality (F) from Jets, Section 2](Jets.md#2-the-exact-height-input) throughout. The [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is a hypothesis here. We have not audited a proof of it.

## 1. Statement

Let $n>1$ be odd with at most one prime occurring to an odd exponent. For each prime $p\mid n$ put

$$
 a_p=v_p(n),\quad S_a(X)=1+X+\cdots+X^a,\quad S_p=S_{a_p}(p),
 \quad W_p=a_p\log p,\quad L=\log n,\quad D=\frac{n}{\gcd(n,\sigma(n))}.
$$

Delete a set $T$ of at most $h$ prime divisors of $n$, including the odd-exponent prime if present. For each $p\notin T$ form the set $Q_p$ of primes outside $T$ dividing both $n$ and $S_p$. Put

$$
 J_T=\sum_{p\mid n,\ p\notin T}
   \left(\sum_{q\in Q_p}\log q-\max_{q\in Q_p}\log q\right)
$$

with the empty maximum zero.

**Theorem 1.** Assume (F). For every fixed $h$, uniformly in all the exponents and the size of the graph,

$$
                 \boxed{L\ll_h 1+\log D+J_T.} \tag{1}
$$

In particular, for odd perfect numbers and for odd harmonic numbers greater than one with $\tau(n)\equiv2\bmod4$, $J_T\gg_h L$ for large $L$. In the harmonic case $\sigma(n)\mid n\tau(n)$ implies that the reduced numerator divides $\tau(n)$, so $\log D\le\log\tau(n)=o(L)$. The last estimate follows by using $a+1\le p^{\epsilon a}$ for all sufficiently large primes and allowing constants for each smaller prime. Exactly one exponent is odd in either family.

One consequence concerns triples of distinct primes $p,q,r$ with $q,r\mid S_p$, all dividing $n$. Along any unbounded sequence in either family the maximum number of **vertex-disjoint** such triples tends to infinity. Otherwise delete the vertices of a maximal disjoint collection and the odd-exponent prime. Then $J_T=0$. The weighted bound (1) is stronger. The triples need not be induced subgraphs.

For odd perfect numbers write $m_T$ for the number of remaining primes, $e_T=\sum_{p\notin T}|Q_p|$ for the number of remaining directed edges and $P$ for the largest prime factor. Then, uniformly for fixed $h$,

$$
             e_T-m_T\longrightarrow+\infty,\qquad
             e_T-m_T\gg_h L/\log P \quad(L\to\infty). \tag{1a}
$$

We justify the count in Section 8.

The constants are ineffective. The estimate permits a large graph with many independent choices of two targets and does not prove either nonexistence conjecture.

## 2. The height inputs

At a scale $X\to\infty$ use the field of rational sequences of logarithmic height $O(X)$ modulo a nonprincipal ultrafilter, and its relatively algebraically closed subfield $F$ of height $o(X)$. Write $\operatorname{ht}$ for logarithmic rational height. For a sequence, nonconstant in the relative argument means outside $F$. An element is sparse if the primes supporting its numerator and denominator together have log radical $o(X)$. We use the following consequences of (F).

For any fixed list of integer sequences $Y_i>1$ algebraically independent over $\mathbb Q$, [Circuits, (4)](Circuits.md) gives

$$
             \sum_i\log Y_i\le
   \log\operatorname{rad}\prod_iY_i(Y_i-1)+o(X). \tag{2}
$$

In particular take $Y=p^{a+1}$ at scale $a\log p\to\infty$. Then

$$
         \log\operatorname{rad} S_a(p)\ge (a-1)\log p-o(a\log p). \tag{3}
$$

By [Jets, Lemma 3](Jets.md) a multiplicatively independent list of sparse elements modulo $F^\times$ is algebraically independent over $F$. By [Local, Corollary 2](Local.md) each integer sequence algebraic over the field generated over $F$ by sparse elements is a finite $F$-linear combination of sparse integer sequences.
By [Branches, Lemma 2](Branches.md), an affine locus over $F$ of a finite tuple whose denominators have negligible log radical has logarithmic Kodaira dimension at most zero. In particular, if one projects to a torus by including sparse generators and their inverses and the geometric generic fiber has dimension one, the smooth completion of each relevant fiber component has genus zero and at most two punctures. Here the generators are chosen multiplicatively independent modulo $F^\times$, so the base is the full torus, of logarithmic Kodaira dimension zero. Use [Fujino, Corollary 1.6](https://www.math.kyoto-u.ac.jp/~fujino/subadd8.pdf#page=3) with its [correction preserving this corollary](https://arxiv.org/pdf/1904.11639#page=1) as in the proof of Branches, Lemma 4. Descend the finite data to characteristic-zero fields finitely generated over $\mathbb Q$ and spread the normalized completed generic curve with its punctures over an open set after a finite base extension. The genus and number of punctures agree with those on a sufficiently general component.

Here is a useful consequence of the sparse substitution result from Local. A finite list of such integral elements together with specified sparse integer factors admits simultaneous polynomial substitution in a variable $t$ over $F$. All polynomial identities over $F$ persist and every specified nonconstant sparse integer becomes a monomial of strictly positive degree. Indeed take a basis of the finitely generated multiplicative subgroup modulo $F^\times$ of all the sparse terms and specified factors. It is torsion-free by relative algebraic closure. Map the basis to powers of $t$, allowing negative exponents on the basis itself. Choose integer weights strictly positive on all the finitely many nonconstant integer monomials in use. This is possible by approximating their normalized real log absolute values on the basis and rescaling, since each such integer monomial has positive normalized height. Independence ensures that all identities persist. In particular $S_a(x)=A y^b$ for fixed positive even $a$ with all three coordinates integral and algebraic over the sparse field forces any sparse $A$ to belong to $F$. Otherwise evaluation at zero contradicts $S_a>0$ on the ordered field.

## 3. When two rows cannot meet

**Lemma 2.** There are $\delta>0$ and $M$ such that in relations

$$
        S_a(x)=A y^b,\qquad W=a\log x>M,\qquad
                   \log\operatorname{rad} A\le\delta W \tag{4}
$$

with odd primes $x,y$, $a$ positive even, $b$ positive and $A$ a positive integer, no two distinct inputs $x$ can have the same target $y$.

**Proof.** Otherwise take $\delta\to0$, $M\to\infty$, and a second relation $S_c(z)=B y^d$ with $z\ne x$. By (3),

$$
          (a-1)\log x\le\log y+o(W),\qquad \log y\le W+O(1).
$$

Thus $X=\log y$ is comparable to both weights. We have $b=1$ except possibly $a=b=2$, in which case $\log A=o(X)$. Indeed $b\log y\le W+O(1)$ and the first inequality excludes $b\ge3$ or $a\ge4,\ b\ge2$. The same holds for $c,d,B$.

If both exponents $a,c$ grow, $\log x,\log z=o(X)$ and $x^{a+1},z^{c+1}$ are sparse and multiplicatively independent modulo $F^\times$ by distinct prime supports. Applying (2) to both gives $2X\le X+o(X)$ since $y$ is counted once. If only $a$ grows, $Y=x^{a+1}$ is sparse and $y=(Y-1)/((x-1)A)$. Thus $y,z$ are algebraic over the sparse field, and $B\in F$ by Section 2. Also $x,A\in F$ by (3) and the log sizes. Make the polynomial substitution of Section 2. At zero the polynomial for $y$ is negative, contradicting $S_c(z)=B y$ if $d=1$. If $c=d=2$, the identity $(2z+1)^2-4B y^2=-3$ precludes nonconstant polynomials by factoring over the algebraic closure, whereas the polynomial for $y$ is nonconstant. Interchange inputs when necessary.

Now let $a,c$ be fixed. Use a multiplicative basis for $A,B$ modulo $F^\times$ and let $K$ be the field it generates over $F$. If one of $x,z,y$ is algebraic over $K$, all are. Then $A,B\in F$ by Section 2, impossible since $y\notin F$. Consequently the affine locus of the basis, its inverses and $x,z,y$ has a curve as geometric generic fiber. Use its component given by the sequence embedding after extending constants. It has genus zero and at most two punctures.

If $b=d=2$, the two roots of $G(U)=U^2+U+1$ modulo $y^2$ for $y>3$ are paired by $U\mapsto-1-U$, by simple lifting. This is impossible since $x,z$ are distinct and $x+z+1<y^2$ for large $y$. If $b=2,d=1$, then

$$
                 (2x+1)^2=(4A/B^2)S_c(z)^2-3 .
$$

For $c\ge4$ each of the two fibers $S_c=\pm\sqrt{3B^2/(4A)}$ has at least $c-2$ simple points, by the critical point calculation in [Circuits, Section 6](Circuits.md). For $c=2$ a multiple root would force $3A=4B^2$, impossible by oddness. Hence there are at least four simple zeros. The resulting double cover of the $z$ line has positive genus by Riemann–Hurwitz, impossible even as a nonconstant image of the fiber. This covers the reversed case too.

Finally take $b=d=1$, $a\le c$. The common map $y$ has degree $D'=a m=c n'$ where $m,n'$ are the degrees of $x,z$ on the smooth completed curve. At most two points lie over infinity, so its total finite ramification is at most $D'$ by Riemann–Hurwitz. Each of the $a-1$ distinct critical values of $S_a/A$ contributes at least $m$, by counting over its critical point. Indeed a point of index $e$ for $x$ there has index $2e$ for $y$ and $2e-1\ge e$. Each unshared critical value of $S_c/B$ adds at least $n'$. Thus $(a-1)m+(c-a)n'\le D'$, impossible for $c>a$ except $a=2,c=4$. In that case there is no shared value. A shared value would make $A/B$ algebraic over $\mathbb Q$, hence rational by specialization. But a rational critical value of $S_4$ would give a rational critical point by the formula $S_4(u)=5/(5-4u)$ there, and $4u^3+3u^2+2u+1$ has none.

When $a=c\ge4$, $A=B$ would imply $x=z$ by strict increase. Otherwise at least two critical values are unshared. Indeed the positive ratio is either transcendental over $\mathbb Q$, when none are shared, or rational. There is precisely one real critical value, since the derivative numerator $aU^{a+1}-(a+1)U^a+1$ increases from negative infinity to 1 on the negative half-line and $S_a'$ is positive on nonnegative inputs. The critical value formula shows that only real critical points can give real values. The nonempty set of nonreal values also cannot be preserved by a positive scaling different from one. Hence the ramification exceeds $D'$.

For $a=c=2$ choose a sign such that $2x+1\mp(2z+1)=2ky$ using the roots modulo $y$. The nonzero integer $k$ has negligible height by the log bounds above. Subtracting the squared identities gives

$$
          k^4 y^2-2k^2(A+B)y+(A-B)^2+3k^2=0.
$$

This makes $y$ algebraic over $K$, already excluded. $\square$

## 4. Two successive quadratic rows at the same scale

**Lemma 3.** Use $G(U)=U^2+U+1$. Consider triples of odd primes satisfying

$$
                G(x)=A y^b,\qquad G(y)=B z^d,\qquad
                \log x,\log y,\log z=(1+o(1))X \tag{5}
$$

where the last estimate holds for each log, $A,B$ are positive integers and $b,d$ positive. The errors are uniform within a collection as $X\to\infty$.

1. A single such triple is impossible if $\log\operatorname{rad}(AB)=o(X)$.
2. There cannot be collections with unboundedly many distinct starts $x$ if every fixed number of their triples has joint log radical of the $A,B$ at most $KX+o(X)$, with $K$ independent of the number selected. The error may depend on that fixed number and is uniform for its choices.

**Proof.** The multiplicities are 1 or 2 and we may fix both. In part 2 the number of distinct starts leading to any one $y$ stays bounded. Otherwise select arbitrarily many $x$ algebraically independent over $\mathbb Q$ by interpolation as in [Circuits, Section 4](Circuits.md). For $s$ such variables use their ordinary derivatives, slots $x$ at infinity, $G(x)$ at its prime divisors other than 3 and unit translates of $x$ elsewhere. The derivative is a unit at the selected prime divisors since $G'(x)^2=4G(x)-3$. The loss at 3 is bounded since $v_3(G(x))\le1$. Thus $sX\le (K+1)X+o(X)$ by (F), counting the common $y$ once.

In part 2 select a countably infinite list of pairs in the sequence field with the $x_i$ algebraically independent over $\mathbb Q$ and separately the $y_i$ algebraically independent. For each finite stage use distinct values in both projections and avoid finitely many nonzero polynomials on each projection. On a set of $N$ values a nonzero polynomial of degree $D$ in $s$ variables vanishes on at most $DN^{s-1}$ ordered tuples by induction. Apply the union bound and diagonalize. This step asserts no joint independence of the two projections.

If arbitrarily many pairs are jointly independent, use ordinary derivatives in both slots. At infinity use $x,y$. At primes dividing $G(x)$ or $G(y)$ use the respective geometric-sum slots as above. At $y$ also use the second slot $y$, since $y\nmid G(y)$. Use unit translates in the remaining slots. Per pair the finite gain is $5X+o(X)$, the archimedean cost $2X+o(X)$, and the truncation charge is at most $2X+o(X)$ from $y,z$ plus a **joint** $KX+o(X)$. This is impossible for more than $K$ pairs. For part 1 the same calculation excludes independence of the single pair with $K=0$.

Let $T_0$ be generated by a finite maximal jointly independent family of pairs over $\mathbb Q$, or just $\mathbb Q$ in part 1. For part 2 thin the remaining list so that the $x_i$ are independent over $T_0$ and every $y_i$ is transcendental over $T_0$. This is possible by the separate independences and finite transcendence degree. By maximality each $y_i$ is algebraic over $T_0(x_i)$.

On the field of a fixed finite sublist over $T_0$, use in each pair the derivation $D$ killing $T_0$ and the other pairs with

$$
 U=G(x)/y,\quad V=G(y)/z,\quad Dx=U,\quad
 \gamma=Dy,\quad g=\gamma/V,\quad \delta=D\log A .
$$

Here $D\log u$ means $Du/u$. We have $\gamma\ne0$ by transcendence of $y$ and separability. Put

$$
       M_0=\gamma^d/G(y)^{d-1}=g^d B,\qquad
       \tau=D\log M_0,\qquad C=\delta^2-2D\delta .
$$

Only $\gamma,A,M_0$ and the derivative expressions used as slots have to be in the pair field. In particular $g,V,z,B$ may be in the ambient sequence field.

We give the simultaneous cost calculation. Use fixed transcendence basis slots for $T_0$ dual to logarithmic derivations extended to kill the $x_i$. Their charge is $O_{T_0}(X)$ once and their block determinant is one. The other block is diagonal since each $y_i$ is algebraic over $T_0(x_i)$.

* At infinity choose $x$ with logarithmic derivative $U/x$ of log absolute value $o(X)$. At finite primes dividing $U$ other than 3 choose $G(x)$ with logarithmic derivative $G'(x)/y$. Elsewhere use a unit translate of $x$, losing at most $\log3$ at 3. Charges outside the support of $A$ can only occur at $y$ if $b=2$, and the gain there pays that charge.
* The corresponding choices with $y,V,G(y)$ have the same estimates times the local absolute value of $g$, with $B,z,d$ in place of $A,y,b$. Switching between these two prescriptions independently in each slot at places where $|g|_v>1$ therefore bounds the sum of heights of $g$ by $O_{T_0,K}(X)+o(X)$ by (F). The leading constant is independent of the number of pairs.
* Similarly, switching from the first prescription to a nonzero coordinate $u$ with $Du\ne0$ where $|D\log u|_v>1$ bounds the sum of heights of $D\log u$ by the same type of bound plus the log radical of the combined numerator and denominator supports of the $u$. Indeed the first prescription breaks even away from the joint charge and the bounded loss at 3. At a switched slot its own charge and any gain used to pay that charge are both dropped. The lists of frames are finite for each fixed number of slots.
* Apply this last estimate to $A$, then to nonzero $\delta$, then to $M_0$. Zero derivatives cost nothing. The radical for $\delta$ is bounded by twice its summed heights in log scale, and that for $M_0$ by the joint radical for $B$ plus twice the summed heights of $g$.

It follows that the normalized limiting heights of $g,\delta,\tau,C$ tend to zero along the list. For $d=2$ the same holds for $M_0$, since $\log B=o(X)$. For part 1 all the leading costs vanish and the individual heights are $o(X)$. In part 2 pass to a diagonal sequence of single specializations with these same estimates, choosing ever later pairs. We use only numerical identities from now on.

Differentiating $G(x)=Ay^b$ gives $2x+1=\delta y+b\gamma$. Differentiating again and using $(2x+1)^2+3=4Uy$ gives

$$
        b^2\gamma^2+2(b-1)\delta y\gamma+Cy^2-2byD\gamma+3=0 . \tag{6}
$$

For $d=1$, $\gamma=gB$ and $D\gamma=\tau\gamma$. Clearing denominators of negligible log size in (6) shows that $B$ divides a small integer multiple of $Cy^2+3$, with $\log B\sim X$. Also $B\mid G(y)$. The resultant of $G(Y)$ and $CY^2+3$ is $C^2-3C+9>0$. More precisely if $m$ clears all the coefficients after substitution, then $B$ divides the nonzero integer $m^2(C^2-3C+9)$ by the resultant identity. Its log size is $o(X)$.

For $d=2$, use $2D\gamma=\tau\gamma+M_0G'(y)$ and $\gamma^2=M_0G(y)$. The denominator of $\gamma=gV$ divides that of $g$. Reduction of (6) modulo $y$ after clearing small denominators gives divisibility of a small integer multiple of $b^2M_0+3$ by $y$. This too is impossible since $M_0>0$ and the cleared integer has log size $o(X)$. This proves Lemma 3. $\square$

**Corollary 4.** In (4) one can choose $\delta$ smaller and $M$ larger so that, for two consecutive such arrows $x\to y\to z$ at even-exponent vertices,

$$
            W_y\ge0.9W_x,\qquad W_z\ge(1+\epsilon)W_x \tag{7}
$$

for some absolute $\epsilon>0$. The first bound applies also to a single arrow. Indeed as $\delta\to0$ and $M\to\infty$, (3) gives $W_y\ge(1-o(1))W_x$, and a factor at least $3/2-o(1)$ if $a_x\ge4$ or $a_y\ge4$. If two steps fail to expand uniformly, all three exponents must be two and the log labels asymptotically equal, contrary to Lemma 3(1).

## 5. Ruling out weight spread over many small rows

Suppose (1) fails along a sequence with $L\to\infty$ and $\log D+J_T=o(L)$. Let $U/D$ be the reduced abundancy. Then $\log U\le\log D+\log(1+L)=o(L)$ by the harmonic sum. For $p\notin T$ set $y_p=\max Q_p$ when defined. Write

$$
         S_p=A_p y_p^{b_p},
$$

removing the entire power of $y_p$, or take $A_p=S_p$ if $Q_p$ is empty. The log radicals $r_p$ of the parts of $A_p$ away from $T$ sum to $o(L)$ by $J_T+\log U$, including all primes outside $n$.

Order the vertices by decreasing $W_p/L$ and pass to limits at every fixed rank, padding by zeros. Write $w_i$ for those limits. We prove

$$
                             \sum_i w_i=1 . \tag{8}
$$

Cut off a prefix $P$ of slowly increasing length so its normalized mass tends to $\sum w_i$, by diagonal selection. Call the rest the tail. The maximum tail weight is $o(L)$, since the prefix length tends to infinity. Also

$$
              \sum_{p\in P}\min(W_p,\max_{\rm tail} W)=o(L) . \tag{9}
$$

Indeed every fixed number of terms gives $o(L)$, and the remaining normalized prefix mass can be made arbitrarily small. Use zero if the tail is empty.

Here are two estimates for the tail.

**Typical rows.** Except on tail rows of total weight $o(L)$, the vertex lies outside $T$, has $W_p\to\infty$, $r_p=o(W_p)$, has a successor $y=y_p$, and

$$
                  \log y\ge (1-1/a_p-o(1))W_p . \tag{10}
$$

The errors are uniform on the retained rows. For the first three conditions use bounded cardinality of $T$, distinct labels and the sum of $r_p$, choosing thresholds slowly. To prove the last two, take $\log y=0$ for a missing target. By (3), a failure by $\eta W_p$ for fixed $\eta>0$ requires a prime $q\in T$ with

$$
                 \eta W_p/(2h)\le\log q\le W_p+\log2
$$

for large $W_p$ (when $h=0$ there is no failure). If failures have nonnegligible mass, some such $q$ has unboundedly many failing suppliers, since each tail weight is $o(L)$. At scale $X=\log q$ these weights are comparable. Choose any fixed number $s$ of their $Y_p=p^{a_p+1}$ independently over $\mathbb Q$ by interpolation. The primes of $T$ used here have joint log sum $O_{\eta,h}(X)$ with a constant independent of $s$. Equation (2) gives

$$
       \sum\big((a_p-1)\log p-\log y_p\big)
                         \le O_{\eta,h}(X)+o(X),
$$

impossible for large fixed $s$. Let $\eta$ decrease diagonally.

A useful consequence is that the predecessors among typical rows of any set of weight $o(L)$ also have weight $o(L)$. Indeed $W_p\le3\log y_p$ there, and all copies received in a set cost at most its weight plus $\log U$. Typical rows pointing into the prefix also have weight $o(L)$. For a fixed target $y$ there are boundedly many typical predecessors, uniformly. Otherwise repeat the interpolation argument at scale $\log y$, since $W_p$ is comparable to this and now $y$ is counted only once along with $T$. The left side after counting $y$ once is $\sum(a_p-1)\log p$, which is impossible for arbitrarily large fixed $s$. Now use (9) and the bound on each predecessor by three times its target weight. These conclusions apply for any fixed number of successive steps by induction.

**Following small-radical rows.** Use (4) with the constants of Corollary 4 on typical tail rows with $\log\operatorname{rad} A_p\le\delta W_p$. Call these rows selected. By Lemma 2 and (7), their arrows form vertex-disjoint directed paths to endpoints outside the selected set. Include each isolated unselected vertex as a path of length zero, with itself as endpoint. There are no cycles by the two-step expansion. The sum of selected weights along a path is at most a constant times the last selected weight by summing two geometric series. That weight is bounded by three times the endpoint weight by (10), even when the endpoint is in the prefix. Thus paths ending in the prefix have total weight $o(L)$ by (9), and paths ending at atypical tail rows also have total weight $o(L)$.

Every remaining endpoint is a typical tail row with $\log\operatorname{rad} A_p>\delta W_p$. As $r_p=o(W_p)$, its weight is comparable within fixed factors to $\log q$ for at least one $q\in T$. Assign one such $q$ to each. If (8) fails, these endpoints themselves must have positive limiting total mass after normalization and passage to a subsequence, by the path bound. Index the at most $h$ primes of $T$ and take limits of the assigned masses and all pairwise log ratios in the extended nonnegative reals. Among indices with positive limiting assigned mass choose one with largest log scale up to bounded factors. Write $X$ for its log. Then $X\to\infty$, $X=o(L)$, and for some fixed $0<c<C$,

* tail weight of order $L$ lies in $cX\le W_p\le CX$,
* total tail weight above $CX$ is $o(L)$, increasing $C$ if necessary.

Indeed all endpoints of positive limiting mass have weight at most a fixed multiple of $X$. Every preceding path weight is bounded by a constant times its endpoint weight. The other endpoint groups and their paths cost $o(L)$ altogether.

**At the upper end of that scale.** Take a weak limit of the tail measures $\sum(W_p/L)\,\delta_{W_p/X}$ on $[0,\infty]$. Its support has a finite positive maximum $u$. For arbitrarily small fixed $\rho>0$, positive mass has $W_p/X$ within $\rho$ of $u$ and negligible mass exceeds $u+\rho$. By the predecessor bounds, positive mass of starts within this window have two steps staying in the typical tail and below $u+\rho$. By (10) the weights cannot decrease by more than a vanishing proportion. Also any exponent at least four among the three would cause a factor at least $3/2-o(1)$ on one step. Thus all three exponents are two for small $\rho$.

As each individual starting weight is $o(L)$, we can let $\rho\to0$ diagonally and obtain unboundedly many distinct starts with all three log labels asymptotic to $uX/2$. Put $X'=uX/2$. For any fixed number of these pairs of rows the joint log radical of the cofactors is at most $2hX'+o(X')$. Each deleted prime used divides one of the quadratic outputs, and every other cofactor radical costs $o(X')$ per row. Lemma 3(2) gives the contradiction. This proves (8).

## 6. Conservation and the chain of predecessors

Use scale $L$. Keep the fixed rank positions with $w_i>0$. Pass to limits on a filter for every position and pair. Write $p_i$ for its prime. Put

$$
            e_{ij}=\lim v_{p_j}(S_{p_i})\log p_j/L .
$$

Then $\sum_j e_{ij}=\sum_j e_{ji}=w_i$. Indeed the row totals differ from the weights by the positive log abundancy increments of total $o(L)$, while the column excesses and deficits together cost $\log U+\log D=o(L)$. The total escaping beyond fixed ranks tends to zero by (8). This is the balance argument of [Denominator, page 8](Denominator.pdf). Every positive edge lies on a finite directed cycle. The reachable set from its target has no outgoing edge, hence no incoming edge by summability and balance.

No kept exponent can tend to infinity. Otherwise start on a cycle there and stop at the next such position, possibly the start. The first row has output dividing $Y-1$, $Y=p^{a+1}$ with $a\to\infty$. All intervening positions have fixed exponents and positive normalized log labels. The final output sends positive weight to a prime whose log is $o(L)$. This contradicts [Branches, Theorem 1(1)](Branches.md), including its empty-chain case and Section 6 for a possible odd intermediate exponent. We take a simple cycle so at most one exponent on the intervening path is odd.

Thus every kept label has positive normalized log and its column is filled exactly. Indeed one missing or excess copy would cost a positive fraction of $L$. Only boundedly many positions can supply this fixed column, since each such row has weight bounded below by a positive fraction of $L$. In the same way, any actual supplier of a kept column occurs at a kept position along the filter.

Apart from finitely many kept positions, each kept row has just one positive target. Indeed mark the kept members of $T$ and all kept suppliers to them, finitely many by column capacity. Two positive targets outside $T$ in an unmarked row would contradict $J_T=o(L)$. A single positive target accounts for the whole row in the limit. Its multiplicity is bounded since it has a fixed exponent, and the remaining cofactor has log size $o(L)$.

By Lemma 2 at most one unmarked row can supply any given kept position. The multiplicity is one, except possibly two with source exponent two by (3). Such a double edge cannot have an unmarked predecessor. Otherwise

$$
         S_a(x)=A y^b,\qquad G(y)=B z^2,\qquad A,B\in F_{>0}.
$$

Here $x,y,z$ have positive normalized log and $a$ is fixed even. If $b=1$, the equation $G(S_a(x)/A)=Bz^2$ gives a positive-genus double cover, since each of the two fibers of $S_a$ contains at least $a-2$ simple points for $a\ge4$, and for $a=2$ the two values are nonreal over the ordered constants and avoid $3/4$. If $b=2$, then $a=2$. The two quadratic extensions of the $y$ line defined by $(2x+1)^2=4Ay^2-3$ and $Bz^2=G(y)$ have disjoint simple branch pairs (one real and one nonreal). Their compositum has degree four and genus one by Riemann–Hurwitz. Both cases contradict the curve bound in Section 2.

A finite strongly connected class is impossible. All its columns are filled internally since every edge is on a cycle. Its product of exact prime powers would divide its own divisor sum although the abundancy is strictly above one and tends to one. Thus take an infinite class. It contains a marked position, since a strongly connected graph with all outdegrees one is a finite cycle. Every unmarked position reaches a mark. With finitely many marks and at most one unmarked predecessor per position, there is an infinite backwards chain of unmarked positions. Away from the mark it satisfies

$$
                 Y_{j-1}=S_{d_j}(Y_j)/C_j\quad(j\ge1), \tag{11}
$$

where each $Y_j$ is a distinct prime sequence, $d_j$ fixed positive even at its position, $C_j\in F$ positive integral, and $\lambda_j=\lim(\log Y_j)/L>0$. Here we used the exclusion of double edges with unmarked predecessors. We have $\lambda_{j-1}=d_j\lambda_j$.

Each $Y_j$ needs at least one more copy, necessarily from a marked position. Hence one marked row $u$ supplies infinitely many fixed levels of (11). There is a finite simple directed path from $Y_0$ to $u$, by the class property. We next exclude exactly this return.

## 7. Two vanishing parameters at a returning prime

This is a frame proof of the return obstruction used in [Denominator, Lemma 4(2)](Denominator.pdf). It compares the original path and a deeper starting label at one prime.

Write $Y_i=f_{i,t}(Y_t)$ for the composition in (11) when $t>i$ and take $f_{i,i}$ to be the identity. List the path labels after $Y_0$ as $z_1,\ldots,z_k=u$, and put $A=S_b(u)$ for its final output, with $b$ fixed. Starting with $Y_0$, adjoin each $z_i$ and its integral cofactor in the preceding output. Let $I$ index the steps where $z_i$ is transcendental over the previous field over $F$. On a compatible proper smooth resolution of the affine locus, the top differential

$$
                  \eta_0=dY_0\wedge\bigwedge_{i\in I} d\log z_i
$$

is nonzero and regular over the affine locus. To see this use the construction of [Branches, Section 3](Branches.md) with the initial regular differential $dY_0$. Pull back the previous form at algebraic steps. At a transcendental step there is at most a simple pole along a divisor of $z_i=0$. It maps into the proper zero locus of the previous output by the cofactor relation. Hence the preceding top form restricts to zero there, killing the residue. Resolutions can be taken compatibly by resolving the dominating components of the fiber products.

Resolve also the zero set of $A$ so its support has simple normal crossings. By generic smoothness of the space and the finitely many strata, outside finitely many finite values of $Y_0$ the map to that line is smooth with relative simple normal crossings support. The elements $c_j=f_{0,j}(0)$ are pairwise distinct in $F$, since each step sends zero to a positive value and is strictly increasing on nonnegative inputs. Fix $j$ supplied by $u$ with $c_j$ a good value and $q=Y_j$ absent from the finite path.

Fix $t>j$ with $Y_t$ absent from the path too. Repeat the construction beginning at $Y_t$ and using $Y_0=f_{0,t}(Y_t)$. The set $I$ is unchanged by algebraic extension of the starting field. The deep form $\eta_t$ replacing $dY_0$ by $dY_t$ is again regular. Normalize the frame determinant by

$$
                     \omega=\eta_t/Y_t
                      =d\log Y_t\wedge\bigwedge_{i\in I}d\log z_i.
$$

We detail the specializations used below. All choices are made for this fixed pair $j,t$. Descend the two finite systems, resolutions, maps, covers and identities to a finitely generated subfield of $F$ containing their necessary coefficients, as in [Branches, Lemma 2](Branches.md). Append a transcendence basis of that subfield over $\mathbb Q$ to all frames, using derivations dual to its logarithmic differentials and those in $\omega$. This gives the relative determinant and only $o(L)$ extra charge. Nonzero functions at the generic points are nonzero on the filter. Spread the finite data over a finitely generated ring of these coefficients, inverting finitely many more elements as necessary. All its generators are integral at every prime used for a special choice below, since those primes have positive normalized log whereas the finitely many coefficient heights are $o(L)$. The integer coordinates and properness of the resolutions give integral lifts there. Smooth local parameters can be taken from finite affine covers with differential bases and the specified divisor equations, and translated to units when desired using 0 or 1. Thus only finitely many frames are needed. At such a lift a regular top form is an integral multiple of the ordinary differential basis, so the determinant of the basis relative to the form has absolute value at least one.

At infinity and all finite primes except $q$ and the $z_i$ with $i\in I$ use the displayed frame of $\omega$. Its determinant is one and the total finite charge there is at most $\log Y_t+o(L)$. At each of those $z_i$ use ordinary smooth parameters on the deep resolution translated to units, taking their logarithmic differentials. Regularity of $\eta_t$ and the fact that $Y_t$ is a unit there give no loss.

At $q$ the quotient $\eta_0/\omega=Y_t f'_{0,t}(Y_t)$ is a unit. Indeed all the $C_i$ in the composition are units there. For $i\le j$ reduce the derivative $S'_{d_i}(Y_i)$ at $f_{i,j}(0)$, a nonnegative input giving a positive derivative of negligible log height. For $j<i\le t$ the derivative is a positive integer smaller than $q$ eventually since

$$
           (d_i-1)\lambda_i<\lambda_{i-1}\le\lambda_j .
$$

On the original resolution the reduction at $q$ meets both $Y_0=c_j$ and $A=0$. If these loci are disjoint, good reduction already gives a contradiction. Otherwise, by the good choice of $c_j$ choose parameters beginning with $Y_0-c_j$ and a local equation of a component of $A=0$ through that reduction. Both vanish modulo $q$. Translate the remaining parameters to units. By regularity of $\eta_0$, passing to logarithmic differentials gives absolute determinant at least $q^2$ relative to $\eta_0$, hence also relative to $\omega$. These functions of the original path are in the deep field. The single truncation charge leaves a gain of at least $\log q$.

Applying (F) gives $\log q\le\log Y_t+o(L)$, contradicting $\lambda_j>\lambda_t$. This completes the conditional proof of (1). $\square$

## 8. Scope and checks

To see (1a), first bound the number of empty $Q_p$ in an odd perfect number. Such a row has $S_p$ supported entirely on $T$, since its exponent is even and it has no prime factors outside $n$. For large $W_p$, (3) puts the largest prime $q$ of that support at $\log q\ge W_p/(3h)$ when $h>0$. Also $\log q\le W_p+\log2$. If unboundedly many rows were empty, some one $q$ would be the largest for arbitrarily many rows, with $\log q\to\infty$ by distinctness. At scale $\log q$, apply (2) to $s$ independent $p^{a_p+1}$ as in Section 5. This gives $\sum(a_p-1)\log p\le h\log q+o(\log q)$, impossible for $s>2h$. For $h=0$ the support cannot be empty.

Consequently $e_T-m_T$ differs from $\sum_{p\notin T} (|Q_p|-1)_+$ by $O_h(1)$, where $s_+=\max(s,0)$. That sum is at least $J_T/\log P$ and also tends to infinity by the disjoint triples consequence of (1), since deleting $h$ vertices destroys at most $h$ triples of a disjoint collection. This proves (1a).

[Reproducible checks](source/Forks-source/verify.py) test the algebra in the local arguments and the count on finite examples. The checks include 2,071 pairs in Section 3, 2,016 derivative tests, 10,530 graph deletions and 88 derivative tests at a prime. No finite search proves the asymptotic assertion or the height hypothesis. This research draft and the earlier arguments it uses have not been formally verified or peer reviewed.

The bound also tolerates deleting some further rows at a cost equal to their summed $W_p$ up to an absolute factor, since their contribution to $J_T$ is at most $\sum\log S_p$. It gives no uniform estimate as $h$ grows. In particular it leaves open a graph where a large and growing collection of primes supplies two or more substantial targets per row.
