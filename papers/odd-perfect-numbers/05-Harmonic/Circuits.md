# Rank-one exits with a bounded number of extra internal edges

**Jacob Sussman** · AI-assisted proof draft for review

On a group of primes draw an arrow from each prime to the prime divisors of its divisor sum at the given exponent. A directed cycle can have arbitrarily many vertices. We allow a fixed number of extra internal arrows as well. Under the rational logarithmic frame hypothesis (F), **if the outside valuation matrix has rank one, every sufficiently large such system sends factors outside from just one row**. The exponents can all vary.

This extends the one-source conclusion of [RankOne](RankOne.md) beyond bounded groups. We also give an unconditional estimate for exponents at most eight. A further consequence under (F) concerns the full ordinary graph, even if disconnected. Deleting the Euler prime still leaves an unbounded excess of directed edges over vertices in any unbounded family. None of these conclusions excludes all odd perfect numbers.

## 1. Statements

Write $S_a(X)=1+X+\cdots+X^a$ and $G=S_2$. Use $m\ge2$ distinct odd primes $x_i$ with positive even exponents $a_i$ and a common integer $P>1$ coprime to all $x_i$. Suppose

$$
 S_{a_i}(x_i)=P^{t_i}\prod_j x_j^{M_{ij}},\qquad
 \sum_i M_{ij}\le a_j,\qquad \sum_i t_i>0 . \tag{1}
$$

All entries are nonnegative integers. An internal edge means $M_{ij}>0$ and is counted once, whatever its multiplicity. Require the internal graph to be strongly connected with at most $m+B$ edges. Call $i$ an exit if $t_i>0$. Put $W_i=a_i\log x_i$, $L=\sum_i W_i$ and $H=\log P$.

In an odd perfect number use any such group of ordinary primes (those of even exponent). The column bounds hold by perfection. If the matrix of valuations at **all outside primes** has rank one over $\mathbb Q$, its columns are $c_q t$ with $t$ a primitive nonnegative integer vector and $c_q$ nonnegative integers by Bézout. Thus (1) holds with $P=\prod q^{c_q}$. No bound on the outside exponents is needed.

**Theorem 1.** Assume [(F) as stated in Jets, Section 2](Jets.md#2-the-exact-height-input). For fixed $B$,

$$
 L\ll_B H,\qquad
 \boxed{\displaystyle\sum_i t_i=1\quad\text{for all sufficiently large }L.} \tag{2}
$$

Thus on any such large group, two distinct rows sending factors outside force at least two independent outside columns. The constants are ineffective. When $B=0$ the group is an induced directed cycle. A shortest directed cycle in any induced ordinary subgraph has this property.

We take the [logarithmic frame inequality from the anonymous release](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) as a hypothesis. We have not verified a proof of it. We use the conditional lemmas of [Jets](Jets.md), [One](One.md) and [Branches](Branches.md), and the polynomial argument of [RankOne](RankOne.md). Sections 3–7 identify their uses.

**Theorem 2 (unconditional).** Allow arbitrary outside factors of any rank. For a strongly connected internal graph with at most $m+B$ edges, if $a_i\le8$ throughout and $d$ rows send factors outside, then

$$
                         m\le27d+53B . \tag{3}
$$

If the outside matrix has rank $r$ and each column sum is at most $D$, then $m\le27Dr+53B$. Under (F), the systems in (1) with fixed $B$ and $a_i\le8$ have bounded $L$ even without any bound on the outside column sums.

There is also an unconditional whole-graph count. Suppose every ordinary exponent of an odd perfect number is at most eight. Write $m$ for the number of ordinary prime divisors and $b$ for the number of ordinary rows with at least two distinct output primes, including the Euler prime among possible targets. Then $m\le27b+26$. This statement allows any Euler exponent.

**Theorem 3.** Assume (F). In an odd perfect number $N$, remove the Euler prime and every edge incident with it. Write $m$ for the number of remaining primes and $e$ for the number of ordered divisibilities between them, counting each ordered pair once. Then

$$
                         e-m\longrightarrow+\infty\qquad(N\to\infty).
$$

Thus for fixed $B$ there are only finitely many odd perfect numbers with $e\le m+B$. There is no bound on the number of primes that can supply or be supplied by the Euler prime in the hypotheses. This is an ineffective finiteness statement.

## 2. Two elementary transitions

If $S_a(x)$ is prime for odd prime $x$ and even $a\ge2$, then $\ell=a+1$ is prime by geometric factorization. Write $\Phi_\ell=S_{\ell-1}$. The prime value $y$ exceeds $\ell$ and is $1\bmod\ell$, by the order of $x$ modulo $y$. Thus the next prime value cannot have length $\ell$.

**Length three cannot follow any prime value.** If $\ell=3$ or $\ell\equiv1\bmod3$, then $y\equiv1\bmod3$, by the preceding observation or direct reduction. Thus $3\mid G(y)$. Otherwise $\ell\equiv5\bmod6$. At a primitive sixth root $\zeta$ we have $\Phi_\ell(\zeta)=-\zeta^{-1}$, a primitive cube root. Hence $x^2-x+1$ is a proper divisor of $G(y)$.

**Two successive squared targets.** The equations $G(x)=P y^2$ and $G(y)=P z^2$ with $P\ge3$ and positive integers $x,y,z$ with $y>1$ are impossible. Indeed $y>z$ since $G(y)<3y^2$. But

$$
 0<(2x+1)z-(2y+1)y
   =\frac{3(y^2-z^2)}{(2x+1)z+(2y+1)y}<1 .
$$

## 3. Bounding the maximum weight

Hereafter assume (F) until Section 8. As in [Jets, Section 2](Jets.md), fix a log-height scale $J\to\infty$ and use the field of rational sequences of height $O(J)$ modulo a nonprincipal ultrafilter. For a fixed number of integer sequences $Y_j>1$ algebraically independent over $\mathbb Q$ we have

$$
 \sum_j\log Y_j\le
   \log\operatorname{rad}\prod_j Y_j(Y_j-1)+o(J). \tag{4}
$$

Take ordinary partial derivatives in these variables. At infinity use $Y_j$. At each prime use whichever of $Y_j,Y_j-1$ is divisible there, and a unit slot otherwise. The valuation gains total $\sum_j\log(Y_j(Y_j-1))$, the archimedean cost is $\sum_j\log Y_j$, and the truncation counts each prime once. Replacing $\log(Y_j-1)$ by $\log Y_j$ costs $O(1)$. A single $Y\to\infty$ always qualifies.

Both the indegree and outdegree are between 1 and $B+1$. At most $B$ rows have two or more internal successors. On a row with one internal successor write $S_a(x)=P^t y^b$. At any scale $J$ dominating $a\log x$ and $H$, with $a\log x\asymp J$, apply (4) to $Y=x^{a+1}$. Since $Y-1=(x-1)P^t y^b$ we have

$$
                     \log y\ge(a-1)\log x-H-o(J). \tag{5}
$$

**Claim.** $W=\max W_i\ll_B H$.

Suppose instead $H=o(W)$ and take $J=W$. We explain precisely how to follow paths as the graph grows. A vertex is a sequence of indices modulo equality on the filter. The edges are those present along the filter. Bounded degree permits listing all neighbors at each step. For example, order them by label and take each position up to the limiting degree. Distinct vertices in a fixed finite list are simultaneously distinct along the filter. Keep vertices of weight $W_i/W$ tending to a positive value $w_i$. From a maximizing vertex take the closure by following edges to kept vertices.

If infinite, this finitely branching closure contains an infinite simple directed path by the tree of simple paths. Past its finitely many branching rows, (5) gives $w_{i+1}\ge w_i$ and even $w_{i+1}\ge3w_i/2$ whenever $a_i\ge4$. Thus all rows sufficiently far along it have $a_i=2$. Every large prime $y$ dividing $G(x)$ is $1\bmod3$, so $v_3(G(y))=1$. Its successor is large too. Hence $v_3(P)=1$ and every such row has $t=1$. Its multiplicity to the next vertex is one or two. Multiplicity one doubles the limiting weight and two preserves it. Eventually two consecutive multiplicities are two, impossible by Section 2.

For a finite closure, every factor outside it except those in $P$ has total log size $o(W)$ in the selected rows, by the column bounds and bounded degrees. Thus the log radical of all exterior factors is at most $H+o(W)$. This contradicts [Jets, Lemma 4](Jets.md), which bounds the sum of weights in a fixed finite collection by a constant times one plus this log radical. This proves the claim. In particular the $t_i$ are bounded in terms of $B$.

On a row with a single internal successor and no exit, $S_a(x)=y^b$. Only boundedly many of these rows have $b\ge2$. Otherwise take $a\log x\to\infty$ and apply (4) at that scale to get

$$
                 (a+1)\log x\le(2+a/b)\log x+o(a\log x).
$$

The gap is uniform for $a\ge4$ and for $a=2,\ b\ge3$. The remaining equation $G(x)=y^2$ is impossible between consecutive squares. Thus all these exceptional rows have bounded weight, and the labels are distinct.

## 4. Bounding the number of exits

We can assume $H\to\infty$ since otherwise the maximum bound and distinct labels bound the entire system. Now use scale $J=H$.

For fixed $\eta>0$, all but $O_{B,\eta}(1)$ rows with one successor satisfy

$$
                   \log y\ge(a-1)\log x-\eta H. \tag{6}
$$

In fact, if there are unboundedly many failures, choose an integer $s>1/\eta$. Select $s$ of their distinct values $Y=x^{a+1}$ algebraically independently over $\mathbb Q$ along a subsequence. To do so enumerate the nonzero rational polynomials in $s$ variables. At stage $n$ avoid the product of the first $n$ polynomials on the Cartesian power of the set of values. This is possible once the set is larger than every individual variable degree of the product, by repeated interpolation. Include the pairwise differences for distinctness. By (4),

$$
 \sum(a+1)\log x\le H+\sum(2\log x+\log y)+o(H),
$$

where the common $P$ is charged only once. This contradicts $s\eta>1$.

Suppose the number of exits is unbounded. Choose arbitrarily long directed paths starting at an exit, on which each row has one successor and satisfies (6), with $\eta\to0$. Indeed for each fixed length and $\eta$, the forbidden rows and their predecessors up to that distance have bounded cardinality by the indegree bound. A repeated vertex along the resulting path would give a closed cycle, hence the whole graph by strong connectivity, which can be taken larger than the path.

Write $\lambda_i=\lim(\log x_i)/H$ at each fixed position starting from position zero. The exit equation and (6) give $\log x_0\ge(1-\eta)H-O(1)$, since $\log y\le a\log x-H+O(1)$ there. Therefore $\lambda_i\ge1$ for every fixed $i$ and the sequence is bounded and nondecreasing. All exponents at fixed positions are bounded and can be fixed on the filter. As in Section 3, (6) forces $a_i=2$ eventually, and modulo 3 gives $t_i=1$ from one position later. On that tail we have

$$
                b_i\lambda_{i+1}=2\lambda_i-1 .
$$

Nondecrease forces $b_i=1$, and boundedness then forces $\lambda_i=1$ throughout that tail.

We now have unboundedly many starting labels of pairs

$$
                    G(x)=P y,\qquad G(y)=P z,\qquad
                     \log x=(1+o(1))H . \tag{7}
$$

Indeed take longer finite windows on this tail in turn and require the errors there to tend uniformly to zero. All labels are coprime to $P$, and $v_3(P)=1$.

Choose two starts $x_1,x_2$ so that $P,x_1,x_2$ are algebraically independent over $\mathbb Q$ as sequences. The same interpolation argument works since any fixed nonzero polynomial in these three variables stays nonzero in the last two after all but finitely many integer specializations of $P$.

Apply (F) with ordinary derivatives in $P,x_1,x_2$. At infinity use these three coordinates, at cost $(3+o(1))H$. At primes not dividing $P$ and at 3 use unit translates of the three coordinates, at zero cost. At each $q\mid P$, $q\ne3$, use $(P,z_1,z_2)$. Its logarithmic Jacobian is

$$
            \frac1P\prod_{i=1}^2
                    \frac{G'(x_i)G'(y_i)}{P^2 z_i}.
$$

The derivatives are units there by $G'(X)^2=4G(X)-3$. Thus the total gain over these primes after one truncation charge per prime is at least $4(H-\log3)$. This contradicts (F), and proves the uniform bound on exits.

Outside a bounded set of rows we now have $S_a(x)=y$ with the sole target $y$ inside. Along these edges $W_y\ge2W_x$. Starting at any such row we must eventually reach an exceptional row. For a transparent count, also put the at most $B$ vertices with indegree above one into the exceptional set. What remains is a disjoint union of paths ending just before exceptional vertices. There are boundedly many paths by the indegree bound, and their weights sum to $O_B(W)$ by geometric growth. Thus $L\ll_B H$.

## 5. Following the rows of positive limiting weight

Suppose $L\to\infty$ and $\sum t_i\ge2$. Take limits on a filter at scale $H$, which now tends to infinity. Write $F$ for the relatively algebraically closed subfield of sequences of height $o(H)$, as in [Jets](Jets.md). Retain a vertex if $W_i/H$ has positive limit. This includes all exits, since $S_a(x)<2x^a$. There are boundedly many exits, so they can all be listed simultaneously. A retained exponent is either fixed or tends to infinity.

The forward closure of every finite collection through retained vertices is finite. Otherwise an infinite simple path eventually consists entirely of nonexits with one internal successor of multiplicity one, doubling limiting weight at every step. Edges to unretained vertices in any finite list of rows contribute total log size $o(H)$, even with multiplicity, by the column bounds. Consequently each finite forward closure satisfies the equations of [One, (1)](One.md), with positive integer remainders of total log size $o(H)$ and common parameter $P$.

If there is a retained vertex $p$ of growing exponent, [One, Theorem 1](One.md) implies that it is unique and receives only $o(H)$ log weight from any retained row. Indeed include any vertices being compared, together with all exits, in the initial finite list and then take forward closure. The sum of the weights there is comparable to $H$. The theorem does not require a predecessor at $p$.

Drop the edges into this $p$ if present, absorbing the factors into the remainders. The remaining graph on retained vertices is acyclic. Otherwise take the finite set of fixed-exponent vertices reachable from a cycle, including the cycle. Every vertex has a predecessor there. Each nonempty subset leaves some column unfilled internally, since otherwise the product of its prime powers divides its own divisor sum while its abundancy lies strictly between one and two for a bounded number of growing primes. [Exit, Theorem 1](Exit.md) bounds their summed log labels by a constant times one plus the total log height of the remainders. The matrix and exponents can be fixed since the column bounds hold. This contradicts the positive limiting sizes.

Every remaining terminal row is an exit since a retained row cannot have all its output negligible. Every retained vertex reaches one by finiteness of its forward closure. Adjoin $P$ as a last target with the indicated multiplicities. Reading backwards, every fixed-exponent retained label is algebraic over $F(P)$, as the remainders are in $F$. If the growing vertex $p$ occurs, $Y=p^{a_p+1}$ is also algebraic over $F(P)$ by its equation and $p\in F$. Thus all these elements of positive limiting log size are transcendental over $F$ and algebraic over the field generated over $F$ by any one of them.

A retained vertex of fixed exponent has a retained predecessor, since any internal supplier must send at least one copy of a label whose logarithm is comparable to $H$. Following predecessors therefore reaches the possible growing vertex or continues indefinitely. In the latter case acyclicity makes the predecessors distinct. After passing all exceptional rows, the backward chain has the form

$$
            X_{j-1}=S_{a_j}(X_j),\qquad j\ge1,\quad a_j\ge4 . \tag{8}
$$

Here the $X_j$ are relabeled prime sequences, and each exponent is fixed at its position. The exclusion of length three follows from Section 2, as every row in this tail has a preceding prime value.

## 6. A lemma on arbitrarily long chains of predecessors

**Lemma.** Given (8), let $Z$ be any fixed finite tuple of elements of the sequence field algebraic over $F(X_0)$ whose denominators together have log radical $o(H)$. Then every entry of $Z$ is a polynomial over $F$ in $X_j$ for all sufficiently large fixed $j$.

**Proof.** The fields $K_j=F(X_j,Z)$ have transcendence degree one. By [Branches, Lemma 2](Branches.md) applied to $(X_j,Z)$, the smooth projective models have genus zero with at most two points removed from each to normalize its affine locus. Indeed the logarithmic canonical degree $2g-2+s$ is nonpositive and at least one puncture is needed for the poles of $X_j$. The statement counts geometric points, and the curves are geometrically integral since $F$ is relatively algebraically closed in the sequence field and has characteristic zero.

The positive integers $d_j=[K_j:F(X_j)]$ cannot increase. After they stabilize at $d$, each successive curve is the normalization of the full base change along $X_j=S_{a_{j+1}}(X_{j+1})$. At the generic point the base change algebra has dimension $d$ and surjects onto the new field of that same dimension, so no other component is lost.

For even $a\ge2$, $S_a$ has simple critical points and distinct critical values. Indeed

$$
 (X-1)^2S_a'(X)=aX^{a+1}-(a+1)X^a+1 .
$$

The right side has derivative $a(a+1)X^{a-1}(X-1)$, and neither 0 nor 1 is critical for $S_a$. At a critical point $u$, $S_a(u)=(a+1)u^a$ and $u^a((a+1)-au)=1$, which recover $u$ from its critical value. Hence every finite value has at least $a-2$ simple preimages.

A finite branch value of the cover given by $X_j$ would lift to branch values at every simple preimage, since the base change is unramified there. By (8) their number would at least double at each step. Riemann–Hurwitz bounds it by $2d-2$. Thus there are no finite branch values, forcing $d=1$ since ramification over infinity contributes at most $d-1$.

Now each coordinate in $Z$ is rational in $X_j$. A finite pole would likewise have at least two distinct preimages at the next level, in addition to the pole at infinity of $X_{j+1}$. This contradicts the bound of two punctures. This proves the lemma. $\square$

In particular a retained growing exponent cannot coexist with (8). Otherwise take $Z=(Y,Y^{-1})$ for the $Y$ of Section 5. The denominator radical has log size at most $\log p=o(H)$. Two polynomials whose product is one must be constant, contradicting $Y\notin F$.

## 7. The last row is unique

If there is a retained growing exponent, all retained vertices are reached from it by Section 5 and the last paragraph of Section 6. Thus the retained graph is finite. We spell out the use of the earlier finite argument, since the growing prime may have lost all its predecessors on this scale.

Apply [One, Theorem 1 and its polynomial realization (4)](One.md) to the retained set with the negligible remainders from Section 5. The growing row sends one copy to just one retained successor or to $P$. In the latter case it is already the only retained vertex. In the former case the resulting polynomial equations from that successor onward have a unique source reaching every vertex and every vertex reaches the exterior polynomial. After rescaling, the first label is $C(t^d-1)$ with $0<C\le1/2$, because the first label equals $(p^{a_p+1}-1)/((p-1)R)$ for some positive integer $R$. All descendants have even degree since they divide a positive geometric sum on the real line. If $d$ is even, all variables agree at $t$ and $-t$ for large $t$, by strict monotonicity in the positive region and backward determination from the last variable. Replace $t^2$ by a parameter until $d$ is odd. Now [RankOne, Lemma 2 and Section 4](RankOne.md) give a single path with multiplicities one, including the centered quadratic case $a=2,C=1/2$. These polynomial steps use no predecessor at the growing vertex. This proves $\sum t_i=1$.

Suppose instead all retained exponents are fixed. For any exit, follow predecessors to a tail (8). By Section 6, $P$ and all the labels in the finite forward closure of $X_0$ are polynomials over $F$ in some $X_j$. Prepend the finite segment from that $X_j$ down to $X_0$. All these polynomials are nonconstant and have positive leading coefficients, since $X_j$ has positive limiting log size and every nonzero coefficient has height $o(H)$. The identities hold as polynomials by transcendence of $X_j$. One can specialize their finitely many coefficients to rationals along the filter, preserving degrees, leading signs, identities and any specified polynomial inequality of nonidentity.

The graph from $X_j$ has a linear source polynomial, and every vertex reaches $P$. Apply [RankOne, Lemma 2](RankOne.md) to the specialized polynomials. The derivative condition holds since $S_a'(0)=1$. Only a path with multiplicities one is possible. In particular the chosen exit is terminal among retained vertices and has $t_i=1$.

If there were two different terminals, use Section 6 on their labels and $P$ together, with any one tail (8). In one polynomial parameter we obtain

$$
                S_a(U)/R=P=S_b(V)/T,\qquad R,T\in F_{>0}.
$$

Specialize, retaining $U\ne V$. Both outer polynomials are indecomposable over $\mathbb C$. In any nontrivial decomposition an outer critical point has either several preimages with equal critical value or a ramified preimage giving a nonsimple critical point, contradicting Section 6. By [Zieve and Müller, Lemma 2.8](https://websites.umich.edu/~zieve/papers/peter.pdf#page=8), the outer polynomials have a common left factor of degree $\gcd(a,b)\ge2$. Thus $a=b$ and $V=uU+v$, with $u>0$ by leading coefficients. The identity $S_a(uX+v)=(T/R)S_a(X)$ gives, from the highest three coefficients,

$$
 T/R=u^a,\qquad av+1=u,\qquad
 \binom a2v^2+(a-1)v+1=u^2 .
$$

Consequently $(a+1)(u^2-1)=0$, so $u=1$, $v=0$, impossible.

All exits were retained. Both cases contradict $\sum_i t_i\ge2$, proving Theorem 1.

## 8. A finite calculation with lengths up to nine

Here assume $a_i\le8$. We do not use (F) in proving (3). Mark every exit and every row of internal outdegree above one. Every unmarked row has $S_a(x)=y^b$ for its successor $y$. For $b\ge2$ the only possibility is $S_4(3)=11^2$ by [Bugeaud and Mihăilescu, Theorem 1 and the list (S)](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf#page=2). Indeed for solutions outside the three listed ones the least prime divisor of the length must be at least 29. The other two listed solutions have even base or even length. No general classification of the Nagell–Ljunggren equation is assumed.

Every unmarked row increases the label strictly, so there is at least one marked row. On a run of unmarked rows, the exceptional $3\to11$ can occur only first, and cannot then be followed by a prime value of length three since $G(11)=133$. All prime values have lengths 3, 5 or 7. Section 2 allows length three only first and forbids equal neighbors. Thus after ignoring at most one initial row, the lengths alternate between 5 and 7.

No output prime in the alternating part equals 41, since $\Phi_5(3)=121$ and $\Phi_7(3)>121$. A length-three prime value is $1\bmod3$, so it too cannot equal 41. Start with all residues modulo 41. At each prime-valued step replace the set by its image under $\Phi_\ell$, removing zero. For the exceptional step start the rest of the run at 11. The first empty sets, counting the optional initial row, are as follows.

| Initial row | Alternation starts with 5 | Alternation starts with 7 |
|---|---:|---:|
| None | 27 | 26 |
| Prime value of length 3 | 24 | 25 |
| $3\to11$ from $S_4(3)$ | 22 | 5 |

There are therefore at most 26 unmarked rows in succession. There are at most $d+B$ marked rows. They have at most $d+2B$ outgoing internal edges altogether. Every unmarked row lies on a run starting just after a marked row by strong connectivity. Counting even repeated coverage gives $m\le d+B+26(d+2B)$ as claimed.

Take $r$ independent outside columns spanning all columns. Their supports cover all exits, and each has at most $D$ nonzero entries. This proves $m\le27Dr+53B$.

For the conditional rank-one assertion, Theorem 1 gives $d=1$ for large $L$, bounding $m$ for fixed $B$. If every nonempty subset has an unfilled column internally, apply [Exit, Theorem 1](Exit.md) directly, with all remainders equal to one. A proper subset has such a column by strong connectivity and the capacity bound. If the entire graph has full columns, the product of row equations gives $P^{\sum t_i}=\prod_i S_{a_i}(x_i)/x_i^{a_i}<2^m$, bounding $H$ and hence $L$ by (2). This proves the last assertion of Theorem 2.

### An unconditional count in the full graph

We check injectivity of the target among ordinary rows having just one distinct output prime, when all ordinary exponents are at most eight. The exception $3\to11$ cannot collide with a prime value since $G(3)>11$. For the rest it suffices to distinguish $S_{2j}(x)$ for $j=1,2,3$ and odd $x\ge3$. At fixed $j$ strict increase suffices.

Set $c_k=\binom{2k}k/4^k$ and $T_j(x)=\sum_{k=0}^j c_k x^{j-k}$. Squaring this truncation of $x^j(1-x^{-1})^{-1/2}$ gives coefficients at most one, with a strict deficit at the constant term. Bounding the omitted series by a geometric tail gives

$$
              0<\sqrt{S_{2j}(x)}-T_j(x)<1/(x-1).
$$

For odd $x$ the fractional part of $T_j(x)$ in sixteenths is 8 for $j=1$, 14 for $j=2$, and one of $3,7,11,15$ for $j=3$. Thus for $x\ge19$ the possible intervals for the three exponents are disjoint. If any base is smaller the common value is at most $S_6(17)=25646167$. The check below enumerates all 2,573 pairs of odd base and exponent within this value bound, without a primality filter. All values are distinct.

The one-target rows now form disjoint paths ending at a branching row or at the Euler prime. Indeed every such step increases the prime and at most one enters any given target. The same residue argument gives at most 26 one-target rows per path. Thus $m-b\le26(b+1)$. In particular if $e$ counts just the edges between ordinary primes and $d$ counts ordinary suppliers of the Euler prime, then $e+d\ge m+b\ge(28m-26)/27$.

## 9. Deleting the Euler prime

We prove Theorem 3. Assume (F), and suppose there are arbitrarily large odd perfect numbers with $e\le m+B$ for fixed $B\ge0$. Write $E$ for the Euler prime. Here we use $P=E$ and $H=\log E$. A row without an internal successor has output $E^t$. Such rows are bounded in number. Indeed (4) with $Y=x^{a+1}$ gives

$$
               (a-1)\log x\le H+o(a\log x)
$$

as its weight tends to infinity. Hence $a\log x\ll H$ and $t$ is bounded. Also $a\log x\ge H-\log2$. If there were arbitrarily many such rows, $H$ would tend to infinity on a subsequence. Choose three algebraically independent $Y$ as in Section 4. Counting $E$ just once gives $\sum(a-1)\log x\le H+o(H)$, whereas the left side is at least $3(H-\log2)/2$.

The sum of the excesses of the positive outdegrees over one is at most $B$ plus the number of rows of outdegree zero. Thus there are boundedly many rows of outdegree different from one, and outdegrees are bounded. The proof of $W\ll H$ in Section 3 needs only these two facts, with the rows of outdegree zero treated as exceptional too. No indegree condition enters that proof. If $H$ were bounded, the ordinary labels and weights would be bounded and the Euler exponent would be bounded by the sum of all $t_i$ (in fact equal to it by perfection). Hence we may assume $H\to\infty$.

We verify the path selection needed for Section 4, since this graph need not be strongly connected. Indegrees are bounded. For a target $y$, a one-successor row without exit satisfies $S_a(x)=y^b$. When $\log y\to\infty$ we have $a\log x\ll\log y$ by (5) with the absent $H$ term removed, and $a\log x\ge\log y-\log2$. The same three-row argument just used for $E$ gives a uniform bound, and bounded $y$ gives bounded labels by the one-row argument. For one-successor rows with an exit supplying $y$, $H-\log2\le a\log x\le K H$ for a fixed constant $K$, and $\log y\le K H+O(1)$. An unbounded number of them would allow a fixed $s>2(1+K)$ independent values $Y$. Then (4) gives $\sum(a-1)\log x\le H+\log y+o(H)$, again impossible. The remaining rows are bounded in number.

If the number of exits were unbounded, Section 4 up to (6) and its subsequent growth argument would give arbitrarily long walks starting at an exit and avoiding the bounded exceptional sets. Repeated vertices are allowed. At every fixed position the limiting $\log x/H$ is at least one. Since these limits are bounded and nondecreasing, eventually all exponents on the limiting walk are two. Take three successive large labels $x,y,z$ there. Then $y\mid G(x)$ forces $y\equiv1\bmod3$ and hence $3\mid G(y)$. But the only possible prime factors of $G(y)$ are $E$ and $z$, and $E\equiv1\bmod4$ by Euler's theorem. This is impossible.

Thus the number of ordinary suppliers of $E$ is bounded. Every ordinary row whose divisor sum has at least two distinct prime factors either supplies $E$ or has at least two internal successors. Their number is therefore bounded. This contradicts [Ends, Theorem 2](Ends.md) under ordinary integer $abc$.

For completeness the $abc$ input follows from (F). On a hypothetical sequence of primitive positive triples $A+B=C$ violating $abc$ for some fixed positive error exponent, use scale $\log C$ and $t=A/B$. Then $t$ is transcendental over $\mathbb Q$ as a sequence since the reduced heights grow. For the derivation $t\,d/dt$, use the slot $t+1$ at primes dividing $C$ and $t$ elsewhere. The gains are $\log C$ and the charge is $\log\operatorname{rad}(ABC)$. This contradicts (F) on that sequence.

## 10. What can still occur

Take $x_1=3$, $x_2=13$, $a_1=2$, $a_2=n-1$ for an odd multiple $n$ of 3 with $9\nmid n$. Then $G(3)=13$ and $v_3(S_{n-1}(13))=v_3(n)=1$ by lifting the exponent. With $P=S_{n-1}(13)/3$ the cycle has just one exit and satisfies (1) for arbitrarily large $L$. This family from [RankOne, Section 6](RankOne.md) leaves copies of the primes to be supplied from outside.

Thus even the conclusion in (2) permits unbounded local systems. Theorem 3 forces an unbounded excess of ordinary edges for an unbounded family, but supplies no conflicting upper bound and does not exclude individual numbers.

[Reproducible checks](source/Circuits-source/verify.py) cover the modular calculation, algebraic identities, and examples. They do not validate (F) or formally verify the proof. This draft has not been peer reviewed.
