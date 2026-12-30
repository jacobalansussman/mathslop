# Small polynomial relations among earlier prime divisors

**Jacob Sussman** · AI-assisted proof draft for review

This note assumes the height hypothesis (V) below. We use determinants of logarithmic differentials to bound the accuracies of several partial products together. The resulting constraint concerns the primes in increasing order, regardless of their distances in the divisibility graph.

## 1. Results

For odd $N>1$ write
$$
 L=\log N,\qquad T=\log L,\qquad k=\omega(N),\qquad
 a_p=v_p(N),\qquad \sigma(N)/N=U/D
$$
in lowest terms. Exempt at most $b$ prime divisors, with arbitrary exponents. Call the other primes ordinary in this note, and suppose $a_p\le A$ at them. In particular one can exempt the Euler prime of an odd perfect number.

Given $B>1$ and an integer $d\ge2$, a **witness** at an ordinary prime $q$ consists of the following data.

* Choose at most $d$ ordinary prime divisors $p<q$ with $p\ge q^{1/d}$.
* Choose an integer $1\le j\le d$ and a real number $1/d\le c\le1$.
* The chosen primes together with $q$ satisfy a nonzero integer polynomial relation of total degree at most $j$ whose maximum absolute coefficient is less than $q^{c/B}$.
* The earlier primes chosen alone have **no** nonzero polynomial relation of total degree at most $j$ with maximum absolute coefficient at most $q^c$.

Thus the new relation must involve $q$. The last condition excludes relations inherited from the earlier labels alone.

**Theorem 1.** Assume (V). Fix $A\ge2$, $b\ge0$, $C\ge1$ and $B>1$. There exists $d$ such that for all sufficiently large odd perfect or odd harmonic $N$ as above with $k\le CT$, the number of ordinary primes with witnesses is at least
$$
                  \boxed{\displaystyle\frac{T}{4\log(4+4AC)}.}
 \tag{1}
$$
For odd perfect $N$ with **all** exponents at most $A$ and no exemptions, one may replace the lower bound by
$$
                        \frac{(1-\epsilon)T}{1+\log A}
 \tag{2}
$$
for each fixed $0<\epsilon<1$, allowing $d$ to depend also on $\epsilon$.

The first assertion works along any sequence of odd integers with the same size and exponent bounds and $\log(1+\log U)=o(T)$. This condition holds for harmonic numbers since $U\mid\tau(N)$ and $\log\tau(N)\le k\log(1+L/\log3)$. For perfect numbers $U=2$.

The witnesses in [the branch argument](Cones.md) must use different incoming branches. Here we require the latest label to create a relation with smaller ones, allow arbitrary ordinary exponent lengths up to the bound, and impose a bound on $k/T$.

## 2. A determinant inequality

For each smooth projective integral variety $X$ over $\mathbb Q$, each reduced simple normal crossings divisor $\Delta$ and each ample divisor $A_0$, assume outside a proper closed set
$$
          h_{K_X+\Delta}\le N^{(1)}(\Delta)+
                        \epsilon h_{A_0}+O(1)
 \tag{V}
$$
for each fixed rational $\epsilon>0$. The count charges a prime once even at a crossing. We take the rational case of [*Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex) as a hypothesis. We need no uniformity in the variety or in its dimension.

At scale $H\to\infty$ use the field of sequences of rational numbers of logarithmic height $O(H)$ modulo equality on a fixed nonprincipal ultrafilter. Use limits along that filter. Let $F$ be its subfield of elements of height $o(H)$. For a list of nonzero rationals write $n(\cdot)$ for the log radical of the union of prime supports of their reduced numerators and denominators. Write $h$ for rational log height.

**Lemma 2.** Suppose $x_1,\ldots,x_r$ are independent over $F$ in the sense of algebraic independence. Let $y_1,\ldots,y_r$ be nonzero elements algebraic over $F(x_1,\ldots,x_r)$. Write in relative differentials
$$
             \bigwedge_i d\log y_i=J\bigwedge_i d\log x_i,\qquad J\ne0.
$$
Choose fixed squarefree integer polynomials $f_i$ not vanishing at zero, allowing the constant 1. Require $f_i=1$ unless $x_i$ is a positive integer tending to infinity. Then
$$
  \boxed{\displaystyle
   \log^+|J|+\sum_i(\deg f_i)h(x_i)
       \le n(x_1,\ldots,x_r,f_1(x_1),\ldots,f_r(x_r))+o(H).}
 \tag{3}
$$
The absolute value is at the real place. The right side charges no primes just for occurring in the $y_i$.

**Proof.** Descend the finitely many algebraic equations to a finitely generated subfield of $F$ with transcendence basis $b_1,\ldots,b_s$ over $\mathbb Q$. The field generated over this subfield by the two tuples is finite over $\mathbb Q(b,x)$. Take a smooth projective model mapping to the product of the lines of the $b$ and $x$ coordinates. Mark zero and infinity on every line and the roots of the $f_i$ on the corresponding lines. Write $D_f$ for just the sum of the root divisors. Mark upstairs the reduced inverse image of the product boundary together with the zeros and poles of the $y_i$, resolving to simple normal crossings with all the functions mapping to lines.

Wedging the two relative forms with $\bigwedge_j d\log b_j$ gives absolute logarithmic canonical sections $\omega_0$ for $x$ and $\omega_1$ for $y$, with ratio $J$ by separability. If $\pi$ is the generically finite map to the product, the zero divisor of $\omega_0$ is
$$
                            \pi^*D_f+E,\qquad E\ge0 .
$$
Indeed on the product its zero divisor as a logarithmic section is exactly $D_f$. Pullback of a logarithmic form has at most logarithmic poles in the reduced inverse image. Every new boundary component not lying over the old boundary occurs in $E$, since the pulled back form was regular there before marking it.

The rational sequences evaluate generically on the model, so they avoid each fixed proper exceptional set along the filter. Every fixed ample height is $O(H)$ by rational evaluation at the generic point. Apply (V), then let $\epsilon$ decrease. The height of $\pi^*D_f$ is $\sum_i(\deg f_i)h(x_i)+O(1)$. At the real place its local height is bounded because the relevant $x_i$ tend to infinity and the roots are finite. In a fixed continuous metric both logarithmic sections are bounded above on the compact real locus. Thus the real local height of $E$ is at least $\log^+|J|-O(1)$.

Outside finitely many primes use good integral models. Each boundary contact not counted by the $b,x,f_i(x_i)$ lies on a new component and contributes at least $\log p$ to the height of $E$. Other good finite contributions are nonnegative. At the finitely many remaining places the effective divisor heights are bounded below. The additional contacts therefore cancel from (V). Finally $n(b_1,\ldots,b_s)=o(H)$ by the small heights. This proves (3).

## 3. A stationary limit in order of size

Take a sequence as in Theorem 1 with $T\to\infty$. Choose $t$ uniformly on $[0,T]$ and put $H=e^t$. Place each ordinary prime at
$$
             u_p=\log\log p-t,\qquad h_p=e^{u_p}=(\log p)/H .
$$
The expected number of points in any interval of length $l$ is at most $Cl$. In particular
$$
                \mathbb E\sum_{u_p<-m}e^{u_p}\le Ce^{-m}
 \tag{4}
$$
for $m\ge0$.

Keep the prime order even if several limiting locations coincide. Use the following marks.

* Record the exponent at each ordinary prime. For each nonempty finite tuple of ordinary primes and each integer $j\ge1$, record the minimum log maximum absolute coefficient of a nonzero integer polynomial of degree at most $j$ vanishing on them, divided by the log of the largest prime in the tuple. This is between zero and one by a linear equation.
* For each ordinary prime $p$ define
$$
        P_p=\frac UD\prod_{\substack{r<p\\r\ \rm ordinary}} I_{a_r}(r)^{-1}
                 \prod_{r\ \rm exempt} B_r(p)^{-1},\qquad
       I_a(x)=(1+x+\cdots+x^a)/x^a .
$$
Use $B_r(p)=1$ for $r\ge p$, use $r/(r-1)$ for $r<p$ with $r^{a_r+1}\ge p$, and otherwise use $I_{a_r}(r)$. Record the same polynomial minima also for tuples including one such $P_p$, normalizing by the largest log of the indexing primes and using $[0,\infty]$ for these marks.

Take a subsequential stationary limit of the ordered configurations. More explicitly, use windows $[-m,m)$ for positive integers $m$. Counts are tight by the expectation bound. For fixed counts use ordered positions in the closed intervals and the compact metrizable product of the marks indexed by their positions in the ordering. Take a joint weak limit on all windows, including the tail sums in (4) for integer $m$, which are tight as well. The interval expectation bound passes to open intervals by lower semicontinuity. No prescribed location has a point almost surely, so restriction to smaller windows agrees. Translation invariance follows by shifting $t$ by a fixed amount, costing at most twice its absolute value divided by $T$ in total variation, since the marks are intrinsic to the indexing primes. In particular the expected counting measure is $\lambda\,du$ with $\lambda\le C$. The tail sums agree almost surely with the actual limiting sums by subtraction on finite windows and (4) as $m\to\infty$.

Almost every configuration can be realized by actual choices with data converging on each fixed window, $H\to\infty$, $(\log U+\log(2k))/H\to0$, and distances from $t$ to all scales of exempt primes and of their $(a_r+1)$st powers tending to infinity. Indeed these extra conditions hold in probability by the growth bound on $\log U$ and the bounded number of exempt scales. Approximate points in the support by successively shrinking neighborhoods. The exempt approximations are eventually the same throughout any fixed window. Their product has height $o(H)$ and approximates the exempt product to relative error $O_M(e^{-MH})$ for every fixed $M$.

An empty limiting configuration is impossible almost surely. On such a realization approximate $U/D$ using ordinary factors below location zero exactly, omitting those above, and the same rules for the exempt factors with threshold $e^H$. Its height is $o(H)$ by (4) and convergence of the recorded tails. Its relative error is $O_M(e^{-MH})$ for every fixed $M$, since the next ordinary location, if present, tends to infinity. Thus it equals $U/D$ by the rational denominator bound. Replacing a factor by $r/(r-1)$ strictly lowers its 2-adic valuation and omitting factors cannot increase it. Thus there are no replacements. Every original factor exceeds one, so there are no omissions either. All the exact powers would have total log size $o(H)$, impossible since $L\ge H$.

A nonempty stationary locally finite ordered configuration is almost surely unbounded in both directions, since a finite endpoint would have a translation invariant distribution of positive finite mass. For a point $i$ write $u_i$ for its location, $h_i=e^{u_i}$, $p_i$ for the realizing prime, $P_i=P_{p_i}$ and $a_i$ for its exponent. Let $i+1$ denote its successor in the retained order. The gap $g_i=u_{i+1}-u_i$ may be zero.

## 4. Independence and the initial rational factor

In a realization use the sequence field of Section 2. All finite-position labels and the $P_i$ have height $O(H)$ by (4), the exponent bound and the exempt approximations. Algebraic dependence of any of the marked tuples over $F$ means exactly that some fixed-degree mark is zero. To see this, clear the denominators of a relation over $F$. The degrees are fixed and the finitely many coefficients together have logarithmic size $o(H)$. Conversely at a zero mark take minimizing polynomials. Their coefficients belong to $F$, with a nonzero coefficient at some fixed position along the filter. Thus these ranks are intrinsic to the marked configuration.

Call $i$ free if $p_i$ is transcendental over the field generated over $F$ by **all** earlier labels. Otherwise call it dependent. A dependence uses just finitely many labels. Both classifications are measurable and translation invariant.

On each fixed finite segment the following recurrence holds in the sequence field,
$$
                   P_{i+1}=P_i/I_{a_i}(p_i).
 \tag{5}
$$
A free point could lose independence when we start at some $l\le i$ and adjoin $P_l$ to the preceding labels $p_l,\ldots,p_{i-1}$. This can occur at at most one free point in the entire configuration. Indeed such a loss persists for every earlier starting point by (5). Two losses would thus occur on a common finite segment. Every originally free point on the segment increases the rank in order before adjoining $P_l$, and adjoining one element can suppress at most one such increase. By stationarity the set of points with a loss is empty almost surely. Its expected count on each unit interval must be zero because its total count is bounded by one.

## 5. Charging the gaps and the completed factors

Work at a realization with the properties just proved. For each point $i$,
$$
                   -\log |P_{i+1}-1|=(h_{i+1}+o(1))H.
 \tag{6}
$$
Indeed the ratio up to the negligible exempt error is the product of the remaining ordinary abundancies beginning at $p_{i+1}$. Its excess above one is at least $1/p_{i+1}$ and at most $O(k/p_{i+1})$ since $\log(2k)=o(H)$.

Fix a large positive integer $m$. Use the finite segment $-m\le u_i\le0$ starting at $l$. Take an ordered transcendence basis greedily from $P_l$ followed by all labels in the segment, retaining a coordinate just when it increases the rank. All free points are retained. In the second tuple of Lemma 2 replace each retained prime $p_i$ by $P_{i+1}-1$, keeping the initial coordinate if present. These are algebraic over the basis field by (5). The matrix of logarithmic differentials is triangular. Indeed the coordinates skipped before $i$ are algebraic over the preceding part of the basis, hence contribute no current derivative. For a retained prime its diagonal entry is
$$
              -\frac{P_{i+1}}{P_{i+1}-1}
                         \frac{p_i I_{a_i}'(p_i)}{I_{a_i}(p_i)} .
$$
The last factor is $-1/p_i+O_A(1/p_i^2)$. Thus by (6) the log absolute determinant divided by $H$ tends to the sum of $h_{i+1}-h_i$ over retained primes. All contributions are nonnegative.

At a retained prime with $a_i h_i<1$, mark also $f_i(X)=1+\cdots+X^{a_i}$ in (3). This polynomial has simple roots. Its value divides $\sigma(N)$ and has log size below $H$ eventually. Each of its prime factors divides $U$ or is a prime divisor of $N$ of log size at most $H$. Exempt primes that small have combined log size $o(H)$. At the other coordinates take $f_i=1$. By the height bound on the initial coordinate,
$$
    \limsup \frac{n(P_l)}H\le \limsup\frac{2h(P_l)}H
                      \le 2(A+1)\sum_{u_i<-m} h_i .
$$
Apply (3), keep only the free points on the left, and let $m\to\infty$ using (4). This gives
$$
  \boxed{\displaystyle
    \sum_{\substack{u_i\le0\\i\ {\rm free}}} (h_{i+1}-h_i)
      +\sum_{\substack{a_i h_i<1\\i\ {\rm free}}}a_i h_i
          \le \sum_{u_i\le0}h_i .}
 \tag{7}
$$
The use of the same radical in (3) for the two terms is important.

There is also an elementary upper bound for the label $h_+$ just to the right of zero. Apply (6) with $i$ the last point at or below zero. The rational $P_{i+1}\ne1$ has denominator of log size at most
$$
            \log D+\sum_{p\ {\rm ordinary},\ \log p\le H}
                         \log S_{a_p}(p)+o(H)
$$
where $S_a(X)=1+\cdots+X^a$. Here $\log D\le\log U=o(H)$ and the total error in replacing $\log S_{a_p}(p)$ by $a_p\log p$ is at most $\log(U/D)=o(H)$. Consequently
$$
                         h_+\le A\sum_{u_i\le0}h_i .
 \tag{8}
$$

## 6. Counting the dependent points

Let $\nu$ be the expected point count on $[0,1)$ with marks consisting of the classification, exponent and forward gap $g$. Its total mass is $\lambda$. Let $\delta$ be its mass on dependent points. By stationarity the joint expected measure in location and these marks is $du\,d\nu$. This follows first on rectangles by translation invariance and then for nonnegative measurable integrands. The intervals from each point to the next partition the line up to endpoints, ignoring zero gaps. Counting the interval containing zero gives
$$
      \int g\,d\nu=1,\qquad
      \int(e^g-1)\,d\nu=\mathbb E h_+\le A\lambda .
 \tag{9}
$$
For the second identity integrate $e^{u+g}$ over $-g<u<0$ and use (8).

In (7) the expected right side is $\lambda$. For a free point the first term contributes $e^g-1$ after integration in location, and the second contributes exactly one since
$$
                     \int_{-\infty}^{-\log a} a e^u\,du=1 .
$$
Thus
$$
                    \int_{\rm free} (e^g-1)\,d\nu\le\delta .
 \tag{10}
$$
Since $g\le e^g-1$, (9) implies $\delta>0$. Jensen's inequality on the dependent points now gives
$$
                   1\le\delta\big(1+\log(1+AC/\delta)\big).
 \tag{11}
$$
In particular $\delta>1/(4\log(4+4AC))$. Indeed the right side increases with $\delta$. At $\delta=1/(4v)$ for $v=\log(4+4AC)>2$ we have $\log(1+4ACv)\le v+\log v$ and $1+v+\log v<4v$.

For an odd perfect number without exemptions each consecutive pair of prime labels satisfies $p_{i+1}\le 2p_i^A$. Otherwise the product $M$ of the exact powers at all labels through $p_i$ would have $\sigma(M)\mid 2M$ since all its prime factors besides 2 have opened. But $1<\sigma(M)/M<2$ by perfection and the strict proper subset. This excludes the divisibility. Thus $g\le\log A$ in the limit and (9)–(10) yield
$$
                      1\le \delta(1+\log A).
 \tag{12}
$$

## 7. Returning to finite integers

If either bound failed for every $d$, choose a violating sequence with $d\to\infty$. Test for a point in $[0,1)$ using any finite set of earlier labels from a fixed window. At a dependent point we may choose those earlier labels independent over $F$ by taking a transcendence basis of a finite set witnessing dependence. The prime at the point is transcendental over $F$ by the rational root bound, so at least one earlier label is needed. At some fixed degree $j$ the joint polynomial minimum is zero, whereas the minimum for the earlier labels alone is positive.

Consequently for some rational $0<c<1$ the joint log coefficient minimum divided by $\log q$ is strictly below $c/B$, and the earlier minimum **also divided by $\log q$** is strictly above $c$. The latter normalization is obtained from the recorded mark by multiplying by the exponential of a location difference. All earlier locations used differ from the current one by less than $\log d_0$ for some fixed $d_0$, which can also be taken larger than $1/c$, $j$ and the number of labels used.

For each fixed integer $d_0$ the existence of these strict tests within its bounds is an open condition in the ordered window data, using interior locations and the order of the indices, even for coincident limiting locations. Count qualifying points in $(0,1)$, taking the union of the tests, so each point counts at most once. By lower semicontinuity, truncating the count first if necessary, its limiting expectation is at most the lower limit of the expectations of the actual counts. Each actual witness contributes probability at most $1/T$ to being in that interval. For $d\ge d_0$ the actual counts are therefore bounded in expectation by the respective coefficient of $T$ in (1) or (2). Let $d_0$ increase. The union covers the dependent points almost surely, contradicting (11) or (12). This proves Theorem 1.

## 8. Limitations

Nothing in (7) forbids the dependent labels from repeatedly occurring. A prime equal to a polynomial in earlier primes is one way this can happen. The argument also does not cover a positive density of unbounded exponents or a sequence with $k/T\to\infty$. It proves neither finiteness nor nonexistence for the unrestricted problems.

The height input remains conditional in this note. We have not independently verified its cited proof. This is an AI-assisted draft without formal verification, peer review or a priority claim.
