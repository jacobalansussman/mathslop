# Separating divisor chains from large prime powers

**Jacob Sussman** · AI-assisted proof draft for review

We assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) throughout. Its [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is a hypothesis here. We combine it with logarithmic Kodaira dimension and the subadditivity theorem for affine varieties. [Transfers, Lemmas 3 and 6 and Theorem 7](Transfers.pdf) treated prime paths and a bound by the weight on small transitions using truncated Vojta. Here we allow composite divisors, obtain a necessary condition for reconvergence even from the same root, and count only small transitions of bounded multiplicity in the limiting estimate. The argument also works without the minimal exterior rank hypothesis of [Exterior](Exterior.md). We need neither algebraic independence of the successive divisors nor assumptions about the ratios of their log sizes.

## 1. The result

Let $H\to\infty$. Write $S_a(X)=1+X+\cdots+X^a$. Start with a prime power $Y=p^n$ with $n\to\infty$ and $\log Y\asymp H$. A chain consists of a fixed finite list of positive integers $x_i$ with $\log x_i\asymp H$ and
$$
             x_1\mid Y-1,\qquad
             x_{i+1}\mid S_{a_i}(x_i)\quad(1\le i<k),
$$
where the $a_i$ are fixed positive even integers, including $a_k$. When $p$ and all the $x_i$ are odd we also allow one of the $a_i$ to be odd, as justified in Section 6. Call $Y-1$ and all $S_{a_i}(x_i)$ its outputs. The empty list is allowed. Integers and primes here are sequences, and log sizes are natural logarithms.

**Theorem 1.** Assume (F).

1. For any output $A$ and any moving set of primes $P$ with $\sum_{\ell\in P}\log\ell=o(H)$,
$$
                   \sum_{\ell\in P}v_\ell(A)\log\ell=o(H).
 \tag{1}
$$
2. For two chains starting from powers of distinct primes, every pair of outputs, one from each chain, satisfies
$$
                         \log\gcd(A,A')=o(H).
 \tag{2}
$$

3. For two chains from the **same** root, truncate each at a chosen output. If the two outputs have a gcd of log size comparable to $H$, the fields of the two truncated chains have the same relative algebraic closure in the sequence field of Section 2. This includes the root in each field. The assertion holds along any filter where the indicated lower bound holds.

In an odd perfect number take $H=\log N$ and $Y=p^{a_p+1}$ from a growing exponent with $a_p\log p\asymp H$. Every prime factor of $\sigma(p^{a_p})$ divides $Y-1$. Follow any fixed number of steps through distinct prime factors of log size comparable to $H$. Their exponents are bounded, and we can pass to subsequences to fix them. The outputs along these paths cannot supply a positive fraction of $H$ to any set of primes of negligible log radical. Also, paths from different such starting powers cannot meet in a prime of log size comparable to $H$. These conclusions concern the actual divisibilities. They do not require that the chosen primes contain one another's entire divisor sums.

## 2. Logarithmic forms and the frame inequality

As in [Jets](Jets.md), work in the field of rational sequences of height $O(H)$ along a nonprincipal ultrafilter. Write $F$ for the subfield of log height $o(H)$, relatively algebraically closed by the rational root bound. Put $d(z)=\log\operatorname{den}(z)$ and $d(0)=0$. We will prove the estimates on every such filter, which suffices by passage to subsequences. The field is ordered by the usual ordering along the filter.

For a finite tuple take its affine locus over $F$, the integral affine variety whose defining ideal is all its polynomial relations. Its function field is the field of the tuple over $F$. The locus is geometrically integral by relative algebraic closure and characteristic zero. For an affine variety $V$ write $\bar\kappa(V)$ for the logarithmic Kodaira dimension of a proper smooth resolution $X\to V$, computed on a smooth projective compactification $\bar X$ with reduced simple normal crossings boundary $D=\bar X\setminus X$. Exceptional divisors above affine points stay in $X$.

**Lemma 2.** If the union of the denominator supports of the tuple has log radical $o(H)$, then $\bar\kappa(V)\le0$.

**Proof.** Take two nonzero sections $s_i=c_i\eta^m$ of $m(K_{\bar X}+D)$ over $F$, where $\eta$ is a rational top form. We show $c_1/c_0\in F$. This bounds the dimension of every such section space by one, also after scalar extension by flat base change.

On finitely many adapted charts use rational functions $u_j$ such that $\omega=\bigwedge_j d\log u_j$ is a local frame of $K_{\bar X}+D$. Use local equations for boundary components through the point, and ordinary smooth parameters shifted by constants to be units for the rest. On the interior we also take a finite cover by charts with all $u_j$ units. On each chart $s_i=g_i\omega^m$ with $g_i$ regular. We record how to select charts so that
$$
 \sum_v\log^+\max_i |g_i|_v=o(H)
$$
and the finite primes with some selected $u_j$ a nonunit have log radical $o(H)$. Here and below all functions are evaluated at the sequence points, using the generic lift, so any fixed finite number of nonzero functions are defined and nonzero along the filter.

* Away from primes of total log radical $o(H)$ the tuple is integral and the proper resolution, its charts, regular functions and specified units can all be used over $\mathbb Z_\ell$. Indeed spread the finite data over a finitely generated coefficient ring in $F$, localizing finitely often to preserve the proper morphism, cover and identities. All ring generators, including required inverses, are integral away from primes of total log radical $o(H)$. Evaluation respects a finite generating set of relations. By properness the lifted point extends over $\mathbb Z_\ell$ and a chart containing its reduction has $u_j$ units and $g_i$ integral.
* At the remaining places, including infinity, refine the adapted projective cover by finitely many homogeneous principal opens $P_j\ne0$ of equal degree. Normalize the projective coordinates to maximum local absolute value one. Identities $X_k^M=\sum_j B_{kj}P_j$ modulo the projective ideal, from the homogeneous Nullstellensatz, give $\max_j |P_j|_v\ge\exp(-e_v)$ for nonnegative $e_v$ with $\sum_v e_v=o(H)$. Indeed all polynomial coefficients have height $o(H)$ and the archimedean term count is fixed. On a maximizing chart each $g_i$ is a homogeneous numerator divided by a fixed power of $P_j$. This proves the claimed error bound. The truncation charges there have negligible total regardless of the selected frame.

Descend the data to a finitely generated subfield of $F$ over $\mathbb Q$, appending a transcendence basis $b$ of that subfield to each frame as in [Jets, Lemma 2](Jets.md). Normalize the derivation basis by $\bigwedge d\log b\wedge\eta$ so that the determinant in (F) is $J=\omega/\eta$. The extra truncation charges are negligible. Since $c_i=g_iJ^m$, summing the log of the local maximum for the $c_i$ gives by (F)
$$
                    h(c_1/c_0)\le m\sum_v\log |J(v)|_v+o(H)\le o(H).
$$
This proves the lemma. $\square$

## 3. Adding a divisor

Start with a point over $F$. We build an affine locus by either adjoining a positive integer and its inverse, with the integer of negligible log radical, or adjoining positive integers $q,r$ with $qr=C$ for a nonzero regular function $C$ on the previous locus. Take the actual locus, allowing additional relations. All sizes are $O(H)$ on the log scale. The second operation includes a step of a chain with the cofactor retained. In both operations call the first new coordinate $q$. The new field is generated over the previous one by $q$ alone.

Each stage has a nonzero logarithmic top form $\eta$. Take the wedge of $d\log q$ over the steps at which $q$ is transcendental over the earlier field, in order. Here is a verification on resolutions. Start with 1. Resolve the new locus compatibly with a resolution of the old one, using the dominating component of the fiber product and resolving further. The resulting map to the new locus remains proper birational. Pull back the earlier form $\eta_0$ in algebraic steps and use $\eta_0\wedge d\log q$ in transcendental steps. These are nonzero by separability. At an interior prime divisor with $q=0$, the image is contained in the proper closed set $C=0$ of the previous locus $B$. Thus the restriction of the earlier top form to that divisor vanishes, because the inverse image of $C=0$ on the earlier resolution has dimension strictly less than $\dim B$. Equivalently the possible simple pole in the wedge has zero residue. An inverted coordinate has no such divisor. At infinity these wedges of logarithmic differentials of rational functions have at most logarithmic poles, as seen at the generic points of boundary divisors. The argument proves regularity as sections of the log canonical bundle on a smooth compactification with simple normal crossings boundary. Consequently every stage has $\bar\kappa=0$ by Lemma 2.

We need two facts concerning a transcendental step $q$ with possibly further **algebraic** steps appended. Write $B$ for the locus just before $q$, $V$ for the final locus, and $E=F(B)$. Put $D_q=q\partial/\partial q$ killing $E$ and extend uniquely to the finite extension $F(V)/E(q)$.

**Lemma 3.** For $z\in F(V)$,
$$
                        d(D_qz)\le 2d(z)+o(H).
 \tag{3}
$$
For $z,D_qz\ne0$ and any set $P$ of primes of negligible log radical, or the primes of positive valuation of a fixed nonzero regular function $g$ on $B$,
$$
                \sum_{\ell\in P}\log^+|D_qz/z|_\ell=o(H).
 \tag{4}
$$

**Proof.** Use the chart selection in Lemma 2 on $V$ with the logarithmic form $\eta=\eta_0\wedge d\log q$, applying it to this single section. The selected determinants have $\log|J|_v$ bounded below by minus an error summing to $o(H)$, and the charges are negligible. The same is true on $B$ relative to $\eta_0$. At any chosen finite places we may instead use the selected base coordinates followed by $z$. For $D_qz\ne0$ their determinant relative to $\eta$ is the base determinant times $D_qz/z$, by wedging differentials. Use common small coefficients and the same appended small basis throughout.

Choose these replacements exactly where $|D_qz|_\ell>1$. At a zero of $z$ the gain from dividing by $z$ pays the extra charge $\log\ell$. At a pole the charge is at most $\log|z|_\ell$. Thus (F) gives (3), the zero derivative case being immediate. For (4) choose replacements on $P$ wherever $|D_qz/z|_\ell>1$. For the first type of set every extra charge there is negligible in total.

For the second type, refine the proper base resolution to make the zero divisor of $g$ have simple normal crossings support on the interior. Pullback keeps $\eta_0$ regular there. Outside primes of negligible log radical the lift over $\mathbb Z_\ell$ exists as before, and positive valuation of $g$ puts its reduction on this divisor. Use finitely many smooth charts with equations for the components among the parameters, spreading also the local factorization of $g$ into a unit and powers of these equations. At least one such parameter $u$ vanishes at the reduction. Keep it and translate the other parameters to units, using shifts by 0 or 1. The coefficient of $\eta_0$ in the ordinary smooth frame is integral there. Changing to logarithmic differentials therefore gives a base determinant with log absolute value at least $\log\ell$ from the factor $1/u$. This already covers the single truncation charge, even if $z$ is also a nonunit. Use this frame followed by $z$ just where $|D_qz/z|_\ell>1$, with the baseline elsewhere. The exceptional primes are covered by the first case. This proves (4). $\square$

**Lemma 4.** After extending the constants of the geometric generic fiber to $\overline E$ and choosing a component, every regular coordinate on $V$ becomes a Laurent polynomial in a parameter $t$ with $q=c t^b$, $c\in\overline E^\times$, $b\ge1$. Each individual term of such a Laurent polynomial belongs to the original sequence field. If the coordinate has $d(z)=o(H)$, so does each term.

**Proof.** Apply the subadditivity theorem for an affine source to $V\to B$, using [Fujino, Corollary 1.6](https://www.math.kyoto-u.ac.jp/~fujino/subadd8.pdf#page=3), with the [corrigendum](https://arxiv.org/pdf/1904.11639#page=1) which preserves this corollary. We use it only in relative dimension one. The logarithmic Kodaira dimensions of both source and base are zero, so the smooth model of the geometric generic fiber component has logarithmic Kodaira dimension at most zero. For clarity, descend the finite geometric data to a finitely generated field of characteristic zero and embed that field in $\mathbb C$. Log plurigenera on proper smooth models with normal crossings boundary are invariant under this extension. On the curve fibers, the genus and number of points removed from the smooth completion agree with those of a sufficiently general fiber component. This follows by spreading the normalized completed generic curve and its finite reduced boundary out over a dense open, after a finite base change to select the component and split the boundary. The normalization of the affine curve retains the points above its affine singularities.

The coordinate $q$ is a nonconstant unit on this curve, since either its inverse is present or $qr=C$ with $C\in E^\times$. The completion therefore has at least two punctures, a zero and a pole. The log canonical degree $2g-2+s$ for genus $g$ and $s$ punctures must be nonpositive. Thus $g=0$ and $s=2$. The open curve is $\mathbb G_m$ over $\overline E$. Its regular functions are Laurent polynomials, and its unit $q$ has the indicated form after possibly inverting $t$.

In this embedding $D_q$ acts on the term of exponent $j$ by multiplication by $j/b$. A rational polynomial in $D_q$ isolates each term by interpolation on the finitely many exponents. This proves that each term belongs to the original field, and iteration of (3) proves the denominator assertion. $\square$

## 4. The last transcendental step

Suppose $U,V$ are coordinates with negligible log denominators, and $UV$ is a Laurent polynomial whose lowest term is a nonzero member of $F$. The lowest terms of $U,V$ multiply to this element. By Lemma 4 each has negligible log denominator, so each has negligible height. Indeed the log numerator of either is bounded by the log numerator of the product plus the other log denominator. Both terms are in $F^\times$ and therefore both have exponent zero, since $D_q$ kills $F$. Thus $U,V$ are ordinary polynomials in $t$ with nonzero constant terms in $F$.

Build a chain in order, adjoining $Y,Y^{-1}$ first and retaining every cofactor. One may start over an already constructed locus. Suppose at least one step in this chain, including the possible step $Y$, is transcendental. Choose the last such step $q$. Its own output is a polynomial in $t$ with nonzero constant in $F$, namely $-1$ for $Y-1$ or 1 for $S_a(q)$. Apply the preceding paragraph to the next chosen divisor and cofactor. The next divisor has positive normalized log size, so it is a nonconstant polynomial in $t$. Its output also has nonzero constant in $F$ because
$$
                         S_a(c)>0\qquad(c\in F,\ a>0\text{ even})
$$
in the ordered field, by the geometric series formula. This argument repeats through the end of the chain.

It follows that every chosen divisor from $q$ onwards is nonconstant along the geometric generic fiber, including the final chosen divisor if there is one. The last output $A$ has a nonzero constant term in $F$. Apply a polynomial in $D_q$ to $A$ to project onto that term as in Lemma 4. By (4), at the primes of $P$ applying $D_q$ can decrease valuations by only $o(H)$ in total log weight. The same holds for a fixed rational polynomial in $D_q$ with nonzero result, by iteration and the ultrametric inequality, ignoring zero intermediate summands. The constant term has height $o(H)$, proving (1) for $A$. In the second case of (4), exactly the same proof bounds the entire valuation of $A$ on the primes dividing $g$, even if their log radical is large. Starting over a point, $Y$ is transcendental because it has positive normalized height. Truncate the chain at any output to obtain (1) for all of them.

## 5. Separating the roots

First take a chain over a point with root $Y=p^n$. Let $E_1$ be the field of its entire tuple, including the cofactors. For every $f\in E_1^\times$ and set $P$ of negligible log radical avoiding $p$, we claim
$$
                    \sum_{\ell\in P}|v_\ell(f)|\log\ell=o(H).
 \tag{5}
$$
Prove this by induction through the steps. The assertion holds over $F$. At a transcendental step $q$, the log valuation mass of $q$ on $P$ is negligible, since either $q=Y$ or $q$ divides an earlier output and (1) applies. In a nonzero polynomial in $q$ over the earlier field each individual term satisfies (5) by induction. The negative valuations of the sum are bounded by the ultrametric inequality. For the positive valuations project onto one term using $D_q$ and (4) at this stage. This proves (5) for polynomials and hence for quotients. At an algebraic step use a polynomial equation for $f$ over the earlier field. At every finite prime the minimum term valuation occurs at least twice. Thus $|v_\ell(f)|$ is bounded by the sum of the absolute valuations of the nonzero coefficients. This proves (5).

Suppose that (2) fails. On a suitable filter the common divisor $z=\gcd(A,A')$ has $\log z\asymp H$. Truncate both chains at the indicated outputs and append $z$ as a final chosen divisor of each, with its respective cofactor. No primality condition on $z$ is needed. Construct the first enlarged chain and then the second, taking the joint locus. Here $E_1$ refers to the enlarged first chain, including $z$ and its cofactor. Its second root $Y'=(p')^{n'}$ must be transcendental over $E_1$. Otherwise (5) extends to $Y'$ by the algebraic step just proved, which contradicts $\log Y'\asymp H$ on $P=\{p'\}$.

There is therefore a last transcendental step in the second enlarged chain. Section 4 makes its final chosen divisor $z$ nonconstant along the corresponding geometric generic fiber. Yet $z$ already belongs to the first chain, hence to the base of this fiber. This contradiction proves (2).

For the same root, first construct one truncated chain, without appending the gcd. Add the second truncated chain. If any step is transcendental over its predecessors, apply Section 4 to the last such step with $g$ the terminal output of the first chain. It is a nonzero regular function on the earlier locus. The second case of (4) makes the log gcd negligible. Thus a substantial common divisor implies the entire second chain is algebraic over the first. Interchanging them proves assertion 3. $\square$

In fact one may take any fixed number of chains rooted at powers of distinct primes, and select one divisor of log size comparable to $H$ from an output of each. Those divisors are algebraically independent over $F$. Append each selected divisor at the end of its truncated chain and build the enlarged chains in order. The argument of (5) applies with all previously used root primes excluded. Each new root is transcendental over the preceding chains, and the last chosen divisor is nonconstant along the last geometric generic fiber. In particular it is transcendental over the preceding chains.

## 6. The odd exponent

Assume $p$ and the $x_i$ are odd and at most one $a_i$ is odd. We need to check just one point in Section 4. If the odd exponent occurs after the last transcendental step $q$, the corresponding input polynomial must not have constant term $-1$. This is the only possible real zero of $S_a$ for odd $a$. When the odd exponent occurs at $q$ itself, its output already has constant 1. An appended common divisor in Section 5 need have no output, so no parity requirement is imposed on it.

In Lemma 4 change the parameter over the algebraic closure so $q=t^b$, taking the positive $b$th root in a real closure of the ordered sequence field. Choose the geometric generic fiber component compatible with the actual embedding of $F(V)$ into an algebraic closure of the sequence field. Rescale the parameter by a root of $c$ and then by a root of unity to choose this positive root. The parameter differs from the old one by a constant factor. Every Laurent term of each coordinate lies in the ordered sequence field by projection, so dividing it by the corresponding power of the new parameter gives real coefficients. If the input in question divides an earlier even-exponent output $S_e(P(t))$, that output is strictly positive on the whole real closed field. Its factors have no real zeros and hence constant sign. The input is positive at the actual positive parameter, so its constant is positive as well.

The only remaining case is $q=Y$ with odd exponent at $x_1$. If the input polynomial has constant $-1$, its value at the actual positive parameter is positive, so it has a positive root. It divides $t^b-1$, hence that root is 1. It is a product
$$
                     -\prod_{\zeta\in J}(1-\zeta t),
                   \qquad \zeta^b=1,\quad 1\in J .
$$
This identity holds at the sequence points with $t=p^{n/b}>0$ and $x_1$ an odd integer, by interpreting the real algebraic coefficients in the ultraproduct of the reals. There are only finitely many such real polynomials, with constant algebraic coefficients. At any such specialization let $g=\gcd(n,b)$ and $e=b/g$. The minimal polynomial of $t$ over the rationals is $X^e-p^{n/g}$ by the valuation argument of [Subproducts, Section 3](Subproducts.md). Since $p$ is odd, the ring $\mathbb Z[t]$ has a homomorphism to $\mathbb F_2$ sending $t$ to 1. Extend its kernel to a prime in the integral extension adjoining the roots of unity. The product is zero modulo that prime because it includes $1-t$. This would make $x_1$ even, a contradiction.

Thus the propagation and separation arguments hold also in this case.

## 7. A constraint on the entire distribution of exponents

Let $N$ run through a hypothetical sequence of odd perfect numbers tending to infinity. The following also works for odd harmonic numbers with $\tau(N)\equiv2\bmod4$. Write $L=\log N$, $a_p=v_p(N)$, $W_p=a_p\log p$, $A_p=S_{a_p}(p)$, and
$$
 \pi_p=W_p/L,\qquad
 P_{pq}=\frac{v_q(A_p)\log q}{\log A_p}\quad(p\mid N,\ q\text{ any prime}).
$$
Thus the transitions choose a target **prime**, including all its copies together. For $\delta>0$ put
$$
                d_{\delta,K}(N)=\sum_{p\mid N}\pi_p
                     \sum_{\substack{q:\,0<P_{pq}<\delta\\v_q(A_p)\le K}}P_{pq}.
$$

**Theorem 5.** Assume (F). Along every such sequence,
$$
 \boxed{\displaystyle
 \lim_{M\to\infty}\limsup_{N\to\infty}
            \sum_{p:\,a_p\ge M}\pi_p
 \ \le\
 \lim_{K\to\infty}\lim_{\delta\downarrow0}\limsup_{N\to\infty} d_{\delta,K}(N).}
 \tag{6}
$$
In particular, if a bounded number of target primes per row capture arbitrarily nearly all the outgoing weight on average, with the bound allowed to depend on the accuracy, then arbitrarily nearly all the weight of $N$ is in bounded exponents. Conversely a positive limiting weight in exponents escaping every fixed bound requires at least that much weight on transitions of arbitrarily small individual probability. For each desired accuracy a **single** bound on the number of copies works as the probability threshold decreases to zero. This is the refinement of [Transfers, Theorem 7](Transfers.pdf).

**Proof.** Both families have exactly one odd exponent. For the harmonic case write $\sigma(N)/N=U/D$ in lowest terms. The defining integrality of $N\tau(N)/\sigma(N)$ gives $U\mid\tau(N)$, so $\log D\le\log U\le\log\tau(N)=o(L)$ as in [Jets, Section 1](Jets.md). For perfect numbers $U=2,D=1$. A random walk started from $\pi$ and using $P$ stays within $o(1)$ in total variation of $\pi$ for each fixed number of steps. Indeed the source weights $\log A_p/\log\sigma(N)$ differ from $\pi$ by $o(1)$ in total variation since $\log A_p\ge W_p$ and the sums differ by $o(L)$. Their targets are weighted by the log prime powers of $\sigma(N)$, differing from those of $N$ by total unnormalized variation at most $\log U+\log D$. Make outside primes absorbing. The assertion follows by contraction.

Fix a length bound $h$, an intermediate exponent bound $b$ and a probability threshold $\delta>0$. Consider paths of one through $h$ transitions, all at least $\delta$, between primes dividing $N$, with every intermediate exponent at most $b$. For all sufficiently large starting exponents the following hold uniformly.

* For starting prime $p$ and ending prime $q$,
$$
                          c W_p\le \log q\le C W_p
 \tag{7}
$$
for some $c,C>0$ depending only on $h,b,\delta$.
* For each given $q$, at most one such starting prime with sufficiently large exponent can reach it.

To see (7), argue along any countersequence with starting exponent tending to infinity. Erase repeated intermediate loops so at most one intermediate exponent is odd, and pass to fixed length and fixed intermediate exponents. The starting prime cannot occur internally. Work at scale $H=W_p$, using $Y=p^{a_p+1}$. The first target has log size $O(H)$ and cannot have log size $o(H)$ by (1), since its copies account for at least $\delta\log A_p$. Pass to limits of the finitely many normalized sizes. Now repeat (1) at each successive output to obtain the same comparability for every next target. This proves (7). If distinct starting primes of growing exponents could reach the same $q$, both scales would be comparable to $\log q$. Apply (2) to the last outputs, both divisible by $q$. This proves uniqueness by contradiction.

For $M$ above the uniform threshold and $b$, the probability starting from $\pi$ of such a path of a prescribed length, with both endpoint exponents at least $M$, is at most
$$
        \sum_{q:\,a_q\ge M}\frac{\log q}{cL}\le\frac1{cM}.
 \tag{8}
$$
Indeed for a fixed target all these paths together have probability at most the mass of its unique possible start. The same estimate holds with an extra $o(1)$ for starts at any of the first $h$ times.

Pass to a subsequence on which the tail masses $t_m(N)=\sum_{a_p\ge m}\pi_p$ have limits $t_m$ for all integers $m$, and $\lim_{m\to\infty}t_m$ equals the left side of (6). This is possible by first choosing increasing indices with $t_j(N_j)$ at least the left side minus $1/j$ and then taking a diagonal subsequence. Write $t=\lim_m t_m$.

We also control the first transition below $\delta$ after a visit to a high exponent. For every $\epsilon>0$ there exist $K$ and $M_0$ depending on $\epsilon,h,b,\delta$ such that the following holds. Start at any exponent at least $M_0$, take up to $h-1$ transitions of probability at least $\delta$ to vertices of exponents at most $b$, and denote the current vertex by $r$. Allow zero transitions. Then
$$
                      \sum_{q:\,v_q(A_r)>K}P_{rq}\le\epsilon.
 \tag{9}
$$
Otherwise take counterexamples with both $K$ and the starting exponent tending to infinity. As in (7), erase loops and use the starting weight as scale $H$. For a nonempty prefix, the terminal output has log size comparable to $H$ and satisfies (1). For the empty prefix $A_r$ divides $Y-1$ and the same bound applies. The indicated primes have total log size at most $\log A_r/K=o(H)$. Thus (1) contradicts the counterexamples.

Fix $h$ and take a further weak limit of the path laws of exponents $a_i$ at the $h+1$ positions and transition probabilities $f_i$ and multiplicities $m_i$ on the $h$ steps. Here $f_i=P_{pq}$ and $m_i=v_q(A_p)$ for the traversed edge $p\to q$. Use the compact space $[0,1]$ for probabilities and the nonnegative integers compactified by $\infty$ for counts. Use exponent zero and absorbing transitions of probability and multiplicity one outside $N$. Each limiting position has probability $t$ of exponent $\infty$, by approximate stationarity at each finite cutoff and then continuity from above.

In this limit there is almost surely an edge with $f_i=0$ in every gap between consecutive visits to exponent $\infty$. Indeed otherwise for some integer $b$ all intermediate exponents would be at most $b$ and for some rational $\delta>0$ all intervening probabilities strictly above $\delta$. With endpoints restricted to exponents at least $M$, this is an open event. Its limiting probability is at most $1/(cM)$ by the open-set inequality for weak convergence and (8). Let $M$ grow and take the countable union over $b,\delta$ and pairs of positions.

The first edge with $f_i=0$ in each such gap has $m_i<\infty$ almost surely. For any fixed positions, $b,\delta$, bound the preceding prefix as above, starting with exponent at least $M_0$. The probability that the next edge has multiplicity greater than $K$ is at most $\epsilon$ jointly with this prefix event, by (9) and the Markov property before passing to the limit. These strict probability and integer cutoff conditions again define an open event. Thus in the limit a start at $\infty$ followed by this prefix and a next multiplicity $\infty$ has probability at most every $\epsilon>0$. Take the countable union as before. The outside state has zero limiting mass.

Consecutive gaps use distinct edges. At each time the limiting probability of $f_i=0,m_i\le K$ is bounded by $\limsup_N d_{\delta,K}(N)$ for every $\delta>0$, using the open event $f_i<\delta,m_i\le K$ and near stationarity. Here the limsup may use the original sequence. First send $\delta$ down to zero and then $K$ to infinity. Write $d_*$ for the resulting right side of (6). Taking expectations of the visit count now gives
$$
                           (h+1)t\le 1+h d_* .
$$
Letting $h$ grow proves (6). The stated consequence follows since any fixed $B$ chosen targets contribute at most $B\delta$ to the low-probability part of a row. $\square$

## 8. Limits of the argument

The geometry controls finite chains at comparable log sizes. The passage to (6) allows arbitrary numbers of primes, exponents and incoming degrees. It does not exclude a large total weight on transitions individually too small for the fixed-chain theorem. It also allows the regime in which nearly all weight is in bounded exponents. Neither odd perfect nonexistence nor the restricted Ore conjecture follows from this estimate. This conditional draft has not been peer reviewed or formally verified.
