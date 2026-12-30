# A rank bound from counting all exponents at once

**Jacob Sussman** · AI-assisted proof draft for review

An ordinary prime power in an odd perfect number has a divisor sum supported on the other primes of that number. Allow one arbitrary prime factor and all its copies to be removed from each such sum. We show that low rank in the remaining valuations forces many of the prime labels or exponents to be large. This holds without a height conjecture. The principal input is point counting in definable families.

## 1. Results

For a hypothetical odd perfect $N$ put $k=\omega(N)$, $P=\max_{p\mid N}p$ over primes, $a_p=v_p(N)$, $n_p=a_p+1$, and $S_a(t)=1+t+\cdots+t^a$. Exactly one exponent is odd, since $\prod_p S_{a_p}(p)=2N$ has valuation one at 2. Call its prime the Euler prime and the rest ordinary.

For each ordinary $p$, either omit no factor or choose one prime $y_p\mid S_{a_p}(p)$ and omit it with its full multiplicity $m_p$. Write
$$
 S_{a_p}(p)=R_p y_p^{m_p},\qquad
 B_{pq}=v_q(R_p),\qquad r=\operatorname{rank}_{\mathbb Q}B.
$$
The omitted factor is interpreted as 1 when absent. Columns range over all prime divisors of $N$, including the Euler prime. All prime factors of an ordinary divisor sum belong to this set. The assertions are uniform over the omissions.

**Theorem 1.** For each fixed $\gamma>0$, for sufficiently large $P$,
$$
                \boxed{k\ge P^\gamma\ \Longrightarrow\
                         r\gg_\gamma\log P.}                    \tag{1}
$$
In particular, if $r=o(\log k)$ on a sequence with $k\to\infty$, the largest prime exceeds every fixed power of $k$ eventually. This complements [WeightedRank](WeightedRank.md) in the case of small total exponents.

**Theorem 2.** Even with no relation between $P$ and $k$, suppose $r=o(\log k)$ and $k\to\infty$. For any fixed $C\ge1$ and $0<\delta<1$,
$$
 \boxed{\#\{p\mid N:\ p>k^C\ \text{or}\ n_p>k^{1-\delta}\}
                         \ge k^{1-o(1)}.}                       \tag{2}
$$
Here and throughout the counts range over primes. In particular if $\Omega(N)=\sum_p a_p\le k^{2-\epsilon}$ for fixed $0<\epsilon<1$, then $\#\{p\mid N:p>k^C\}\ge k^{1-o(1)}$ for every fixed $C$. Indeed take $\delta=\epsilon/2$ and use $\sum_p n_p=\Omega(N)+k$. The exponent $1-o(1)$ does not assert a positive fraction.

The starting rank question comes from [Escape, Theorem 10](Escape.pdf). [Residual](Residual.md) gives a different conclusion under a logarithmic frame hypothesis, including triangular minors under further erasures. Here the result is for actual valuations and rational rank.

## 2. Counting starts with a common residual

We detail a use of [Pila, *Modular Ax-Lindemann-Weierstrass with derivatives*, Definition 4.1 and Theorem 4.2](https://people.maths.ox.ac.uk/pila/ModularALW.pdf#page=7). For a fixed definable family in the real exponential field and any $\epsilon>0$, the rational points of coordinate heights at most $T$ in a fiber are covered by $O_\epsilon(T^\epsilon)$ blocks in that fiber. The constants and a bound on the degrees of their semialgebraic containers are uniform in the parameters. Each block is connected and regular inside a regular semialgebraic set of the same dimension. It is locally open there by invariance of domain. One can therefore test local constancy on real algebraic arcs, using semialgebraic paths split into finitely many Nash arcs in a small connected semialgebraic neighborhood.

Use the family with real parameter $R>0$,
$$
 x,y>1,\qquad n>2,\quad m>0,\qquad
                x^n-R(x-1)y^m=1.                                \tag{3}
$$
These conditions are definable since real powers on positive bases use $\exp$ and $\log$. We will also use the family with both $R,y$ fixed as parameters.

**Arc calculation.** On an algebraic arc in (3), $n$ and $m$ are constant. To see this, work near a regular point and take a smooth projective complex model of the algebraic curve carrying the arc. The coordinates are meromorphic there. Start with the logarithms real on the arc. Continue the identity along paths that avoid zeros and poles of the bases and poles of the exponents.

If $x$ varies, loop around a zero of $x$, along a path from and back to the starting point. Let $b\ne0,c$ be the orders of $x,y$ there. With
$$
 F=x^n,\qquad G=R(x-1)y^m,\qquad
 u=\exp(2\pi i b n),\quad v=\exp(2\pi i c m),
$$
the identities of germs after zero, one and two circuits are $Fu^j-Gv^j=1$ for $j=0,1,2$. Subtracting gives $F(u-1)=G(v-1)$ and $Fu(u-1)=Gv(v-1)$. If the first common value were nonzero we would have $u=v$, forcing $u=v=1$ by $F-G=1$. Thus in all cases $u=v=1$, and $n$ is constant rational. Looping around a zero of a varying $y$ likewise makes $m$ constant rational.

When just one base varies, its power is now algebraic. Hence the other power is algebraic too. The exponential of a nonconstant algebraic function cannot be algebraic, since on a compact model the function has a pole and the exponential has an essential singularity there, even after finite pullback. The constant base has nonzero real logarithm, so its exponent is constant as well. If both bases are fixed, differentiate in a local algebraic coordinate. We obtain $\alpha F-\beta G=0$ with $\alpha=n'\log x$ and $\beta=m'\log y$ algebraic. If $\alpha\ne\beta$ as germs this makes $F,G$ algebraic, forcing constant exponents. If $\alpha=\beta$, both derivatives vanish by $F-G=1$. This proves the calculation.

Consequently $n,m$ are constant on each block. For a positive-dimensional block with an integer point, the remaining coordinates lie on the plane curve
$$
                 S_{n-1}(X)-RY^m=0.                             \tag{4}
$$
It is absolutely irreducible by Eisenstein in $Y$ at any simple complex root of $S_{n-1}$. The block has dimension one and contains an arc Zariski dense in this curve. Its degree $\max(n-1,m)$ is bounded in terms of the block degree bound. Indeed the semialgebraic container in the fixed exponent plane contains that arc and has dimension at most one. A nonzero polynomial of bounded degree vanishes on a subarc, by restricting its defining sign conditions to the plane and dropping identically zero polynomials. Such a polynomial is divisible by (4). Equivalently one can bound the degree using the one-dimensional Zariski closure of the container.

In what follows $K\to\infty$ is a size parameter and $A$ is any fixed positive constant. Thus for $x,y,n,m$ positive integers at most $K^A$ satisfying (3), all points with $\max(n-1,m)>D_{\epsilon,A}$ number $O_{\epsilon,A}(K^\epsilon)$, uniformly in $R$. Apply the block theorem with $T=K^{\max(A,1)}$ and exponent $\epsilon/\max(A,1)$. Only point blocks contribute. When **$y$ is fixed as a parameter of any size**, the bound $K^{o(1)}$ holds for all the integer triples $x,n,m\le K^A$, since there is no positive-dimensional block at all. With $n,m,y$ fixed, $x$ cannot vary in (3).

### Bounded degrees

Take $R$ a positive odd integer. For fixed integers $a=n-1\ge2$ and $m\ge2$, we claim that the number of starts $2\le x\le K^A$ with $S_a(x)=R y^m$ for integer $y>1$ is $K^{o(1)}$, uniformly in $R$.

We may assume $R\le 2K^{Aa}$. Thus $\omega(R)=O_{a,A}(\log K/\log\log K)$ by the factorial lower bound for a product of distinct primes. In the fixed field $L=\mathbb Q(\zeta)$ for a primitive $(a+1)$st root of unity, consider $x-\zeta$ and $x-\zeta^{-1}$. Outside primes over $R(a+1)$ the linear factors of $S_a(x)$ are pairwise coprime locally by separability of $X^{a+1}-1$. Each of the two elements therefore has valuations divisible by $m$ there.

The two classes in $L^\times/L^{\times m}$ have at most $\exp(O_{a,m}(1+\omega(R)))$ possibilities. Record exceptional valuations modulo $m$. For elements with the same record the quotient generates an ideal that is an $m$th power of a fractional ideal. Its ideal root has class in the finite $m$-torsion of the class group. Equal root classes leave only a unit modulo $m$th powers, a finite choice by the unit theorem.

For each pair of classes, adjoin $m$th roots of fixed representatives. In this common field $F$ of bounded degree $d$ we can take
$$
 U^m=x-\zeta,\qquad V^m=x-\zeta^{-1},\qquad W=U-V.
$$
These are algebraic integers. Since $W$ divides $\zeta^{-1}-\zeta\ne0$, its absolute norm is between 1 and $2^d$. At each embedding its modulus is $O(K^A)$ and hence also bounded below by a constant times $K^{-A(d-1)}$. Group the values by moduli in geometric intervals of ratio $1.1$ and arguments in intervals of width at most $0.1$ radians at every embedding. If distinct $W,W'$ were in the same group, each $|\sigma(W-W')|$ would be strictly less than $|\sigma(W)|/2$. This gives a nonzero algebraic integer of absolute norm below one. Thus there are $O_{a,m,A}((1+\log K)^d)$ values per class pair. Each gives at most $m-1$ choices for $V$ by $(V+W)^m-V^m=\zeta^{-1}-\zeta$, proving the claim.

For fixed $a\ge2$ and $m=1$, count only starts with $y\le x K^\eta$, for fixed $\eta>0$. Then $x^2\le S_a(x)\le R xK^\eta$, so $x\le RK^\eta$. Also $x^{a+1}\equiv1\bmod R$. By cyclicity at odd prime powers this leaves at most $(a+1)^{\omega(R)}$ residue classes, hence $K^{\eta+o(1)}$ starts. For no omission, put $y=2,m=1$ in (3) and take the parameter $R/2$ to count $S_a(x)=R$ by the fixed-target argument.

We have proved the following uniform bounds per positive odd residual $R$, assuming $x,n,m\le K^A$ and increasing $A$ by a fixed amount for the slow targets if needed.

* At most $K^{\eta+o(1)}$ starts have no omission or have $y\le xK^\eta$. For the high-degree count take any fixed $\epsilon<\eta$.
* For any prescribed target $y>1$, at most $K^{o(1)}$ starts point to $y$, with no size limit on $y$.
* With $m\ge2$ and $y\le K^A$, at most $K^{o(1)}$ starts occur, by taking arbitrarily small fixed $\epsilon$ in the high-degree estimate and treating the finitely many remaining pairs as above.

## 3. Projecting the rows to a few columns

Take $K=k$, $r=o(\log k)$, and ordinary bases $p\le k^C$ for fixed $C\ge1$. We consider two settings.

* In setting I, $P\le k^C$. By [WeightedRank, Section 1](WeightedRank.md#1-retaining-a-substantial-sum-of-entries), $n_p\le k^{O_C(1)}$ by lifting the exponent and summation. All column primes are at most $k^C$.
* In setting II, $P$ is unrestricted but we only take rows with $n_p\le k^{1-\delta}$ for fixed $0<\delta<1$.

In either case, after discarding $O(k^{1-\xi})$ rows for some fixed $\xi>0$, there are only $k^{o(1)}$ different residuals $R_p$ on these rows. Choose $r$ independent columns $J$ of $B$. Their entries determine a row by linearity, including the case of rank zero.

Write $b_{pq}=\min(B_{pq},v_q(n_p))$ and $e_{pq}=B_{pq}-b_{pq}$. For $e_{pq}>0$ we have
$$
                     p^{q-1}\equiv1\bmod q^{e_{pq}}.             \tag{5}
$$
Indeed $d=\operatorname{ord}_q(p)$ divides $n_p$ and $q-1$. Lifting the exponent gives $B_{pq}\le v_q(p^d-1)+v_q(n_p)$, also for $d=1$.

For any fixed $A>0$ there are only $k^{o(1)}$ integers at most $k^A$ supported on $J$. For each fixed $0<\alpha<1$ their count is at most
$$
 k^{A\alpha}\prod_{q\in J}(1-q^{-\alpha})^{-1}
 \le k^{A\alpha}\exp(O_\alpha(1+r^{1-\alpha})).
$$
Use increasing order of the primes to bound the sum of $q^{-\alpha}$, then let $\alpha$ decrease to zero. Thus the $b$-vectors on $J$ have $k^{o(1)}$ possibilities, since the corresponding products divide $n_p$.

Fix $\rho=1/10$ and a large fixed integer $B_0$. Entries with $e_{pq}\le B_0$ plus a flag for larger entries give at most $(B_0+2)^r=k^{o(1)}$ patterns.

**Large primes.** For $q>k^\rho$ in $J$, put $t=\log_k q$. In setting I we have $t\le C$. In setting II each column in use satisfies $t\le C k^{1-\delta}$ by $q\le S_{a_p}(p)<p^{n_p}$. Use $\delta=1/2$ for setting I in this paragraph. Choose $D>3/\delta$, $j=\lceil Dt\rceil$, and $B_0>C(D+1/\rho)$. If $L\ge k^{1-\delta/2}$ suppliers in that column have $e_{pq}>B_0$, the products of $j$ of those suppliers, allowing repetitions, are distinct for distinct multisets. Each is at most $k^{Cj}<q^{B_0}$ and satisfies (5) modulo $q^{B_0}$. There are exactly $q-1$ such root classes by simple lifting. But $j=O_{C,D}(k^{1-\delta})$ and
$$
           \binom{L+j-1}{j}\ge(L/j)^j\ge k^{j\delta/3}>q
$$
for large $k$, impossible. Discarding all such rows costs at most $r k^{1-\delta/2}$.

**Small primes.** In each remaining row put
$$
                  M=\prod_{q\in J,\ e_{pq}>B_0}q^{e_{pq}} .
$$
Every base in the product is at most $k^\rho$. If $M\ge k^C$, take a divisor $M'$ between $k^{C-\rho}$ and $k^C$ by adjoining powers in order and stopping before the next single prime would exceed the upper bound. At most one power is partial. There are $k^{o(1)}$ candidate integers $M'$. By (5) and the Chinese remainder theorem, the number of classes of $p$ modulo each $M'$ is at most
$$
             \prod_{q\mid M'}(q-1)\le k^{C/B_0+\rho}.
$$
The partial power costs at most $k^\rho$. Each class contains at most $1+k^\rho$ integers in range. Take $B_0>10C$ as well. Discarding these starts costs at most $k^{C/B_0+2\rho+o(1)}$. With $M<k^C$, the supported-integer bound counts the remaining large entries. This proves the projection estimate.

## 4. Counting backwards

Treat as stops the Euler prime, all vertices outside the chosen range, the discarded rows, and every remaining row with no omission or $y_p\le pk^{1/4}$. By Section 2 the last group has size $k^{1/4+o(1)}$, since there are only $k^{o(1)}$ remaining residuals. Indeed $m_p\le n_p\log p/\log2$ is polynomially bounded here.

Every non-stop points to a vertex $y_p>pk^{1/4}$. At any vertex, including a stop of arbitrary size, the number of incoming arrows from non-stops is $k^{o(1)}$ by the fixed-target bound. Every path reaches a stop within $\lceil4C\rceil+1$ steps, since the start of each arrow is at most $k^C$. Counting backwards from all stops through this bounded number of steps gives
$$
                         k\le \#\{\text{stops}\}\ k^{o(1)}.       \tag{6}
$$

In setting I there are only $O(k^{1-\xi'})$ stops for some $\xi'>0$, a contradiction. A failure of (1) along a sequence would give $r=o(\log P)=o(\log k)$ with $P\le k^{1/\gamma}$, so this proves Theorem 1. In setting II the only way to meet (6) is for $k^{1-o(1)}$ vertices to be outside the chosen range, proving Theorem 2. $\square$

## 5. Allowing much larger exponents at bounded rank

**Theorem 3.** Suppose $r$ stays bounded, $P$ is unrestricted and $k\to\infty$. For every fixed $C\ge1$ and any function $f(k)\ge1$ with $f(k)=k^{o(1)}$,
$$
 \boxed{\#\{p\mid N:\ p>k^C\ \text{or}\ \log n_p> f(k)\}
                       \ge k^{1-o(1)}.}                          \tag{7}
$$
For example one can take $f(k)=\exp(\sqrt{\log k})$. Here we will allow $R$ itself to vary in the point count.

We use [Binyamini, Novikov and Zak, *Wilkie’s conjecture for Pfaffian structures*](https://annals.math.princeton.edu/2024/199-2/p05), specifically [Theorem 2, the proof of Corollary 1, and Sections 2–3 of the preprint](https://arxiv.org/pdf/2202.05305#page=2). For a family of fixed format and degree in the restricted Pfaffian structure, taking $g=1$, the number of covering blocks at coordinate height $T$ is polynomial in $1+\log T$. Their regular semialgebraic containers have bounded format and degree polynomial in $1+\log T$ in the semialgebraic filtration of that theorem.

Use the entries $z=(B_{pq})_{q\in J}$ in basis columns as additional integer coordinates. There is a fixed real vector $\lambda$ for each $N$ and choice of omissions with $\log R_p=\lambda\cdot z$, by expanding every column in that basis and weighting by $\log q$. The dimension is bounded by hypothesis. Use
$$
         x^n-(x-1)\exp(\lambda\cdot z)y^m=1,\qquad
                       x,y>1,\quad n>2,\quad m>0.                 \tag{8}
$$
We use three families, with $y$ a coordinate, with $y$ a fixed parameter, and with $y^m$ removed completely. For any height cutoff restrict all the coordinates and auxiliary variables to a sufficiently large compact box to keep the relevant integer points. For example introduce $u,v$ with $\exp u=x,\exp v=y$, use exponentials of polynomial expressions and then project away $u,v$. For fixed $y$, put $\log y$ into the coefficients. As in the proof of Corollary 1 these box restrictions have uniformly bounded format and degree, independent of box sizes and real coefficients. Auxiliary coordinates are projected away **before** counting. Each resulting set lies in the corresponding equation and contains all desired points at the cutoff.

Consider an algebraic arc in (8) on which $x$ varies. As in Section 2, $n$ is constant rational since $\exp(\lambda\cdot z)$ has trivial monodromy away from poles of the coordinates. If $y$ varies, $m$ is constant rational as well. Thus $\exp(\lambda\cdot z)$ is algebraic and $\lambda\cdot z$ is constant by the essential singularity argument. If $y$ is fixed, then $\exp(\lambda\cdot z+m\log y)$ is algebraic, so it is constant. This is impossible since $(x^n-1)/(x-1)$ increases strictly for $x>1$ at fixed $n>2$ by strict convexity of $x^n$. The same argument handles an absent $y^m$. In the last two families every block therefore has constant $x$.

**Bounding the number of triples in the first family.** Write $U=(n,m,\lambda\cdot z)$. On any arc with $x$ varying, $U$ is constant. We allow for the extra directions in $z$ as follows.

Let $S$ be the semialgebraic container of one block. For each of the maps $x$ and $U$, the set of values attained on a nonempty relatively open subset of $S$ has cardinality polynomial in $1+\log T$. Indeed, there are at most countably many fibers with nonempty relative interior, since these interiors are disjoint and the space is second countable. The set of those values is semialgebraic, hence finite. The bound follows by applying the one-dimensional component bound of Section 2.1 of the cited preprint to each coordinate projection of that finite set. The defining formula just requires a point of $S$ and a positive radius such that throughout $S$ in the ball the map takes the given value. This is a fixed-depth formula in $S$ and bounded-degree polynomial predicates, so the format stays bounded and the degree is polynomial in $1+\log T$ by (12) of the preprint.

For each block point $s$, either $x$ is locally constant there on $S$ or every small neighborhood contains points with different $x$. In the latter case, in a sufficiently small neighborhood in $S$ we have
$$
                     x=x(s)\quad\text{or}\quad U=U(s).
$$
Otherwise semialgebraic curve selection gives a real algebraic arc approaching $s$ with both values different from their values at $s$. Take the neighborhood in the block, which is open in $S$. After restricting the arc to a Nash piece abutting $s$, this contradicts the arc calculation and continuity. Thus $U(s)$ occurs on a nonempty relatively open set where $x\ne x(s)$. Summing over the blocks, we have only polynomially many exceptional $x$-values and polynomially many triples $U$ for the remaining points, in $1+\log T$.

Now restrict the starts to $p\le k^C$ and $\log n_p\le f(k)$. The entries of $z$ and $m_p$ are at most $n_p\log p/\log 2$. For targets $y_p\le p k^{1/4}$ we can take $\log T=O_C(f(k)+\log k)=k^{o(1)}$, giving $k^{o(1)}$ exceptional starts and $k^{o(1)}$ triples. For each triple apply the ordinary Pila theorem again just in $x,y$, with $n,m,R$ fixed parameters. The height of $x,y$ is polynomial in $k$ even when the parameters are much larger. The irreducibility and degree argument for (4) gives $O(k^{1/8})$ points above a fixed degree bound. For the finitely many smaller degrees use the algebraic-integer and congruence estimates in Section 2. This costs at most $k^{1/4+o(1)}$ starts altogether.

For an arbitrarily large prescribed target, or for no omission, the other two families give $k^{o(1)}$ starts directly, since $x$ is constant on every block. The height cutoff now excludes the prescribed parameter. Counting backwards exactly as in (6) proves (7). $\square$

## 6. A power bound when many primes occur

**Theorem 4.** At arbitrary rank, uniformly as $P\to\infty$,
$$
                \boxed{k\le (r+1)P^{1/2+o(1)}.}                 \tag{9}
$$
Put $H=\log(2P)$ and let $t$ be the size of the union of all the residual supports, the singleton consisting of the Euler prime and the odd prime factors of the Euler divisor sum. We prove
$$
                          k\ll H^5(t+P^{o(1)}).                  \tag{10}
$$

For any row, including Euler, the number of odd targets is at most $P^{1/2+o(1)}$. Indeed for each order $d\mid n_p$ the targets divide $p^d-1$ and are $1\bmod d$, so their count is $O(\min(dH,P/d))$. Sum over the $P^{o(1)}$ divisors of $n_p\le P^{O(1)}$ as in [WeightedRank, Sections 1 and 4](WeightedRank.md). Every column occurring in a residual row occurs in one of $r$ basis rows. Thus $t\le1+(r+1)P^{1/2+o(1)}$.

Draw the chosen arrows $p\to y_p$, at most one per ordinary row. Each of the $k-t$ primes outside the union defining $t$ receives all its copies by these arrows, so it needs at least one predecessor. At most $t$ such primes have multiple predecessors, since there are at most $k$ arrows in total. This leaves at least $k-2t$ arrows into distinct ordinary targets $y$ where the sole chosen supplier $p$ satisfies
$$
                       S_{a_p}(p)=R_p y^{a_y}.
$$
Discard arrows with $R_p=1$. There are at most $P^{o(1)}$ of them by Section 2 with $K=P$, since $a_y\ge2$. Indeed take arbitrarily small fixed $\epsilon$ for the high-degree count and use the fixed-degree estimate with $m\ge2$ for every remaining pair of degrees.

Put $W_p=a_p\log p$. On the remaining arrows $R_p\ge3$, so
$$
 W_p-W_y\ge\log R_p-\log(3/2)\gg\log R_p.
$$
By [WeightedRank, (4)](WeightedRank.md), $W_p\ll H^4(1+\sum_q B_{pq})\ll H^4\log R_p$. Thus $W_y\le(1-c/H^4)W_p$ for an absolute $c>0$. There are no cycles. Each vertex has at most one incoming and one outgoing arrow, giving disjoint paths including isolated vertices. Each path has length $O(H^5)$ since $\log W_p=O(H)$ and $W_p\ge\log3$. The number of paths is the number of vertices minus the number of retained edges, at most $2t+P^{o(1)}$. This proves (10) and (9). $\square$

## 7. Scope and checks

The [Python checker](source/Definable-source/verify.py) exercises the valuation splitting on 3,120 geometric sums, including 88 instances with $e>1$, the product and truncation bounds, and the two graph counts. It checks 71,351 admissible choices of a partial function and exceptional set on five labels. Run with `python3 -B verify.py`. These finite checks do not verify the point-counting theorems or the asymptotic arguments.

The rank can grow, and the largest prime and the exponents may grow much faster than the number of distinct prime divisors. We have no incompatible upper bound on the residual rank. This draft gives necessary conditions and leaves both general finiteness and nonexistence open. No formal verification or claim of priority is intended.
