# How many primes can one ordinary prime reach?

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## Statement

Suppose an odd integer $N$ satisfies $\sigma(N)=2N$, where $\sigma$ is the sum of positive divisors. Put $a_p=v_p(N)$. Exactly one exponent is odd because $v_2(\sigma(N))=1$. Call the primes of even exponent ordinary. Fix integers $L\ge3$ and $h\ge0$. Delete the unique prime of odd exponent and at most $h$ other primes. For each remaining prime select **any** odd prime $\ell_p\le L$ dividing $a_p+1$. The result assumes such choices exist. The exponents themselves can grow without bound.

Put $F_d(z)=1+z+\cdots+z^d$. Draw $p\to q$ when $q$ is a remaining prime dividing $F_{\ell_p-1}(p)$. Every factor of that odd sum belongs to $N$, since it divides $\sigma(p^{a_p})$. A simple directed path of length $k$ uses $k+1$ distinct primes. Let $P_k$ be the set of vertices at which at least one such path begins.

**Theorem.** Fix $L,h$ and a positive integer $k$. For all sufficiently large such $N$, uniformly in the deletions and choices,

$$
             \sum_{p\in P_k}\frac1p\ \ge\ c(L,h,k)>0.
$$

**Fixed-box consequence.** Fix also a positive integer $m$. There exists a bound $Z=Z(L,h,k,m)$ such that for all sufficiently large such $N$ the graph contains $m$ vertex-disjoint simple paths of length $k$ **entirely on primes at most $Z$**. Every edge of those paths lies in $[1,Z]^2$. The bound is independent of $N$, the deletions and the choices.

This strengthens the single-arrow conclusion of [the deletion argument](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation/WIDTH.md) for bounded choices of $\ell_p$. We impose no bound on the number of outgoing arrows. The argument gives no practical threshold.

## 1. Closed sets with bounded components and depth

Fix a set $T$ of at most $s$ primes. Consider any finite set $C$ of distinct odd primes outside $T$ with a choice of $d_p=\ell_p-1$ as above at each vertex, all prime divisors of $F_{d_p}(p)$ belonging to $C\cup T$. Here $N$ need not exist. Form the directed graph inside $C$. A block is a strongly connected component. Contract the blocks to obtain an acyclic graph.

Let $Z_{b,j}(T)$ be the union of all such $C$ with at most $b$ vertices per block and at most $j$ blocks along any directed path. The total number of blocks in $C$ is unrestricted.

**Lemma.** For fixed $T$, the set $Z_{b,j}(T)$ is finite. Uniformly in $T$, for every $\delta>0$,

$$
   |Z_{b,j}(T)\cap[1,X]|\ll_{b,j,L,s,\delta} X^\delta
                       \qquad(X\ge 2).
   \tag{1}
$$

The two conclusions serve different purposes. The estimate controls the reciprocal tail when $T$ moves. Finiteness rules out an infinite set of fixed primes surviving in the limit.

First consider a strongly connected block of $m$ primes $p_i$, with outside factors in some set $Q$ of primes. Write

$$
 F_{d_i}(p_i)= A_i\prod_j p_j^{M_{ij}},\qquad
 D=\operatorname{diag}(d_i),\quad M_{ij}\ge0,\quad M_{ii}=0.
 \tag{2}
$$

Each $A_i$ is a positive integer supported on $Q$. For $m=1$, each $A_1$ determines at most one base for each $d_1$. When $Q$ is fixed and finite there are finitely many such bases by [Yamada, Remark 3.4](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=7), summing over possible lengths and largest used output prime.

Now let $m\ge2$. Each arrow gives $p_j\le F_{d_i}(p_i)<p_i^L$. Thus the logarithms of all bases in the block are comparable with constants depending only on $m,L$. The entries $M_{ij}$ are bounded for the same reason. There are finitely many matrix choices.

For any matrix choice admitting arbitrarily large minimum base,

$$
                  \rho(D^{-1}M)<1,\qquad H=(D-M)^{-1}>0
                  \quad\text{entrywise}.                         \tag{3}
$$

Indeed with $x_i=\log p_i$ and $\epsilon_i=\log(F_{d_i}(p_i)/p_i^{d_i})>0$,

$$
             (D-M)x=\log A-\epsilon .
$$

Multiply by a positive left Perron vector of $D^{-1}M$ after premultiplying by $D^{-1}$. A spectral radius greater than one would send the left side to minus infinity as all $p_i$ grow, with right side bounded below by $-o(1)$. Equality forces all $A_i=1$ eventually by integrality and then forces a strictly negative right side against zero. The positive inverse now follows from the geometric series and strong connectivity.

For large minimum base the $A_i$ determine at most one solution for given $D,M$. Subtract the logged equations for two solutions. The coefficient matrix on the difference of log bases is $\operatorname{diag}(c_i)-M$, where $c_i$ is the slope of $\log F_{d_i}(e^x)$ between the two log bases, or its derivative for equal bases. As the minimum increases, $c_i\to d_i$, so the matrix is invertible by (3). The threshold is uniform over the finite matrix list. A bounded minimum bounds every base. Thus each tuple $A$ determines a bounded number of solutions uniformly in $Q$. If one base is at most $X$, each $A_i$ is at most $X^{L^m}$ by strong connectivity.

## 2. Why fixed outside primes allow only finitely many blocks

Suppose infinitely many distinct blocks occur with fixed outside support. Take fixed $D,M$ and minimum base tending to infinity, so (3) holds. Define

$$
 U_i=\prod_j A_j^{H_{ij}}.
$$

Then $U_i^{d_i}=A_i\prod_j U_j^{M_{ij}}$ and $\log U-x=H\epsilon\to0$. The $U_i$ are positive algebraic integers since $H$ has positive rational entries. Take the number field generated by positive roots of the outside primes of degree a common denominator of $H$. Let $S$ contain all places over those primes and all infinite places.

At $z=0$ the equations

$$
    \sum_{k=0}^{d_i} z_i^{d_i-k} f_i^k
                  =\prod_j f_j^{M_{ij}}                       \tag{4}
$$

have solution $f_i=1$ and Jacobian $D-M$ in the unknowns $f_i$ after moving the right sides to the left. Thus there are convergent power series with rational coefficients there by the implicit function theorem and coefficient recursion. At $z_i=1/U_i$ their values are $p_i/U_i$ by local uniqueness.

Apply [Corvaja and Zannier, *S-unit points on analytic hypersurfaces*, Theorem 1](https://www.numdam.org/item/10.1016/j.ansens.2004.09.003.pdf#page=3) to each series, with input $w=(z_1,\dots,z_m,z_1^2)$, ignoring the last coordinate in the series. Here are the height checks.

* The coordinates are $S$-units tending to zero at the chosen real embedding.
* All conjugates of each $U_i$ have the same modulus. Hence $h(U_i)=\log U_i$. These logarithms are comparable, so the sum of coordinate heights is $O(-\log\max_j |w_j|)$.
* Each value $p_i/U_i$ is an $S$-integer, with zero contribution to height outside $S$.
* Its height is at most $\log p_i+\log U_i=O(h(w))$, where $h(w)$ is projective height. The extra coordinate gives $h(w)\ge h(z_1^2/z_1)=\log U_1$.

Passing to an infinite subsequence, each series agrees near the origin with a polynomial $P_i$ on a translate of a subtorus containing that subsequence. Different series may use different translates. Choose two points of the subsequence with every $U_i$ strictly increasing and every $A_i$ nondecreasing, possible by successively taking nondecreasing subsequences of integers. Put

$$
 U_i(t)=U_i(0)\left(\frac{U_i(1)}{U_i(0)}\right)^t,\quad
 A_i(t)=\frac{U_i(t)^{d_i}}{\prod_jU_j(t)^{M_{ij}}},\quad
 y_i(t)=U_i(t)P_i(w(t)),
$$

where $w(t)$ uses the same inverse coordinates. The entire real parameter curve belongs to every chosen translate, because their defining monomial equations hold at both endpoints and the coordinates are positive. As $t\to+\infty$ the curve approaches the origin in $w$ and (4) gives

$$
                F_{d_i}(y_i(t))=A_i(t)\prod_j y_j(t)^{M_{ij}}.
$$

These identities extend to all real $t$ by real analyticity, as does the reality of the $y_i$. No $y_j$ can vanish, since some $M_{ij}>0$ and $F_{d_i}$ has no real zero for even $d_i$. Thus all $y_i$ are positive, as they are for large positive $t$. Applying $H$ to the logged equations as before gives $y_i(t)<U_i(t)$ everywhere. As $t\to-\infty$, all $y_i(t)$ tend to zero while each $A_i(t)$ stays bounded, by the endpoint ordering. Every row has a positive entry, so each equation has left side tending to one and right side tending to zero. This proves fixed-support finiteness.

## 3. How to handle arbitrarily many targets

Induct on $j$, starting with $Z_{b,0}(T)=\varnothing$. For any $p\in C$ consider its block. All vertices reachable from the block outside it form a closed set relative to $T$, since no arrow can return to the block. Every path of blocks there can be extended backwards to include the block of $p$, so this outside set has depth at most $j-1$. Thus all exterior prime factors of (2) belong to

$$
                      Q=T\cup Z_{b,j-1}(T).
$$

For fixed $T$ this is finite by induction, and Sections 1–2 prove fixed-support finiteness at depth $j$.

For moving $T$, induction gives $\sum_{q\in Q}q^{-\eta}\ll_{b,j,L,s,\eta}1$ for any $\eta>0$, by summing the exponent $\eta/2$ version of (1) on dyadic intervals and adding the at most $s$ primes of $T$. Hence

$$
 \#\{a\le Y : a\text{ a positive integer supported on }Q\}
 \le Y^\eta\prod_{q\in Q}(1-q^{-\eta})^{-1}\ll Y^\eta.
$$

The last step follows by taking logs and using $-\log(1-u)\le u/(1-2^{-\eta})$ for $0\le u\le 2^{-\eta}$. When $p\le X$, the tuple of at most $b$ integers $A_i\le X^{L^b}$ therefore has $O(X^{\eta b L^b})$ possibilities. Section 1 bounds the number of solutions per tuple, with a bounded number of matrix choices. Taking $\eta=\delta/(b L^b)$ proves (1). This step allows the number of distinct external targets to grow without bound.

## 4. From a short path bound at one vertex to bounded blocks

Take any $p\notin P_k$ among the remaining vertices. Let $C$ consist of all vertices reachable from $p$, including $p$ itself, and let $T$ consist of the deleted primes. The set $C$ is closed relative to $T$. The block graph has depth at most $k$, since any path of blocks extends back to the block of $p$ and can be realized by a simple path from $p$ using simple connecting paths inside successive blocks.

A simple path starting anywhere in $C$ has at most $k^2$ vertices. Indeed choose a simple route from $p$ to its start, containing at most $k$ vertices. Mark the vertices of the path that are on this route, including its start. Each marked vertex followed by the run of unmarked vertices up to the next mark or the end forms a segment with at most $k$ vertices, since the route prefix to that mark can be prepended without repetition. There are at most $k$ segments.

Put $a=k^2$. Inside any one block the inequality $q<u^L$ on arrows $u\to q$ now gives $\log u\le L^a\log q$ for every pair, by following a path back. The product of distinct internal targets at $u$ is less than $u^L$, so their number is at most $D_0=L^{a+1}$. Every vertex in the block can be reached from a given one by a simple internal path, hence its size is at most $b=\sum_{i=0}^{a-1}D_0^i$. Consequently $p\in Z_{b,k}(T)$.

## 5. Applying the lemma to perfect numbers

By summing (1) with $\delta=1/2$ over dyadic intervals,

$$
          \sum_{p\in Z_{b,k}(T),\ p>X} \frac1p
                   \ll_{b,k,L,s} X^{-1/2}.
$$

Suppose the theorem fails along $N\to\infty$, with the displayed mass in the theorem tending to zero. Take $T$ to be the deleted primes, $s=h+1$. Pass to a subsequence with each deleted position fixed or tending to infinity, and call the fixed set $T_0$. For fixed $X$, every remaining $p\le X$ outside $P_k$ eventually belongs to $Z_{b,k}(T_0)$, since every reachable prime and every factor of its selected sum is at most $X^{L^k}$. First taking the limit superior, then $X\to\infty$, the tail bound shows that outside the **fixed finite set** $T_0\cup Z_{b,k}(T_0)$ the reciprocal mass tends to zero.

Since $0<\log(\sigma(p^a)/p^a)<1/(p-1)$, only this fixed set contributes in the limit. Pass to a subsequence with each retained prime absent, fixed in exponent or divergent in exponent. Its limiting abundancy contribution is respectively one, $\sigma(p^a)/p^a$ or $p/(p-1)$. The product is two. The fixed powers have total 2-adic valuation of their abundancies at most one, and each divergent exponent would lower it. Thus only fixed powers occur, forming a fixed perfect divisor, impossible by strict increase of abundancy under proper divisibility.

## 6. When the selected lengths are unrestricted

Choose any prime $\ell_p\mid a_p+1$ at each remaining prime and draw the same arrows. Let $U_{k,L}$ consist of the vertices that can reach some $q$ with $\ell_q>L$ in fewer than $k$ edges, including a route of zero edges. Then

$$
               \sum_{p\in P_k\cup U_{k,L}}\frac1p\ge c(L,h,k)>0
$$

for all sufficiently large $N$, with no restriction on the choices. Indeed, for each vertex outside the union, **every** reachable vertex has selected length at most $L$, as a shortest route is simple. Sections 4–5 then apply verbatim with the union replacing $P_k$. This does not give a lower bound on the mass of the large-length vertices themselves.

## 7. A uniform tail for bounded choices

The estimate in this section holds for every odd perfect number, regardless of the choices at other primes. Let $B_L(N)$ consist of all ordinary $p\mid N$ such that some odd prime $\ell\le L$ divides $a_p+1$. Then for $Z\ge 3$,

$$
             \sum_{\substack{p\in B_L(N)\\p\ge Z}}\frac1p
                    \ll_L\frac1{\log Z}.                         \tag{5}
$$

We give the fixed-modulus sieve argument to make uniformity in $N$ and the cutoff explicit. For a related sieve with variable length labels see [Blocks](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/05-Harmonic/Blocks.md).

Fix $\ell$ and count its eligible primes $p\in[X,2X)$, $X$ large. Put $Q=\lfloor\sqrt X\rfloor$. For every prime $q\le Q$, exclude residue zero modulo $q$ since $p>q$. If $q\equiv1\pmod\ell$ and $q\nmid N$, exclude also the $\ell-1$ elements of order $\ell$ modulo $q$. They are roots of $F_{\ell-1}$, which at an eligible base divides $N$. Thus the number of excluded classes is

$$
 \nu(q)=1+(\ell-1)\mathbf{1}_{q\equiv1\pmod\ell,\ q\nmid N}
                  <q \qquad(q\le Q).
$$

For $q>Q$ set $\nu(q)=0$. By [Montgomery's large sieve, as stated by Croot and Elsholtz, Theorem 1](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf#page=2), the count is $O(X/\mathcal D)$, where

$$
        \mathcal D=\sum_{d\le Q}\mu^2(d)
                       \prod_{q\mid d}\frac{\nu(q)}{q-\nu(q)} .
$$

Here $\mu$ denotes the Möbius function. To estimate the denominator take $y=Q^{1/(4\ell)}$. The [prime number theorem for fixed progressions with remainder, Rudnick, §2](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) and partial summation give

$$
 \sum_{q\le y}\frac1q=\log\log y+O(1),\quad
 \sum_{\substack{q\le y\\q\equiv1\pmod\ell}}\frac1q
       =\frac{\log\log y}{\ell-1}+O_\ell(1),\quad
 \sum_{q\le y}\frac{\log q}{q}=\log y+O(1).
$$

All sums here are over primes. The possible loss from primes of $N$ is bounded uniformly, since

$$
   \sum_{q\mid N}\frac1q\le\frac32\sum_{q\mid N}\log(1+1/q)
                          \le\frac32\log 2.
$$

Indeed $\log(1+1/q)\ge1/(q+1)\ge2/(3q)$ and the product of $1+1/q$ is bounded by the abundancy. Consequently the unrestricted squarefree weight over primes up to $y$ satisfies

$$
   W=\prod_{q\le y}\left(1+\frac{\nu(q)}{q-\nu(q)}\right),
   \qquad \log W\ge\sum_{q\le y}\frac{\nu(q)}q
                        \ge 2\log\log y-O_\ell(1).
$$

Normalize this product expansion by $W$ to obtain a probability distribution on squarefree $d$. Each $q\le y$ divides $d$ with probability $\nu(q)/q$. Hence

$$
     \mathbb E[\log d]\le\ell\sum_{q\le y}\frac{\log q}q
                       \le\tfrac14\log Q+O_\ell(1).
$$

At least half the weight lies on $d\le Q$ for large $X$ by Markov's inequality. Thus $\mathcal D\ge W/2\gg_\ell(\log X)^2$. Summing the resulting $O_\ell(X/(\log X)^2)$ count over the finitely many eligible labels and summing reciprocals on intervals $[2^j Z,2^{j+1} Z)$ proves (5). Enlarging the constant handles bounded $Z$.

## 8. Paths in a fixed box and infinite limiting support

Return to the bounded-selection hypothesis. Use the theorem with deletion budget $H=h+(m-1)(k+1)$, and choose $X$ so large that the tail bound in (5) is below $c(L,H,k)/2$. Even after deleting the vertices of up to $m-1$ previously chosen disjoint paths, a simple path of length $k$ starts at some $p<X$. Every edge $u\to q$ satisfies $q<u^L$. Thus all vertices of this path are at most $Z=\lceil X^{L^k}\rceil$. Repeating gives the fixed-box consequence.

For any sequence of these selected graphs with $N\to\infty$, take a diagonal subsequence along which each fixed prime is eventually absent, deleted or present with fixed selected label. For every prime dividing $N$ eventually, also arrange that its exponent stabilizes or tends to infinity. The resulting graph on the persistently present, undeleted primes stabilizes inside each finite box. For every $k,m$ it contains $m$ disjoint paths of length $k$, since the same finite box works throughout the subsequence. In particular the limiting support is infinite.

Let $S$ be the set of all persistent prime divisors, including persistent deletions, and let $a_p^*$ denote their limiting exponents. Equation (5) bounds the reciprocal tail for the whole support of each $N$ by $O_L(1/\log Z)+(h+1)/Z$. The corresponding log abundancy tails are uniformly small by Section 5, so

$$
  2=\prod_{p\in S}
        \left(\sum_{j=0}^{a_p^*}p^{-j}\right),
$$

where an infinite exponent gives $p/(p-1)$. This is an absolutely convergent product in the real numbers. The finite-product valuation argument of Section 5 does not extend to it.

The box may depend on $k$ and the starting primes may change with $k$. Even a locally finite graph consisting of disjoint finite paths of increasing lengths meets the path-packing conclusion without any infinite directed path. Establishing an infinite path in the arithmetic graph would require additional reasoning.

## Relation to other drafts and checks

[Exit](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/05-Harmonic/Exit.md) treats a varying common integer with controlled remainders and internal column constraints. Here several independent fixed exterior primes are allowed, the selected rows need only divide the actual divisor sums, and Section 1 separately treats moving support for counting. [Ends](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/05-Harmonic/Ends.md) restricts the number of branching rows or large exponents. Neither number is bounded here.

Run `python3 check.py` with Python 3.9 or later. It checks the graph bounds for all 16,585 rooted cases on up to four labeled vertices. It checks the block normalization on 15 pairs and 22 triples of odd primes below 501 with selected lengths in $\{3,5,7,11,13\}$, counting different length choices separately. The analytic argument needs mathematical review independently of those checks.
