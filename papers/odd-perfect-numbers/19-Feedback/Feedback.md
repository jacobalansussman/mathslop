# Extracting odd squares from stationary concentration

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. An arithmetic consequence of excess visits

Suppose $N$ is odd perfect. Start at a prime dividing it, choose a copy uniformly and move to the prime power whose divisor sum supplied that copy. Repeat in equilibrium. If a prime power accounts for little of $\log N$ but receives a positive fraction of the visits, what must the rest of the factorization look like?

We extract a divisor $Y$ of $N$ containing that full prime power. It is an odd square, its logarithm is comparable with that of the given power, and the numerator and denominator of $\sigma(Y)/Y$ in lowest terms have logarithms $O(\sqrt{\log Y})$. The bound improves when $\sigma(Y)/Y$ is close to one. We give an estimate for arbitrary groups as well, even if each individual stationary share vanishes.

The proof matches crossings on cycles. It gives a sufficient condition for vanishing log share to imply vanishing stationary mass. The arithmetic lower bound needed for this conclusion remains open here.

## 2. The exact mixture

For each prime $i\mid N$ put $a_i=v_i(N)$, $s_i=\sigma(i^{a_i})$, $h_i=a_i\log i$, $b_i=\log s_i-h_i$. Write $H=\log N$, $B=\log2$. Since $\prod_i s_i=2N$, we have $\sum b_i=B$ and a unique prime $E$ of odd exponent. Put
$$
 M_{ij}=v_i(s_j)\log i,\quad P_{ij}=M_{ij}/h_i,\quad
 \nu_i=h_i/H,\quad \pi P=\pi,\quad r_i=\pi_i/h_i .
$$
Here $\pi$ is a probability. The rows of $M$ sum to $h_i$ and the columns to $h_j+b_j-B{\bf1}_{j=E}$. The walk is irreducible. A proper nonempty closed set would give a product of full components dividing its own divisor sum, with abundancy strictly between one and two. Thus $\pi$ is unique and positive. Since $\sum_i M_{ij}r_i=h_jr_j$, the minimum of $r$ occurs only at $E$. Put $\theta=Hr_E\le1$.

For $r_E\le u<\max r_i$ define
$$
 U_u=\{i:r_i>u\},\qquad Y_u=\prod_{i\in U_u}i^{a_i},\qquad
 h(u)=\log Y_u,\qquad b(u)=\sum_{i\in U_u}b_i.
$$
At $u=\max r_i$ set $U_u=\varnothing$ and $h(u)=0$. Below that endpoint these sets exclude $E$, so each $Y_u$ is an odd square coprime to $N/Y_u$. Write $\sigma(Y_u)/Y_u=A_u/D_u$ in lowest terms. Then
$$
 J(u)=\log D_u=M(U_u,U_u^c),\qquad
 K(u)=\log A_u=M(U_u^c,U_u)=J(u)+b(u).
$$
Indeed all internal deliveries are within capacity, since $\sigma(Y_u)\mid 2N$. In particular $\gcd(A_u,Y_u)=1$ and $D_u$ counts exactly the prime copies still needed from outside. Since $1<A_u/D_u<2$ and $Y_u$ is odd, $J(u)\ge\log3>B\ge b(u)>0$.

Write $\nu_U$ for the probability on $U$ proportional to $h_i$. All unmarked integrals run over the indicated interval of levels. Direct integration gives
$$
 \boxed{\displaystyle\pi=\theta\nu+\int h(u)\nu_{U_u}\,du,\qquad
                  \int h(u)\,du=1-\theta.}                       \tag{1}
$$
Indeed the integral in coordinate $i$ equals $h_i(r_i-r_E)$. This writes excess visits as a positive mixture of ordinary log sizes on actual odd squares.


## 3. A bound for both tails

**Theorem 1.** Put $C(u)=J(u)K(u)/b(u)$ on the interval of levels and zero elsewhere. For every real $t$,
$$
 \boxed{\displaystyle
 \int_{u>t} C(u)\,du\le\pi\{r>t\},\qquad
 \int_{u<t} C(u)\,du\le\pi\{r<t\}.}                                \tag{2}
$$
In particular
$$
              \int C(u)\,du\le1-\max_t\pi\{r=t\}.                 \tag{3}
$$
The two sides of (2) exclude all ties at $t$. No estimate of a mixing time is involved.

**Proof.** The stationary flow $r_i M_{ij}$ has both margins $\pi$. Decompose it into directed simple cycles with positive weights $f$, using weight $f$ on each edge of a cycle. Follow positive edges to a repetition, subtract the smallest edge weight around the cycle and repeat. Each subtraction preserves balance and eliminates at least one edge. The weights of cycles visiting vertex $i$ sum to $\pi_i$.

At a level away from vertex densities, each cycle crosses into $U_u$ as often as it crosses out. Match the two kinds of crossing one to one. If the source densities on an entering and a leaving edge are $a<u<d$, respectively, their contributions to $K,J$ are $k=f/a$ and $j=f/d$. Thus $k-j>0$ and
$$
 \frac{jk}{k-j}=\frac f{d-a},\qquad
 C=J+\frac{J^2}{K-J}\le\sum_{\text{pairs}}
             \left(j+\frac{j^2}{k-j}\right)=\sum_{\text{pairs}}\frac f{d-a}.
$$
This is Cauchy–Schwarz applied to the pairs across all cycles.

Sweep down from above the largest density, adding vertices to $U_u$ one at a time. Ties may be processed in any order, ignoring zero-length intervals. On one cycle each vertex added creates at most one new pair, keeping all unaffected pairs in place.

* Two new crossings are paired together.
* If one crossing replaces another, the new crossing takes the old partner.
* When two crossings disappear, delete their pair if matched together. Otherwise match the two abandoned partners to each other.

The same rules apply to cycles of length two. A pair persists only in $(a,d)$ up to endpoints. Its integrated contribution during its lifetime is therefore at most $f$. Count a recreated pair as new. Stopping just above $t$ charges only vertices with density strictly above $t$, proving the first bound. Sweeping up from below the smallest density gives the second. Add at a common $t$ to get (3). $\square$

**Sharpness for general flows.** Take a directed cycle on $n$ vertices in order of increasing density, returning from $n$ to $1$, with flow $1/n$ per edge. Set $h_i=1/(nr_i)$ and $M_{i,i+1}=h_i$ cyclically. Column excess is positive except at the minimum. Take $r_n=1$ and $r_n-r_i=\epsilon z^{i-1}$ for $1\le i<n$ with $0<\epsilon,z<1$. The integral on $(r_i,r_{i+1})$ is
$$
                 \frac1n\frac{r_{i+1}-r_i}{r_n-r_i}.
$$
The sum tends to $1-1/n$ as $z\downarrow0$. This proves sharpness of (3) for the underlying flow inequality. The cycle has no asserted realization by prime powers.


**Interval form.** For $r_E\le a<t\le\max r$, put $h_-(t)=\sum_{r_i\ge t}h_i$. Then
$$
 \int_a^t C(u)\,du
 \le\pi\{a<r<t\}+aK(a)
 =\int_a^t h(u)\,du+a(h(a)+K(a))-t h_-(t).                         \tag{4}
$$
Start the upward sweep just above $a$. Charge each pair already present its full weight. This costs the stationary flow entering $U_a$, at most $aK(a)$ because the entering sources have $r_i\le a$. Every new pair costs at most its cycle weight as before. For the equality integrate one vertex at a time. Always $K(a)\le h(a)+B$, so $h(a)+K(a)<3h(a)$.

## 4. Extracting a square below the critical value

For an odd square $Y>1$ of abundancy strictly below two, write $\sigma(Y)/Y=A/D$ in lowest terms. Define
$$
          R(Y)=\frac{\log D\,\log A}{\log(A/D)\log Y}.
$$
On a level $R(Y_u)=C(u)/h(u)$. The key value is **one**. The cost of any level with $R\ge1$ covers its entire contribution to the mixture (1).

**Theorem 2.** For a prime $p$ put $s=h_p$, $m=\pi_p$, $t=r_p=m/s$. If $\log(m/\nu_p)>3/m$, there exists an upper set containing $p$ with
$$
 \boxed{\displaystyle
 s\le\log Y\le e^{3/m}s/m,\qquad
 R(Y)<1,\qquad
 \log D<\sqrt{\log(A/D)\log Y}.}                                   \tag{5}
$$
Every prime $i\mid Y$ satisfies $r_i\ge e^{-3/m}m/s$. More generally whenever $t h_-(t)\ge m>0$ and $t e^{-3/m}\ge r_E$, there is such a square containing every component with $r_i\ge t$, with $\log Y\le e^{3/m}/t$.

**Proof.** The single-prime hypotheses imply the general ones since $r_E\le1/H$. Put $a_0=t e^{-3/m}$. Since $\int_{a_0}^t h<1$, averaging $ah(a)$ against $da/a$ gives some $a_0<a<t$ with $3ah(a)<m$. By (4) the integral of $C-h$ on $(a,t)$ is negative. Some level there has $R<1$. Its height is at most $1/a_0$ since $uh(u)\le1$. The last bound in (5) follows from $A>D$. $\square$

For example, if $m$ stays above any fixed positive constant while $\nu_p\to0$ and $s\to\infty$, the extracted squares satisfy $\log Y\asymp s=o(H)$. Each demanded prime larger than $D$ in such a square has **all** its copies supplied internally. Both $\log D$ and $\log A=\log D+b$ are $O(\sqrt s)$. A simpler trade is available from (3). Any $r_E\le a<t=r_p$ gives a level containing $p$ with $\log Y\le1/a$ and $\log D\le\sqrt{B(1-m)/(t-a)}$ by averaging $J^2\le BC$. For $a=t/2$ the upper height bound is just $2s/m$.


## 5. A test for dispersion on arbitrary moving sets

Consider the following **unproved arithmetic condition**, with fixed $X\ge1$ and $\delta>0$. For every odd square $Y$ satisfying
$$
 \log Y\ge X,\quad 1<\sigma(Y)/Y=A/D<2,\quad
 \gcd(A,D)=\gcd(A,Y)=1,
$$
suppose $R(Y)\ge1+\delta$. It suffices to impose this condition only on the upper sets occurring here. It concerns ordinary integers and can be tested independently of any perfect number.

**Theorem 3.** Under this condition there is a constant depending only on $X,\delta$ such that for every group $S$ of prime factors, even one varying with $N$,
$$
 \boxed{\displaystyle
                 \pi(S)\ll_{X,\delta}\nu(S)^{\delta/(1+\delta)}.}   \tag{6}
$$
Thus stationary mass on vanishing log share would vanish too. This is uniform over the number of primes in $S$.

**Proof.** Increase $X$ if necessary so $X\ge4B/\delta$. Suppose $H>X$. Choose the density $t$ at which cumulative height in decreasing density order first reaches $X$, including ties. Then $h_-(t)\ge X$ and $h(t)<X$. For $r_E\le a<t$ the hypothesis applies throughout $(a,t)$. Set $W(a)=\int_a^t h$.

Now run the matching sweep **downward** starting just below $t$. The initial pairs cost at most $t K(t-)$, by the stationary flow entering the set with $r_i\ge t$. As in (4) this gives
$$
 \begin{aligned}
 (1+\delta)W(a)&\le\int_a^t C
       \le\pi\{a<r<t\}+tK(t-)\\
       &\le W(a)+ah(a)+tB .
 \end{aligned}
$$
Here $K(t-)\le h_-(t)+B$. Thus $a^\delta(W(a)-tB/\delta)$ is nonincreasing, by differentiation between jumps and continuity. When $1/H\le a\le t$,
$$
                    W(a)\le(aH)^{-\delta}+tB/\delta.
$$
If $t\ge2/H$, take $a=t/2$. Since $W(t/2)\ge tX/2$, this gives $tX/4\le(tH/2)^{-\delta}$. In either case $t\ll_{X,\delta} H^{-\delta/(1+\delta)}$.

To control the small sets above $t$, adjacent densities differ by a factor at most three. Indeed stationary flow balance at $U_u$ gives
$$
 \sum_{i\in U_u,j\notin U_u} M_{ij}(r_i-u)
 +\sum_{i\notin U_u,j\in U_u} M_{ij}(u-r_i)=u b(u).
$$
Apply this to an edge $i\to j$ at $u=r_j$ if $r_i>r_j$, or just below $r_j$ otherwise for unequal densities. Since $M_{ij}\ge\log3$, one has $|r_i/r_j-1|\le B/\log3<2/3$. A simple path to the complement of $U_t$ now gives $\max r_i\le c_X t$ with $c_X=3^{\lceil X/\log3\rceil+1}$, since $U_t$ has fewer than $X/\log3$ vertices.

For $a\ge1/H$ we consequently have
$$
 \sum_i h_i(r_i-a)_+
 \le (aH)^{-\delta}+tB/\delta+c_XtX.
$$
Indeed the part of the integral below $t$ is bounded by the estimate for $W$ when $a<t$ and zero otherwise. The part above $t$ is at most $c_X t h(t)$. Add $aH\nu(S)$ to bound $\pi(S)$ and take $aH=\nu(S)^{-1/(1+\delta)}$ for nonempty $S$. The additive term $O_{X,\delta}(t)$ is absorbed since $\nu(S)\ge\log3/H$. This last lower bound also deals with $H\le X$ by increasing the constant. $\square$

**Unconditional contrapositive.** If $\nu(S)\to0$ but $\pi(S)$ stays bounded below, the same candidates contain upper-level squares with $\log Y\to\infty$ and $R(Y)\le1+o(1)$. For each fixed $X,\delta$ the proof would give (6) for every candidate lacking such a violation at those parameters. Apply this with $X=j,\delta=1/j$ for increasing integers $j$, advancing after the bound fails permanently for each $j$. This includes the case where each individual stationary weight vanishes.

For a single prime of unbounded height with stationary weight bounded below and $\nu_p\to0$, (5) forces the strict inequality $R(Y)<1$ at a comparable size. For a fixed bounded height the square in (5) need not grow. The contrapositive above still supplies growing squares, which need not contain that particular prime.


## 6. What the infinite obstruction would require

Consider the [all-even infinite system](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/18-Short-Returns/flow/README.md) of actual odd primes. Assume even positive finite exponents, exact prime balances with no outside factors, strong connectivity, a stationary probability and $\sum b_i\le B$. There is no Euler vertex. Define $r_i$ as above. Each $U_a$ for $a>0$ is finite by $h_i\ge\log3$ and $\sum h_i r_i=1$. The products have abundancy strictly below two since there are infinitely many positive $b_i$.

**Every finite list of vertices would be contained in arbitrarily large nested upper sets with $R(Y)<1$.** In fact for any $0<t\le\max r_i$ one has
$$
           \int_0^t C(u)\,du\le\pi\{r<t\}
                     =\int_0^t h(u)\,du-t h_-(t).
$$
To justify the cycle argument without decomposing an infinite graph, fix $0<a<t$ and keep each vertex of $U_a$ and each outside neighbor as a separate vertex at its own density. There are finitely many by the finite copy and output counts. Aggregate the remaining vertices and their stationary flows into one vertex, including the self-loop. Give it any positive density at most $a$ and divide its outgoing flow by that density to define its row of $M$. On $(a,t)$ all cut weights are unchanged since no edge links the aggregate to $U_a$. The upward sweep gives the first inequality of (4). As $a\downarrow0$, $aK(a)\le a(h(a)+B)\to0$ by summable domination using $h_i r_i$. The identity for $h$ follows by integration. This proves the display.

The subtracted term is positive, so some level below $t$ has $C<h$. Taking $t\downarrow0$ proves the claim. In particular an eventual lower bound $R\ge1$ alone would already exclude this stationary infinite system.

## 7. Why the remaining arithmetic condition is substantial

The very first upper set is the entire square part $Y=N/E^{a_E}$. Its reduced numerator and denominator are exactly
$$
            A=E^{a_E},\qquad D=\sigma(E^{a_E})/2 .
$$
Indeed the two are coprime, and $\sigma(Y)/Y=2E^{a_E}/\sigma(E^{a_E})$. Since $E\ge3$ we have $b=\log(A/D)\ge\log(4/3)$. Thus the hypothesis of Theorem 3, even just for actual levels with $\log Y\ge X$, would force
$$
    (a_E\log E)^2\ge(1+\delta)\log(4/3)\,(H-a_E\log E).
$$
In particular the Euler component would have log size at least a constant times $\sqrt H$ on any unbounded family, also true trivially if $\log Y<X$. This is one reason to take the arithmetic hypothesis seriously as a further problem. Failure of the hypothesis would not by itself give concentrated visits.

Conversely a putative family with very different measures must admit nearly balanced odd squares by Theorem 3. Part II derives local restrictions on their prime factors. Even if the measures could always be compared as in (6), the case of **both** measures dispersed would remain. The [two-step order tests](entropy/README.md) address some of that case. No general incompatibility follows here.

