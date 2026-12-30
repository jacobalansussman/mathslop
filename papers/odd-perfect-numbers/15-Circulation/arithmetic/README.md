# Stationary density from denominator bounds on nested cuts

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

The earlier [conductance argument](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/12-Cancellation/Cut-conductance-bridge-2026-12-21.md) needed both a denominator hypothesis and control of a stationary density. Here a denominator estimate just on a nested family supplies the density control. Even a sufficiently strong square-root estimate suffices. We do **not** establish that hypothetical odd perfect numbers satisfy that estimate. The unconditional content is an alternative between small cut denominators and a bounded density ratio.

## 1. The two flows

Let $N$ be odd perfect, $S$ its set of primes, $a_i=v_i(N)$ and $E$ the unique prime with odd exponent. Define
$$
 h_i=a_i\log i,\quad s_i=\sigma(i^{a_i}),\quad
 P_{ij}=v_i(s_j)/a_i,\quad M_{ij}=h_i P_{ij},\quad
 b_i=\log(s_i/i^{a_i}),\quad B=\log 2 .
$$
The row sums of $M$ are $h_i$. The column sums are $h_i+\delta_i$ with $\delta_i=b_i-B{\bf1}_{i=E}$ by factorization. Here $b_i>0$ and $\sum b_i=B$. Every positive entry in row $i$ is at least $\log i$. The matrix $P$ is stochastic and irreducible. Indeed if a nonempty proper set were closed, its product of exact prime powers would divide its own divisor sum despite having abundancy strictly between one and two.

Write $\pi$ for the stationary probability and $r_i=\pi_i/h_i$. This is the reciprocal of the earlier potential. For any nonempty $U\subseteq S\setminus\{E\}$ put
$$
 A_U=\prod_{i\in U}i^{a_i},\quad H(U)=\log A_U,\quad
 D(U)=\frac{A_U}{\gcd(A_U,\sigma(A_U))},\quad L(U)=\log D(U).
$$
Exact balance gives
$$
 M(U,U^c)=L(U),\qquad M(U^c,U)=L(U)+b(U),\quad
 b(U)=\sum_{i\in U}b_i.
$$
Indeed the missing valuation of $i$ in $\sigma(A_U)$ is supplied exactly outside $U$. In particular $L(U)\ge\log 3$.

Stationarity says $\sum_i M_{ij}r_i=h_jr_j$. A minimum at any $j\ne E$ is impossible since $\delta_j>0$. For $u\ge r_E$, take $U=\{i:r_i>u\}$. Comparing weighted flow in both directions gives
$$
 \sum_{i\in U,j\notin U}M_{ij}(r_i-u)
 +\sum_{i\notin U,j\in U}M_{ij}(u-r_i)=u b(U).                 \tag{1}
$$
If $M_{ij}>0$ and $r_i>r_j$, set $u=r_j$. Then
$$
 \frac{r_i}{r_j}\le 1+\frac B{\log i}.                         \tag{2}
$$

## 2. One estimate at every truncation

Fix $\lambda>1$, put $t=\lambda r_E$, and define
$$
 g_i=\min(r_i,t),\qquad x_i=\frac{g_i-r_E}{t-r_E},\qquad
 \beta=B\frac{\lambda+1}{\lambda-1},\qquad H_*=\sum_{r_i\ge t}h_i.
$$
Thus $0\le x_i\le1$, and $x_E=0$. For the directed energy we claim
$$
 \mathcal D(x)=\sum_{ij}M_{ij}(x_i-x_j)^2\le\beta.             \tag{3}
$$
To see this let $\psi(v)=\int_0^v\min(w,t)\,dw$. For $v,w\ge0$ one has
$$
 2[\psi(v)-\psi(w)-(v-w)\min(w,t)]\ge
 (\min(v,t)-\min(w,t))^2.
$$
This follows by splitting at $t$, with equality when both values are below $t$. Sum with $v=r_i,w=r_j$ and weights $M_{ij}$. The row and column sums and stationarity give the left side exactly as
$$
 2\sum_j\delta_j(r_jg_j-\psi(r_j))=\sum_j\delta_j g_j^2
 \le B(t^2-r_E^2).
$$
Division proves (3). In particular the right side is independent of the largest stationary density.

## 3. What a large region of high density forces

Assume $H_*>0$. For $0\le z<1$ put $U_z=\{i:x_i^2>z\}$. These are nested upper level sets of $r$, all excluding $E$ and containing every vertex of density at least $t$. Let $m=\sum_i h_i x_i^2=\int_0^1 H(U_z)\,dz$. We have
$$
 \int_0^1 L(U_z)\,dz=\sum_{ij}M_{ij}(x_i^2-x_j^2)_+
 \le\sqrt{\beta m}.                                           \tag{4}
$$
For the bound write $d=\mathcal D(x)$ and $v=\sum_i\delta_i x_i^2\ge0$. The signed sum is $-v$. The absolute sum is at most $\sqrt{d(4m+2v-d)}$ by Cauchy–Schwarz applied to $|x_i-x_j|(x_i+x_j)$. The positive part therefore sums to at most $\sqrt{dm}$, since
$(2\sqrt{dm}+v)^2-d(4m+2v-d)=4v\sqrt{dm}+(v-d)^2$.

**Unconditional alternative.** Some upper level set $U$ of mass at least $H_*$ satisfies
$$
 \frac{L(U)}{H(U)}\le \sqrt{\frac{\beta}{H_*}}.
$$
Indeed the ratio of the integrals is at most $\sqrt{\beta/m}$.

**Linear profile.** If every such level set obeys $L(U)\ge\kappa H(U)-C$ with $\kappa>0$, $C\ge0$, then $\kappa m-C\le\sqrt{\beta m}$, so
$$
 H_*\le \left(\frac{\sqrt\beta+\sqrt{\beta+4\kappa C}}{2\kappa}\right)^2. \tag{5}
$$

## 4. Weaker profiles also suffice

Suppose $L(U)\ge F(H(U))$ for all nonempty strict upper level sets excluding $E$, with $F$ positive and nondecreasing. If $H_*>0$, then
$$
 1\le 2\beta\sum_{\substack{j\ge0\\2^j H_*\le\log N}}
          \frac{2^j H_*}{F(2^j H_*)^2}.                        \tag{6}
$$
Use the levels $V_s=\{i:x_i>s\}$ for $0\le s<1$. For $a=2^jH_*$ the levels where $a\le H(V_s)<2a$ form an interval by monotonicity. Ignore zero widths. For an interval with endpoints $l,u$, put $y_i=\min((x_i-l)_+,u-l)$. Integration gives
$$
 (u-l)F(a)\le\int_l^u L(V_s)\,ds
 =\sum_{ij} M_{ij}(y_i-y_j)_+
 \le \sqrt{2a\,\mathcal D(y)}.
$$
The final inequality uses that positive terms start at vertices with $x_i>l$. Their total row mass is at most $2a$, by the right limit at $l$ on this finite graph. For each edge all the interval increments have the same sign and sum to $x_i-x_j$, so the energies sum to at most $\mathcal D(x)$. The widths sum to one. Apply Cauchy–Schwarz across intervals to obtain (6).

Thus $H_*$ is bounded whenever $\int_1^\infty F(v)^{-2}dv<\infty$, since the sum of $a/F(a)^2$ is at most twice that integral starting at $H_*/2$. This applies to $\sqrt v\,(\log(2+v))^{1/2+\epsilon}$ times any fixed positive constant. For $F(v)=c v^\alpha$ with $\alpha>1/2$, (6) gives
$$
 H_*^{2\alpha-1}\le\frac{2\beta}{c^2(1-2^{1-2\alpha})}.
$$
These hypotheses may be imposed only above a fixed mass cutoff. If $H_*$ is smaller than the cutoff the desired boundedness already holds. The argument does not settle the critical profile $c\sqrt v$.

## 5. A concrete conditional consequence

Any fixed bound on $H_*$ gives a dimension-independent bound on $R=\max r_i/r_E$. If there are at most $k$ vertices with $r_i\ge t$, take a simple directed path from a maximizer to $E$ and stop when $r_i<t$. Apply (2) to decreasing edges and discard increases. The starting primes of the edges are distinct. For $p_j$ the $j$th odd prime,
$$
 R\le\lambda\prod_{j=1}^k(1+B/\log p_j).                       \tag{7}
$$
Also $2\sum_{j=1}^k\log p_j\le H_*$ when $k$ is the actual count, since every vertex counted is ordinary.

For example, assume the earlier cubic cut conjecture on just the nonempty upper level sets of $r$ excluding $E$,
$$
 \sum_{i\in U}(a_i-1)\log i\le 16\log 10+3L(U).
$$
Then $\kappa=1/6$, $C=(16/3)\log 10$. At $\lambda=3$, (5) gives $H_*<165$. The first 24 odd primes have twice their log sum above 165. Thus at most 23 primes can have $r_i\ge3r_E$, and (7) gives $R<327$. See [the check](check.py) for rational bounds on all rounding.

For any nonempty Euler-free set $W$, the stationary conductance is now bounded by
$$
 \frac{\sum_{i\in W,j\notin W}\pi_iP_{ij}}{\pi(W)}
 \ge \frac{L(W)}{327 H(W)} .
$$
If the cubic estimate holds on **all** such sets, then $L(W)\ge\max(\log3,H(W)/6-C)$ and this lower bound is at least $\log3/[1962(C+\log3)]$. This also bounds the usual conductance of the chain from below, by using the complement if a set of stationary mass at most one half contains $E$. The two stationary cut flows agree.

The bound concerns circulation across cuts. Even fast escape from every small set is compatible with an irreducible finite chain. Neither the stationary estimate nor a positive conductance bound contradicts perfection on its own.

## 6. A sharp limitation of the abstract flow argument

The logarithmic endpoint really can fail if only the two flows and their drift are retained. The following family satisfies $L(U)\ge(2/5)\sqrt{H(U)\log(2+H(U))}$ for **every** nonempty set avoiding the special vertex. Its stationary density ratios tend to infinity. Here $L$ is outgoing mass and $H$ is row mass. The example makes no claim that these are logarithms of actual divisor products.

Normalize $B=1$. Take vertices $0,\ldots,n$ with special vertex $0$. Give vertex $n$ drift parameter $b_n=1/2$ and each earlier vertex $b_i=1/(2n)$. For $1\le i\le n$ put
$$
 d=n+1-i,\quad k_d=1+\lfloor\log_2 d\rfloor,\quad c_d=2d k_d,\qquad
 M_{i,i-1}=c_d,\quad M_{i-1,i}=c_d+\sum_{j=i}^n b_j.
$$
All other entries vanish. Row totals define $h$. Column totals minus row totals equal $b_i-{\bf1}_{i=0}$, and every positive entry exceeds $B$. For $U$ avoiding $0$, take $i=\min U$ and the corresponding $d$. Then $L(U)\ge c_d$ and $H(U)\le d(2c_d+1)\le5d^2k_d$. Since $k_d\le d$ and $d<2^{k_d}$, we have $\log(2+H(U))\le\log(7d^3)\le5k_d$. These bounds give the stated profile.

Weighted balance on each edge yields
$$
 \frac{r_n}{r_0}=\prod_{i=1}^n\left(1+\frac{\sum_{j=i}^n b_j}{c_{n+1-i}}\right)
 \ge\prod_{d=1}^n\left(1+\frac1{4d k_d}\right).
$$
The logarithm of the right side is at least $\sum_{d=1}^n 1/(8d k_d)$. Each complete block $2^{k-1}\le d<2^k$ contributes at least $1/(16k)$, proving divergence. Thus in the logarithmic family of profiles, Section 4 reaches the threshold allowed by the abstract model. Any endpoint result for divisor sums will require additional structure.
