# Transfers between primes supplying the same fixed prime

**Jacob Sussman** · AI-assisted proof draft for review

Consider the group of primes on the far side of the cut in [Ancestors, Section 8](Ancestors.md#8-where-the-rank-one-problem-moves). The group can have unbounded size, so the bounded rank-one argument of [Escape](Escape.pdf) does not apply. We give a restriction that is uniform in the size of the group. It becomes strong when supplying the fixed prime uses nearly all the group's available capacity.

**The main bound uses the classical $p$-adic Subspace Theorem.** It applies to arbitrary subsets, without assumptions about a largest prime, prime paths, or the recent height conjectures. Section 5 gives a strengthening assuming the rational frame inequality. Section 6 specifies what remains open.

## 1. A weighted bound

Let $N$ be odd, with at most one prime of odd exponent (called the Euler prime when present). Fix an odd prime $r$ such that $r-1$ has an odd prime divisor. Let $\ell$ be its least odd prime divisor and put $f=\ell-1$. Write
$$
 H=\log N,\quad a_x=v_x(N),\quad h_x=\log x,\quad
 S_a(X)=1+\cdots+X^a,\quad m_{xy}=v_y(S_{a_x}(x)).
$$
Let $U$ be any product of full prime power components of $N$ excluding $r$. Indices in $U$ mean primes dividing $U$. Put
$$
 E_N=\log\frac{\sigma(N)}{\gcd(N,\sigma(N))}.
$$
This quantity bounds the total excess over the column capacities $a_y$, counted with weights $h_y$. It is $\log 2$ for a perfect number and at most $\log\tau(N)=o(H)$ for a harmonic number, since $\sigma(N)\mid N\tau(N)$. More generally $E_N=o(H)$ when $N/\gcd(N,\sigma(N))=N^{o(1)}$, by $\sigma(N)/N\le 1+H$.

An index $x$ in $U$ is active if $a_x$ is even and $d_x=\operatorname{ord}_r(x)>1$ divides $a_x+1$. For an active index set
$$
 b_x=\min\{h_x,v_r(\Phi_{d_x}(x))\log r\},
$$
where $\Phi$ denotes a cyclotomic polynomial. Set $b_x=0$ otherwise. Define
$$
 D_x=h_x-b_x,\qquad B=\sum_{x\mid U}b_x,\qquad
 R=\log U-fB=\sum_{x\mid U} R_x,\qquad R_x=a_x h_x-fb_x .
$$
Active orders are odd divisors of $r-1$, so active exponents are at least $f$. Thus $R_x\ge a_xD_x\ge0$.

**Theorem 1.** As $N$ grows, uniformly in the subset and all exponents, with $r$ fixed,
$$
 \boxed{\displaystyle
 \mathcal L=\sum_{x,y\mid U}m_{xy}h_y\min\{1,h_y/h_x\}
 \ \le\ 2fR+fE_N+o(H).}                 \tag{1}
$$
In addition
$$
 B=\sum_{\substack{x\mid U\\a_x\ {\rm even}}} m_{xr}\log r+o(H).      \tag{2}
$$
In particular if $E_N+R=o(H)$, then for each fixed $\epsilon>0$ the total internal transfer weight on $h_y\ge\epsilon h_x$ is $o(H)$, **counting all copies**. Here an internal transfer means that both $x,y$ lie in $U$. The coefficient of $R$ in (1) is $4$ for $r\equiv1\bmod 3$.

## 2. A two-variable estimate

Use [Schlickewei's $p$-adic Subspace Theorem as stated by Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf). For primitive integer vectors of log norm $O(L)$ use coordinate forms at infinity and an algebraic basis of linear forms at $r$. If the sum of $-\log|\cdot|_r$ on those forms exceeds the sum of the archimedean log costs by $\delta L$ along an infinite sequence with $L\to\infty$ and $\delta>0$ fixed, there is a fixed nonzero rational linear relation on an infinite subsequence. Every dimension and every form must be fixed first. All vectors below include the coordinate 1. We use the relation argument of [FixedPlaces, Sections 3–4](FixedPlaces.md#3-a-common-set-of-monomials). For independent variables we compare two triangles of monomials.

For any integer $x>1$ coprime to $r$, let $\alpha$ be the unique $(r-1)$st root of unity in $\mathbb Q_r$ reducing to $x$. Its order is $d_x$. Write $t_x=v_r(x-\alpha)\log r$. In particular $t_x=v_r(\Phi_{d_x}(x))\log r$ since all the roots are simple and distinct modulo $r$. The two coordinates $(1,x)$ with forms $1,x-\alpha$ give
$$
                         t_x\le h_x+o(h_x).                         \tag{3}
$$
Indeed the finitely many choices for $\alpha$ may be fixed on subsequences, and each rational line accounts for at most one $x$. For active $x$, lifting gives $m_{xr}\log r=t_x+v_r(a_x+1)\log r$. For an inactive even exponent the same contribution is at most $\log(a_x+1)$ by lifting at order one or is zero. Summing (3) proves (2), because $\sum\log(a_x+1)=\log\tau(N)=o(H)$ and any fixed bounded set of primes contributes a bounded clipping error.

**Lemma 2.** Let $d>1$ divide $r-1$, put $g=\varphi(d)$, and take $m\ge1$ fixed. Let $x,y$ tend to infinity through positive integers prime to $r$, with $x$ of order $d$ modulo $r$ and $y^m\mid\Phi_d(x)$. Then
$$
 \boxed{\displaystyle
      \frac{t_x}{h_x}\frac{t_y}{h_y}+\frac{m h_y}{g h_x}
                            \le 1+o(1).}                           \tag{4}
$$
For example if both relative depths are at least $1-\delta$ for fixed $0<\delta<1$, the entire block $y^m$ has log size at most $g(2\delta-\delta^2+o(1))h_x$. The integers need not be prime.

**Proof.** On a violating sequence fix the lifts $\alpha,\beta$ of $x,y$ and take limits relative to $L=h_x$. Write
$$
 V=\Phi_d(x)/y^m,\qquad
 (z,w,c,e)=\lim L^{-1}(h_y,\log V,t_x,t_y).
$$
Here $w=g-mz$, $c\le1$, $e\le z$ by (3), and $w\ge c$ because $v_r(V)\log r=t_x$. If $z=0$ the result follows directly from (3). Otherwise a violation requires
$$
                      gce>wz,\qquad gc>w,\qquad c,e>0.
$$
In particular $V\to\infty$.

### Excluding an algebraic relation

Suppose a nonzero polynomial over $\mathbb Q$ in $(V,x)$ vanishes infinitely often. Take an irreducible factor $P(V,X)$ along a subsequence, of $X$-degree $D>0$. Since $P$ is not a multiple of $V$, $P(0,X)$ is nonzero. It vanishes at $\alpha$ by the $r$-adic limit. The total order $\nu$ of $P$ at $(0,\alpha)$ is at most the multiplicity of $\alpha$ in this specialization, hence at most $D/g$ because $[\mathbb Q(\alpha):\mathbb Q]=g$.

Take $s=(M+1)D$ coordinates $V^i x^j$ for $0\le i\le M$, $0\le j<D$. Requiring order at least $k$ at $(0,\alpha)$ modulo $P$ costs at most $\nu k$ linear conditions over the algebraic numbers. Indeed in the space of Taylor terms of degree below $k$, subtract the dimension of the multiples of $P$, getting
$$
 \frac{k(k+1)-(k-\nu)_+((k-\nu)_++1)}{2}\le\nu k .
$$
Multiplication by the first homogeneous part of $P$ is injective, which gives the dimension used here. A linear form satisfying these conditions has saving at least $kt_x-O_M(1)$ on the given points, since $P$ vanishes and $V,x-\alpha$ both have that first-order saving. Choose a basis adapted to these nested subspaces up to $k=g(M+1)-1$. Its average saving is at least
$$
 \frac{t_x}{s}\sum_{k=1}^{g(M+1)-1}(s-Dk/g)-O_M(1)
          =\tfrac12(g(M+1)-1)t_x-O_M(1).
$$
The average archimedean cost is $(M\log V+(D-1)L)/2$. For sufficiently large fixed $M$, the Subspace Theorem forces a rational relation of $X$-degree less than $D$. This is coprime to $P$ over $\mathbb Q(V)$, so a Bézout identity forces $V$ into a fixed finite set, impossible.

The ring $\mathbb Q[X,Y,V]/(\Phi_d(X)-VY^m)$ is a domain by primitivity and linearity in $V$. It embeds in the Laurent ring in $X,Y,Y^{-1}$. After adjoining the field $\mathbb Q(X,V)$ it is a finite-dimensional domain over that field, hence a field. Thus no nonzero polynomial class can vanish on an infinite subsequence. Clearing the denominators of its inverse would give a forbidden relation in $V,x$.

### Two different triangles

For a large fixed integer $M$ use coordinates
$$
             V^i y^j x^k,\qquad wi+zj\le M,\quad i,j\ge0,
                             \quad 0\le k<g .                      \tag{5}
$$
They are independent in the ring by monicity in $X$. Their number is $s=gM^2/(2wz)+O(M)$ and the average archimedean cost divided by $L$ tends to $2M/3+O(1)$. Indeed the limiting costs are $wi+zj+k$. For any fixed $a,b>0$ the nonnegative lattice points with $ai+bj\le T$ number $T^2/(2ab)+O(T+1)$ and have mean weight $2T/3+O(1)$, by summing unit squares along the boundary or integrating the count.

At $r$ put $X=\alpha+S$, $Y=\beta+T$ and expand $V=\Phi_d(\alpha+S)/(\beta+T)^m$. The series for the coordinates are independent over the algebraic numbers by the Laurent embedding and the injectivity of expansion at a point with nonzero $Y$, which also holds after extending constants. Their coefficients are integral at $r$ since $\beta$ is a unit. Order columns $S^i T^j$ by increasing $ci+ej$, breaking ties arbitrarily. Retain the first column increasing the rank at each step until rank $s$ is reached. This requires only finitely many columns since the series are independent. Row reduction produces $s$ independent forms with algebraic coefficients whose first nonzero terms lie in those pivot columns.

For a form with pivot weight $p$, its saving divided by $L$ has lower limit at least $p$. Indeed for every $\eta>0$ sufficiently small, both actual normalized depths are at least $(1-\eta)$ times their positive limits eventually. All terms therefore save at least $(1-\eta)pL-O_M(1)$, uniformly even in the tails by the common coefficient bound after the fixed row operations. The series converge at the points in question. Let $\eta$ decrease to zero.

The mean pivot weight is at least the mean of the first $s$ lattice weights for $c,e$, which is
$$
     \tfrac23\sqrt{2sce}+O(1)
       =\tfrac{2M}3\sqrt{\frac{gce}{wz}}+O(1).
$$
This strictly exceeds the limiting cost for sufficiently large fixed $M$. The Subspace Theorem gives a forbidden relation. This proves (4). $\square$

## 3. Summing without a lower cutoff on sizes

Let $u_{xy}=\min(1,h_y/h_x)$. For active rows of exponent $f$ the output is $\Phi_\ell(x)$ and the order is $\ell$. For each fixed $0<\epsilon<1$, take all internal transfers from such rows with $u_{xy}\ge\epsilon$. Lemma 2 with $m=1$ gives
$$
 u_{xy}h_y\le\frac{h_y^2}{h_x}\le
          f\frac{h_y}{h_x}D_x+ f\frac{b_x}{h_x}D_y+o(h_x).          \tag{6}
$$
This follows by multiplying (4) by $fh_y$ and decreasing $t_x,t_y$ to $b_x,b_y$. The estimate is uniform as $x\to\infty$ in this range, since $y\to\infty$ and $h_y/h_x\le f+\log 2/h_x$. There are at most $(f+1)/\epsilon$ such copies in a row. We use $m=1$ once per copy, avoiding any uniformity assumption on $m$.

Sum (6) over these copies. The first term costs at most $f^2D_x+O_f(1)=fR_x+O_f(1)$ per row since $\sum_y m_{xy}h_y\le f h_x+\log 2$. Copies with $u_{xy}<\epsilon$ contribute at most $\epsilon\log S_f(x)$ to the left. Every other row is inactive or has $a_x\ge f+2$ and costs at most
$$
        a_x h_x+\log 2\le (1+f/2)R_x+\log 2\le fR_x+\log 2 .
$$
For the second term on the right of (6) use
$$
                 \sum_{x,y\mid U}m_{xy}D_y
          \le \sum_{y\mid U}a_yD_y+E_N\le R+E_N.                     \tag{7}
$$
There are $o(H)$ rows since their primes are distinct. The uniform errors for fixed $\epsilon$ sum to $o(H)$ by a fixed large cutoff on $x$ followed by taking the cutoff to infinity. We obtain (1) with an extra $\epsilon H+o(H)$ on the right. Let $\epsilon$ decrease after taking the normalized upper limit. This proves Theorem 1. $\square$

## 4. A lower bound from repeated descent

We now work entirely with $U$, which may itself be any positive odd integer coprime to $r$ with at most one odd exponent. Put $L=\log U$ and
$$
 J=\log\frac{\sigma(U)}{\gcd(U,\sigma(U))}-v_r(\sigma(U))\log r .
$$
Thus $J\ge0$ counts the output outside $U$ other than at $r$, **plus** any excess over the internal columns. Let
$$
 W_0=\sum_{\substack{x\mid U\\a_x\ {\rm even}}}m_{xr}\log r,\qquad
 \Delta=L-fW_0,\qquad
 M=\max_{\substack{x\mid U\ {\rm active}\\ a_x=f}}(t_x-h_x)_+ ,
$$
with empty maximum zero. In particular the Euler row is excluded from $W_0$.

**Theorem 3.** For every $\epsilon>0$ as $L\to\infty$, with constants depending only on $r,\epsilon$,
$$
             \boxed{R+J\gg_{r,\epsilon} L^{1-\epsilon},\qquad
        \Delta+J+C_r\sqrt{LM}\gg_{r,\epsilon} L^{1-\epsilon}.}        \tag{8}
$$
Here $C_r$ is a constant depending only on $r$. In particular if $J=O(1)$ and $M=O(L^{1-\delta})$ for **any** fixed $\delta>0$, then $\Delta\gg_{r,\epsilon} L^{1-\epsilon}$ for every $\epsilon>0$.

### Proof of the first bound

Fix $0<\lambda<1$ as small as needed. Choose $0<\eta<1$ so that $f(2\eta-\eta^2)<\lambda$. Call $x$ good when it is active, $a_x=f$, $b_x\ge(1-\eta)h_x$, and $x>X_0$. Call the remaining primes of $U$ bad. By (4) with $m=1$, for sufficiently large fixed $X_0$ every arrow between good rows has
$$
                             h_y<\lambda h_x .
$$
To see uniformity, if arbitrarily large cutoffs failed we would have both primes tending to infinity. Also by (3) we can require each good row to have output away from $r$ of log size at least $(f-1)h_x/2$, since its $r$ contribution is exactly $t_x$ and $S_f(x)>x^f$.

Let $G$ be the set of good primes. The total weight $\sum_{x\notin G}a_x h_x$ in $U$ is $O_{r,\lambda}(1+R)$. Indeed (as in Section 3) inactive and larger-exponent rows cost at most $fR_x$ in component weight, an active row with $x>X_0$ and $a_x=f$ failing the depth test costs at most $R_x/\eta$, and the bounded minimal rows cost a constant.

For $V\subseteq G$ put $S_V(s)=\sum_{x\in V,\ h_x\le s} h_x$, and let $T$ be the set of good targets of good rows. Put $K=1+R+J$. The preceding estimates and column capacities imply for every $s>0$
$$
   S_T(\lambda s)\ge \rho S_G(s)-C K,\qquad
                    \rho=(f-1)/(2f).                              \tag{9}
$$
Indeed after removing output at $r$, the total that misses good targets is at most the bad columns' capacity plus the exterior part of $J$ and possible overfills. Good targets can accept at most $f$ copies each before any overfill. All excess, including excess there, is covered once by $J$.

Since $T\subseteq G$, iteration gives
$$
        S_T(\lambda^j s)\ge\rho^j S_G(s)-C K/(1-\rho),\qquad j\ge1.
$$
Take $s=L$, with $S_G(L)\ge L/f-O_{r,\lambda}(K)$, and $j=\lceil\log L/\log(1/\lambda)\rceil$. Then the left side vanishes because every prime in $U$ has log greater than one. Thus
$$
              K\gg_{r,\lambda} L^{1-\log(1/\rho)/\log(1/\lambda)} .
$$
Choosing $\lambda$ sufficiently small proves the first bound in (8).

There is a refinement at smaller scales. Increase $X_0$ past $\ell$. Every $y\in T$ divides $\Phi_\ell(x)$ for a good $x$ and therefore $y\equiv1\bmod\ell$. So $\ell\mid\Phi_\ell(y)$ and $|T|\le v_\ell(U)+J/\log\ell$. In particular for any $s$ with $S_G(s)\ge c_0L$, $c_0>0$,
$$
      c_0 \rho^j L\le
         (v_\ell(U)+J/\log\ell)\lambda^j s + C K/(1-\rho).
$$
The constants in this argument are fixed **before** iterating. No accumulation of nonuniform little-oh errors is allowed in (9).

### A weighted form

For each fixed $0<\theta\le1$ one also has
$$
       \sum_{x\mid U}a_x h_x^{1-\theta}
          \ll_{r,\theta} 1+J+\sum_{x\mid U}R_x h_x^{-\theta}.
$$
Choose $\lambda^\theta\le(f-1)/(4f)$ and construct $G$ as above. Weight every outgoing copy from $x\in G$ other than at $r$ by $h_x^{-\theta}$ times its log weight. These copies contribute at least $(f-1)\sum_G h_x^{1-\theta}/2$. At good targets a copy costs at most $\lambda^\theta h_y^{1-\theta}$. At bad targets use $h_y\le(f+1)h_x$, giving cost at most $(f+1)^\theta h_y^{1-\theta}$. All excess and exterior copies cost at most $J$ since $h_x>1$. Thus the good targets within capacity take at most half the lower bound. The bad targets' weighted capacity is bounded by the right hand side by the same row estimates used above. This proves the weighted form. At $\theta=1$ this is a restriction on the exponent count even when the heights are very uneven.

### From capped to actual valuations

Call a row ordinary when its exponent is even. For an inactive ordinary row the contribution $m_{xr}\log r$ is at most $\log(a_x+1)$. For an active row of exponent above $f$, the difference $m_{xr}\log r-b_x$ is at most
$$
                         (t_x-h_x)_+ + \log(a_x+1).
$$
On either kind of row this difference times $f$ is at most $R_x/2$ except for finitely many pairs $(x,a_x)$ depending on $r$. Indeed $R_x\ge a_x h_x/f$ there. For growing $a_x$ use $t_x\le(r-1)h_x$ and for bounded $a_x$ use (3).

On each active minimal row the excess over $b_x$ is exactly $s_x=(t_x-h_x)_+$. Group them by the lift $\alpha$ at $r$. For each lift the intervals $(h_x,t_x]$ of positive length have disjoint interiors. Indeed if $x<y$ and both endpoints $t_x,t_y$ exceed $h_y$, the positive difference $y-x<y$ is divisible by a power of $r$ greater than $y$, an impossibility. Integrating the identity function over these intervals for one lift gives
$$
           \tfrac12\Big(\sum s_x\Big)^2\le
                \sum t_x s_x\le M\sum t_x .
$$
The left bound follows since moving the union to an interval starting at zero only decreases the integral. Summing over at most $f$ lifts by Cauchy–Schwarz and using $t_x\le f h_x+\log 2$ on these rows gives
$$
                    \sum s_x\le 2\sqrt{fML}.
$$
Consequently
$$
      \Delta\ge R/2-O_r(1)-2 f\sqrt{fML}.
$$
Together with the first bound this proves (8), for example with $C_r=2f^{3/2}$. For its final assertion apply (8) with an exponent strictly smaller than $\min(\epsilon,\delta/2)$. $\square$

### A stronger bound with few missing copies

Let $\mathcal S$ consist of all active rows with exponent $f$. Put
$$
 e_y=\Big(a_y-\sum_{x\mid U}m_{xy}\Big)_+,\qquad
 Q=\sum_{y\in\mathcal S}(e_y-1)_+ h_y .
$$
Thus $Q$ counts the log weight of missing copies after allowing one per column of $\mathcal S$. Then
$$
                   \frac{(R+J+Q)\log L}{L}\longrightarrow\infty .    \tag{9a}
$$
Suppose the quotient were bounded along a sequence. Then $R+J=o(L)$, and rows outside $\mathcal S$ have total component weight at most $fR$. Rows in $\mathcal S$ send $(1-1/f)L+o(L)$ away from $r$ by (2) used with $N=U$, since other rows send at most $fR+\log(1+L)$. All but $o(L)$ of this remains within $\mathcal S$ by capacity and $J$.

By (1), applied with $N=U$ using $J$ in place of $E_N$ in (7), all but $o(L)$ of this internal weight satisfies $h_x/h_y>A$ for each fixed $A>1$. Negative terms in the following sum cost at most $\log(f+1)$ per unit of weight because $h_y\le(f+1)h_x$. Hence
$$
       L^{-1}\sum_{x,y\in\mathcal S}m_{xy}h_y\log(h_x/h_y)
                                      \longrightarrow\infty .
$$
Without the prefactor, the sum equals $\sum_{\mathcal S}(\operatorname{out}_x-\operatorname{in}_x)\log h_x$ using weights $m_{xy}h_y$ restricted to $\mathcal S$. Here $\operatorname{out}_x\le(f-1)h_x+D_x+\log(S_f(x)/x^f)$, and $\operatorname{in}_x\ge(f-e_x)h_x$ minus receipts from outside $\mathcal S$ within $U$. Those receipts total at most $fR+\log(1+L)$. Since $0<\log h_x\le\log L$, the sum is at most
$$
       \big(Q+(f+1)R+2\log(1+L)\big)\log L=O(L),
$$
a contradiction. This proves (9a). If $J,Q=O(1)$ and $M=O(L/(\log L)^2)$, the last estimate in the proof of (8) now gives $\Delta\log L/L\to\infty$ as well.

## 5. Repeated copies under an additional height hypothesis

The following strengthening assumes the rational frame inequality [(F)](Jets.md#2-the-exact-height-input) from the [external formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). We do not claim independent verification of that input. In fact, only the one-variable radical bound below is needed.

In the setting of Section 4 we have
$$
 \sum_{\substack{x,y\mid U\\m_{xy}\ge2}}m_{xy}h_y
                                      \le f R+o(L).                 \tag{10}
$$
For an active minimal row the one-variable bound is
$$
       \sum_{p\mid\Phi_\ell(x)}(v_p(\Phi_\ell(x))-1)\log p
                                              \le h_x+o(h_x).
$$
To derive it from (F) use scale $h_x$ and the derivation $X\,d/dX$ at the varying prime $x$. Use $X$ everywhere except at primes where $v_p(\Phi_\ell(x))>v_p(\Phi_\ell'(x))$. At those primes use $\Phi_\ell(X)$. They do not divide $x$, and the determinant there is $x\Phi_\ell'(x)/\Phi_\ell(x)$. Taking the positive part in this way makes the total log gain before truncation exactly
$$
       \log\Phi_\ell(x)-\log\gcd(\Phi_\ell(x),\Phi_\ell'(x)).
$$
The gcd divides the fixed nonzero resultant. This selection matters because the derivative alone can have large valuations even where the polynomial has small valuation. The original slot costs $h_x$ at $x$, and the new slots cost at most the full log radical. This gives the displayed bound.

Remove the repeated contribution at $r$, which is $t_x-\log r\ge b_x-\log r$. Using $m\le2(m-1)$ for $m\ge2$ leaves at most $2D_x+o(h_x)$ for the internal repeated transfers. This is at most $R_x+o(h_x)$ since $f\ge2$. For other rows use the full bound $fR_x+\log 2$ as in Section 3. Summing gives (10).

## 6. What this says about a single exit

Suppose $N$ is odd perfect, $r\mid N$, and all odd output from $U$ outside $U$ goes to $r$. Exact column balance gives $0\le J\le\log 2$. Thus (8) applies without any height conjecture. If $\Delta\le L^{1-\delta}$ along a sequence for some fixed $\delta>0$, then necessarily
$$
             M\gg_{r,\epsilon} L^{1-\epsilon}\quad
                               \text{for every }\epsilon>0 .
$$
Apply the second bound with exponent below $\min(\epsilon/2,\delta)$. This forces at least one active minimal prime with $\log x\gg_{r,\epsilon}L^{1-\epsilon}$, since $t_x\le f h_x+\log 2$. This need not be a fixed positive fraction of $L$.

In the regime of [Ancestors, Section 8](Ancestors.md#8-where-the-rank-one-problem-moves), take its fixed $r$ and complementary $U$ along the indicated subsequence. The earlier conditional argument there gives $v_r(\sigma(U))\log r=a_r\log r+O(1)\gg H$, and the possible Euler row contributes $o(H)$ at $r$. Indeed a prime of log size comparable to $H$ contributes negligibly there by that argument. For the other case use $m_{xr}\log r\le(r-1)h_x+\log(a_x+1)$. Here $r-1$ must have an odd prime divisor, since otherwise the ordinary contributions total at most $\log\tau(N)=o(H)$ by lifting. Hence $W_0=a_r\log r+o(H)$ and $L\asymp H$.

If $L=f a_r\log r+o(H)$, (2) gives $R=o(H)$. The internal weight is
$$
              \log\sigma(U)-v_r(\sigma(U))\log r-J
                     =(f-1)a_r\log r+o(H).
$$
For each fixed $\epsilon>0$, all but $o(H)$ of this weight goes to targets with $h_y<\epsilon h_x$ by (1). Under the extra input of Section 5, all but $o(H)$ also has multiplicity one.

For $f=2$, having at least one internal incoming copy at each active square would give $Q=0$ in (9a). Internal receipt was one of the conditions used for the bounded group in Escape. It has not been proved for this complementary group.

**Limitations.** The descent estimate rules out a fixed power saving in the capped discrepancy for a single exit. It allows $R=L/\sqrt{\log L}$, for instance, even if $Q=0$. For actual valuations one must also control $M$. The Euler contribution must be tracked separately at any quantitative scale. Most importantly there is no proof that the group must be near its minimum size in the first place. These restrictions do not resolve the odd perfect number or restricted Ore questions.

## 7. Finite checks

Run the [plain JavaScript checker](source/ReturnsAtOne-source/verify.mjs) with `node verify.mjs`. A V8 run gave the following counts.

| Check | Instances |
|---|---:|
| Exact geometric sums tested against lifting | 107,997 |
| Positive contributions among them | 14,049 |
| Active minimal rows exceeding the cap in the interval test | 24 |
| Products of full prime powers with column and telescoping checks | 352 |
| Nonzero internal arrows in those products | 9,169 |
| Steps testing the geometric error sum in (9) | 17,600 |
| Truncated coefficient matrices modulo 211 | 81 |
| Independent pivot columns selected | 3,348 |
| Polynomial gcd and derivative valuation checks | 1,000 |
| Cases with $v_\ell(\Phi_\ell'(x))>v_\ell(\Phi_\ell(x))>0$ | 32 |

The matrices use orders 3, 5 and 7, multiplicities 1 through 3, and three pairs of weights. In 72 cases the pivot weights strictly exceed the lower bound from the first lattice weights. The integer arithmetic and modular rank tests are exact. Log comparisons use floating point tolerances. No finite test here verifies the asymptotic estimates, the additional frame hypothesis or the nonexistence of odd perfect numbers.
