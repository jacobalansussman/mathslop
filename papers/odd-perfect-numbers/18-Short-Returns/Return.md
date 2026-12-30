# Short returns to an arbitrary prime force branching or new orders

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The proposed obstruction

Let $N$ be odd perfect. Index its components by their prime bases. Put
$$
 a_i=v_i(N),\quad h_i=a_i\log i,\quad s_i=G_{a_i+1}(i)=\sigma(i^{a_i}),
 \qquad G_d(z)=1+z+\cdots+z^{d-1}.
$$
There is one Euler prime $E$ of odd exponent, since $\sigma(N)=2N$ has one factor of two. From prime $i$ choose one copy of $i$ uniformly and move to the component that supplied it. Thus the transition matrix and its log weights are
$$
 P_{ij}=v_i(s_j)/a_i,\qquad M_{ij}=h_i P_{ij}.
$$
By exact factorization the row sums of $M$ are $h_i$, and the column sums are $h_j+b_j-(\log 2){\bf1}_{j=E}$, where $b_j=\log(s_j/j^{a_j})>0$ and $\sum b_j=\log 2$. When describing delivery we reverse the arrows of the walk.

Start at **any** prime $p$ of $N$, put $s=h_p$ and let $\tau$ be its first positive return. Fix integers $D,L\ge2$, $k\ge0$. Choose an arbitrary set $\mathcal A$ of at most $k$ odd primes, depending on $N,p$. Call the first supplier $x$ covered if at least one of the following holds.

* $x=E$.
* The multiplicative order of $x$ modulo $p$ differs from $a_x+1$.
* Some $\ell\in\mathcal A$ divides $a_x+1$.

Consider the event $\mathcal C$ that $\tau\le D$, that $X_1$ is covered, and that **every transition after the first**, up to and including the return, has probability at least $1/L$. There is no restriction on the probability of the first step or on the number of choices at that step.

**Theorem.** There exists an explicit constant $\delta(D,L,k)>0$ such that
$$
               1-\Pr_p(\mathcal C)+1/s\ \ge\ \delta(D,L,k).          \tag{1}
$$
In particular a short return with bounded intermediate exponents has a uniform gap from certainty as $s\to\infty$. Take $L=K$ for an exponent ceiling $K\ge2$ and take all odd primes up to $K+1$ in the list. Every nonzero transition from an intermediate vertex then has probability at least $1/K$. This conclusion allows any mixture of lengths from 2 through $D$.

The stronger form (1) even allows unbounded intermediate exponents. For example if $p-1$ has at most $k$ distinct odd prime divisors, include them in the list. Every supplier is then covered since each ordinary length is odd and a full order divides $p-1$. For large $s$, a positive fraction of excursions must either last longer than $D$ or use a transition below $1/L$ after leaving $p$.

For arbitrary $p$ with $s\to\infty$, if the first two alternatives (delay or a small transition) have combined probability $o(1)$, the uncovered first suppliers must have probability at least $\delta(D,L,k)-o(1)$ for **every** choice of list. Each such supplier has full order $a_x+1\mid p-1$ coprime to the chosen primes. Consequently $\omega(p-1)$ must grow without bound. This need not put most of the mass outside a fixed list.

The [earlier return argument](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/14-Global-Incompatibility/RETURNS.md) tests a prescribed time. Here bounded time, a list of prime divisors of lengths and the probabilities of later steps are traded against one another. The proof also applies to countable systems with each exponent finite, exact prime balance, one factor of two and total abundancy two.

## 2. Outline and constants

A nearly certain return of the indicated type would produce a set with little outside supply. Order its vertices by the number of steps still needed to reach $p$. At the outermost level almost all output must go to $p$. A spacing argument compresses the covered part of that level to at most $k+1$ representatives, up to a controlled error in log size. Include the suppliers reached by the large transitions from these representatives. Repeat at the next level. A bounded set retaining most of the original demand would then have too small a denominator in its abundancy.

The following constants are chosen for simplicity. They are extremely conservative.
$$
 \begin{aligned}
 m &= 1+(k+1)\sum_{t=1}^{D-1}\sum_{j=0}^{t-1}L^j,\qquad A=10^7(k+1),\\
 F &= 32D L^{D-2}+\log(3m),\\
 \delta(D,L,k)&=F^{-2}\big(4^{-m} A^{-2}\big)^{2\cdot 8^{D-1}} .
 \end{aligned}                                                     \tag{2}
$$

We first prove the single-level estimate, independently of any walk. The fixed-length ingredient makes the earlier [polynomial spacing argument](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/spacing/README.md) quantitative. We will also need orders whose sizes are unbounded.

## 3. Quantitative spacing at one prime length

Let $d=c+1$ be an odd prime, $x<y$ distinct odd primes different from $p$. For $w=x,y$ use
$$
 u_w=v_p(G_d(w))\log p,\qquad v_w=\log G_d(w)-u_w .
$$
Assume $v_w\le(\log w)/4$. Write $l=\log x$, $Y=\log y$. Then
$$
                 l^2\le 100 Y (v_x+v_y+\log(2d)).                   \tag{3}
$$

Both valuations are positive. The case $p=d$ is impossible, since the valuation would be at most one by lifting the exponent, and $(d-1-1/4)\log3>\log d$. Thus both bases have order $d$ modulo $p$, $p>d$, and $y\equiv x^j\bmod p$ with $1\le j\le c$. Write $\lambda=Y/l$ and $n=\lfloor\lambda+1/(2c)\rfloor\ge1$. For $G=G_d$, take the remainder $U$ modulo $G^n$ of
$$
                  z^j\sum_{i=0}^{n-1}\binom{-j/d}{i}(z^d-1)^i .
$$
Then $U\equiv z^j\bmod G$, $G^n\mid G(U)$ over the rationals and $\deg U\le cn-1$. Indeed the binomial identity gives $U^d\equiv1\bmod G^n$, and $U-1$ is coprime to $G$.

**Coefficient cost.** Put $B=d^{2n}$. Each binomial coefficient used has denominator dividing $B$. For primes other than $d$, the product of the $i$ consecutive terms of an arithmetic progression of step $d$ contains at least the valuation in $i!$, by counting multiples of every prime power. At $d$ the cost is at most $i+v_d(i!)\le2i$. The polynomial before taking the remainder, multiplied by $B$, has coefficient norm (sum of absolute values) at most $B2^n$ since $j/d<1$. It has degree at most $dn-1$. In division by the monic $G^n$, the quotient has at most $n$ coefficients. Reversing the polynomials computes it using the first $n$ coefficients of
$$
                 (1-z)^n(1-z^d)^{-n}.
$$
Their norm is at most $2^{3n}$, by the binomial expansion and $\sum_{r=0}^{n-1}\binom{n+r-1}{r}=\binom{2n-1}{n-1}$. It follows that $BU$ is integral with norm at most $C=2B\,2^{4n}d^n$, and $\log(4C)\le10n\log(2d)$.

**From a congruence to equality.** The bases $y,U(x)$ agree modulo $p$ and are roots of $G$ modulo the common prime power whose log is $\min(u_y,n u_x)$. The denominator is a unit at $p$. Simplicity of the root, or the divided difference of $G$, gives the same congruence between the two bases at this power. Now
$$
        \min(c\lambda,cn)\ge\max(\lambda,cn-1)+1/4 .
$$
Indeed $\lambda\in[n-1/(2c),n+1-1/(2c))$ and $\lambda\ge1$. If $l/4>n(v_x+v_y)+\log(4C)$ then $B(y-U(x))$ is strictly smaller in absolute value than the modulus, and is therefore zero.

This equality is impossible under the same size condition. For $n=1$ the remainder is $z^j$ if $j<c$ and $-1-z-\dots-z^{c-1}$ otherwise. None can give $y>x$ at the stated $\lambda<2$. For $n\ge2$, differentiation gives $G^{n-1}\mid U'$ since $G'(U)$ is coprime to $G$. Therefore $\deg U\ge c(n-1)+1\ge\lambda+1/4$. At $x>4C$ the leading term of $BU$ exceeds twice the total absolute contribution of the lower terms. Thus $|U(x)|\ge x^{\deg U}/(2B)>y$, a contradiction. Consequently $l\le4n(v_x+v_y+10\log(2d))$. Using $n\le2Y/l$ proves (3).

## 4. Compressing a group of suppliers

Take distinct ordinary bases $x\ne p$ of lengths $d_x=a_x+1$ and write
$$
 u_x=v_p(s_x)\log p,\quad v_x=\log s_x-u_x,\quad
 V=\sum v_x,\qquad \sum u_x\le s .
$$
Suppose each base is covered. If $z=(1+V)/s\le1$, we can select at most $k$ bases so that
$$
               \sum_{\rm unselected} h_x\le10^6(k+1)s z^{1/8}.       \tag{4}
$$
An Euler vertex, if present, can simply be selected in addition. The same estimate holds with $z$ replaced by any larger number at most one.

First discard bases with $u_x=0$ or order $r<d_x$. If $u_x>0$ then $r\mid d_x$, and in the latter case $r\le d_x/3$. Lifting the exponent bounds $u_x$ by $\log G_r(x)+\log(d_x/r)$. For $d_x\ge9$ this is at most $(2d_x/3)\log x\le3h_x/4$, using $\log d_x\le d_x(\log3)/3$. For $d_x=3,5,7$ a proper order is one and $u_x\le\log d_x\le3h_x/4$. Thus these discards cost at most $4V$ in log size.

Assign each remaining base to one chosen prime $\ell$ dividing $d_x$, using a single label even when several are available. Fix $T=12z^{-1/8}$. We treat the two ranges separately.

**Labels $\ell\le T$.** For composite $d_x$, the factor $G_{d_x/\ell}(x)$ of $s_x$ is prime to $p$ by the full order. Thus $v_x\ge(d_x/\ell-1)\log x$, which pays for $h_x$ with multiplier at most $2T$. Otherwise $d_x=\ell$ is prime. Discard terms with $v_x>(\log x)/4$ at cost at most $4T$ times their loss. For each such prime length select the largest remaining base $y$. Every other base of that length satisfies
$$
             \log x\le 10\sqrt{(s+V)(V+\log(2T))}
$$
by (3) and $\log y\le s+V$. In each residue class modulo $p$ the ordered logs increase by a factor at least $7/4$. Indeed two bases in this class agree modulo the smaller of their associated powers of $p$ by simple root lifting. The log of this modulus is at least $(\ell-1-1/4)$ times the smaller log. There are at most $\ell-1$ classes. Summing geometric series bounds the total remaining height per label by $30T^2\sqrt{(s+V)(V+\log(2T))}$.

**Labels $\ell>T$.** Discard $v_x>h_x/10$ at cost at most $10V$. Put $l_x=d_x\log x$. Then $u_x\ge(9/10)(1-1/d_x)l_x\ge(4/5)l_x$. For two remaining bases of the same label with $l_x\le l_y$, the [common-order inequality](dispersion/README.md) gives
$$
                 l_x+l_y/\ell>2\min(u_x,u_y)\ge(8/5)l_x.
$$
Here their two orders share $\ell$, and using the full gcd in place of $\ell$ can only strengthen the restriction. Thus the ordered $l_x$ increase by a factor greater than $\ell/2$. Select the largest. The sum of the others is at most $1/(\ell/2-1)$ times the largest. Since $l_x\le(3/2)h_x$, the discarded tail over all large labels has height at most $5(s+V)/T$.

Together the costs are bounded by
$$
 (14+6T)V+30 k T^2\sqrt{(s+V)(V+\log(2T))}+5(s+V)/T.
$$
Use $s+V\le2s$, $V+\log(2T)\le T(1+V)$ and the chosen $T$ to obtain (4).

## 5. Extracting levels when the return time can vary

Write $\epsilon=1-\Pr_p(\mathcal C)$, $t_0=\sqrt{\epsilon+1/s}$ and $z_0=F t_0$. If $z_0\ge1$ the theorem holds. Assume $z_0<1$. Call an edge large when its transition probability is at least $1/L$. For $x\ne p$ let $g_t(x)$ be the probability of reaching $p$ within $t$ steps using only large edges before and including the hit. Use $g_0(x)=0$ there and boundary value $g_t(p)=1$. For $1\le t\le D-1$ put
$$
       B_t=\{x\ne p:g_t(x)\ge1-\eta_t\},\qquad
       \eta_t=L^{D-1-t} t_0,\qquad \eta=\eta_1<1/2 .
$$
Assign a vertex in $B_*=\bigcup_t B_t$ the smallest level $t$ for which it belongs. A large edge from a level-$t$ vertex goes to $p$ or to a vertex of strictly lower level. Indeed a successor other than $p$ must satisfy $1-g_{t-1}\le L\eta_t$. At level one this excludes all such successors. The total probability of small edges from any vertex of $B_*$ is at most $\eta$. These facts follow by conditioning the failure probability on the first step.

Write $h(S)=\sum_{x\in S}h_x$. We claim $h(B_*)\le4Ds$. To see this, let $f_u(i)$ be the probability of first hitting $p$ at time $u$, including time zero and without restricting the edges. Then $f_0={\bf1}_p$ and $f_{u+1}={\bf1}_{i\ne p}(Pf_u)(i)$ in coordinate notation. The column sums give
$$
              \sum_i h_i f_u(i)\le s+\sum_{v<u}\sum_i b_i f_v(i)
                                 \le s+\log2
$$
by disjointness of hitting times. Sum over $1\le u<D$ and use that the total hitting probability is at least $1-\eta$ on $B_*$. This also proves finiteness of $B_*$ in a countable system.

Let $U=\{p\}\cup B_*$. The total mass $J_U=\sum_{i\in U,j\notin U} M_{ij}$ satisfies
$$
                  J_U\le s\epsilon/t_0+\eta h(B_*).                  \tag{5}
$$
Indeed a first step outside $U$ has conditional failure probability at least $t_0$, and all other exits use small edges. The total mass delivered by vertices of $U$ to odd primes outside it is at most $J_U+\log2$ by the column sums. There is also at most $\log2$ delivered to 2. This is where near return of a walk becomes a restriction on the actual factorizations.

## 6. Reducing the levels and closing the estimate

Keep $p$. Process levels $D-1$ down through 1. At each level consider only vertices not already kept. Select the Euler vertex if present and choose at most $k$ covered ordinary representatives by (4). Keep each new representative and everything reachable from it by large transitions until reaching $p$, stopping there. This costs at most $\sum_{j=0}^{t-1}L^j$ vertices per representative at level $t$, by strict decrease and the row sums. The final set $S$ has at most $m$ vertices and is closed under large edges except at $p$.

Here are the loss estimates justifying the algorithm. Let $R$ denote the combined height already left out at higher levels, initially zero. For the remaining vertices at the current level, the sum $V$ of logs of all their output factors other than $p$ satisfies
$$
              V\le J_U+2\log2+\eta h(B_*)+R .                       \tag{6}
$$
Indeed outside deliveries and the factor two have already been bounded. For deliveries to $y\in B_*$, the corresponding transition from $y$ is either small, with total charge at most $\eta h(B_*)$, or large. In the latter case $y$ lies at a higher level. It cannot already be kept, because then its large successor would also be kept. All such deliveries cost at most $R$. Finally the **uncovered** ordinary rows at this level have total height at most $V+s\epsilon$, since all their deliveries to $p$ give failed first steps.

For explicit accounting define
$$
 Z=\frac{R+J_U+2\log 2+\eta h(B_*)+s\epsilon+1+\log(3m)}s .
$$
Initially $Z\le z_0$ by (5), $h(B_*)\le4Ds$, $1/s\le t_0$ and $\epsilon\le t_0$. At any stage with $Z\le1$, the total increment of $R/s$ is at most $Z+10^6(k+1)Z^{1/8}$ by (4) and (6). Thus the updated value is at most $A Z^{1/8}$. After $j$ levels this gives the upper bound $A^2 z_0^{1/8^j}$ as long as all prior stages have value at most one.

If $A^2 z_0^{1/8^{D-1}}<4^{-m}$, the calculation remains valid throughout and gives final $Z<4^{-m}$. Additional transitions leaving $S$ into $U\setminus S$ have total mass at most $R+\log2$ by the column sums. It follows that $J_S\le J_U+R+\log2$. Thus $J_S+\log(3m)\le sZ$. The [finite-set denominator argument](cycles/README.md) gives
$$
             s\le h(S)\le 4^m(J_S+\log(3m))\le4^m s Z ,
$$
a contradiction. The coarse denominator inequality also holds for the entire finite support. Indeed before each of the $2|S|$ opening and closing events in that argument, the rational approximation differs from the true abundancy by parity when any component is open, and by strict monotonicity otherwise. The same comparison works with true abundancy two and reduced denominator one. Each event at most doubles the running denominator budget.

We conclude $A^2 z_0^{1/8^{D-1}}\ge4^{-m}$, giving (1) with (2).

## 7. What this leaves open

The conclusion concerns a **union** of return paths. A first step may have arbitrarily many choices. A later step of small probability can still be part of a very likely return event when summed over many paths. The proof permits such dispersion, arbitrarily long delays, or use of prime factors of orders outside every bounded list. It supplies no contradiction for bounded starting height. The explicit constants illustrate uniformity and are too small for a practical numerical cutoff.

For instance, near a four-step return at 3 with exponent-one Euler prime, use the empty list since the specified first step is to $E$. As $h_3\to\infty$, a positive share must then have a small transition for every fixed threshold $1/L$ if that return pattern has probability tending to one. The [specialized argument](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/Intermediate.md) gives more detail at that particular endpoint. The present obstruction works for arbitrary starting primes and mixed durations.

[Reproducible checks](Learning.md) accompany the proof. These are finite controls. No independent formal verification or resolution of the odd perfect number problem is claimed.
