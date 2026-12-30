# How many small components can feed the same prime?

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. A restriction on dispersion

Consider any sequence of finite collections of distinct odd prime bases $q$, each with an even exponent $c_q\ge2$. Write
$$
 d_q=c_q+1,\quad h_q=c_q\log q,\quad R=\sum_q h_q,\quad h_* = \max_q h_q,
 \qquad G_d(x)=1+x+\dots+x^{d-1}.
$$
Let $p$ be an odd prime outside the collection, allowed to vary, and $j_q=v_p(G_{d_q}(q))$. Assume
$$
 p\to\infty,\qquad R\to\infty,\qquad h_*=o(R),\qquad
 \sum_q\big(\log G_{d_q}(q)-j_q\log p\big)=o(R).                    \tag{1}
$$
Thus no one component carries a fixed fraction of the log size, and the components collectively send almost all of it to one prime. No perfection assumption is required.

**Proposed theorem.** Under (1), with $\omega$ counting distinct prime factors,
$$
 \omega(p-1)\ge(1-o(1))R/h_*,\qquad
 \log p\ge(1-o(1))(R/h_*)\log(R/h_*).                                \tag{2}
$$
For every fixed $t>0$,
$$
 \frac1R\sum_{h_q\le t\sqrt R\log R}h_q\le 4t^2+o(1).
                                                                         \tag{3}
$$
If one fixed prime $f$ with a varying exponent $a$ supplies almost the full demand as well, in the precise sense
$$
 a=O(R),\quad e_q=\min\{c_q,v_q(G_{a+1}(f))\},\qquad
 \sum_q(h_q-e_q\log q)=o(R),                                            \tag{4}
$$
the upper bound in (3) improves to $2t^2+o(1)$. In particular $h_*\ge(1/2-o(1))\sqrt R\log R$ under (1), and
$$
                    h_*\ge(1/\sqrt2-o(1))\sqrt R\log R
                                                                         \tag{5}
$$
under (1) and (4). The lower bounds follow by taking any fixed $t$ below the asserted constant and arguing on a contrary subsequence.

Even though every share vanishes, the distribution cannot be arbitrarily flat. The two-sided variant applies to the middle of a four-step return in the [quarter-bound argument](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/Fermat.md). Section 5 gives a stronger family of tests.

## 2. A finite separation inequality

Take distinct primes $x,y$ with $d_x=\operatorname{ord}_p(x)$ and $d_y=\operatorname{ord}_p(y)$. Suppose $p^{j_w}\mid w^{d_w}-1$ with $j_w\ge1$ for $w=x,y$. Put $L_w=d_w\log w$ and $M=p^{\min(j_x,j_y)}$. If $g=\gcd(d_x,d_y)>1$, then
$$
                    L_x+\frac{L_y}{g}>2\log M.                        \tag{6}
$$

Indeed put $u=x^{d_x/g}$ and $v=y^{d_y/g}$. Both are primitive $g$-th roots modulo $p$. Thus $v\equiv u^r\pmod p$ for some $1\le r<g$, by cyclicity of the multiplicative group modulo a prime. Both sides are $g$-th roots modulo $M$, and $p\nmid g$ since $g\mid p-1$. They agree modulo $M$, as the divided difference of $z^g-1$ is a unit at the common root modulo $p$.

If $u^r\le M$, then $v>M$ since otherwise the congruence forces equality, impossible by unique factorization. Also $u^g>M$ as it is greater than one and congruent to one. If $u^r>M$, the integer $u^{g-r}v$ is likewise greater than one and congruent to one, so $u^{g-r}v>M$. Both cases give $u^g v>M^2$ and prove (6). For two near-complete deliveries with $L_x\le L_y$ and $\log M\ge(1-o(1))L_x$ this gives $L_y>(1-o(1))g L_x$.

## 3. Orders on almost all the mass

For any fixed even $c$, the components with $c_q=c$ carry $o(R)$ mass. To see this, discard first those with $\log G_{d_q}(q)-j_q\log p>\epsilon h_q$ for $\epsilon\downarrow0$ sufficiently slowly. The discarded mass is $o(R)$ by (1). Among the remaining bases at fixed $c$, any larger and smaller pair must have the ratio of their logarithms tending to infinity, uniformly. Otherwise a subsequence of pairs would violate the [fixed-exponent spacing lemma, Section 2](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/spacing/README.md). Its hypotheses hold since $p\to\infty$ and $j_q\log p=(c+o(1))\log q$ there. Ordering the log sizes decreasingly and summing a geometric series gives total at most $(1+o(1))h_*=o(R)$ in that class. The same holds for every finite collection of fixed exponents.

By diagonal selection one can therefore retain a set $\mathcal G$ of mass $R-o(R)$ with $c_q\to\infty$ uniformly and $j_q\log p=(1+o(1))d_q\log q$. In detail, discard all exponents up to $k$ once their total is at most $R/k$ for all remaining indices, increasing $k$ in successive stages. Each retained $j_q$ is positive eventually.

Write $d=d_q$ and $r=\operatorname{ord}_p(q)$. Then $r\mid d$. If $r<d$ then $r\le d/3$, as $d$ is odd. Lifting the exponent at $q^r-1$ gives
$$
             j_q\log p\le r\log q+\log d,
$$
impossible uniformly for large indices. Hence $d=\operatorname{ord}_p(q)\mid p-1$. Moreover, writing $\ell$ for the smallest prime divisor of $d$, the factor $G_{d/\ell}(q)$ of $G_d(q)$ is coprime to $p$. The loss in (1) at $q$ is at least $(d/\ell-1)\log q$. Thus $\ell\to\infty$ uniformly on $\mathcal G$.

**Capacity of a single prime factor.** For every prime $\ell$, every real cutoff $Y>0$, and uniformly in both,
$$
           \sum_{q\in\mathcal G,\ h_q\le Y,\ \ell\mid d_q} h_q
                         \le (1+o(1))Y.                              \tag{7}
$$
Indeed (6) gives a ratio of larger to smaller $L_q$ of at least $(1-o(1))\ell$ for each pair in this sum. The smallest possible such $\ell$ tends to infinity. The largest $L_q$ is at most $(1+o(1))Y$, and $h_q<L_q$. The geometric series proves (7).

Summing (7) at $Y=h_*$ over the prime divisors of $p-1$ proves the first part of (2). For the second, a number with $m$ distinct prime factors is at least $(m+1)!$. Apply the elementary estimate $\log(m!)\ge m\log m-m+1$ for $m\ge1$. More locally, deleting all rows whose lengths have any factor from an arbitrary set of $o(R/h_*)$ primes loses only $o(R)$ mass.

## 4. An input bound at small primes

Under (4), for every fixed $\delta\in(0,1)$ the total mass of bases $q\le R^{1-\delta}$ is $o(R)$. This step does not require (1).

In fact let $Y\ge1$, write $m=a+1$, and group odd primes $q\le Y$ dividing $G_m(f)$ by $r=\operatorname{ord}_q(f)\mid m$. The base $f$ cannot divide its own geometric sum. Lifting the exponent at $f^r-1$ gives
$$
             e_q\log q\le r\log f+\log m .
$$
There are at most $Y/r$ possibilities for each $r$ since $q\equiv1\bmod r$. Therefore
$$
          \sum_{q\le Y}e_q\log q\le Y\tau(m)(\log f+\log m).           \tag{8}
$$
Here $\tau$ counts divisors. We have $\tau(m)=R^{o(1)}$ for $m=O(R)$, since for every $\epsilon>0$ the inequality $b+1\le s^{\epsilon b}$ holds for all $b\ge0$ and all sufficiently large primes $s$, and the ratios at each of the finitely many other primes are bounded. Take $Y=R^{1-\delta}$, then apply (4).

## 5. Simultaneous bounds on size and length

Let $\Omega(d)$ count prime factors with multiplicity. Fix $k\ge1$ and $t>0$, and form
$$
              Y=t R^{k/(k+1)}\log R,\qquad
   F_k(t)=\frac1R\sum_{h_q\le Y,\ \Omega(d_q)\ge k}h_q.
$$
Under (1) we obtain
$$
 \limsup F_k(t)\le
 \begin{cases}
 (k+1)t^{1+1/k}, &\text{if (4) also holds},\\
 (k+1)^{1+1/k}t^{1+1/k}, &\text{in general}.
 \end{cases}                                                         \tag{9}
$$

To prove this, fix $0<\beta<1/(k+1)$ in general, or $0<\beta<1$ under (4). The contribution of $q<R^\beta$ to $F_k(t)$ is $o(1)$. Indeed there are at most $R^\beta$ of them each of mass at most $Y$ in the general case. Under (4) use Section 4. The omitted part outside $\mathcal G$ contributes $o(1)$ as well.

For the remaining bases,
$$
 d_q=1+h_q/\log q\le 1+ (t/\beta)R^{k/(k+1)}.
$$
Since $\Omega(d_q)\ge k$, some prime divisor of $d_q$ is at most
$X=(1+(t/\beta)R^{k/(k+1)})^{1/k}$. Using (7) and the prime number theorem,
$$
 F_k(t)\le o(1)+(1+o(1))\pi(X)Y/R
        \le (k+1)\beta^{-1/k}t^{1+1/k}+o(1),
$$
where $\pi(X)$ counts primes. Letting $\beta$ increase to its allowed endpoint gives (9), including (3) for $k=1$.

For example if $h_*=o(R^{2/3}\log R)$ then almost all mass must have **prime** length $c_q+1$, by (9) with $k=2$ and then $t\downarrow0$. More generally, a fixed positive fraction of mass on lengths with at least $k$ prime factors forces a component on the scale $R^{k/(k+1)}\log R$ or larger. These are lower bounds on component size, compatible with $h_*=o(R)$.

## 6. Consequences for a return near one quarter

In the notation of the [four-step argument, Sections 5–6](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/Fermat.md), take a fixed odd prime $f$ with $f-1$ a power of two. If $\log(f^a)/\log N\to1/4$ along hypothetical odd perfect numbers, write $N=f^a E p^b D$, with $E$ the Euler prime and $p$ its sole supplier. Use the exact components $q^{c_q}$ of $D$ in (1), with $R=\log D\sim(\log N)/4$.

Equation (8) of the four-step argument supplies the two loss estimates (1) and (4), and $p\to\infty$. The [intermediate component argument](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/Intermediate.md) supplies $h_*=o(R)$. Thus (2), (5) and the stronger version of (9) apply. In this application the latter estimates can also be read as probability bounds for the intermediate choice on the route $f,E,p,q,f$.

Indeed the first two steps occur with probability $1-o(1)$, and the last two have probability
$$
          \frac{j_q\log p}{b\log p}\ \frac{e_q\log q}{h_q}
$$
via a particular $q$. Since $\sum_{q\mid D}\log(G_{d_q}(q)/q^{c_q})\le\log 2$, the first loss estimate gives $\sum_{q\mid D}|j_q\log p-h_q|=o(R)$. The second factor is at most one and $b\log p\sim R$. By (4), over any subset of the intermediate choices the sum of route probabilities differs from the fraction of log mass by $o(1)$, uniformly. In particular the probability of choosing a component with $h_q\le\sqrt R\log R/2$ is at most $1/2+o(1)$.

These deductions use the indicated prior proof drafts. They do not exclude the possibility of many larger components with suitably separated orders. The [checker](check.py) exercises the finite separation lemma, prime-factor capacities and the input bound using integer arithmetic. No finite computation here verifies the asymptotic statements.
