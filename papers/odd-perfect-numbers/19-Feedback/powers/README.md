# Where dispersion forces the supplier sizes to concentrate

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. What a fast approach to one half would require

In a hypothetical odd perfect number $N$, fix $p^a\parallel N$. Put
$$
 L=\log p,\quad s=aL,\quad A=a+1,\quad G_j(y)=1+y+\cdots+y^{j-1}.
$$
For each supplier $x^c\parallel N$ with $p\mid G_{c+1}(x)$ write
$$
 \begin{gathered}
 d=c+1,\quad Z=\log x,\quad h=cZ,\quad G_d(x)=p^e w,\quad p\nmid w,\\
 u=eL,\qquad l=\log w,\qquad D=(c-\nu_x(G_A(p)))Z .
 \end{gathered}
$$
Here $\nu_x$ is the valuation at $x$. Letters without an index vary with the supplier. The probability of choosing this supplier from $p$ is $u/s$, and the probability of returning from it is $1-D/h$. In particular $D\ge0$, $\sum u=s$. Set
$$
 r=\sum_x\frac{u_x}{s}\left(1-\frac{D_x}{h_x}\right),
 \qquad Q=\frac{1}{1-r+1/s}.
$$
By [Collision, (2)](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/18-Short-Returns/Collision.md), this covers concentration of the stationary probability or of $s/\log N$ near $1/2$. For example a gap $O(s^{-\alpha})$ in either with $0<\alpha<1$ gives $Q\gg s^\alpha$.

**Proposed theorem.** Suppose $s\to\infty$ and $Q\ge s^\eta$ for some fixed $\eta>0$. There is a set of ordinary suppliers of probability $1-o(1)$ on which all estimates below hold uniformly. The notation $s^{o(1)}$ in an upper bound allows any fixed positive exponent eventually, and likewise for a negative exponent in a lower bound.
$$
 \begin{aligned}
 Q^2s^{-o(1)}&\le u\le (s/Q)s^{o(1)}, &h&\sim u,\\
 Qs^{-o(1)}&\le \min(Z,d)\le\max(Z,d)\le (u/Q)s^{o(1)}, &
 d&=\operatorname{ord}_p(x),\\
 (u^2/s)s^{-o(1)}&\le l\le l+D\le (u/Q)s^{o(1)}, &
 t&=\operatorname{ord}_x(p)\mid A,\qquad t\ge eQ s^{-o(1)} .
 \end{aligned}                                                     \tag{1}
$$
Every prime divisor of $d$ is at least $Qs^{-o(1)}$. In particular
$$
              \log\operatorname{rad}(\sigma(p^a))\ge Q^2s^{-o(1)}. \tag{2}
$$

If $Q=s^{\alpha+o(1)}$ for fixed $\alpha>0$, then $\alpha\le1/3$. Both the number of prime factors of any retained length, counted with multiplicity, and the number of retained lengths using any one prime are at most
$$
                       \lfloor 1/\alpha-2\rfloor .                \tag{3}
$$
Thus above $\alpha=1/4$ the retained lengths are **distinct primes**. At $\alpha=1/3$ there are $s^{1/3+o(1)}$ retained suppliers. Uniformly on them,
$$
 h,u=s^{2/3+o(1)},\qquad d,\ \log x,\ \log w=s^{1/3+o(1)},
 \qquad t=A s^{o(1)}.
$$
Even the multiplicative relations among the bases and cofactors are restricted in this case, as detailed in Section 5.

[Star](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/05-Harmonic/Star.md) already gives the limiting exponent $1/3$ via the total cost of a star. Indeed its cost is at most $1+2s(1-r)+\sum_G D$ for the set $G$ below. Here the additional information concerns the individual factors of $h=c\log x$, the reverse orders, and the need for independent arithmetic data. All of this remains compatible with an unbounded number of suppliers.

## 2. Preliminary pruning and the reverse order

Use [Collision, Sections 2–4](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/18-Short-Returns/Collision.md). Outside $G=\{D\le h/2\}$ the sum of $u$ is $O(s/Q)$. Inside, $\sum_G(l+D)\ll s/Q$, the pure rows $w=1$ supply $O(s/Q+\log s)$, and the possible Euler row supplies $O(s/\sqrt Q)$. Discard them and any row with $l+D>u\log s/Q$. These deletions cost $o(s)$ in all. On the survivors the local bound $u^2\ll s(l+D)$ and $l\ge\log 2$ give
$$
             Q/\log s\ll u\ll s\log s/Q,\qquad h\sim u,
$$
since $h=u+l-\log(G_d(x)/x^c)$ and the last logarithm is bounded. Now $d$ is odd. If the order of $x$ modulo $p$ were a proper divisor of $d$, it would be at most $d/3$. Lifting from that order gives $u\le(d/3)Z+\log d$, impossible since $d/(3c)\le1/2$ and $\log d=o(u)$. Thus $d\mid p-1$ is the full order.

Since $D=o(h)$, $x\mid G_A(p)$ and $t\mid A$. If $t=1$, lifting gives $h-D=\nu_x(A) Z\le\log A$, impossible. For $t>1$,
$$
 \nu_x(G_A(p))=\nu_x(G_t(p))+\nu_x(A/t).
$$
Apply [Star, Section 2, (4)](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/05-Harmonic/Star.md) to the single row $X=x^c$ with center length **$t$**. Its missing log size is at most $D+\log A$. The stated local estimate allows $t<e$ as well. It gives
$$
        u\ll D+\log A+(1+t/e)\log(2w).
$$
Since $D+l=o(u)$ and $\log A=o(u)$, we have $u\ll(t/e)l$. Thus $t/e\gg Q/\log s$ and $l\gg u^2/s$ by $t\le A\le2s/L$.

## 3. Removing small length factors

If $d$ is composite and $\ell$ is its least prime factor, then $G_{d/\ell}(x)$ divides $w$ by full order. Thus $l\ge(d/\ell-1)Z\ge h/(2\ell)$, so $\ell\gg Q/\log s$.

It remains to treat prime lengths. For any fixed value of the length, allowed to grow with $s$, the sum of $u$ is $O(s\log s/Q)$ with an absolute constant. To see this put $B_x=d_xZ_x$ and use the [common-order inequality, (6)](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/18-Short-Returns/dispersion/README.md)
$$
         B_x+B_y/g>2\min(u_x,u_y),\qquad g=\gcd(d_x,d_y)>1.
$$
For equal $d\ge5$ and $B_x\le B_y$, this gives $B_y>(d-2-o(d))B_x\ge 2B_x$ eventually, uniformly. For $d=3$ there are at most two simple root classes modulo $p$. In each class, for $x<y$, lifting to $p^{\min(e_x,e_y)}$ gives $\log y\ge\min(u_x,u_y)\ge(2-o(1))\log x$. In either case sum the geometric series. Discarding all prime lengths $d\le Q/(\log s)^3$ therefore costs $o(s)$.

Now every prime divisor of $d$ exceeds $Q/(\log s)^3$ eventually. In particular
$$
                   Z\ll u(\log s)^3/Q.                             \tag{4}
$$

## 4. Bounding each base from below, allowing different powers of $p$

Fix an integer $m\ge2$ and take any $m$ remaining rows, with no condition that their exponents $e_i$ agree. Put $T_i=(x_i-1)w_i$. Since $x_i^{d_i}=1+p^{e_i}T_i$, the forms
$$
 \Lambda_i=d_i\log x_i-e_i\log p-\log T_i=-\log(1-x_i^{-d_i})
$$
satisfy $0<\Lambda_i\le 2\exp(-u_i)$. Their values are rationally independent by the denominator argument in Star. Indeed a relation would equate products of positive powers of $1-x_i^{-d_i}$ on disjoint sets of indices. Reduced denominators are then coprime, forcing both products to be integers. Every nonempty such product lies strictly between zero and one.

Choose a maximal independent sublist of the real logarithms of $x_i,T_i$ and append $\log p$ if independent. Write $\mathcal B$ for the corresponding integers. Then
$$
 \min_i u_i\ll_m (\log s)^2
               \left(\prod_{b\in\mathcal B}(1+\log b)\right)^{1/m}. \tag{5}
$$
Here we use [Éric Gaudron, Théorème 5.1, p. 18](https://arxiv.org/pdf/1004.3652#page=18) with the individual heights kept separate. To check the hypotheses, logarithmic relations among positive rationals are exactly relations on their prime valuation vectors. Select an invertible minor on the basis vectors. Its entries and all input valuations are $O(s)$, since the integers have log size $O(s)$. Cramer's rule in dimension at most $2m+1$ gives rational coefficients of logarithmic height $O_m(\log s)$, with a common denominator. The same holds after multiplying by $d_i,e_i=O(s)$ and combining terms. The transformed forms have row rank $m$ by independence of their values. Use the real embedding of $\mathbb Q$, zero constant terms, exponential parameter $\exp(1)$, individual height parameters $\log a_j=C(1+\log b_j)$ for $b_j\in\mathcal B$, and coefficient parameter $\log b=C_m\log s$ for sufficiently large constants. The auxiliary integer in the theorem is $O_m(\log s)$. Its bound on $-\log\max_i|\Lambda_i|$ now gives (5).

Since $\log T_i\le Z_i+l_i$, bounding the basis product by all arguments gives
$$
 \min_i u_i\ll_m(\log s)^2 (1+L)^{1/m}
               \left(\prod_i Z_i(Z_i+l_i)\right)^{1/m}.             \tag{6}
$$
Fix $\delta>0$ and choose $m>2/\delta$. If $m$ rows in one interval $U\le u<2U$ all had $Z\le Q s^{-\delta}$, then (4), (6) and $L\le s$ would give
$$
                  U\ll_m U (\log s)^5 s^{1/m-\delta},
$$
a contradiction for large $s$. Hence at most $m-1$ such rows occur per dyadic interval. There are $O(\log s)$ intervals and each row has $u\ll s\log s/Q$, so the total removed is $o(s)$ for every fixed $\delta$. Choosing $\delta$ decreasing to zero in successive stages gives $Z\ge Qs^{-o(1)}$ uniformly off a set of probability $o(1)$. For example start stage $j$ with $\delta=1/j$ once the discarded fraction is at most $1/j$ for all later indices.

Now $h=cZ\sim u$ gives (1). There are at least $Qs^{-o(1)}$ retained suppliers by the upper bound for $u$. Each base divides $G_A(p)$ and contributes $Z\ge Qs^{-o(1)}$ to its log radical, proving (2).

## 5. At the limiting exponent

The bounds on $u$ give $Q^3\le s^{1+o(1)}$. Also $d\le(s/Q^2)s^{o(1)}$. Each prime factor is at least $Qs^{-o(1)}$, giving the first count in (3). For the second count let $k$ retained lengths use one prime $\ell$. Now $B_x\sim u_x$ uniformly, so the common-order inequality gives successive ratios at least $(1-o(1))\ell$ in increasing $B_x$. For fixed $k$ this forces
$$
              Q^{k+1}s^{-o(1)}\le (s/Q)s^{o(1)}.
$$
Taking $k=\lfloor 1/\alpha-2\rfloor+1$ is impossible, as required.

At $\alpha=1/3$, substitution in (1) gives the scales stated above, including $t/A\gg u Q/(s\log s)$. Also $L\le\min u_i\le s^{2/3+o(1)}$. For any fixed $m$ retained rows the $2m$ numbers $x_i,T_i$ have **multiplicative rank at least $2m-2$**. Indeed if that rank is $b$, then (5) yields
$$
              s^{2m/3+o(1)}\le s^{(b+2)/3+o(1)},
$$
as each basis element except possibly $p$ has log size at most $s^{1/3+o(1)}$.

More strongly, after a further deletion of probability $o(1)$, every bounded group of retained rows has full multiplicative rank. The same rank bound for a singleton is automatic. Fix a support bound $k$. Three relations on disjoint groups of at most $k$ rows would have independent coefficient vectors on their union, contradicting the rank bound applied there. Take a maximal disjoint collection of such supports and remove its union, at most $2k$ rows. Every relation involving at most $k$ rows has now been hit. This costs $o(1)$ probability for fixed $k$. Increase $k$ to infinity in successive stages as in Section 4.

This leaves an explicit difficulty. A dispersed family with separate large length primes, nearly maximal reverse orders on a logarithmic scale, and independent pairs $x,(x-1)w$ still meets the tests. Ruling out such families would require more than the scale bounds proved here.

Run [check.py](check.py) with Python 3 for finite tests of the order, lifting, separation and rank calculations. These tests use ordinary geometric sums, without assuming any examples of odd perfect numbers. They do not certify the asymptotic argument or the external theorem.
