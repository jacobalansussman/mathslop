# Simultaneous orders and the radicals of exponent lengths

**Jacob Sussman** · AI-assisted proof draft for review

Assume $\sigma(N)=2N$ with $N$ odd. At a prime divisor $p$ put $a_p=v_p(N)$ and $n_p=a_p+1$. Call $p$ ordinary when $a_p$ is even. Exactly one prime is exceptional. Let $\tau$ count positive divisors, $\Omega$ count prime factors with multiplicity, and $\operatorname{rad}$ denote the product of distinct prime factors.

## 1. Results

Fix $s\ge0$ with $\omega(N)>s$. Write $V$ for the product of the full prime powers at the first $s$ primes in increasing order, $Y$ for the next prime and

$$
 H=\log Y,\qquad \Delta=\frac{2V}{\sigma(V)},\qquad
 X=Y^\Delta,\qquad \mathcal O=\{p\mid N:\ p\ge Y,\ p\ {\rm ordinary}\}.
$$

With $s=0$ these are $V=1$, $Y$ the least prime and $X=Y^2$. All bounds hold for sufficiently large $Y$. Write $\mu(S)=\sum_{p\in S}1/p$ for sets of primes.

**Theorem 1.** Fix an integer $t\ge1$ and $\varepsilon>0$. For $1\le M\le H^t$, let

$$
 \mathcal E_t(M)=
 \{p\in\mathcal O:\ \exists d\mid n_p,\quad
              \tau(d)\ge t+1,\quad \operatorname{rad}(d)\le M\}.
$$

Then

$$
 \mu(\mathcal E_t(M))\ll_{s,t,\varepsilon} M H^{-t+\varepsilon}.
 \tag{1}
$$

For every $U\ge Y$ we have the sharper local estimate

$$
 \mu(\mathcal E_t(M)\cap[U,eU))\ll_{s,t,\varepsilon} M H^{-t-1+\varepsilon}.
 \tag{2}
$$

The integer $d$ in this test has no size restriction. In particular, given $0<\delta<1$, outside a set of reciprocal sum $O_{s,t,\delta}(H^{-\delta/2})$, **every** divisor of the length having at least $t+1$ divisors of its own has radical exceeding $H^{t-\delta}$.

**Examples.** Outside a set of vanishing reciprocal sum, the following hold simultaneously for each fixed finite list of patterns. Here $r,r'$ are distinct primes, $b\ge1$ is fixed and $\delta>0$ is fixed.

| Divisor of $n_p$ | Necessary bound outside the exceptional set |
|---|---|
| $r^b$ | $r>H^{b-\delta}$ |
| $rr'$ | $rr'>H^{3-\delta}$ |
| $r^2r'$ | $r^2r'>H^{7-\delta}$ |
| $r_1\cdots r_k$ with all $k$ primes distinct | $r_1\cdots r_k>H^{2^k-1-\delta}$ |

For the third row apply the theorem separately to $r^2$ and $r^2r'$ with tolerance $\delta/2$. The two bounds are on $r$ and $rr'$.

**Theorem 2.** For $s$ fixed at least one of the following holds, with constants depending only on $s$.

* There are $\gg_s X/H$ ordinary primes $p\ge X/e$ for which $n_p$ is prime.
* We have
$$
       \Omega(N)\gg_s\frac{X H^2}{(\log H)^2},\qquad
       \log N\gg_s\frac{X H^3}{(\log H)^2}.
 \tag{3}
$$

In particular (3) holds if every ordinary length above the cutoff is composite. If $\Omega(N)\le C X$ for fixed $C$, there are $\gg_{s,C} X/H$ ordinary primes with **both** $p\asymp_{s,C}X$ and $n_p\asymp_{s,C}H$ prime. The number of distinct prime lengths among them is $\gg_{s,C}H/\log H$.

The method starts from [the sieve in Blocks](Blocks.md) and [the critical scale in Horizon](Horizon.pdf). A prime length supplies one forbidden order. For a length divisible by $rr'$ we can use **three** disjoint orders $r,r',rr'$ at once. Section 5 averages the three starting points to retain the logarithms in (3).

## 2. Reducing to boundedly many factors

For $p\in\mathcal E_t(M)$ build a divisor of $d$ by adjoining its prime factors one at a time, repetitions included. Stop the first time the divisor count is at least $t+1$. It increases strictly at every step. The resulting label $b$ has

$$
 \Omega(b)\le t,\quad \tau(b)\ge t+1,\quad
            \operatorname{rad}(b)\le M,\quad b\le M^t\le H^{t^2}.
$$

Choose one such $b$ per input. There are $O_t(M)$ possible labels and at most $O_t(M/r)$ divisible by a specified prime $r$, by counting radicals and observing that each radical supports at most $t^t$ exponent assignments with $\Omega(b)\le t$.

For each label fix $t$ distinct divisors $d_i>1$ of $b$, including one prime $r=r(b)$. Since $b\mid n_p$, all $\Phi_{d_i}(p)$ divide the odd integer $\sigma(p^{a_p})$ and thus divide $N$. At a prime $\ell\nmid N$ any residue of exact multiplicative order $d_i$ is forbidden. These sets of residues are pairwise disjoint. They contain $\varphi(d_i)$ classes when $\ell\equiv1\bmod d_i$ and are empty otherwise.

## 3. Local estimates for several orders

First take a common lower threshold $T=\exp(H^\eta)$ with $0<\eta<1$. For $d\le H^{t^2}$ the Siegel–Walfisz theorem [V] gives, uniformly for $x\ge T$,

$$
       \varphi(d)\theta(x;d,1)=x+O_{t,\eta}(x/\log^2 x).
 \tag{4}
$$

Indeed $d\le(\log x)^{t^2/\eta}$. The function $\theta$ sums $\log\ell$ over primes in the indicated progression. We will also use individual thresholds $T_d$ satisfying (4) with $T_d>d^2$ and $\log T_d=o(H)$ uniformly for the selected divisors.

Take $u\ge H$, $z=e^{u/4}$, $w=e^{\beta u}$ with $\beta>0$ sufficiently small in terms of the fixed parameters. For $\ell\le w$ exclude zero and, if $\ell\nmid N$, the exact orders $d_i$ with $\ell>T_{d_i}$. Let $\nu(\ell)$ be the number of excluded classes. It is less than $\ell$ because the nonidentity orders omit 1. Use $\nu=0$ above $w$.

The large sieve [F, Proposition 1] bounds the number of inputs of label $b$ in $[e^u,e^{u+1})$ by

$$
  \ll e^u\left(\sum_{m\le z,\ m\ {\rm squarefree}}
                    \prod_{\ell\mid m}\frac{\nu(\ell)}{\ell-\nu(\ell)}
                \right)^{-1}.
$$

Indeed $z^2\le e^u$. The sum is at least half the full product $\prod_{\ell\le w}(1-\nu(\ell)/\ell)^{-1}$. To see this, normalize the expansion to total weight one. The mean of $\log m$ is $\sum_{\ell\le w}\nu(\ell)(\log\ell)/\ell\ll_{t,\eta}\log w$ by partial summation of (4) for each of the $t$ orders and Chebyshev's estimate for the zero classes. Choose $\beta$ to make this at most $(\log z)/2$.

The zero classes supply a factor $\gg u$. In the logarithm each order adds at least

$$
 \varphi(d_i)
 \sum_{\substack{T_{d_i}<\ell<\min(w,Y)\\
 \ell\equiv1\bmod d_i,\ \ell\nmid N}}\frac1\ell
       \ \ge\ \log\frac{H}{\log T_{d_i}}-O_{s,t,\eta}(1).
$$

This follows by partial summation of (4) against $1/(x\log x)$, using $\log\min(w,Y)\ge\beta H$. Omitting at most $s$ initial primes costs at most $s$ per order. Consequently the reciprocal sum at one label in the interval is

$$
 \ll_{s,t,\eta}\frac{\prod_i\log T_{d_i}}{uH^t}.
 \tag{5}
$$

For common $T$ take $\eta$ small enough that $t\eta<\varepsilon/2$. Summing over the labels proves (2).

## 4. Passing to all intervals

Use $I_k=[\exp(2^kH),\exp(2^{k+1}H))$ for $k\ge0$, and call $(k,r)$ good when primes outside $N$ in the interval that are 1 modulo $r$ contribute at least $1/(4(r-1))$ in reciprocal sum. Let $B_r$ count the remaining, bad, indices. For $r\le M$ the progression estimate (4), or directly Siegel–Walfisz, gives a total $(\log2+o(1))/(r-1)$ in that class in each block. Thus each bad pair requires at least $0.3/(r-1)$ from primes dividing $N$.

As in [Blocks, Section 4](Blocks.md), retain the additional gain from just the selected prime order $r(b)$ on completed good intervals. More explicitly, choose an integer $L$ with $2^{1-L}<\beta$. For $u\ge2^kH$ every good $I_h$ with $h\le k-L$ contributes at least $1/4$ to the log of the sieve product above the part already used in (5). If $g_r(k)$ counts such intervals, multiply (5) by $\exp(-g_r(k)/4)$. Cover $I_k$ by unit intervals in the logarithmic coordinate. The sum of the factors $1/u$ is $O(1)$. Summing over $k$ costs $O(1+B_r)$ since each bad pair delays the geometric decay by one index.

It remains to control simultaneous delays. Use just the selected labels $r$, let $\mathcal B_k$ be those bad at $k$, and put

$$
 W_k=\sum_{r\in\mathcal B_k}\frac1{r-1},
 \qquad Z_k(q)=\#\{r\in\mathcal B_k:r\mid q-1\}.
$$

We have $\sum_{q\mid N,\ q\in I_k} Z_k(q)/q\gg W_k$. On the other hand, summing over **all primes** in $I_k$ gives $\sum Z_k(q)^2/q\ll W_k+W_k^2$ by expanding the square and applying Siegel–Walfisz for $r$ and $rr'\le H^{2t}$. Cauchy–Schwarz gives

$$
 W_k\ll (1+W_k)\sum_{q\mid N,\ q\in I_k}\frac1q.
$$

Since $W_k\ll\log(2H)$ even by the harmonic sum up to $H^t$, and $\sum_{q\mid N}1/q\le2\log2$, we obtain $\sum_r B_r/r\ll_t\log(2H)$. Group the labels by $r(b)$ and apply Section 2. With the common threshold the global result is

$$
 \mu(\mathcal E_t(M))
 \ll_{s,t,\eta} H^{-t+t\eta}\left(M+M\sum_r B_r/r\right),
$$

which proves (1).

## 5. A sharper local estimate for two distinct prime divisors

For $1\le M\le H^3$ and $U\ge Y$, we claim

$$
 \mu\{p\in \mathcal O\cap[U,eU): rr'\mid n_p
              \text{ for distinct primes } r,r',\ rr'\le M\}
 \ll_s\frac{M\log^2(2M)}{H^4}.
 \tag{6}
$$

We need starting points for composite moduli as well as primes. For each integer $d\ge2$ define $J_d$ as the greater of $\lceil 8\log_2 d\rceil$ and the largest integer $j\ge1$ with $d\le 2^{j/3}$ and

$$
 \max_{0\le x\le2^j}|\theta(x;d,1)-x/\varphi(d)|
                      >\frac{2^j}{\varphi(d)j^2},
$$

taking zero if there is no such $j$. These integers are finite. As in [Blocks, Section 3](Blocks.md), Siegel–Walfisz gives $J_d\ll_\gamma d^\gamma$ for every $\gamma>0$. Indeed when $j\ge d^\gamma$, use $\theta(x)\ll x$ up to $2^j/j^A$ for $A>2+1/\gamma$ and Siegel–Walfisz above it. Then $T_d=2^{J_d+1}$ gives (4) with absolute constant and $\log T_d=o(H)$ uniformly for $d\le H^3$.

For $D\ge2$ and any fixed $A>0$ the number of $d\le D$ failing the test at index $j$ is $O_A(D/j^A)$. This follows by the maximal Bombieri–Vinogradov theorem [V] with exponent $A+2$ up to $2^{j/3}$. Prime powers of exponent at least 2 cost $O(2^{5j/6}j^2)$ in total. Thus for any subset $\mathcal D\subset[2,D]$ of integers and any fixed $K>0$,

$$
 \sum_{d\in\mathcal D} J_d^3
 \ll_K |\mathcal D|\log^3(2D)+D/\log^K(2D).
 \tag{7}
$$

In fact the large exceptional indices contribute at most a constant times $D\sum_{j>8\log_2 D}j^{3-A}$ with $A>K+4$.

Let $r\in[R,2R)$ and $r'\in[S,2S)$ with $R,S$ powers of two at least 2. Write $l_R=\log(2R)$ and similarly for $S$ and $RS$. Discard $r=r'$. Applying (7) to the primes and then to their products, using Chebyshev's prime count and at most two representations of each product, yields

$$
 \begin{aligned}
 \sum_{r,r'} J_r^3 &\ll \frac{RS}{l_R l_S}l_R^3,\\
 \sum_{r,r'} J_{r'}^3 &\ll \frac{RS}{l_R l_S}l_S^3,\\
 \sum_{r,r'} J_{rr'}^3 &\ll \frac{RS}{l_R l_S}l_{RS}^3 .
 \end{aligned}
$$

The last error is absorbed since $l_R l_S\le l_{RS}^2$. Hölder bounds the sum of $J_r J_{r'} J_{rr'}$ on this rectangle by $O(RS l_{RS})$. Summing over $RS\le M$ gives $O(M\log^2(2M))$ because there are $O(j)$ rectangles with $RS=2^j$. Apply (5) with the three orders $r,r',rr'$ and $u=\log U$ to prove (6). The same starting points give $\sum_{r\le M}J_r\ll M$ by (7), Hölder and the prime count. In particular

$$
 \mu\{p\in\mathcal O\cap[U,eU): P^-(n_p)\le M\}
                 \ll_s M/H^2\qquad(1\le M\le H^3),
 \tag{8}
$$

where $P^-$ is the least prime factor.

## 6. The size alternative

First recall

$$
   \mu(\mathcal O\cap[X/e,\infty))\ge\frac1{3H}.
 \tag{9}
$$

By [Blocks, Section 2](Blocks.md), $\Delta$ is bounded away from 1 in terms of $s$ and $\Delta\le2$. Hence $X/e>Y$ for large $Y$. The reciprocal sum over all prime divisors at least $Y$ is at least $(1-1/Y)\log\Delta$ by multiplicativity and $-\log(1-1/p)\le1/(p-1)$. By the prime number theorem with its classical remainder, partial summation over all primes in $[Y,X/e)$ gives

$$
 \log\frac{\Delta H-1}H+O(H^{-2})
               =\log\Delta-\frac{1}{\Delta H}+O(H^{-2}).
$$

The exceptional prime costs at most $1/Y$, proving (9).

For $j\ge0$ put $U_j=Xe^{j-1}$, $L=H^3/(\log H)^2$ and $M_j=c L e^{-j}$ with $c>0$ sufficiently small. In each $[U_j,eU_j)$ discard the ordinary inputs whose lengths are composite and at most $M_j$. Such a length either has two distinct prime factors with product at most $M_j$ or is divisible by $r^2$ for some prime $r\le\sqrt{M_j}$. For these two possibilities (6) and (2) with $t=2$, $\varepsilon=1/4$ give respective costs

$$
 \ll_s \frac{M_j\log^2(2H)}{H^4},\qquad
 \ll_s \frac{\sqrt{M_j}}{H^{3-1/4}} .
$$

Terms for $M_j<1$ are empty. Their sums over $j$ are $O_s(c/H)$ and $o(1/H)$, respectively. Choose $c$ so that together they cost at most $1/(12H)$ for large $Y$.

If the prime lengths account for at least $1/(12H)$ in (9), their number is at least $X/(12eH)$. Otherwise the remaining composite lengths account for at least $1/(6H)$ and satisfy $p n_p> c X L/e$. Since $a_p\ge 2n_p/3$, summing $(p n_p)/p$ proves the first bound of (3). Use $\log p\ge H$ on the same set for the second.

## 7. If the total number of factors is small

Suppose $\Omega(N)\le C X$. From Section 6 the prime lengths above $X/e$ account for at least $1/(12H)$ once $H$ is sufficiently large. In interval $j$ discard lengths below $c_1 H e^{-j}$ and above $C_1 H e^{-j}$. By (8) the first cost over all $j$ is $O_s(c_1/H)$. For the second, $p n_p>C_1 H X/e$, so the cost is at most $3e C/(2C_1 H)$. Take $c_1$ sufficiently small and then $C_1$ large. For $j>J$ the cost of all lengths below the upper cutoff is $O_s(C_1 e^{-J}/H)$ again by (8). Thus some fixed $J=J(s,C)$ leaves $\gg_{s,C}1/H$ in the retained intervals. This proves the simultaneous size and count assertions.

For any set $\mathcal R$ of retained prime lengths, the sum from it in these intervals is $\ll_{s,C}H^{-2}\sum_{r\in\mathcal R}J_r$ by (5). Thus for the set of all retained lengths $\sum J_r\gg_{s,C}H$. From (7) and the prime count, $\sum J_r^3\ll_{s,C}H(\log H)^2$. Hölder gives $|\mathcal R|\gg_{s,C} H/\log H$, proving Theorem 2.

In particular, when $\Omega(N)\le CX$, the part of $\operatorname{rad}(\tau(N))$ coprime to the primes of $N$ at least $Y$ is at least $Y^{c_{s,C}}$ for some $c_{s,C}>0$. Indeed $\tau(N)=\prod_{p\mid N}n_p$, every retained length is smaller than $Y$, and the logarithm of their distinct product is $\gg_{s,C} H$. When $s=0$ this product is coprime to all of $N$.

The estimates do not rule out simultaneous occurrence of many prime lengths. They provide no bound on $Y$ independent of $N$.

## References

* [V] R. C. Vaughan, [The Bombieri–Vinogradov theorem](https://personal.science.psu.edu/rcv4/Bombieri.pdf), Section 1, for Siegel–Walfisz and the maximal distribution estimate.
* [F] S. Adam Fletcher, Pace P. Nielsen and Pascal Ochem, [Sieve methods for odd perfect numbers](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf), Proposition 1.
* Jacob Sussman, [Prime factors of the exponent lengths in an odd perfect number](Blocks.md), Sections 2–5, and [Exponents and the extremes of the prime support of an odd perfect number](Horizon.pdf), Sections 3–6.

This is a proof draft for review, with no formal verification or priority claim.
