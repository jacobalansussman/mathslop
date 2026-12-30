# Prime factors of the exponent lengths in an odd perfect number

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd with $\sigma(N)=2N$. Write $a_p=v_p(N)$ and $n_p=a_p+1$ at each prime divisor. Call $p$ ordinary if $a_p$ is even. Exactly one prime divisor is exceptional, by the 2-adic valuation of $\sigma(N)$. Write $\lambda_p=P^-(n_p)$ for the least prime factor of an ordinary length.

Fix $s\ge0$, assume $\omega(N)>s$, and let $Y$ be the $(s+1)$-st smallest prime factor of $N$. Put $H=\log Y$ and

$$
 \mathcal O=\{p\mid N:\ p\ {\rm ordinary},\ p\ge Y\},
 \qquad \mu(S)=\sum_{p\in S}\frac1p .
$$

All bounds are for $Y$ sufficiently large with $s$ fixed. All logarithms without subscripts are natural. There is no restriction on any exponent.

## 1. Results

**Theorem 1.** For every fixed $\varepsilon>0$,

$$
 \sum_{p\in\mathcal O}\frac{1}{p\lambda_p^{1+\varepsilon}}
       \ll_{s,\varepsilon}\frac1H .
 \tag{1}
$$

In particular, for $0<\delta<1$,

$$
 \mu\{p\in\mathcal O:\lambda_p\le H^{1-\delta}\}
       \ll_{s,\delta} H^{-\delta/2}.
 \tag{2}
$$

Also there exists $c_s>0$ such that

$$
 \mu\{p\in\mathcal O:\lambda_p> c_s H\}
       \gg_{s,\varepsilon} H^{-\varepsilon}.
 \tag{3}
$$

Thus a prime with length having **no prime divisor at most $c_s\log Y$** must occur. In (2) the complementary set accounts for all but a vanishing proportion of the reciprocal sum. For $s=0$ that sum tends to $\log 2$ if $Y$ tends to infinity.

The more general result uses positive integers $J_r$ indexed by odd primes. We recall their construction in Section 3. They satisfy

$$
 J_r\ll_\eta r^\eta\quad(\eta>0),\qquad
 \sum_{r\le M}J_r\ll M.
 \tag{4}
$$

**Theorem 2.** Let $\mathcal R$ be any set of odd primes at most $H$. Partition $\mathcal O$ into $G$ and $D$. For each $p\in G$ choose any $r\in\mathcal R$ dividing $n_p$. There is no condition on $D$. Put

$$
 A=\sum_{r\in\mathcal R}J_r,\qquad B=\max_{r\in\mathcal R} rJ_r ,
$$

using zero for the empty maximum. Then

$$
 \boxed{\displaystyle H\mu(G)\ll_s A+B\mu(D).}
 \tag{5}
$$

For instance, if every length in $\mathcal O$ has a prime divisor in $\mathcal R$, then $H\ll_s A$. In the proof, a progression containing many primes of $N$ weakens the sieve for its label $r$. It also forces many members of $D$ in that progression when $A/H$ is small. A second moment counts the overlap of these demands.

## 2. The size of the reciprocal sum

We have

$$
           0<b_s\le\mu(\mathcal O)\le2\log 2.
 \tag{6}
$$

Indeed, for $p\mid N$ we have

$$
 \frac1{2p}\le\log\frac{\sigma(p^{a_p})}{p^{a_p}}
             =\frac1p+O(p^{-2})\le\frac2p .
$$

The upper bound in (6) follows by summation. For the lower bound let $V$ be the product of the full components at the first $s$ primes. As in [Horizon](Horizon.pdf), Section 3, $\sigma(V)/V$ stays uniformly below 2. Otherwise take a sequence approaching 2. After taking subsequences, each base is fixed or tends to infinity, and at each fixed base the exponent is fixed or tends to infinity. Growing bases give limiting factors 1. Each fixed base with growing exponent gives $p/(p-1)$ of negative 2-adic valuation. The components fixed in both base and exponent contribute at most one in total to the 2-adic valuation. Thus any growing exponent at a fixed base precludes a limiting product equal to 2. In the remaining case the limit would be the abundancy of a fixed proper unitary divisor of all sufficiently late members, strictly below 2 by multiplicativity, again impossible. The exceptional prime above the cutoff, if present, contributes at most $2/Y$ to the logarithm. This proves (6). When $s=0$, summing the error term gives $\mu(\mathcal O)=\log2+O(1/Y)$.

## 3. Progressions and starting points

Write $\theta(x;r,1)$ for the sum of $\log q$ over primes $q\le x$ congruent to 1 modulo $r$. We use the construction of [Horizon](Horizon.pdf), Lemma 3, with an individual estimate added. Put $T_r=2^{J_r}\ge r^8$. The integers in (4) can be chosen so that

$$
 (r-1)\theta(x;r,1)=x+O(x/\log^2x)\qquad(x\ge T_r).
 \tag{7}
$$

For completeness, call $j\ge1$ exceptional for $r$ if $r\le2^{j/3}$ and

$$
 \sup_{0\le x\le 2^j}|\theta(x;r,1)-x/(r-1)|
                   >\frac{2^j}{(r-1)j^2}.
$$

By the maximal Bombieri–Vinogradov theorem [V] with exponent 6, the sum of the suprema over the eligible $r$ is $O(2^j/j^6)$. Removing higher prime powers from the von Mangoldt sums costs at most $O(2^{5j/6}j^2)$ in total. The number of exceptional $r\le M$ for this $j$ is therefore $O(M/j^4)$. Set

$$
 J_r=1+\lceil8\log_2 r\rceil+\sum_{j\ {\rm exceptional\ for}\ r}j.
$$

This is finite, gives (7) by taking $j=\lceil\log_2 x\rceil$, and has the asserted sum bound by Chebyshev's estimate and $\sum j^{-3}<\infty$.

For the individual bound fix $\gamma>0$. No sufficiently large $j\ge r^\gamma$ is exceptional. Indeed $r\le j^{1/\gamma}$. Up to $x=2^j/j^L$ with $L>2+1/\gamma$, use $\theta(x)\ll x$. Above that point $\log x\asymp j$, so Siegel–Walfisz [V] gives an error $O_{\gamma,L}(2^j/j^{L+1})$. This proves $J_r\ll_\gamma r^{2\gamma}$, as required. Constants need not be effective.

By partial summation, uniformly for $w\ge T_r$,

$$
 \begin{aligned}
 (r-1)\sum_{\substack{T_r<q\le w\\q\equiv1\bmod r}}\frac1q
    &=\log\frac{\log w}{\log T_r}+O(1),\\
 (r-1)\sum_{\substack{T_r<q\le w\\q\equiv1\bmod r}}\frac{\log q}{q}
    &\ll\log w .
 \end{aligned}
 \tag{8}
$$

Here and below the variables $p,q,\ell,r$ in prime sums are prime. For the first estimate integrate (7) against $1/(x\log x)$, with integrated error bounded by a constant times $\int_{T_r}^\infty dx/(x\log^3 x)$. For the second use $1/x$.

Divide $[Y,\infty)$ into intervals

$$
 I_k=[\exp(2^k H),\exp(2^{k+1}H)),\qquad k=0,1,\ldots.
$$

For $d=r$ or $rr'$ with $r,r'\in\mathcal R$ distinct in the latter case,

$$
 \sum_{\substack{q\in I_k\\ q\equiv1\bmod d}}\frac1q
             =\frac{\log2+o(1)}{\varphi(d)} .
 \tag{9}
$$

The error is uniform in $k,d$ as $Y\to\infty$, by Siegel–Walfisz and partial summation since $d\le H^2$. Call $(k,r)$ good if

$$
 \sum_{\substack{q\in I_k,\ q\nmid N\\ q\equiv1\bmod r}}\frac1q
               \ge\frac1{4(r-1)}
$$

and bad otherwise.

## 4. A bound in one progression

Let $G_r$ consist of the members assigned $r$. Fix a sufficiently large absolute integer $L$ as below and let $g_r(k)$ count the good pairs $(h,r)$ with $0\le h\le k-L$. For $m=1$ or any prime $m\le H$ we claim

$$
 \sum_{\substack{p\in G_r\cap I_k\\p\equiv1\bmod m}}\frac1p
          \ll_s\frac{J_r}{mH}\exp(-g_r(k)/4).
 \tag{10}
$$

For $p\in G_r$ we have $\Phi_r(p)\mid\sigma(p^{a_p})\mid2N$. This cyclotomic factor is odd and divides $N$. Let $u\ge 2^k H$ and consider $p=1+mv$ in $[e^u,e^{u+1})$. Put $z=e^{u/4}$ and $w=e^{\beta u}$, with $0<\beta<1/4$ an absolute constant to be fixed. At each prime $\ell\le w$ other than $m$, exclude $p\equiv0\bmod\ell$. If in addition

$$
            \ell>T_r,\qquad\ell\equiv1\bmod r,\qquad\ell\nmid N,
$$

exclude the $r-1$ elements of order $r$ modulo $\ell$, since otherwise $\ell\mid\Phi_r(p)$. The exclusions give the same number $\nu(\ell)$ of classes on $v$ because the step is invertible. Set $\nu=0$ on unused primes.

The large sieve for excluded classes [F, Proposition 1] bounds the count by a constant times

$$
 \frac{e^{u+1}/m+1+z^2}{\mathcal L(z)},\qquad
 \mathcal L(z)=\sum_{\substack{d\le z\\d\ {\rm squarefree}}}
                 \prod_{\ell\mid d}\frac{\nu(\ell)}{\ell-\nu(\ell)} .
$$

The numerator is $O(e^u/m)$. In the unrestricted product over $\ell\le w$, normalize the weights of squarefree $d$ to sum to 1. The mean of $\log d$ is

$$
 \sum_{\ell\le w}\frac{\nu(\ell)\log\ell}{\ell}\ll\log w
$$

by (8) and Chebyshev's estimate. Choose $\beta$ small enough that this is at most $(\log z)/2$. Hence at least half the product survives the truncation.

The zero classes give a product $\gg\log w\gg u$ by comparison with the harmonic sum, allowing a factor of 2 for omission of $m$. Each enlarged exclusion adds at least $(r-1)/\ell$ to the logarithm of the product. For $T_r<\ell<\min(Y,w)$ this gives a total gain in the logarithm of at least

$$
                  \log(H/J_r)-O_s(1).
$$

In fact $\log T_r\ll H^{1/2}$ by (4), and $\log\min(Y,w)\ge\beta H$. Apply (8), omitting at most $s$ primes dividing $N$ and possibly $m$, each costing at most 1. Endpoint changes cost at most a constant.

Choose $L$ so that $2^{1-L}<\beta$. For every good pair counted by $g_r(k)$ the whole interval $I_h$ lies above $T_r,m$ and below $w$, and contributes at least $1/4$ more. The intervals are disjoint and start at or above $Y$. Thus

$$
             \mathcal L(z)\gg_s u(H/J_r)\exp(g_r(k)/4).
$$

Multiplying the resulting count by $e^{-u}$ and summing over unit intervals in the logarithmic coordinate, starting at $2^k H$ and ending just past the upper endpoint if necessary, proves (10). The sum of the $1/u$ factors is bounded absolutely.

## 5. The overlap estimate

Write $\mathcal B_k$ for the labels $r\in\mathcal R$ with $(k,r)$ bad. By (9) each bad pair requires at least $0.3/(r-1)$ in reciprocal sum from primes of $N$ in that progression. Thus for each fixed $r$ only finitely many pairs are bad. As $k$ increases, $g_r(k)$ counts the good indices with a fixed delay. Beyond the delay each bad index repeats one term of the geometric series, at cost at most 1. By (10) with $m=1$,

$$
 H\mu(G)\ll_s A+\sum_{k\ge0}\sum_{r\in\mathcal B_k}J_r .
 \tag{11}
$$

If $A\ge cH$ for a sufficiently small fixed $c=c(s)>0$, (5) follows from (6). Otherwise apply (10) with $m=r$ and sum over **all** assigned labels, including $r$ itself. The contribution of $G$ in that block and progression is at most $C_s A/(rH)\le 0.1/(r-1)$ by the choice of $c$. The exceptional prime costs at most $1/Y$. Thus

$$
 \sum_{\substack{q\in D\cap I_k\\q\equiv1\bmod r}}\frac1q
                    \ge\frac{0.1}{r-1}\qquad(r\in\mathcal B_k).
 \tag{12}
$$

Set $W=\sum_{r\in\mathcal B_k}1/(r-1)$ and $Z(q)=\#\{r\in\mathcal B_k:r\mid q-1\}$. Then

$$
 \sum_{q\in D\cap I_k}\frac{Z(q)}q\gg W,\qquad
 \sum_{q\in I_k}\frac{Z(q)^2}q\ll W+W^2 .
$$

The first inequality sums (12). In the second, expand the square and apply (9) to the single moduli and the products of distinct moduli. Cauchy–Schwarz now gives $\mu(D\cap I_k)\gg\min(W,1)$, trivially also for $W=0$. Consequently

$$
 \sum_{r\in\mathcal B_k}J_r
       \le\min(A,BW)\ll (A+B)\mu(D\cap I_k).
$$

Substitute this in (11), sum over the disjoint intervals and use $\mu(D)\ll1$ on the term with $A$. This proves (5).

## 6. Deductions and scope

Take all odd prime labels at most $M\le H$ and assign the least prime divisor when possible. By (4)–(6),

$$
 H\mu\{p\in\mathcal O:\lambda_p\le M\}
          \ll_{s,\eta} M^{1+\eta}.
 \tag{13}
$$

For (1), take $\eta=\varepsilon/2$ and split $\lambda_p\le H$ into dyadic intervals $(2^{j-1},2^j]$ truncated at $H$. By (13) their contributions are $O_{s,\varepsilon}(2^{-j\varepsilon/2}/H)$. The tail costs $O(H^{-1-\varepsilon})$ by (6). Taking $M=H^{1-\delta}$ and $\eta=\delta/2$ in (13) gives (2).

For (3) keep the two terms of (5) separate. For $M=c_s H$ we have

$$
 H b_s\le H\mu(G)+H\mu(D)
 \le C_s M+(H+C_{s,\varepsilon}M^{1+\varepsilon})\mu(D).
$$

Choose $0<c_s<1$ with $C_s c_s\le b_s/2$, independently of $\varepsilon$. This proves (3).

The estimates constrain which exponents can account for an appreciable part of the reciprocal sum. They allow arbitrarily large least prime factors of the lengths. They give no contradiction for that case. A hypothetical infinite family could also keep the first several prime divisors fixed, in which case the large-$Y$ hypothesis for those cutoffs would fail.

## References

* [V] R. C. Vaughan, [The Bombieri–Vinogradov theorem](https://personal.science.psu.edu/rcv4/Bombieri.pdf), Section 1, for Siegel–Walfisz and the maximal mean estimate.
* [F] S. Adam Fletcher, Pace P. Nielsen and Pascal Ochem, [Sieve methods for odd perfect numbers](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf), Proposition 1 and the use of multiplicative orders.
* [H] Jacob Sussman, [Exponents and the extremes of the prime support of an odd perfect number](Horizon.pdf), Sections 3–5, for the initial-prime argument, choice of starting points and short-interval sieve.
* For comparison with results assuming coverage by a prescribed set of indices, see [A polynomial bound for the least prime factor of odd perfect numbers with restricted exponents](https://hexagonmath.org/pdf/2612.00265v3), Theorem 1.2 and Sections 4–6.

This draft has no formal verification or claim of priority.
