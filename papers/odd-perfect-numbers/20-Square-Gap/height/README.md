# Lengths that force small prime factors out of a square

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The result and its scope

Write $Y>1$ for an odd square, $\sigma(Y)/Y=A/D$ in lowest terms with $1<A/D<2$ and $\gcd(A,Y)=1$. For each prime $p\mid Y$ put $a_p=v_p(Y)$, $n_p=a_p+1$, $h_p=a_p\log p$ and $S_p=\sigma(p^{a_p})$. Write
$$
 H=\log Y,\quad b=\log(A/D),\quad J=\log D,\quad K=\log A,\quad
 R(Y)=\frac{JK}{bH},\qquad M=\max_{p\mid Y}\log p.
$$
We study $H\to\infty$. Put $h_q=0$ at absent primes and $h(B)=\sum_{p\in B}h_p$. The label $n_p$ is called the length.

**Theorem 1.** Fix an odd prime $\ell$ and suppose every length is a positive power of $\ell$. Let
$$
          T=\sqrt{H/M},\qquad \beta_\ell=1-\frac{\ell-1}{\ell^2}.
$$
Under the consecutive integer height input (AC) below, if $T\to\infty$, then
$$
          \boxed{\displaystyle K+h_\ell\ \ge\
                   (\beta_\ell^{-1/2}-o(1))\,T\log T.}             \tag{1}
$$
If $\ell$ is absent, or $h_\ell=o(T\log T)$, this gives
$$
               R(Y)\ge
          \left(\frac{1}{4\beta_\ell}-o(1)\right)
                        \frac{\log^2(H/M)}{bM}.                    \tag{2}
$$
In particular $R(Y)$ stays strictly above one in the limit if
$$
        M\le c(\log H)^2,\qquad c<1/(4\beta_\ell\log 2)
$$
and the same condition on $h_\ell$ holds. For $\ell=3$ the cutoff constant is $9/(28\log2)$. This range includes prime bases growing faster than any fixed power of $H$. Under both restrictions the square cannot be one of the unbounded, low-score witnesses in [the extraction theorem](https://github.com/jacobalansussman/mathslop/blob/f25d7ba510e1c28393ebfa89872e44666f4b6ae9/papers/odd-perfect-numbers/19-Feedback/Feedback.md).

For bases at most $H^C$, Section 5 gives a power improvement with a weaker height input. It also allows mixed lengths. The hypotheses on the length distribution, on the size of the bases, and on the possible internal consumption at $\ell$ are substantial. Neither argument proves a universal lower bound for $R$.


## 2. Two routes to the height input

Our stronger input is the following inequality for each $\epsilon>0$, with $c_\epsilon\ge1$ independent of the prime $p$ and integer $n\ge2$,
$$
      p^n\le c_\epsilon\,\operatorname{rad}(p(p^n-1))^{1+\epsilon}.    \tag{AC}
$$
The weaker input (W) uses only $\epsilon=1$.

* The constant-multiple form of integer $abc$ applied to $1+(p^n-1)=p^n$ gives (AC) immediately by coprimality. [Sutherland's verification report](https://math.mit.edu/~drew/abc/) gives the statement of the declaration **abc.variants.lt_constant_mul** and reports checks for the external Lean development. We have not replayed it.
* Alternatively the rational logarithmic frame hypothesis [(F) in Jets, Section 2](https://github.com/jacobalansussman/mathslop/blob/e55a0a553cd84d69ce5c62dfdf3b16a6cbdda206/papers/odd-perfect-numbers/05-Harmonic/Jets.md) suffices by itself. If (AC) fails, take an unbounded sequence $w=p^n$ violating it by arbitrarily large factors at one fixed $\epsilon$, with scale $\log w$. The sequence is transcendental over $\mathbb Q$ in the sequence field since $w\to\infty$. Use $w\,d/dw$ on $\mathbb Q(w)$. At infinity and all primes away from $w-1$ choose the frame $w$ with logarithmic Jacobian one. At primes dividing $w-1$ choose $w-1$ with logarithmic Jacobian $w/(w-1)$. The sum in (F) is precisely
$$
                  \log(w-1)-\log\operatorname{rad}(w(w-1)).
$$
It would be at most $o(\log w)$, a contradiction. This uses only the dimension-one specialization. The two routes incur no cumulative saving.

We label the consequences by their inputs so that the dependence can be checked separately. All the counting arguments below are elementary except where the earlier two-step descent estimate is explicitly invoked.

## 3. Paying for lengths and counting distinct deliveries

Write $m_{pq}=v_q(S_p)$ for $q\mid Y$. Each target $q$ receives at most $a_q$ copies since $\gcd(A,Y)=1$, and all factors of the $S_p$ outside $Y$ together have log weight $K$. The unfilled copies have total log weight $J$. An arrow $p\to q$ means $m_{pq}>0$. For any set $B$ of odd primes put
$$
   f_p(B)=\sum_{\substack{\ell\in B\\\ell\mid p-1}} v_\ell(n_p)\log\ell.
$$
Lifting the exponent gives
$$
                      \sum_{p\mid Y} f_p(B)\le K+h(B).              \tag{3}
$$
In fact each term counts factors of $S_p$ at primes of $B$, hence uses either the outside numerator or the limited capacity inside $Y$. This works with a different $B$ for each $Y$.

For any collection $U$ of rows the weight of repeated copies beyond the first in each internal pair satisfies
$$
 E(U)=\sum_{p\in U,\ q\mid Y}(m_{pq}-1)_+\log q
     \le \epsilon h(U)+2\sum_{p\in U}\log p+O_\epsilon(|U|).           \tag{4}
$$
Indeed the loss in one row is at most $\log S_p-\log\operatorname{rad} S_p$. By $(p-1)S_p=p^{n_p}-1$, (AC) gives
$$
 \log\operatorname{rad} S_p\ge
    \frac{n_p\log p-\log c_\epsilon}{1+\epsilon}-2\log p.
$$
Use $\log S_p\le h_p+\log 2$ and sum. In particular if the minimum length in $U$ tends to infinity, then $E(U)=o(H)$ by taking $\epsilon$ arbitrarily small **after** the upper limit.


## 4. The loss from a missing residue in each coset

We prove (1) even if the rows whose lengths are **not** powers of $\ell$ form an exceptional set $X$ with $h(X)=o(H)$. First suppose $K+h_\ell=O(T\log T)$, as suffices along any subsequence violating (1). In particular $J<K=o(H)$.

For an arrow $p\to q$ with $p\notin X$, the order of $p$ modulo $q$ divides $n_p$. If the order is one, $q\mid n_p$ by the geometric sum, hence $q=\ell$. Otherwise $q\equiv1\bmod\ell$. Consequently targets different from $\ell$ and not one modulo $\ell$ have total height at most $J+h(X)+\log 2=o(H)$. This includes all their possible incoming supplies from $X$.

On the remaining ordinary rows with $p\equiv1\bmod\ell$, (3) charges the full $\log n_p$ to $K+h_\ell$. Their count is $O(T\log T)$ as each length is at least three. Keep just those with
$$
                n_p\ge T/(\log T)^2
$$
and denote this set by $U$ with size $m$. The smaller rows just discarded cost $O(T\log T\cdot TM/(\log T)^2)=o(H)$. Thus
$$
         h(U)=H-o(H),\quad m=O(T),\quad
         K+h_\ell\ge m(\log T-2\log\log T).                          \tag{5}
$$
Let $d_q(U)$ count the distinct suppliers in $U$. By (4) we have
$$
         \sum_{q\in U} (a_q-d_q(U))\log q
                    \le J+H-h(U)+\log2+E(U)=o(H).                  \tag{6}
$$
The same conclusion holds with $U$ replaced by any subset still carrying $H-o(H)$. In particular $H-o(H)\le m^2 M$ and $m\ge(1-o(1))T$.

Fix $0<\rho<1/4$. Remove the vertices with $n_q>(1+\rho)m$. Their total height is $o(H)$ by (6), since $d_q(U)\le m$ and $a_q-d_q(U)\ge c_\rho a_q$ there for large $m$. Write $V$ for the remaining set and $N$ for the largest power of $\ell$ at most $(1+\rho)m$. All lengths in $V$ divide $N$. A length smaller than $N$ is at most $N/\ell$.

**Coset count.** For any $q\in V$, at most $(1-1/\ell)N$ suppliers in $V$ are less than $q$. Indeed these primes give distinct representatives in $[1,q-1]$ of roots of $z^N=1$ in $\mathbb F_q^\times$. There are $\gcd(N,q-1)$ roots by cyclicity. If fewer than $N$, the count is at most $N/\ell$. Otherwise partition the roots into cosets of the subgroup of order $\ell$. The residues in each coset sum to zero modulo $q$ by a geometric series. If all $\ell$ of them were represented by the indicated primes, their sum would be a positive multiple $j q$ with $1\le j<\ell$. Each prime is one modulo $\ell$ and $q\ne\ell$, so $\ell\mid j$, impossible.


Order $V$ by decreasing prime, starting with index zero. At index $j<N/\ell-\rho m$, the coset count gives
$$
                  d_q(V)\le j+(1-1/\ell)N<N-\rho m .
$$
Among these indices all rows with $n_q=N$ together have height $o(H)$ by (6) for $V$, since their deficit in distinct suppliers is at least $\rho m-1$ and $N\le(1+\rho)m$. Every other early row contributes at most $(N/\ell)M$. Pad the ordered list to $m$ terms with zero heights at the end. There are at least $N/\ell-\rho m$ early indices, counting any padding. Hence
$$
 \begin{aligned}
       H&\le \left[mN-(N/\ell-\rho m)(1-1/\ell)N\right] M+o(H)\\
        &\le \left[\beta_\ell+O(\rho)\right] m^2 M+o(H).
 \end{aligned}
$$
Indeed $v-(\ell-1)v^2/\ell^2$ is increasing on $0\le v\le5/4$, and $N/m\le1+\rho$. Letting $\rho$ decrease after the limit gives $m\ge(\beta_\ell^{-1/2}-o(1))T$. Apply (5) to finish (1), then use $J=K-b$ and $b<\log2$ for (2). $\square$

The same proof applies uniformly to a varying odd prime $\ell$ with the coefficient $\beta_\ell$ at each index. If no such vertices survive in $V$ the height estimates have already contradicted the starting assumption. For comparison, omitting the coset step would give only $\beta_\ell=1$.

**Improvement for actual upper sets.** In (3) with $B=\{\ell\}$ we may replace $K$ by $v_\ell(A)\log\ell$. To draw the consequence, suppose $h_\ell=o(T\log T)$, $K=O(T\log T)$ and $\ell$ is fixed. Then (5) with this replacement and $m\ge(\beta_\ell^{-1/2}-o(1))T$ force $v_\ell(A)\to\infty$. In particular $\ell$ must be absent from $Y$. Under the [complement condition](../Layer.md) $\sigma(A)\le2D$, monotonicity of abundancy gives
$$
                   b\le\log(2(1-1/\ell))+o(1).
$$
Thus for squares with the complement condition the cutoff in Section 1 improves to $c<1/(4\beta_\ell\log(2(1-1/\ell)))$. For example at $\ell=3$ this is $9/(28\log(4/3))$. Indeed, on a subsequence with $R\le1+o(1)$ and $M\le c\log^2 H$ we have $K=O(\sqrt H)=O(T\log T)$, exactly the extra bound used above.

## 5. A power bound for polynomial-size bases

We use only (W) in this section. Call $U$ a set of components and write $Y_U=\prod_{p\in U}p^{a_p}$.

**Lemma 2.** Fix $C\ge1$. There are constants $\eta,c>0$ depending only on $C$ and the input bounds such that for all sufficiently large $H$, if $|U|\le H^{1/2+\eta}$ and $p\le H^C$ for all $p\in U$, then
$$
                        K+H-h(U)\ge cH.                           \tag{7}
$$
There is no restriction on the number or size of the bases outside $U$.

**Proof.** It suffices to suppose $h=h(U)\ge H/2$. Write $K_U$ for the log numerator of the reduced abundancy of $Y_U$. The outside factors of $\sigma(Y_U)$ contribute at most $K+H-h$, since the ones in $Y/Y_U$ cost at most the height of that product. There is no internal surplus since $\gcd(A,Y)=1$, so $K_U\le K+H-h$.


Apply [Descent, Section 4, (11)](https://github.com/jacobalansussman/mathslop/blob/e55a0a553cd84d69ce5c62dfdf3b16a6cbdda206/papers/odd-perfect-numbers/05-Harmonic/Descent.md) to $Y_U$ with fixed parameters
$$
 Q=\sqrt{h/\log h},\quad A_0=3C,\quad
 u=2^{-600 A_0}/100,\quad \eta=u/10,\quad r=\lceil4A_0\rceil+1.
$$
Here $Q,A_0,r$ denote the parameters called $K,A,M$ in that estimate. Its hypotheses hold since $H^C\le Q^{A_0}$ and $\sum_{p\in U}\log p\le C H^{1/2+\eta}\log H\le Q^{1+u}$ eventually. Both tail terms vanish. The important choice is a **fixed** retention $z=1/2$, giving
$$
       2^{-(r+1)} h\le(r+1)\left(K_U+
       \sum_{p\in U}(h_p/2-\log\operatorname{rad} S_p)_+
                                      +O_C(h Q^{-3u})\right).
$$
By the row estimate preceding (5) with $\epsilon=1$, the sum is at most $2\sum_{p\in U}\log p+O(|U|)=o(h)$. Consequently $K+H-h\ge K_U\gg_C h$ and (7) follows. This application uses the earlier draft's two-step counting argument, including its exponential sum input, without a conjecture about $R$. $\square$

**Corollary 3.** With $C,\eta,c$ as above, suppose outside a set of total height at most $cH/2$ one has
$$
                  p\le H^C,\qquad f_p(B)\ge w
$$
for some $w>0$ and any set $B$ of odd primes. Then
$$
             K+h(B)\ge \min(cH/2,\ w H^{1/2+\eta}).                 \tag{8}
$$
Indeed the indicated rows either exceed the count limit in (7), when (3) applies, or they meet it, when (7) applies. If $w$ is bounded below by a positive constant and $h(B)=o(H^{1/2+\eta})$, then $R(Y)\gg H^{2\eta}$ since $b<\log2$.

In particular take all bases at most $H^C$ and all lengths powers of a common odd prime $\ell$, allowing exceptions in length of height $o(H)$. If $h_\ell=o(H^{1/2+\eta})$, then $R(Y)\gg H^{2\eta}$. To see this, if $K\ge cH/8$ the assertion is immediate. Otherwise the total height of the nonpaying rows is at most $J+h_\ell+2h(X)+\log2<cH/2$ eventually, by the order argument of Section 4. Take $B=\{\ell\}$ and $w=\log3$.

Even without a length assumption, if $K=o(H)$, any group of at most $H^{1/2+\eta}$ primes of polynomial size must leave at least $cH/2$ of the height outside it. These exponents and constants are asymptotic and exceptionally small. No numerical cutoff is claimed.


## 6. Mixed lengths beyond the polynomial range

A consequence of the proof before the coset count is useful with many length types. Fix $0<\tau\le1$ and suppose $f_p(B)\ge\tau\log n_p$ except on a set of height $o(H)$. With $T\to\infty$, (AC) implies
$$
                K+h(B)\ge(\tau-o(1))T\log T .                      \tag{9}
$$
Indeed it suffices to treat $K+h(B)=O(T\log T)$. Equation (3) bounds the number of nonexceptional rows by $O_\tau(T\log T)$. Keeping lengths at least $T/(\log T)^2$ among those rows still leaves height $H-o(H)$. For their count $m$, (6) gives $m\ge(1-o(1))T$ without any congruence assumption. Applying (3) again gives (9). Thus the same method can use different primes in $B$ on different rows.

In the [copy-coordinate calculation](../geometry/README.md) the squared discrepancy is $L=J+K=2K-b$. For instance (9) gives
$$
                 L+2h(B)\ge(2\tau-o(1))T\log T .
$$
The count of actual prime copies is essential for both (3) and (6). In particular reducing every entry modulo two before estimating (3) can erase the whole contribution of a selected length factor.

Run [check.py](check.py) with Python 3.11 or later. It checks 47,148 payment inequalities and 56,812 induced products on qualifying small squares, as well as 2,730 order tests, 671 complete cosets and 2,710 capacity calculations. The finite tests do not certify the external hypotheses, the two-step estimate or the asymptotic arguments.


## 7. A quantitative limit on a single length family

Here we combine the payment test with the subsequent [VisitBounds, Theorem 1 and its corollary](https://github.com/jacobalansussman/mathslop/blob/077c040ac0c3addec9e549d47e5c3d9d83578421/papers/odd-perfect-numbers/05-Harmonic/VisitBounds.md). The improvement applies even if a substantial fraction of the square has other lengths and arbitrary prime sizes. This section depends on the cited draft's two-step descent proof.

**Proposition 4.** Fix $C>0$ and an odd prime $\ell$. Write $r=\max(1,\lfloor2C\rfloor)$ and let $L$ consist of the bases $p\le H^C$ with $n_p$ a positive power of $\ell$. There is an $\eta'>0$ depending only on $C$ such that, on any family of bounded score with $h_\ell\le H^{1/2+\eta'}$,
$$
              \boxed{\displaystyle
                 \frac{h(L)}H\le\frac{1+c}{1+2c}+o(1),\qquad
                 c=\begin{cases}
                    1/r&\text{under (AC)},\\
                    1/(2^{r+1}-2)&\text{under (W)} .
                 \end{cases}}                                      \tag{10}
$$
For example under (AC) a bounded-score family with $h_3=O(\sqrt H)$ can put at most $3/4+o(1)$ of its weight on bases up to $H$ with lengths $3,9,27,\ldots$ . For the cutoff $H^2$ the limit is $5/6$.

**Proof.** Put $U=\{p\in L:p\equiv1\bmod\ell\}$. Every delivery within $L$ from a row of $L$ lands in $U$ or at $\ell$. The total log weight from $L$ is at least $h(L)$. Thus
$$
  h(U)\ge 2h(L)-H-K-h_\ell,\qquad
  K_U\le H-h(L)+K+h_\ell,
$$
where $K_U$ is the log numerator for the subproduct on $U$. The first inequality charges every output outside $U$ to the complement of $L$, the outside numerator or $\ell$. The second does the same for rows in $U$ alone, using the absence of internal surplus.

Bounded score gives $K=O(\sqrt H)$. Each member of $U$ pays $\log\ell$, so $|U|\le(K+h_\ell)/\log\ell$ by (3). Choose $C'>C$ close enough that the value of $r$ does not change and take $0<\eta'<\min(1/4,\eta(C')/2)$ using VisitBounds. On any subsequence with $h(U)\gg H$ one has $p\le h(U)^{C'}$ on $U$ and $|U|\le h(U)^{1/2+\eta(C')}$. The cited bound gives $K_U\ge c h(U)-o(H)$ under the respective inputs. The same inequality is trivial when $h(U)=o(H)$, so it holds in general by subsequences. Hence
$$
            c(2h(L)-H)\le H-h(L)+o(H),
$$
as claimed. $\square$

