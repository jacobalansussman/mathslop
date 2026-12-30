# The primes supplying and receiving divisor sums near the least-prime bound

**Jacob Sussman** · AI-assisted proof draft for review

Suppose $N$ is odd and $\sigma(N)=2N$. Write $Y$ and $P$ for its smallest and largest prime factors, put $a_p=v_p(N)$, $n_p=a_p+1$, and set

$$
 X=Y^2,\qquad H=\log Y,\qquad h=\log H,\qquad
 T=2+\Omega(N)/X,\qquad t=\log T.
$$

Here $\Omega$ counts prime factors with multiplicity, $\omega$ counts distinct primes and $\tau$ counts positive divisors. The unique prime of odd exponent is denoted by $E$. Other prime divisors are called ordinary. The results are unconditional asymptotic estimates as $Y$ grows. Their constants need not be effective.

## 1. Two directions of divisibility

An ordinary prime $p$ requires $a_p$ copies of itself from other divisor sums. It also sends out the full factorization of $\sigma(p^{a_p})$. The two directions give different restrictions.

**Theorem 1.** Assume $\Omega(N)\le C X$ for fixed $C$.

1. For fixed $0<\delta\le1$, if $P\le X H^{2-\delta}$, there is $c=c(C,\delta)>0$ such that at least $\exp(c h^2)$ **distinct** primes in $(\exp(c h^2),Y)$ divide ordinary lengths. Their product divides $\tau(N)$ and is coprime to $N$. Moreover, for each fixed $A\ge1$, cyclotomic factors with largest order prime in $(H^A,Y)$ must account for $\gg_{C,\delta,A}XH$ in logarithmic size. Section 2 gives a version limiting the contribution counted at each order prime.
2. For fixed $A\ge1$, if $P\le X h^A$, then

$$
                \omega(N)\ge(1+c_{C,A})\operatorname{li}(X)
 \tag{1}
$$
for some $c_{C,A}>0$. More generally, if $P\le X H^A$ then
$$
         \omega(N)\ge\operatorname{li}(X)+
              c'_{C,A}\frac{X\log h}{Hh}.
 \tag{2}
$$

Here $\operatorname{li}(x)$ denotes the logarithmic integral. A consequence of part 1 is that if the prime factors of all ordinary lengths are at most $H^A$ for fixed $A$, then $P\ge X H^{2-o(1)}$ under the same size assumption. Section 2 also allows $\Omega(N)/X$ to grow.

The reference scale $X$ comes from the reciprocal sum over primes between $Y$ and $Y^2$. We use [Exponents and the extremes of the prime support](Horizon.pdf), denoted by [H], and [Simultaneous orders and the radicals of exponent lengths](Radicals.md), denoted by [R]. In particular [H] requires $\Omega(N)\gg X$ and under $\Omega(N)\le CX$ gives $P\gg_C X h$ and $\omega(N)\ge\operatorname{li}(X)+c_C Xh/H^2$. The assumptions on $P$ in (1) and (2) matter.

## 2. Incoming divisibilities

For any prime $r$ put

$$
 B_r=\sum_{\substack{q\mid N\\q\ne E}} \log q
       \sum_{\substack{d\mid n_q,\ d>1\\P^+(d)=r}}\varphi(d)
$$

where $P^+$ denotes the largest prime factor. The sums divide the ordinary logarithmic weight exactly, since $\sum_{d\mid n_q,\ d>1}\varphi(d)=a_q$. Each $\Phi_d(q)$ has logarithm between $\varphi(d)\log(q-1)$ and $\varphi(d)\log(q+1)$ by the product over primitive roots.

**Theorem 2.** There are absolute constants $K$ sufficiently large and $c_0>0$ sufficiently small with the following property. Suppose

$$
 0<\delta\le1,\qquad v\ge1,\qquad vt\le c_0\delta^2 h .
$$

Put $R=H^v$, $D=H^{\delta/16}$, $Q=XH^{2-\delta}$ and $L=\lceil Kvt/\delta\rceil$. Then

$$
 \begin{aligned}
 &\sum_{\substack{q\mid N\\q>Q}}\log q
              \sum_{\substack{d\mid n_q\\1<d\le D}}\varphi(d)
       +\sum_{R<r<Y}\min\left(B_r,\frac{XH e^{-L}t}{r}\right)\\
 &\hspace{30mm}\gg XH e^{-L}t\,\frac{\delta}{v}.
 \end{aligned}
 \tag{3}
$$

All sums over $p,q,r,\ell$ hereafter are over primes. In particular, if $P\le Q$, then

$$
 \sum_{\substack{R<r<Y\\ B_r>0}}\frac1r\gg\frac{\delta}{v},
 \qquad \#\{R<r<Y:B_r>0\}\gg R\,\frac{\delta}{v}.
 \tag{4}
$$

When $T$ is bounded, take $v$ a sufficiently small positive constant times $\delta^2 h$ for fixed $\delta$. The lower bound in (4) and $R=\exp(vh)$ give the first assertion in Theorem 1 after decreasing $c$. Taking $v=A$ fixed in (3) proves the size assertion there. Conversely, if no prime in $(H^A,Y)$ divides any ordinary length, $P\le XH^{2-\delta}$ forces $t>c_0\delta^2h/A$ for fixed $A,\delta$ and large $Y$. Hence $\Omega(N)\gg XH^{c_0\delta^2/A}$.

## 3. The missing primes below $X$

At an ordinary prime put $\lambda_p=P^-(n_p)$. By [R, (8)], uniformly for $U\ge Y$ and $1\le M\le H^3$,

$$
 \sum_{\substack{p\mid N,\ p\ne E\\ U\le p<eU,\ \lambda_p\le M}}\frac1p
               \ll M/H^2 .
 \tag{5}
$$

For $M<1$ the sum vanishes. We claim

$$
             \sum_{\substack{Y\le p<X\\p\nmid N}}\frac1p\ll t/H.
 \tag{6}
$$

Indeed, above $X$ split into intervals $[Xe^j,Xe^{j+1})$. The first $\lceil 2t\rceil$ intervals cost $O(t/H)$ by prime counting. On the others the inputs with $\lambda_p\le H e^{-j/2}$ cost $O(1/H)$ in total by (5). On the remainder $p\lambda_p\ge XH e^t$, so their sum is $\ll \Omega(N)/(XH e^t)\ll 1/H$. The exceptional prime costs at most $1/Y$. Finally $\sum_{p\mid N}1/p=\log2+O(1/Y)$ by the divisor-sum product, and the sum over all primes in $[Y,X)$ is $\log2+O(H^{-2})$ by the prime number theorem. This proves (6).

## 4. Selecting primes with few small orders available

Take the parameters of Theorem 2. We can assume $L\le\delta h/4$ by first fixing $K$ and then taking $c_0$ small enough. In fact $\delta h\gg\sqrt h$, $v\ll h$, and $T\le H$ for large $Y$. Write

$$
                 \rho=\frac{\log D}{\log R}=\frac{\delta}{16v}.
$$

We use the $L$ intervals $[U,eU)$ with $U=Xe^{-j}$ for $1\le j\le L$. In each there are $\gg \rho U/H$ primes $p$ for which

$$
             \prod_{\ell\le R}\ell^{v_\ell(p-1)}\le D .
 \tag{7}
$$

Here is a uniform proof. For each even integer $b\le D$ count primes $p\equiv1\bmod b$ such that $(p-1)/b$ has no prime divisor at most $R$. These sets are disjoint. For squarefree $m$ composed of primes at most $R$ the condition $m\mid(p-1)/b$ is exactly $p\equiv1\bmod bm$. The main term normalized by the prime integral on the interval is $1/\varphi(bm)$. The corresponding product is

$$
 \frac1{\varphi(b)}
       \prod_{\ell\le R}\left(1-\frac{\varphi(b)}{\varphi(b\ell)}\right)
              \gg\frac1{\varphi(b)\log R}.
$$

Indeed the ratios are $1/\ell$ if $\ell\mid b$ and $1/(\ell-1)$ otherwise. At 2 the former applies. Compare with Mertens' product, using the convergent correction over odd primes.

Apply odd Bonferroni truncation at the first odd integer $k\ge C_1\log\log R$ for sufficiently large absolute $C_1$. Since the sum of the local ratios is at most $\log\log R+O(1)$, the discarded main terms relative to $1/\varphi(b)$ are bounded by $\sum_{i>k}(\log\log R+O(1))^i/i!=O((\log R)^{-2})$. All moduli are at most $DR^k=X^{o(1)}$. For a fixed modulus there are at most $D$ choices of $b$, each fixing $m$. The maximal Bombieri–Vinogradov theorem [V], with partial summation on $[U,eU)$ and higher prime powers removed, bounds the combined absolute error by $O(U/H^{6})$ using a sufficiently large fixed logarithmic saving. This absorbs the repetitions since $D\le H$. Summing $1/\varphi(b)\ge1/b$ over even $b\le D$ now proves (7) with the stated count, since $\rho\gg1/h$.

We remove several exceptional sets. We use the Brun–Titchmarsh bound [X] in the form $\#\{p\in[U,eU):p\equiv1\bmod r\}\ll U/(rH)$ for $r\le YH^2$, since $\log(U/r)\gg H$.

* Discard primes dividing any length, at most $O(\Omega(N)/Y)$ globally since the sum of distinct prime factors of an integer is at most the integer and $\sum n_q\le 2\Omega(N)$. This is $o(\rho U/H)$ even on the smallest interval.
* Discard $p$ with $r\mid p-1$ for some $r\ge Y$ dividing a length. For $Y\le r\le YH^2$ the cost is $O((U/H)h/H)$ by Brun–Titchmarsh and prime counting. There are $O(\Omega(N)/(YH^2))$ possible larger $r$, each allowing at most $eU/(YH^2)$ multiples, hence cost $O(U/H^3)$ since $\Omega(N)\le XH$.
* Discard $p$ with $r\mid p-1$ for some $R<r<Y$ dividing $n_E$. The sum of $1/r$ over such $r$ is $O(H/(R\log R))=o(\rho)$ since $\log n_E=O(H)$ and $\delta h\to\infty$. Thus this costs $o(\rho U/H)$ as well. Remove $p=E$ if present.

## 5. Counting what reaches the selected primes

Let $\mathcal B$ consist of $R<r<Y$ with $B_r>XH e^{-L}t/r$. If $\sum_{r\in\mathcal B}1/r\ge c_1\rho$ for sufficiently small fixed $c_1>0$, (3) follows at once. Otherwise remove from (7) also the primes with $p\equiv1\bmod r$ for any $r\in\mathcal B$. This costs at most $O(c_1\rho U/H)$ and leaves $\gg \rho U/H$ primes per interval.

Their combined reciprocal sum is $\gg L\rho/H$. By (6) the same order remains among primes actually dividing $N$ if $K$ was taken large enough, since $L\rho\ge Kt/16$. By (5) we may further discard all with $\lambda_p\le c_2\rho H$ for a sufficiently small absolute $c_2>0$. The remaining set $S$ satisfies

$$
     \sum_{p\in S}a_p\log p
       \gg X e^{-L}(\rho H)H\frac{L\rho}{H}
       \gg XH e^{-L}t\,\frac{\delta}{v}.
 \tag{8}
$$

Here $p\ge Xe^{-L}$ and $a_p\ge(2/3)\lambda_p$. Every copy in (8) is supplied by some $\Phi_d(q)$ with $d>1$ dividing $n_q$. Since $p$ divides no length, the order of $q$ modulo $p$ is exactly $d$ by separability of $x^{n_q}-1$ in characteristic $p$. Thus $d\mid p-1$. If $d>D$ then (7) implies $r=P^+(d)>R$. All the removals force $R<r<Y$, $q\ne E$ and $r\notin\mathcal B$. The logarithms of these factors are bounded by twice the corresponding terms $B_r$, which have not been reduced by the minimum in (3).

For $d\le D$ the terms at $q>Q$ cost at most twice the first sum in (3). Those at $q\le Q$ cost

$$
  \ll D^2\log Q+
       D^2\sum_{\substack{q\mid N,\ q\le Q,\ q\ne E\\\lambda_q\le D}}\log q
       \ll D^2\log Q+D^3 Q/H .
$$

Here we separated the Euler prime, used $\sum_{d\le D}\varphi(d)\le D^2$, and summed (5) over unit logarithmic intervals up to $Q$. The last term is $XH\exp(-13\delta h/16)$. This is negligible relative to (8) since $L\le\delta h/4$, $\delta h\gg\sqrt h$ and $\delta/v\gg1/h$. This proves (3).

## 6. How many primes receive the outgoing factors?

For the rest assume $\Omega(N)\le CX$. We prove a more general version of (1)–(2). For any $Z\ge X$ put

$$
                  m=2+\left\lceil\frac{4\log(Z/X)}{\log h}\right\rceil.
$$

At least one of the following holds, with positive constants depending only on $C$.

$$
 \begin{aligned}
 &\sum_{q\mid N,\ q>Z}a_q\log q\gg_C XH,\quad\text{or}\\
 &\omega(N)\ge \operatorname{li}(X)+
               c_C\frac{X}{H\min(m,H/h)} .
 \end{aligned}
 \tag{9}
$$

Thus the unrestricted version of the second bound, with denominator $H^2/h$, is recovered at the largest scales by the direct argument below. Taking $Z=\max(P,X)$ gives the conclusions of Theorem 1, part 2.

By [R, Section 7] there is a set of $\gg_C X/H$ ordinary inputs $p\asymp_C X$ with prime $n_p\asymp_C H$. For $Q_0=c_3 X h$ with $c_3>0$ sufficiently small in terms of $C$, at least $\gg_C X/H$ of these inputs send at least half the logarithm of $\Phi_{n_p}(p)$ to primes larger than $Q_0$. Indeed, cover the two bounded ratios by $O_C(1)$ unit logarithmic intervals for $p$ and doubling intervals for $n_p$. By [H, Lemma 6] the total reciprocal sum of the inputs with at least half their output at or below $Q_0$ is

$$
                  O_C\left(\frac{\log h+c_3 h}{Hh}\right).
$$

For large $Y$, $Q_0$ is larger than every input. Hence the outgoing factors at $q>Q_0$ from the selected inputs carry logarithmic size $\gg_C XH$. Their product divides $N$ by multiplication of the row divisibilities. If at least half that size occurs beyond $Z$, the first assertion of (9) follows.

For a fixed prime $q>Q_0$ let

$$
    F(q)=\#\{r\in\mathcal R:r\mid q-1\},
$$

where $\mathcal R$ is the set of prime lengths occurring at the selected inputs. A contribution from length $r$ requires $r\mid q-1$ since $q>r$. By [H, Lemma 5] for a fixed $q,r$ the sum of $v_q(\Phi_r(p))\log q$ over these inputs of length $r$ is $O_C(rH)=O_C(H^2)$. The lemma applies since every positive power of $q$ exceeds the input bound. For clarity, its proof counts products of the input primes below $q^j$ that belong to the roots of $x^r=1\bmod q^j$. If $k_j$ inputs qualify and $l=\lfloor j\log q/\log U_0\rfloor$ with $U_0$ a strict upper bound for the inputs below $Q_0$, then $\binom{k_j+l-1}l\le r$ by unique factorization. Summation gives the stated bound including repeated factors.

Consequently if the first case of (9) has not occurred, we must have

$$
             \sum_{\substack{q\mid N\\ Q_0<q\le Z}}F(q)\gg_C X/H .
 \tag{10}
$$

The estimate $F(q)\le|\mathcal R|\ll_C H/h$ already requires $\gg_C Xh/H^2$ distinct primes. We improve it when $m\le H/(8h)$.

## 7. Counting the overlaps

We have $\sum_{r\in\mathcal R}1/(r-1)\ll_C 1/h$ by prime counting, as all $r$ are in a fixed multiplicative range about $H$. A product of $m$ distinct such primes is at most $\exp(2mh)\le\exp(H/4)$, so Brun–Titchmarsh applies up to $Z\ge X$. Summing over **all** primes $q$ gives

$$
 \sum_{q\le Z}\binom{F(q)}m
       \ll\frac{Z}{H\,m!}
              \left(\sum_{r\in\mathcal R}\frac1{r-1}\right)^m.
$$

Indeed each subset of $m$ labels imposes one progression modulo their product. For $F(q)\ge m$ we have $F(q)\le m\binom{F(q)}m$. Thus these primes contribute at most

$$
               O\left(\frac ZH \frac{(C_4/h)^m}{(m-1)!}\right)
                     =o_C(X/H)
$$

to (10), uniformly by the choice of $m$, since $C_4/h\le h^{-1/2}$ eventually. All remaining terms in (10) are less than $m$. This forces $\gg_C X/(Hm)$ different primes beyond $Q_0$. When $m>H/(8h)$ use the preceding direct estimate. Altogether the number $M$ of distinct primes of $N$ beyond $Q_0$ satisfies

$$
                M\gg_C X/(H\min(m,H/h)).
$$

Finally compare with the full set of primes in $[Y,X]$. Each omission loses at least $1/X$ in the reciprocal sum and each addition earns at most $1/X$, or at most $1/Q_0$ beyond $Q_0$. By the prime number theorem with classical remainder and the abundancy identity,

$$
 \omega(N)\ge\pi(X)-\pi(Y-1)+M(1-X/Q_0)-O(X/H^4+X/Y).
$$

As $\pi(X)-\pi(Y-1)=\operatorname{li}(X)+O(X/H^4+Y)$, the errors are $o(M)$. This proves (9).

## 8. Scope and sources

Both directions permit ordinary lengths with many large prime factors and substantial output at large primes. The results do not imply a universal bound for the least prime, or settle existence.

* [H] Jacob Sussman, [Exponents and the extremes of the prime support of an odd perfect number](Horizon.pdf), Lemmas 5 and 6 and Sections 10–13.
* [R] Jacob Sussman, [Simultaneous orders and the radicals of exponent lengths](Radicals.md), Sections 5–7.
* [V] R. C. Vaughan, [The Bombieri–Vinogradov theorem](https://personal.science.psu.edu/rcv4/Bombieri.pdf), Section 1, maximal form.
* [X] Wei Xie, [Primary components and large prime factors of cyclotomic values](https://arxiv.org/abs/2611.00075), Lemma 2.1 for the classical Brun–Titchmarsh inequality.

This draft has no formal verification or priority claim.
