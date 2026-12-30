# A sieve with delayed reciprocal sums for odd perfect numbers

**Jacob Sussman** · AI-assisted conditional proof draft for review · [Numerical checks](source/Delayed-source/verify.mjs)

Suppose $N$ is odd with $\sigma(N)=2N$. Let $E$ be its Euler prime, $Y$ and $P$ its smallest and largest prime divisors, $a_p=v_p(N)$ and $n_p=a_p+1$. Call the primes other than $E$ ordinary. Use the [primitive positive weights](Weights.md) satisfying

$$
 M_{pq}=v_q(\sigma(p^{a_p})),\qquad
 \sum_{q\mid N}M_{pq}w_q=a_pw_p,\qquad
 m=\min w_p,\quad W=\max w_p,\quad \lambda=W/m.
$$

We use **(H)**, the Riemann hypothesis for zeta and all primitive Dirichlet $L$-functions. The estimates below use (H) explicitly. Write $\mu(S)=\sum_{p\in S}1/p$.

**Theorem 1.** Assume (H), $Y>1000$ and every ordinary length $n_p$ has all its prime factors in $\{3,7\}$. There is **no bound on the exponents in the hypotheses**. Then

$$
     \log P<5001\lambda.
$$

More than 120 million distinct ordinary primes $p>12\,000\,000\,000$ satisfy $p^{a_p}\mid\sigma(E^{a_E})$. Among them more than 9.4 million different weights occur, and $w_E>9\,400\,000\log E$. In particular every fixed upper bound on $\lambda$ gives finiteness in this family.

Here is a local version allowing arbitrary lengths. Put $X_1=12\,000\,000\,000$. Define

$$
 \begin{aligned}
 D_0&=\{p\mid N:\ p\ne E,\ (n_p,21)=1\},\\
 U&=\{p\mid N:\ p\ne E,\ p\notin D_0,\ p>X_1,\
                  p\equiv 2\bmod3,\ p\not\equiv1\bmod7\}.
 \end{aligned}
$$

**Theorem 2.** Assume (H), $Y>1000$, every member of $D_0$ exceeds $X_1$, and $\mu(D_0)\le0.0005$. Then

$$
 \mu(U)>0.0100-\mu(D_0),\qquad
 \mu(U\cap(X_1,e^{5000}])>0.0018 .
$$

If also $\log P\ge5001\lambda$, **every** member $p$ of that interval in $U$ has an ordinary supplier $\ell<e^{5001\lambda}$ whose length has a prime factor outside $\{3,7\}$ at most $p$. There are more than 21.6 million such targets. The suppliers need not be distinct.

The main change from [the earlier conditional sieve](Supply.md), cited below as [S], is to remove all actual divisors of $N$ from the sieving primes. This avoids any estimate on the total exponent at small primes. The cost at each scale is controlled by the reciprocal sum in a different set at a smaller scale. The [finite-zero argument](Finite.md) gives an unconditional estimate with a growth condition on the exponents, including the case of ordinary exponents 2 and 6.

## 1. Assignment and the finite ranges

Outside $D_0$, assign each ordinary $p$ to type 3 when $3\mid n_p$, otherwise to type 7. At type $j$ the divisor sum contains $\Phi_j(p)=1+p+\cdots+p^{j-1}$. Thus $p\not\equiv1\bmod j$ because $j\nmid N$. Every prime factor of this polynomial is 1 modulo $j$. For assigned primes above $X_1$ outside $U$ we have the two sets

| Set | Type | Modulo 3 | Modulo 7 | Proportion $b_j$ of reduced classes mod 42 | Absolute character coefficient sum $B_j$ |
|---|---:|---:|---|---:|---:|
| $T_3$ | 3 | 2 | 1 | $1/12$ | 1 |
| $T_7$ | 7 | 1 | other than 1 | $5/12$ | $5/3$ |

In particular a prime of $N$ eligible for sieving type $j$, meaning 1 modulo $j$, belongs to the **opposite** set $T_{10-j}$, its lower-range counterpart, $D_0$ or $\{E\}$. The Euler prime satisfies $E\equiv1\bmod12$ and $E>2000$ since $(E+1)/2$ is odd and divides $N$.

Use the finite tables in [S, Section 2](Supply.md) and [the finite-zero argument, Section 2](Finite.md). The sum over all ordinary primes below $X_1$ is less than $0.18001+0.04890=0.22891$. The corresponding individual bounds on the low classes of $T_3,T_7$ are $0.0162,0.0873$. These tables remain valid here. The tests on a prime or on the factors of a possible Euler half only require assignments below $X_1$. In particular all the primes used to eliminate roots are below $X_1$. Thus with

$$
         d_3=0.0883,\qquad d_7=0.0172
$$

the reciprocal sum of the omitted sieving primes through $e^v$ is at most $d_j+\mu(T_{10-j}\cap[1,e^v])$. The $0.001$ allowance includes both $E$ and $D_0$.

## 2. Sieve inequality

Write $t_1=371/16<\log X_1$, $X=e^t$, $V(x)=6x(1-x)$ on $[0,1]$ and zero otherwise, and

$$
    P_j(t)=e^{-t}\sum_{p\in T_j}(\log p)V(pe^{-t}),\qquad
    g(t)=1/t+5/(6t^2)+1/(3t^3).
$$

As in [S, Section 3], $\mu(T_j)=\int_{t_1}^\infty g(t)P_j(t)\,dt$ and $g(t)\le1/t+0.86/t^2$ on this interval. For $v>t_1$,

$$
 \mu(T_j\cap[1,e^v])\le1.009\int_{t_1}^{v+3}g(t)P_j(t)\,dt. \tag{1}
$$

Indeed the part lost for one prime beyond $\log p+3$ is at most $3e^{-6}(1+0.86/t_1)/p<0.008/p$, by bounding $V(x)\le6x$ and integrating. For $v\le t_1$ the left side vanishes.

On squarefree indices built from primes $\ell>7$ with $\ell\equiv1\bmod j$, use the multiplicative functions

$$
 f(\ell)=\frac{j-1}{\ell-j},\qquad c(\ell)=1+2(\ell-1)/j.
$$

Include 1 in the sums $G(z)=\sum_{k\le z}f(k)$, $C(z)=\sum_{k\le z}f(k)c(k)$ and $D(z)=\sum_{k\le z}f(k)c(k)\log k$ when $z\ge1$. A star omits every prime dividing $N$. For any $1\le z\le e^{t/4}$,

$$
 P_j(t)\le\frac{b_j}{G^*(z)}
    +1.61 B_j e^{-t/2}
        \frac{4C^*(z)^2+2C^*(z)D^*(z)}{G^*(z)^2}. \tag{2}
$$

This is [S, (5)] with the indicator cutoff. The character bound there holds with 1.61 for $X\ge75\,000\,000$ and modulus $Q\ge42$, by the displayed residual estimate following [S, (4)]. No prime in $T_j$ hits an order-$j$ residue at a retained modulus. Such a hit would put that modulus in $N$.

Let $\kappa_3=2.01,\ \kappa_7=6.05$. At an omitted prime $f(\ell)\le\kappa_j/\ell$ because $\ell>1000$. If $R$ bounds the reciprocal sum of all omissions through $z$, then

$$
 \frac{G(z)}{G^*(z)}\le e^{\kappa_j R},\qquad
 G^*(z)\ge G(z)-\kappa_j
    \sum_{\ell\ \mathrm{omitted},\ \ell\le z}\frac{G(z/\ell)}{\ell}. \tag{3}
$$

For the first inequality split each index into omitted and retained prime factors and extend the sum on the former to a product. For the second charge an index to every omitted prime dividing it.

## 3. The unrestricted denominator

Let $X_0=10^8$, $h_\ell=(j-1)/(\ell-1)$, $M(v)=\sum_{\ell\le e^v} h_\ell\log\ell$ on the unrestricted sieving primes, $F(v)=G(e^v)$ and $I(u)=\int_0^u F(v)\,dv$. We use

$$
 M(v)\ge v-\beta_j\quad(v\ge0),\qquad
 F(u)\ge c_j(u+\beta_j)\quad(u\ge16), \tag{4}
$$

where $(\beta_3,c_3)=(3.2,0.209)$ and $(\beta_7,c_7)=(3.5,0.185)$.

The first bound through $\log X_0$ is checked directly. To continue it define $J(x)=3x^2-2x^3$ on $[0,1]$ and $J(x)=1$ above 1. Write

$$
 A(t)=(j-1)e^{-t}\sum_{n\equiv1\bmod j,\ (n,42)=1}\Lambda(n)V(ne^{-t}).
$$

The sum of absolute character coefficients of the multiplier is $j-1$ and its principal coefficient is 1. For $v\ge\log X_0$ use

$$
       \int_{\log X_0}^v A(t)\,dt+A(v)-\frac9{32}A(v+\log(3/4)).
$$

The lower bound from [S, (4)] with 1.61 is $v-\log X_0+23/32-0.013$, since $1.61\cdot6\log(42)(3+9/(32\sqrt{0.75}))/10^4<0.013$. For $x=n/e^v$ we have

$$
       xV(x)-\tfrac9{32}(4x/3)V(4x/3)\le J(x),
$$

with equality up to $3/4$, and $J(x)-xV(x)=x^2(4x-3)$ between $3/4$ and 1. The coefficient of $(j-1)\Lambda(n)/n$ is therefore at most $J(n/X_0)$ and vanishes above $e^v$.

The contribution from prime powers of exponent at least two is below 0.06 as in [the weight ratio estimate](Span.md). For $p\le10^4$ split the sum of $\min(3p^{2k}/X_0^2,1)/p^k$ at $p^k=X_0$, obtaining at most $8/X_0$. For larger primes majorize by $1/(p(p-1))$. The cost is at most $6(8\cdot10^4\log(10^4)/X_0+1.0001(1+\log(10^4))/10^4)$. The verifier gives

$$
 \sum_{\ell\le X_0}\frac{(j-1)\log\ell}{\ell}(1-J(\ell/X_0))
          >14.652,\ 14.383
$$

for the two types respectively. Adding this unused contribution proves the first bound of (4).

Expand $\log k$ over the primes of $k$ in $uF(u)-I(u)$. The sum with a prime $\ell$ excluded is at least the unrestricted sum divided by $1+f(\ell)$. Since $f(\ell)/(1+f(\ell))=h_\ell$, this gives

$$
 uF(u)-I(u)\ge\sum_{k\le e^u}f(k)M(u-\log k)\ge I(u)-\beta_j F(u).
$$

Hence $I(u)/(u+\beta_j)^2$ is nondecreasing by absolute continuity on compact intervals. The verifier checks the second bound directly for $16\le u\le u_0=4715/256$, and checks $2I(u_0)>c_j(u_0+\beta_j)^2$. This proves (4).

## 4. Controlling the error after primes are omitted

For $x\ge1$,

$$
      \sum_{\ell\le x} \ell f(\ell)\log\ell\le 2.3 x. \tag{5}
$$

This is checked through $X_0$. Above it, $V(\ell/(1.5x))\ge4/3$ for $x/2<\ell\le x$. The sum in this shell is at most

$$
 \frac{1.125x}{1-14/x}\left(1+\frac{1.61\cdot6\log42}{\sqrt{1.5x}}\right)
        <1.13 x
$$

by the bound on $A(\log(1.5x))$. Iterate down to the verified range.

Let $z=e^u$ and $A^*(z)=\sum_{k\le z}^*k f(k)$. Split $\log z=\log(z/k)+\log k$ in $A^*(z)\log z$. The first term contributes at most $zG^*(z)/e$. Expand the second by prime factors and use (5) at $z/d$ for the remaining index $d=k/\ell$. This gives

$$
             A^*(z)\log z\le(2.3+1/e)zG^*(z).
$$

By [S, Section 6], for $k>10^5$ the ratio $c(k)/k$ is at most $0.667,0.286$ respectively and $C(10^5)<11747,3578$. Since $G^*\ge1$ and $u e^{-u}$ decreases for $u\ge1$,

$$
      \frac{C^*(z)}{zG^*(z)}\le\frac{L_j}{u},\qquad
 L_3=1.80,\quad L_7=0.78\quad(u\ge16.8).
$$

Use $t\ge80$, $u=t/4-x_j$, $h_j=4(\beta_j-x_j)$. Then $D^*\le u C^*$, so (2) and (4) imply

$$
 (t+h_j)P_j(t)
 \le\frac{4b_j}{c_j}\frac{G(z)}{G^*(z)}
        +1.61 B_j(t+h_j)(2u+4)e^{-2x_j}(L_j/u)^2
 \le A_j\frac{G(z)}{G^*(z)} . \tag{6}
$$

| Type | $x_j$ | $h_j$ | $A_j$ |
|---|---:|---:|---:|
| 3 | 3.2 | 0 | 1.688 |
| 7 | 2.2 | 5.2 | 9.223 |

The constants follow at $t=80$, since $(t+h_j)(2u+4)/u^2=4(1+\beta_j/u)(2+4/u)$ decreases.

## 5. Computing the two integrals in increasing order

Write $H_j(b)=\int_{t_1}^b g(t)P_j(t)\,dt$. The [verifier](source/Delayed-source/verify.mjs) gives the following upper bounds. The last column uses the same endpoint for both types.

| Type | $H_j(80)$ | $H_j(160023244/16)$ |
|---|---:|---:|
| 3 | 0.047729 | 0.080769 |
| 7 | 0.224808 | 0.371873 |

The sum at the last endpoint is at most **0.452641** before rounding the entries separately.

**Initial range.** For $t_1\le t<80$ the cutoff satisfies $z\le e^{20}<X_1$. Hence (3) gives

$$
         G^*(z)\ge G(z)-\kappa_j d_j G(z/1000).
$$

Replace $C^*,D^*$ in (2) by $C,D$ and use this lower bound in the denominator. On each interval of width $1/16$ use the left endpoint for $g$ and the exponential factor and minimize over the tested cutoffs $z=e^{i/256}\le e^{t/4}$, $0\le i\le4715$. It suffices to test indices at which the computed lower sum for $G$ increases. For the subtracted term use index $i-1766$, taking zero below index zero, since $1766/256<\log1000$.

**Subsequent range.** Work in units of $1/16$ for the time grid. Start at $a=1280$ and set $b=a+\lfloor a/512\rfloor+1$. On $[a/16,b/16]$ use

$$
     u\le U_0/256,\qquad U_0=4b-\lfloor256x_j\rfloor,\qquad
     G(z)\ge G_0=c_j(a/64+\beta_j-x_j).
$$

Group omitted primes by $\log\ell$ with initial left endpoint $1766/256$. The right endpoints in units of $1/16$ are 371, then $384,400,\ldots,1232$, stopping at $S=\lceil U_0/16\rceil$ and including $S$ even when it falls within a bin. At endpoint $s$ use the cumulative upper bound

$$
 R_s=d_j+[s>371]\,1.009 H_{10-j}((s+48)/16)
$$

where the integral is bounded at the first available grid endpoint at or above the indicated time. This follows from (1). All needed entries have already been bounded because $(S+48)/16<a/16$.

For a bin with left endpoint $v$ put

$$
       b_v=\min(1,G(\exp(U_0/256-v))/G_0).
$$

Use 1 beyond the upper end of the computed $G$ table and 0 for arguments below 1. These upper bounds are nonincreasing in $v$. Summation by parts therefore bounds the sum in (3), divided by $G(z)$, by

$$
 L=\sum_{\rm bins} b_v(R_s-R_{\rm previous}),
$$

starting with previous value zero. This uses **cumulative** bounds only. Differences of the bounds need not bound the individual bin masses. In (6) use the lesser of $e^{\kappa_j R_S}$ and $(1-\kappa_j L)^{-1}$, ignoring the latter when its denominator is nonpositive. Use the left endpoint in $(1/t+0.86/t^2)/(t+h_j)$, multiply by the width and add to the previous upper integral. Continue until $a/16\ge10^7$.

**Remaining integral.** Since $\log(1+1/p)\ge0.999/p$ for $p>1000$ and the total log abundancy is $\log2$, all prime divisors together have reciprocal sum below 0.7. Thus (3) gives a factor at most $e^{6.05\cdot0.7}<70$. Beyond the final endpoint (6) costs at most

$$
        70\cdot10.911(10^{-7}+0.43\cdot10^{-14})<0.000077
$$

for the two types together.

## 6. Deductions for the support and weights

For every prime power $p^a$, its log abundancy is less than $1/p+1/(p(p-1))$. The remainders over the support sum to at most 0.001. Counting $1/E$ separately gives

$$
 \mu(U)>0.69314-0.0015-0.22891-0.452641-0.000077-\mu(D_0)
           >0.0100-\mu(D_0).
$$

By the separate integral bounds, the reciprocal sums of all omitted sieving primes are below $0.0883+0.371873+0.000077$ and $0.0172+0.080769+0.000077$, respectively. Thus in (3) the exponential factors are less than 2.53 and 1.82. For each assigned type in $U$ we can use all five classes that are 2 modulo 3 and different from 1 modulo 7. In (6) this allows $b_j=5/12$, $B_j=5/3$ for both types, increasing $A_3$ to 8.14 and keeping $A_7=9.223$. Hence

$$
       \mu(U\cap(e^T,\infty))\le38(1/T+0.43/T^2)\qquad(T\ge80),
$$

since $2.53\cdot8.14+1.82\cdot9.223<38$ and the sum for primes above $e^T$ starts at $t\ge T$. Setting $T=5000$ gives the asserted interval bound and count.

Put $r=\log E/w_E$, $K=e^{mr}$. By the [weight maximum and cut inequality](Weights.md), $\log p\le w_p r$ at every prime, so $\log P\le\lambda\log K$. The total of $w_p r-\log p$ with multiplicities in the Euler output is $\log2-\log(\sigma(E^{a_E})/E^{a_E})<\log2$. Thus every prime supplied by $E$ exceeds $K/2$. If $\log P\ge5001\lambda$, none of the indicated targets through $e^{5000}$ can be so supplied.

At any ordinary supplier $\ell$ of such a target $p$, the order of $\ell$ modulo $p$ divides $n_\ell$. If the order is 1 then $p\mid n_\ell$. Otherwise any prime factor of the order divides $p-1$, which is coprime to 21 by the definition of $U$. Both cases give a factor outside $\{3,7\}$ at most $p$. Finally the cut bound $|\log p-(w_p/w_\ell)\log\ell|<\log2$ gives $\ell<(2p)^\lambda<e^{5001\lambda}$. This proves Theorem 2.

In Theorem 1, $D_0$ is empty and the order argument applies at every member of $U$, ruling out any ordinary supplier. Theorem 2 yields the claimed bound on $\log P$. A bound on $P$ implies finiteness since every length at least three has a primitive prime of that order by the [primitive divisor theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html), hence is less than $P$. Also $|U|>0.0100X_1$ and the Euler row supplies every copy of every member of $U$.

For the distinct weights use [S, Section 8]. Group $U$ by weight and let $R_k$ be the reciprocal sum of the first $k$ primes of each group combined, using the entire group when smaller. The Euler deficit, at least two copies per prime and spacing at least 6 within each group give

$$
 \sum_{k\ge1}(\mu(U)-R_k)<\frac{\log2}{12}<0.05777.
$$

With $b$ groups we have both $R_k\le kb/X_1$ and $R_k\le(k(1+1/r)+0.347)/X_1$ by the geometric sum in [S]. If either $b$ or $1/r$ is at most 9.4 million, the first eleven terms sum to more than

$$
         0.11-\frac{66(9\,400\,001)+11(0.347)}{X_1}>0.05777 ,
$$

a contradiction. This proves Theorem 1. $\square$

## 7. Verification and scope

Run the [checks](source/Delayed-source/verify.mjs) with Node.js. The code uses integer bounds, with floating summaries only for display. The initial residue exclusions are the prior [S verifier](source/Supply-source/verify.mjs) and [finite-zero verifier](source/Finite-source/verify.mjs), not repeated in this script.

* At scale $10^{24}$ bracket $\exp(1/256)$ by its first eleven terms starting with the constant and twice the next term for the upper tail. Round in the indicated directions, iterate and check equality of integer floors up to grid index 4800. This gives two-sided logarithm bounds for the prime and squarefree tables. The comparisons for $M$ use lower logarithms in contributions and upper logarithms for the next jump. In (5) use upper logarithms and test at each jump.
* Enumerate squarefree products in increasing prime order along each recursion path. Multiply and round down for the lower $G$ table, up for the upper table and the $C$ terms. Bin each contribution by the upper grid index of its logarithm. This gives exact membership at the grid endpoints. Use that upper index in the logarithmic moment and in the lower sum for $I(u_0)$.
* The first integral uses the lower exponential table to bound $e^{-t/2}$ from above. In the second integral each term of the exponential through degree 30 is rounded up, adding the last term once more for the tail. Its argument is checked to be at most 5. All integrals here are upper sums with directed division.

The conclusions leave the ratio $\lambda$ unbounded and permit lengths with many different prime factors in the general problem. No nonexistence claim follows. This draft has not been peer reviewed or formally verified.
