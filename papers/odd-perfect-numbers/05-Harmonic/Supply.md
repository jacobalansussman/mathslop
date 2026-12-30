# How many primes must the Euler component supply?

**Jacob Sussman** · Conditional proof draft for review · [Standalone verifier](source/Supply-source/verify.mjs)

Let $N$ be odd with $\sigma(N)=2N$, let $a_p=v_p(N)$ at its prime divisors, and let $E$ be the unique prime of odd exponent $\alpha$. All other primes are called ordinary. We use the following hypothesis.

**(H)** All nontrivial zeros of the Riemann zeta function and primitive Dirichlet $L$-functions lie on the critical line.

**Theorem 1.** Assume (H). Suppose every ordinary exponent is 2 or 6. Then **more than 2 billion distinct primes** $p>12\,000\,000\,000$ satisfy

$$
                p^{a_p}\mid \sigma(E^\alpha).
$$

Their product squared divides $\sigma(E^\alpha)/2$. In particular $E^\alpha>10^{40\,000\,000\,000}$. Among these primes there are **more than 500 million distinct integer weights** in the prime divisor graph. In the primitive positive normalization,

$$
    w_E>250\,000\,000\log E,\qquad \min_{p\mid N} w_p>1\,700\,000\,000.
$$

The Euler exponent has no upper bound in this statement. The number of distinct weights concerns actual integer values of the stationary vector. It also lower bounds the number of target weights in one row in [the spacing estimates](Spacing.md).

**Theorem 2.** Assume (H), all prime divisors exceed 1,000 and for every ordinary $p$ we have $3\mid a_p+1$ or $7\mid a_p+1$. Suppose also that

$$
           \sum_{\ell\mid N,\ \ell\ne E,\ \ell\le z}a_\ell\le 10 z^2
                    \quad(z\ge 300), \tag{1}
$$

where $\ell$ runs over primes. With $X_1=12\,000\,000\,000$, let

$$
 U=\{p\mid N:\ p\ne E,\ p>X_1,\ p\equiv2\bmod3,\ p\not\equiv1\bmod7\}.
$$

Then $\sum_{p\in U}1/p>0.0609$ and $|U|>2\,000\,000\,000$. If every ordinary length $a_p+1$ has all its prime factors in $\{3,7\}$, the full conclusions of Theorem 1 hold. Condition (1) allows growing exponents, for example $a_p\le10p$ at every ordinary prime.

In the case $\{2,6\}$ the least-prime input is [the finite exclusion through 1,000](Lengths37.md), and (1) is immediate. The main argument improves the smoothed sieve in [the weight ratio estimate](Span.md), hereafter [S]. We give the arithmetic and computation details since the estimates use several different ranges.

## 1. The residue classes

Write $\Phi_j(x)=1+x+\cdots+x^{j-1}$ for $j=3,7$. Assign each ordinary prime to type 3 if $3\mid a_p+1$, and otherwise to type 7. At type $j$, $\Phi_j(p)\mid\sigma(p^{a_p})$. Thus $p\not\equiv1\bmod j$ since $j\nmid N$. All prime factors of $\Phi_j(p)$ are $1\bmod j$ by their orders.

For primes above $X_1$ outside $U$ the only possible ordinary types and classes are the following. The fraction $b_j$ is among reduced classes modulo 42. The number $B_j$ bounds the sum of the absolute values of the character coefficients of the class indicator.

| Set | Type | Modulo 3 | Modulo 7 | $b_j$ | $B_j$ |
|---|---:|---:|---|---:|---:|
| $T_3$ | 3 | 2 | 1 | $1/12$ | 1 |
| $T_7$ | 7 | 1 | other than 1 | $5/12$ | $5/3$ |

The coefficient bounds follow by character orthogonality. A single reduced class costs one, and excluding one out of six classes costs $5/6+5/6$.

We have $E\equiv1\bmod12$ by Euler's congruence modulo 4 and $3\nmid E+1$. Since the odd integer $(E+1)/2$ divides $N$, we have $E>2000$. If $E\le10^5$ this half is prime by the least-prime hypothesis, and it is $1\bmod3$. It must have type 7, so $E\not\equiv1\bmod7$ in that range.

Whenever all ordinary lengths have only the prime factors 3 and 7, every ordinary output prime $q$ is $1\bmod3$ or $1\bmod7$. Indeed the order of the supplying prime modulo $q$ divides the length, and order one would require $q$ to divide the length. Thus all copies of every prime in $U$ must be supplied by $E$. For the more general lengths of Theorem 2 we use only the mandatory factors $\Phi_j$ in the sieve.

## 2. The finite range

The verifier gives upper bounds for the sum of $1/p$ over ordinary primes in the two ranges below, without (H) or (1).

| Range | Upper bound |
|---|---:|
| $1000<p<10^8$ | 0.18001 |
| $10^8\le p<X_1$ | 0.04890 |

The verifier's integer upper numerators in units of $10^{-13}$ are 1,800,005,093,574 and 488,193,090,018 respectively. The following exclusions concern the **possibility** of a type. No factor of an unexamined cofactor is presumed prime.

* Use Eratosthenes below $10^8$. A type 3 prime must be 2 modulo 3 and cannot be 2 or 4 modulo 7, since $7\nmid\Phi_3(p)$. A type 7 prime cannot be 1 modulo 7. Reject both types for primes at most 1,000.
* Make up to five increasing passes through primes $11\le\ell\le90\,000\,000$ that are 1 modulo 3 or 7. Retain $\ell$ as a possible factor if either ordinary type still works. Also retain it if $\ell>2000$, $\ell\equiv1\bmod12$ and every prime factor of $(\ell+1)/2$ can still have some ordinary type. This last allowance covers $E$. The half is tested using the prime table and trial division.
* For every remaining $\ell$ neither role is possible. Mark it absent. For $j=3,7$ with $j\mid\ell-1$ exclude type $j$ at all nonidentity $j$th roots of unity modulo $\ell$. To enumerate these roots, take successive trial bases raised to $(\ell-1)/j$ until a value other than 1 occurs, then use its first $j-1$ powers. All exclusions follow inductively from previously established exclusions. Stopping before stabilization is safe.

Below $10^8$ count each surviving prime only once. For the next range sieve $6k+1$ and $6k+5$ in blocks of $2^{21}$ successive indices. Mark composite numbers using primes through $10^7$, and exclude the two types as above using the absent primes through $10^7$ and the separate tests modulo 3 and 7. Carry the first excluded index of each progression forward to the next block. A prime that could occur in $N$ with an ordinary exponent survives.

The tables use exact integer products below $2^{53}$, including the modular products with moduli at most $90\,000\,000$. The reciprocal sums round upwards by adding $\lfloor10^{13}/p\rfloor+1$ in units of $10^{-13}$. Division rounded to binary64 cannot fall below the exact integer floor, which is representable here. The integer totals are below $2^{53}$.

## 3. A weighted sieve for the remaining primes

We record the form of the Selberg inequality used here. For each sieving prime $\ell$ let $h_\ell$ be the fraction of forbidden residues, with $0<h_\ell<1$. Use squarefree indices built from the sieving primes, including 1. Extend $h$ and $f(\ell)=h_\ell/(1-h_\ell)$ multiplicatively. Write $I_k$ for the indicator of simultaneous membership in the forbidden sets at primes dividing $k$. Given $0\le y_k\le1$ supported on $k\le z$, set

$$
 F_y=\sum_k f(k)y_k>0,\qquad
 \lambda_d=\frac{\mu(d)}{h_d F_y}\sum_{d\mid k} f(k)y_k .
$$

Then $\lambda_1=1$ and $(\sum_d\lambda_d I_d)^2$ majorizes avoidance. We have

$$
 \sum_{d,e}\lambda_d\lambda_e h_{[d,e]}
   =\frac{\sum_k f(k)y_k^2}{F_y^2}\le\frac1{F_y},
 \qquad
 \sum_d|\lambda_d|\eta_d
   =\frac{\sum_k f(k)y_k\prod_{\ell\mid k}(1+\eta_\ell/h_\ell)}{F_y}
 \tag{2}
$$

for nonnegative multiplicative $\eta$. For the first formula expand $1/h_{(d,e)}=\sum_{r\mid(d,e)}1/f(r)$ and use $\sum_{r\mid d}\lambda_d h_d=\mu(r) f(r)y_r/F_y$ by Möbius inversion. For the second interchange the sums.

For type $j$ use sieving primes $\ell>7$ with $\ell\equiv1\bmod j$. Omit $E$ in actual applications. A star denotes this omission. On units use the forbidden residues of order $j$. Then

$$
 h_\ell=(j-1)/(\ell-1),\quad f(\ell)=(j-1)/(\ell-j),\quad
 \eta_\ell=2(j-1)/j,\quad
 c(k)=\prod_{\ell\mid k}(1+2(\ell-1)/j).
$$

Here $\eta_\ell$ is the sum of absolute character coefficients of the forbidden indicator, by summing each character over the subgroup and removing the identity. Define

$$
 G(z)=\sum_{k\le z} f(k),\quad C(z)=\sum_{k\le z} f(k)c(k),\quad
 D(z)=\sum_{k\le z} f(k)c(k)\log k.
$$

We suppress the type in this notation. The Euler exception satisfies

$$
           G(z)\le 1.0011\,G^*(z). \tag{3}
$$

Indeed the terms containing $E$ contribute at most $f(E)G^*(z)$. For type 3 use $E>2000$. For type 7 use $E>10^5$ whenever eligible, by Section 1.

Let $V(x)=6x(1-x)$ on $[0,1]$ and zero otherwise. We use [S, (5)] and its source, [the smoothed character estimate](Sixth.pdf), pages 4–6. Under (H), for characters modulo $Q\ge42$ and $X\ge 60\,000\,000$,

$$
 \left|\sum_n\Lambda(n)\chi(n)V(n/X)-[\chi\text{ principal}] X\right|
            \le 1.7\sqrt X\log Q . \tag{4}
$$

The bound before the final comparison there is
$1.6\sqrt X\log Q+3+12\log Q+(6\log Q+120)/\sqrt X$, which suffices on this range.

Write $X=e^t$, $t_1=742/32<\log X_1$, and

$$
 P_j(t)=\frac1X\sum_{p\in T_j}(\log p)V(p/X),\qquad
 g(t)=1/t+5/(6t^2)+1/(3t^3).
$$

As in [S, (6)], $\sum_{p\in T_j}1/p=\int_{t_1}^\infty g(t)P_j(t)\,dt$. For $b=\log p$ the integral of the single summand is $(b/p)\int_0^\infty6(e^{-2u}-e^{-3u})g(b+u)\,du=1/p$, using the Laplace representation of $g$ with density $(s+2)(s+3)/6$. We use $g(t)\le1/t+0.86/t^2$.

For a choice of starred weights in (2) put $L_y=\sum_d|\lambda_d|\eta_d$ and $D_y=\sum_d|\lambda_d|\eta_d\log d$. Multiply the sieve square by the class indicator modulo 42 and by $\Lambda(n)V(n/X)$. Expand over characters and apply (4) at modulus $42[d,e]$. Its principal coefficient uses (2). Since $\eta_{[d,e]}\le\eta_d\eta_e$ and $\log(42[d,e])\le4+\log d+\log e$, the result is

$$
 P_j(t)\le \frac{b_j}{F_y}
   +1.7 B_j e^{-t/2}\big(4L_y^2+2L_y D_y\big)+\mathcal E_j(t). \tag{5}
$$

Here $F_y$ uses the starred support. Extra prime powers and primes in the sum are harmless by nonnegativity. The only loss $\mathcal E_j(t)$ is from members of $T_j$ hitting a forbidden prime.

All our cutoffs satisfy $z\le e^{t/4}$. Every lost prime consumes at least one copy of some ordinary $\ell\le e^{t/4}$ in $\sigma(N)$, and the two sets are disjoint. Since $e^{t_1/4}>300$ and $V\le1.5$, (1) gives

$$
 \sum_j \mathcal E_j(t)\le15 t e^{-t/2},\qquad
 \int_{t_1}^\infty g(t)\sum_j\mathcal E_j(t)\,dt
    \le31.2 e^{-t_1/2}<0.00030. \tag{6}
$$

## 4. The finite integral

For $t_1\le t<56$ take $y_k=1$ up to $z\le10^5$ on the starred support. We have $L_y\le 1.0011 C/G$ and $D_y\le1.0011 D/G$. The latter follows as in (2) by replacing $\log d$ by $\log k$ for $d\mid k$. Thus, writing $Z=1.0011$, an upper bound in (5) before the loss term is

$$
        \frac{Z b_j}{G(z)}
       +1.7 B_j Z^2 e^{-t/2}
             \frac{4 C(z)^2+2 C(z)D(z)}{G(z)^2}. \tag{7}
$$

For integers $742\le a<1792$ the verifier takes the minimum of (7) over a finite list of $z\le\min(10^5,e^{a/128})$ at $t=a/32$. This bounds the whole interval $[a/32,(a+1)/32)$ by monotonicity for each fixed $z$. Multiply by $(100a+2752)/(100a^2)$ for the kernel and width. The sums are bounded above by **0.037656** for type 3 and **0.176987** for type 7.

## 5. A lower bound for the sieve denominator

For each type let

$$
 M(v)=\sum_{\ell\le e^v} h_\ell\log\ell,\quad
 F(u)=G(e^u),\quad I(u)=\int_0^u F(v)\,dv,
$$

with unrestricted sieving support. We claim

$$
       M(v)\ge v-\beta_j\qquad(v\ge0),\qquad
       \beta_3=3.2,\quad \beta_7=3.4. \tag{8}
$$

Up to $\log 10^8$ the verifier gives this directly. For larger $v$ let $Q_0=66\,666\,666$, $J(x)=3x^2-2x^3$ on $[0,1]$ and $J(x)=1$ for $x>1$. Apply (4) to the weighted prime sum

$$
 A(t)=(j-1)e^{-t}
       \sum_{n\equiv1\bmod j,\ (n,42)=1}\Lambda(n)V(ne^{-t}).
$$

The main term is one and the absolute character coefficient sum is $j-1$. Integrate $A(t)$ from $\log Q_0$ to $v-\log(3/2)$ and add $9A(v)/8$. The result is at least

$$
      v-\log Q_0+9/8-\log(3/2)-0.014.
$$

Indeed the error is at most $1.7\cdot6\log(42)(2/\sqrt{Q_0}+9/(8\cdot10^4))$. For $x=n/e^v$, the coefficient multiplying $(j-1)\Lambda(n)/n$ is

$$
          J(n/Q_0)-J(3x/2)+(9/8)xV(x)\le J(n/Q_0).
$$

For $x\le2/3$ the last two terms cancel exactly. Above that threshold $(9/8)xV(x)\le1$. The coefficient vanishes when $n>e^v$.

Prime powers of exponent at least two cost less than 0.073. For each prime $p\le10^4$, sum $\min(3p^{2k}/Q_0^2,1)/p^k$ for $k\ge2$, splitting at $p^k=Q_0$. The geometric series give at most $8/Q_0$. For larger primes use $1/(p(p-1))$. The resulting upper bound is

$$
 6\left(8\cdot10^4\log(10^4)/Q_0+\sum_{n>10^4}\log n/(n(n-1))\right)<0.073 .
$$

For example in the last sum use $1/(n(n-1))\le1.0001/n^2$ and compare with an integral. The unused early prime contribution in $M(v)$ includes

$$
 \sum_{\ell\le Q_0}\frac{(j-1)\log\ell}{\ell}(1-J(\ell/Q_0))
 \ge\begin{cases}14.224&j=3,\\13.954&j=7,\end{cases}
$$

by the verifier. For $j=7$ also retain the difference between denominators $\ell-1$ and $\ell$ just at $\ell=29,43,71$, adding $\sum 6\log\ell/(\ell(\ell-1))>0.040$. These bounds with $\log Q_0<18.016$ and $9/8-\log(3/2)>0.719$ give (8).

As in [S, Section 6], expand the logarithm in $uF(u)-I(u)=\sum_{k\le e^u} f(k)\log k$. The sum excluding a prime $\ell$ is at least the full sum divided by $1+f(\ell)$. Consequently

$$
 uF(u)-I(u)\ge\sum_{k\le e^u}f(k) M(u-\log k)
                      \ge I(u)-\beta_j F(u).
$$

Thus $I(u)/(u+\beta_j)^2$ is nondecreasing by differentiation almost everywhere and absolute continuity on compact intervals. The verifier gives $I(11.5)>21.90,20.15$ respectively. Using (3) we get

$$
 G^*(e^u)\ge c_j(u+\beta_j)\quad(u\ge11.5),
       \qquad c_3=0.202,\quad c_7=0.181 . \tag{9}
$$

## 6. The infinite tail with a fractional cutoff

For $t\ge56$ use $u=t/4-\lambda$, with the following choices for each type. The letter $\lambda$ without subscript here means a shift in the logarithmic cutoff.

| Type | $\lambda$ | $\kappa$ | $D_0=4(\beta_j-\lambda)$ | $A_0$ |
|---|---:|---:|---:|---:|
| 3 | 2.4 | 0.667 | 3.2 | 1.701 |
| 7 | 1.5 | 0.286 | 7.6 | 9.301 |

By (9) we can take starred indices in increasing order up to $e^u$, setting $y_k=1$ until a last, possibly fractional, coefficient gives $F_y=c_j(u+\beta_j)$. Set all later coefficients to zero. We claim

$$
                       L_y\le\frac{\kappa e^u}{u+\beta_j}. \tag{10}
$$

Put $z_0=10^5$, $u_0=\log z_0$. In both cases $u>u_0$. The verifier gives $C(z_0)<11747,3578$ respectively, each below $\kappa c_j z_0$. For $k>z_0$ we have $c(k)\le\kappa k$. For prime indices this is immediate from $c(k)/k=2/j+(1-2/j)/k$, and for composite indices use at least two factors bounded by the value at the smallest sieving prime.

If the selection ends by $z_0$, (10) follows already from $C(z_0)$. Otherwise between $u_0$ and $u$ the selected weight on indices exceeding $e^v$ is $\max(0,F_y-G^*(e^v))\le c_j(u-v)$ by (9). Integrating this bound, including the term at $z_0$, gives

$$
 \sum_{k>z_0} k f(k)y_k
   \le z_0 c_j(u-u_0)+\int_{u_0}^u e^v c_j(u-v)\,dv
   =c_j(e^u-z_0).
$$

Together with (2) this proves (10). Also $D_y\le u L_y$. Since $4+2u\le2(u+\beta_j)$, (5) gives

$$
 P_j(t)-\mathcal E_j(t)\le
 \frac{4(b_j/c_j+3.4 B_j\kappa^2 e^{-2\lambda})}{t+D_0}
        <\frac{A_0}{t+D_0}.
$$

Integrating against the upper bound for $g(t)$ from 56 to infinity gives

$$
 A_0\left(\left(1-\frac{0.86}{D_0}\right)
       \frac{\log(1+D_0/56)}{D_0}+\frac{0.86}{56D_0}\right).
$$

The sum of these bounds is below **0.18680**, even using $x-x^2/2+x^3/3$ for $\log(1+x)$.

## 7. From a reciprocal sum to a count of primes

For any prime power $p^a$ the logarithm of its abundancy is below $1/p+1/(p(p-1))$. The remainders over the whole support sum to at most $1/1000$, and $1/E<0.0005$. Combining Sections 2–6 yields, for $\mu_U=\sum_{p\in U}1/p$,

$$
 \begin{aligned}
 \mu_U &>0.69314-0.0015-0.18001-0.04890\\
       &\hspace{18mm}{}-0.037656-0.176987-0.18680-0.00030
        >0.0609. \tag{11}
 \end{aligned}
$$

To convert this into a count we use an elementary interval sieve. For any $s\ge0$ we have

$$
             |U\cap(X_1,X_1+s]|\le d s+B,\qquad
                   d=0.032,\quad B=23\,000\,000 . \tag{12}
$$

Indeed the type 3 primes in $U$ belong to three reduced classes modulo 42, as they are 2 modulo 3 and exclude $1,2,4$ modulo 7. Type 7 has five classes. Work in each progression, taking all primes $\ell\le12000$ coprime to 42. Exclude zero at each prime, and if $\ell\equiv1\bmod j$ was eliminated in the first pass of Section 2, also the residues of order $j$. This second rule applies to $\ell>7$. Write $\rho(\ell)$ for the resulting number of forbidden residues, extending multiplicatively over squarefree indices. Use (2) with $h_\ell=\rho(\ell)/\ell$, $y_k=1$ up to 12,000 and zero above.

For each $[i,j]$ in the expanded square the count differs from $(s/42)h_{[i,j]}$ by at most $\rho([i,j])\le\rho(i)\rho(j)$ by the Chinese remainder theorem. Thus the bound per progression is

$$
     \frac{s}{42 F_y}
       +\left(\frac{\sum_{k\le12000} f(k)\prod_{\ell\mid k}(1+\ell)}
                    {F_y}\right)^2 .
$$

The verifier gives the following upper bounds after multiplying by the number of classes.

| Type | Coefficient of $s$ | Constant |
|---|---:|---:|
| 3 | 0.0114 | 9,000,000 |
| 7 | 0.0206 | 14,000,000 |

For any subset of $U$ of size at most $n$ the sum of its reciprocals is therefore at most

$$
 H(n)=B/X_1+d\log\left(1+\frac{n}{d X_1}\right). \tag{13}
$$

Indeed after its first $B$ primes, the $i$th further prime exceeds or equals $X_1+i/d$ by (12), so integrate the decreasing reciprocal. Since $H(2\,000\,000\,000)<0.06035$, (11) proves the count. When the lengths have only prime factors 3 and 7 we have

$$
          E^\alpha>\sigma(E^\alpha)/2\ge\prod_{p\in U}p^2
                       >10^{40\,000\,000\,000}.
$$

## 8. How many different weights are necessary?

Assume all ordinary lengths have prime factors in $\{3,7\}$. For the primitive positive integer solution

$$
      \sum_{q\mid N}v_q(\sigma(p^{a_p}))w_q=a_p w_p,\qquad
      r=\frac{\log E}{w_E},
$$

the [weight identities](Weights.md) give $w_p r\ge\log p$ at every prime. Put $\delta_p=w_p r-\log p$. Since the Euler row supplies at least two copies of each prime in $U$,

$$
      2\sum_{p\in U}\delta_p
      \le \alpha\log E-\log(\sigma(E^\alpha)/2)<\log2 . \tag{14}
$$

Group the primes in $U$ by equal weight. In one group $p_1<\cdots<p_b$, the sum of the deficits is at least

$$
 \sum_i\log(p_b/p_i)=\sum_{i=2}^b(i-1)\log(p_i/p_{i-1})
                   \ge6\sum_{i=2}^b (i-1)/p_i.
$$

The last inequality uses the common class 5 modulo 6. Let $R_k$ denote the reciprocal sum of the first $k$ primes in each group combined, using the entire group if smaller. Thus

$$
                 \sum_{k\ge1}(\mu_U-R_k)<\frac{\log2}{12}<0.05777. \tag{15}
$$

If the number of groups were at most $T=500\,000\,000$, then $R_k\le H(kT)$ by (13). For $k=1,2,3$ these upper bounds are below $0.02860,0.04295,0.05282$, respectively. Consequently the first three terms of (15) sum to more than $3\cdot0.0609-0.02860-0.04295-0.05282=0.05833$, a contradiction.

There is a further bound using the integral spacing of the weights. Since

$$
       1/p-e^{-w_p r}\le\delta_p/X_1,
$$

we can sum a geometric series over all positive integer weights with $w r\ge\log X_1$. For each $k$ this gives

$$
 R_k\le\frac{k}{X_1(1-e^{-r})}+\frac{\log2}{2X_1}
     \le\frac{k(1+1/r)+0.347}{X_1}.
$$

If $1/r\le250\,000\,000$ then the first two terms of (15) sum to more than $0.0592$. Thus $w_E/\log E>250\,000\,000$ and every weight is at least $(\log1000)/r>1\,700\,000\,000$. This completes both theorems. $\square$

## 9. Reproduction and limits

Run the [verifier](source/Supply-source/verify.mjs) with Node.js and no external libraries. The finite sections use a single array of odd indices. Its bits from low to high indicate composite, type 3 excluded, type 7 excluded and eliminated as a factor. An unmarked type still has to pass the residue tests. The density computation takes place after the first pass, before any stronger exclusions.

In the analytic checks, the grid for $\exp(i/256)$ brackets one step by the degree-ten exponential series and twice the next term for the remainder. Scale is $10^{24}$, with directed division at every step. The verifier checks agreement of the two integer floors at the points used for logarithm comparisons. In the progression sums it takes the lower logarithm and upper prime endpoint on each grid interval. Before the interval the accumulated lower bound is compared to its right logarithmic endpoint minus the allowance in (8). A partial interval at $Q_0$ may be omitted from the lower bound on the early contribution.

For the sieve denominators multiply in one prime at a time with descending indices. Lower bounds for $f(k)$ are rounded down. The terms for $C$ and its logarithmic moment are rounded up. All positive lower entries in Section 4 are checked to remain positive. Use the upper logarithm for $\log k$ in $D$ and in $I(11.5)=\sum_k f(k)(11.5-\log k)_+$. Discarding some trial cutoffs from the minimum in Section 4 only weakens the bound. The analogous density calculation uses scale $10^{20}$.

The proof is conditional on (H) and uses the indicated earlier lemmas and finite checks. A large number of prime divisors of the Euler sum is compatible with a very large Euler component. These bounds do not give finiteness in the stated families or rule out odd perfect numbers. The arguments have not been peer reviewed or formally verified.
