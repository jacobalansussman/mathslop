# Paying for the primes inside the support

[Overview](README.md) · [Arithmetic checker](check.py) · [Output](checks.log)

## Two explicit alternatives

Let $N$ be odd and perfect. Give each ordinary prime $p$ one label $j\in J$ dividing $a_p+1$. For an ordinary prime $r\mid N$ let $c_r$ be the number of different ordinary primes $p$ with $r\mid\Phi_{j(p)}(p)$. Put $A=\max c_r$. Then $c_r\le a_r$ by the exact incoming column sum. There is **no** restriction on the exponent or number of suppliers of the Euler prime $Q$.

**Proposition.** For either row of the table, at least one of the two conclusions holds.

| Available labels $J$ | Least prime of $N$ | Or some ordinary target has |
|---|---|---|
| $\{3,5\}$ | $<e^{49}$ | more than $10^8$ distinct ordinary suppliers |
| $\{3,5,7\}$ | $<e^{104}$ | more than $10^{20}$ distinct ordinary suppliers |

In the second alternative these are suppliers through just the assigned cyclotomic layers. In particular the least-prime conclusions hold for exponents $\{2,4\}$ and $\{2,4,6\}$ respectively. These estimates require neither a range bound on the prime factors nor Dirichlet GRH. They use the numerical sieve lemma specified below. The thresholds are large. An upper bound on the smallest prime alone gives no upper bound on $N$.

**Origin.** The idea of forcing many suppliers by sieving ordinary primes is credited to [E. B. Schorvitz](https://doi.org/10.83249/5zg0-kc29). His reported Dirichlet-GRH result is far stronger in the two-label family. The proof below is independent of that computation. It uses the full sieve denominator from the [Alderliefste-coordinated preprint, v3, Lemma 4.2](https://hexagonmath.org/pdf/2612.00265v3), which gives least-prime cutoffs $e^{58}$ and $e^{125}$ in Theorem 1.1 without a supplier cap. Here we pay for all small ordinary targets by deleting their actual suppliers once across all classes. The only prime whose sieve restrictions can be lost altogether is the Euler prime.

## 1. Input and finite interval

Let $Y=e^g$ be the relevant cutoff and assume all divisor primes are at least $Y$. For label $j$ remove the zero residue at every prime $r$, the $j-1$ residues of order $j$ at $r\equiv1\pmod j$, and the residue 1 at $r=j$. Let $\rho_j(r)$ be the number removed. The last rule holds since $j<Y$ and $p\equiv1\pmod j$ would give $j\mid\Phi_j(p)\mid 2N$. Use
$$
 G_j(u)=\sum_{d\le u}\mu^2(d)\prod_{r\mid d}\frac{\rho_j(r)}{r-\rho_j(r)}.
$$
The cited Lemma 4.2, with $X=4\cdot10^6$, $\delta=1.99$, gives $G_j(u)\ge c_j(b_j+\log u)^\delta$ for $u\ge X$. Here $c_j=2.99J_j/(b_j+\log X)^{2.99}$, with inputs and rounded-down coefficients as follows.

| $j$ | $b_j$ | $J_j$ | $c_j$ lower bound $d_j$ |
|---|---|---|---|
| 3 | 3.23506 | 646.38045 | 0.3175 |
| 5 | 3.47183 | 396.37253 | 0.1874 |
| 7 | 4.23811 | 264.25570 | 0.11078 |

Write $P(x)$ for the number of ordinary bases in $[Y,x]$. Take $u=\sqrt x/k$ with $k=7$ for $g=49$ and $k=10$ for $g=104$. Then $u\ge X$. Discard at most $u$ bases at most $u$. For every ordinary target $r\le u$, discard its $c_r$ suppliers. This costs at most $Au$ **in total**, since there are at most $u$ such targets. At other primes $\le u$ except $Q$ there are no remaining order hits. Indeed $\Phi_j(p)\mid\sigma(p^{a_p})$ and any odd prime dividing this divisor sum divides $N$.

At $Q$ keep the zero residue and drop the order restrictions. By the local-weight comparison of Lemma 4.1 in the same preprint the loss is at most $(Q-1)/(Q-j)\le 1+10^{-18}=E$. Directly, a weight change $a\to b\le a$ changes a sum $H+aH'$ with $0\le H'\le H$ by a ratio at most $(1+a)/(1+b)$. There is no loss when $Q$ has no such restriction.

Apply the [large sieve of Fletcher, Nielsen and Ochem, Proposition 1](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf) to the remaining bases of each class on the translated interval, which has at most $x-Y+1$ integers. Translating the interval translates the removed classes without changing their counts. This gives
$$
 P(x)\le(A+1)u+
 E\sum_{j\in J}\frac{x-Y+1+u^2}{d_j(b_j+\log u)^\delta}. \tag{1}
$$

## 2. Integration

Integrate (1) against $dx/x^2$ from $Y$ to infinity. This counts each reciprocal $1/p$ exactly. Put $h_j=g/2-\log k+b_j$. Substituting $x=Ye^t$, the main numerator becomes $1+k^{-2}-(1-Y^{-1})e^{-t}$. Convexity gives
$$
 \int_0^\infty e^{-t}(h_j+t/2)^{-\delta}dt\ge(h_j+1/2)^{-\delta}
$$
since the mean of the exponential distribution is 1. The negative sign on this term matters. Thus the ordinary reciprocal mass is at most
$$
 M=\frac{2(A+1)}{k\sqrt Y}
 +E\sum_{j\in J}\frac1{d_j}
 \left(\frac{2(1+k^{-2})}{(\delta-1)h_j^{\delta-1}}
 -\frac{1-Y^{-1}}{(h_j+1/2)^\delta}\right). \tag{2}
$$
The Euler prime adds at most $Y^{-1}$. Since $\log(p/(p-1))\le1/(p-1)$, perfection implies
$$
 \log2 < \sum_{p\mid N}\log\frac p{p-1}\le\frac{M+Y^{-1}}{1-Y^{-1}}.
$$
At the stated caps the last expression is below $0.686$ and $0.690$ respectively. Both are below $\log2$. The checker verifies the rounding and the inequalities using rational arithmetic, including the fractional powers. Section 4 replays the three cases of Lemma 4.2 used here.

## 3. Use with unrestricted extra rows

For an arbitrary odd perfect number with least prime at least $Y$, assign labels only to the ordinary primes that admit one. Apply (1)–(2) to this subset alone. The cap still applies at **every** ordinary target for incoming arrows from this subset. If the cap holds, the ordinary primes without any eligible label have
$$
 \sum_{p\ \mathrm{unlabelled}}\frac1p>(1-Y^{-1})\log2-M-Y^{-1}.
$$
In the two rows this forces more than $0.007$ and $0.003$ respectively, by the same numerical check. This last alternative keeps arbitrary lengths in the problem. It cannot rule out a model in which all lengths avoid the available labels.

## 4. Independent replay of the denominator

The three numerical inputs can be checked locally. Here are the details so the sieve result can be used without relying on the preprint's computation. Use [Ramaré and Rumely, Theorem 1 and Tables 1 and 2](https://ramare-olivier.github.io/Maths/rumely.pdf) and put
$$
 \Theta_j(t)=\sum_{r\le t}\rho_j(r)\log r
 =\theta(t)+(j-1)\theta(t;j,1)+\log j\quad(t\ge X),
 \qquad A_j(t)=\sum_{r\le t}\rho_j(r)\log r/r.
$$
Here $r$ ranges over primes. On $[X,10^{10}]$ the two theta errors combined are at most $(2.052818+6\cdot1.798158)\sqrt t<0.01t$. Thereafter the relative errors for the two main terms of size $t$ are at most $0.000213$ and $0.003248$. Thus $\Theta_j(t)\ge\delta t$. Partial summation gives
$$
 A_j(t)\ge A_j(X)+\delta\log(t/X)+\delta-\Theta_j(X)/X \qquad(t\ge X).
$$

[denominator.py](denominator.py) checks $A_j(t)\ge\delta\log t-b_j$ up to $X$ at the left limits of all prime jumps and the endpoint, with the displayed correction for the tail. It also checks $I_j(\log X)\ge J_j$ for $I_j(v)=\int_0^vG_j(e^t)dt$. It brackets logarithms after removing powers of two by a mesh of step $1/2048$ on $[1,2]$ and 15 terms of the $2\operatorname{arctanh}$ series. The discarded positive tail is at most $2(1/3)^{31}/(31(1-1/9))<10^{-12}$. For each squarefree integer, accumulate the multiplicative weight scaled by $10^{12}$ and rounded down at each multiplication. On $[n,n+1)$ use $\log(1+1/n)\ge2/(2n+1)+2/(3(2n+1)^3)$, rounding each contribution down. See [the exact output](denominator.log).

To finish, write $a(d)$ for the summand of $G_j$ and $G^{(r)}$ for the sum excluding multiples of $r$. Since $G^{(r)}(w)\ge G_j(w)/(1+a(r))$, expanding $\log d$ into prime terms gives
$$
 \sum_{d\le z}a(d)\log d
 \ge\sum_{d\le z}a(d) A_j(z/d)
 \ge\delta I_j(\log z)-b_jG_j(z).
$$
The left side is $(\log z)G_j(z)-I_j(\log z)$. Thus $(v+b_j)I'_j(v)\ge(1+\delta)I_j(v)$ almost everywhere. Integrating from $\log X$ and inserting this lower bound back into $(v+b_j)G_j(e^v)\ge(1+\delta)I_j(v)$ yields exactly the coefficient $c_j$ in §1.
