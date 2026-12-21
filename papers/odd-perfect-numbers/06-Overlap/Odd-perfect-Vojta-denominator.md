# Applying a truncated height inequality to the abundancy denominator

Research draft · 20 December 2026

## Main deduction for review

Let $m>1$ be odd with $\sigma(m)\le 2m$ and $4\nmid\sigma(m)$. Put $R=\operatorname{rad}(m)$, $H=m/R$, $g=\gcd(m,\sigma(m))$, $D=m/g$, $U=\sigma(m)/g$ and $k=\omega(m)$. Write $m=\prod_{i=1}^k p_i^{a_i}$ with distinct primes.

Taking the product-of-lines case of truncated Vojta as input, for each fixed $k$ there is a constant $B_k$ and a proper algebraic exceptional set $Z_k$ such that
$$
\boxed{H\le B_k D^2}
\quad\text{if}\quad (p_1^{a_1+1},\ldots,p_k^{a_k+1})\notin Z_k.
$$
There is no cap on the exponents. In particular **for each fixed $k$, all failures of $H\le 10^{16}D^3$ lie in a proper algebraic subset of the space of these tuples**. This second set may include finitely many additional points. An algebraic subset can have infinitely many integer points. Its dimension alone gives no bound on how many of the relevant tuples it contains.

This is a reduction, not a proof of the uniform bound. Neither the constant nor the exceptional set is controlled uniformly in the number of primes. The conclusion concerns tuples of shifted prime powers, not the bases alone. It is separate from the earlier estimates involving abc and from the conditional spectral estimates.

## The external input

Use [OpenAI, Vojta’s conjecture and strong Bombieri–Lang, Theorem A](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026). The precise product specialization used here appears in [Sums of powerful numbers and canonical heights of rational maps, Section 2.1, (V)](https://hexagonmath.org/pdf/2612.01710v1). For $0<\eta<1$ rational and fixed $k$, there exist $C=C(k,\eta)\ge0$ and a proper closed $Z\subset(\mathbb P^1)^k$ such that for integer coordinates $t_i>1$ off $Z$,
$$
(1-\eta)\sum_i\log t_i
\le \log\operatorname{rad}\!\left(\prod_i t_i(t_i-1)\right)+C. \tag{V}
$$
The boundary is the reduced union of the coordinates equal to zero, one or infinity. The log canonical degree is one on each factor. A rational point contributes no discriminant term. Each prime hitting that union counts once even if it hits multiple coordinates. That last point is the benefit over applying ordinary abc one component at a time.

## Elementary argument

Choose $t_i=p_i^{a_i+1}$. Then $\prod t_i=mR$ and $\prod(t_i-1)=\sigma(m)\prod(p_i-1)$. Since $g\mid m$,
$$
\operatorname{rad}\!\left(\prod_i t_i(t_i-1)\right)
\le R\operatorname{rad}(U)\prod_i(p_i-1)\le 2DR^2.
$$
In particular the common primes in $m$ and $\sigma(m)$ have already been counted in $R$. Applying (V) yields
$$
H\le 2 e^C D (mR)^\eta. \tag{1}
$$

At most one exponent is odd because each odd exponent contributes an even divisor sum. Let $q$ be its prime, using $q=1$ for a square. We have $R^2\le mq$. If $q>1$ and $q^a\parallel m$, then $q^a\mid D\sigma(m)$ and $\gcd(q^a,\sigma(q^a))=1$. Hence $q^a\le D\sigma(m/q^a)\le 2Dm/q^a$, using multiplicativity. Thus in either case $q\le\sqrt{2Dm}$. This gives
$$
m\le H^2q\le H^2\sqrt{2Dm},\qquad m\le 2DH^4,\qquad mR=m^2/H\le 4D^2 H^7. \tag{2}
$$
For $\eta<1/7$, combine (1) and (2) to get
$$
H\le e^{C/(1-7\eta)}(2D)^{(1+2\eta)/(1-7\eta)}.
$$
At $\eta=1/16$ this is $H\le B_kD^2$ with $B_k=4e^{16C/9}$. For a square one can instead use $mR\le H^3$ in (1).

If the proposed cubic bound fails off $Z$, then $D<B_k/10^{16}$ and $m\le2 B_k^4D^9$ by (2). There are finitely many such integers for each fixed $k$, so their tuples can be added to $Z$ without filling the space. For a perfect number $D=1$ gives $N\le2 B_k^4$ outside $Z$. No explicit useful value of $B_k$ is claimed.

## Avoiding exceptional tuples when many choices are available

This additional consequence uses only a fixed dimension $d$ in (V). Write $C_d=C(d,1/16)$ and choose a nonzero rational polynomial vanishing on the affine part of its exceptional set. Let $b_d$ be the maximum degree in any individual variable. Given any $d+b_d$ distinct coordinates, some ordered choice of $d$ distinct ones lies outside the set. Otherwise multiply the polynomial by $\prod_{i<j}(X_i-X_j)$. The resulting nonzero polynomial vanishes on the full grid although its degree in each variable is strictly below the size of the grid. Repeated univariate interpolation rules this out.

In the chosen subset $I$, $\prod_{i\in I}(t_i-1)$ divides $\sigma(m)\prod_{i\in I}(p_i-1)$. Therefore
$$
\frac{15}{16}\sum_{i\in I}(a_i+1)\log p_i
\le \log(2DR)+\sum_{i\in I}\log p_i+C_d.
$$
Since $15a_i-1\ge14a_i$, this implies
$$
\frac78 \sum_{i\in I}\log(p_i^{a_i})\le \log(2DR)+C_d.
$$
If the full powers are sorted as $x_1>\cdots>x_k$ and $k\ge d+b_d$, use the first $d+b_d$ coordinates. Even the smallest possible product of $d$ among them satisfies
$$
\boxed{\left(\prod_{i=b_d+1}^{b_d+d}x_i\right)^{7/8}\le 2DR e^{C_d}.}
$$
Here the full powers are sorted before converting them to the shifted coordinates. This avoids a prescribed exceptional set but loses the largest $b_d$ components. When the mass is diffuse or concentrated on those discarded components it can give little information.

## Open issues

* The exceptional set in (V) must be analyzed, not discarded. At fixed exponents, perfection itself is an algebraic equation in the prime bases. The coordinatewise power map is finite, so those points already lie in a proper algebraic subset in the shifted coordinates. There is no reason yet that the relevant points avoid $Z$.
* For fixed dimension $d$, quantify $b_d$ and $C_d$, then compare the subset bound with known or independently provable constraints on the largest full powers. The term $\log(2DR)$ may be sharpened by tracking exactly which primes the selected subset can hit.
* A direct attack on the original universal bound requires controlling all dimensions or replacing the product inequality by a genuinely uniform estimate on these special tuples.
* No claim of Lean verification or novelty. The algebra can be checked in verify_vojta_denominator.py. This checker has no information about the location of the exceptional sets.
