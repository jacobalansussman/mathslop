# What a deterministic Euler return would cost

Jacob Sussman · AI-assisted mathematical draft · 30 December 2026

This note addresses an exact exception in [Return times, §§4–6](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/14-Global-Incompatibility/RETURNS.md). We give an unconditional reduction to perfect powers of geometric sums. The general Nagell–Ljunggren conjecture is **not** an assumption. The auxiliary-polynomial certificates can be checked with the Python standard library. No priority or formal verification is claimed.

## 1. Proposed restriction

Suppose an odd perfect number has a cyclic partition of its divisor graph of length $d\ge2$ in which its Euler prime $E$ forms a class by itself. Then

- $d\ge3$ and $E$ occurs to exponent one. The class supplying $E$ is another singleton, of product $x^{2k}$ with $x$ prime.
- $2k+1$ is prime, $2k+1\ge53$, and $x<2^{3k}$.
- **More than half** the $2k$ copies of $x$ must be supplied by ordinary components $y^{n-1}$ satisfying
$$
 G_n(y)=\frac{y^n-1}{y-1}=x^c,\qquad
 n\ge5\text{ prime},\quad c\ge3\text{ odd}.
$$

Each such component would give a solution outside the three classical examples of the Nagell–Ljunggren equation. No solution of that kind is produced here. In particular, if all ordinary exponents are at most 50, the Euler prime cannot have a deterministic first return of any period. This still allows other cyclic partitions and aperiodic graphs.

## 2. Three consecutive classes

Write a cyclic partition as a sequence of class products in the direction of applying $\sigma$. Its products are pairwise coprime and each is a product of the exact components in that class. Each ordinary product maps to the next product, and the Euler product maps to twice the next. These follow directly by collecting all odd prime factors in the divisor sums from one class. They also follow from equation (7) of the linked note, with reversed indices.

If the Euler class is $E^\alpha$ alone, write $\alpha+1=2m$ with $m$ odd by Euler's form. The next class product is an odd square $s^2$, so
$$
 s^2=\frac{E^m+1}{2}G_m(E).
$$
The two factors are coprime as $G_m(E)$ is odd and divides $E^m-1$. If $m>1$, the square case of [Bugeaud and Mihăilescu, Theorem NL](https://journals.msp.org/mscand/article/download/659/658) would force $E=3,m=5$, impossible for an Euler prime. Thus $\alpha=1$. This step also occurs in the project's [earlier single-root argument](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/12-Cancellation/No-single-Euler-root-2026-12-21-ER5.md).

The class preceding $E$ in this sequence has divisor sum equal to the prime $E$, so its only component is $x^{2k}$. Thus
$$
 E=G_{2k+1}(x),\qquad 2s^2=1+G_{2k+1}(x).                       \tag{1}
$$
The length $2k+1$ is prime by geometric factorization. Period two would give $s^2=x^{2k}$, impossible modulo $x$ in (1). More generally neither class of a bipartition can be a singleton. The ordinary product $u$ would satisfy $\sigma(\sigma(u))=2u$, and [Dandapat, Hunsucker and Pomerance, Theorem 3](https://math.dartmouth.edu/~carlp/PDF/paper10.pdf) excludes prime powers on either side of this identity for odd $u$.

## 3. An all-exponent bound for the prime base

Let $C(t)=\sum_{j\ge0}c_jt^j$ be the formal power series
$$
 C(t)=\sqrt{\frac{1-t/2}{1-t}},\qquad c_0=1 .
$$
Every $c_j$ is positive. Indeed $\log C(t)=\sum_{j\ge1}(1-2^{-j})t^j/(2j)$. For $j\ge1$ the recurrence
$$
 2c_j=\tfrac12-\sum_{i=1}^{j-1}c_i c_{j-i}
$$
shows by induction that $2^{3j-1}c_j$ is integral. Put $C_k(t)=\sum_{j=0}^k c_j t^j$. Its square agrees with $(1+G_{2k+1}(t))/2$ through degree $k$ and has strictly smaller coefficients from degrees $k+1$ through $2k$ by positivity. Hence
$$
 0<C_k(x)<s<x^k.
$$
For the last inequality use $G_{2k+1}(x)<\tfrac32 x^{2k}$ and $x\ge3$.

Modulo $x^{k+1}$ the rational coefficients have invertible denominators. Since $x$ is an odd prime, $s\equiv\pm C_k(x)\pmod{x^{k+1}}$. Indeed the difference of the squares vanishes and $C_k(x)\equiv1\pmod x$, so at most one factor is divisible by $x$. For one choice of sign the positive integer $2^{3k-1}(s\pm C_k(x))$ is therefore a multiple of $x^{k+1}$. This proves the bound $x<2^{3k}$.

## 4. The price in perfect powers

As $d\ge3$, the class immediately before $x^{2k}$ consists only of ordinary components. Write their divisor sums as $G_n(y)=x^c$, with $y$ distinct odd primes, $n>1$ odd, and $\sum c=2k$.

For any prime $r\mid n$, $G_r(y)$ is a power of $x$. If $x\mid y-1$, reduction modulo $x$ gives $r=x$, and binomial expansion gives $v_x(G_x(y))=1$, impossible since $G_x(y)>x$. Thus $y$ has order $r$ modulo $x$. In particular $r\mid x-1$ and $n$ is a power of this one prime $r$. If $n>r$, the factor $G_{n/r}(y^r)>1$ must be divisible by $x$, but is congruent to $n/r$ modulo $x$. This is impossible, proving $n=r$.

Each row with $c=1$ satisfies $y\mid x-1$. If there are $m$ such rows, the product of these distinct odd primes divides $x-1$. For $k\ge9$ even the product of the first $k$ odd primes exceeds $2^{3k+1}$, starting with $3\cdot5\cdots29>2^{28}$ and multiplying by a factor larger than eight at every subsequent step. Hence $m<k$.

An even $c$ forces $y=3,n=5,x=11,c=2$ by the square theorem. For $x=11$ no $c=1$ row is possible since it would require $y=5$ and $G_n(5)\ge31$. Thus even and unit exponents combined contribute at most $\max(k-1,2)<k$ for $k\ge9$. For every remaining row $c\ge3$ is odd. The case $n=3$ is excluded by Theorem NL, whose sole length-three perfect power example has even base 18. This proves the majority assertion once the small lengths are excluded.

**Sharpening by a published bound.** Applying [Bugeaud and Mihăilescu, Lemma 3, p. 180](https://journals.msp.org/mscand/article/download/659/658#page=4) to these remaining rows gives $n\ge29$ and $y\ge10^6$. One can first pass from $c$ to any prime divisor $q$ of $c$, with right side $(x^{c/q})^q$. Since $n\mid x-1$, also $x\ge59$. Hence the $x=11$ case cannot occur.

**Extra restriction at period three.** Here every unit supplier ($c=1$) has $y^2\mid s^2$ since its class coincides with the class following $E$ in the divisor-sum sequence. But $x=G_n(y)\equiv1+y\pmod{y^2}$. Expanding (1) gives
$$
 2(k+1)+k(2k+1)y\equiv0\pmod{y^2}.
$$
Thus $y\mid k+1$ and $2(k+1)/y\equiv-1\pmod y$. In particular the number of unit suppliers is at most the number of distinct odd primes occurring to exponent one in $k+1$. All remaining suppliers in this class have the large-base restriction just given.

## 5. Finite certificates covering unbounded prime bases

[check.py](check.py) lists one integer polynomial $f$ per tested $k$, in ascending coefficient order. To verify a certificate put $g=[fC]_{\le2k}$, the Taylor truncation. Check that $g$ has integer coefficients and that
$$
 R(t)=2g(t)^2-(1+G_{2k+1}(t))f(t)^2
$$
is nonzero with zero coefficients below $2k+1$. For a polynomial $u$ let $|u|_*(X)$ sum the absolute coefficient values weighted by the corresponding powers of $X$. The checker finds an integer cutoff $X$ where
$$
 X^k |f|_*(X)+|g|_*(X)<X^{2k+1}
$$
and the leading term of $R$ dominates all its lower terms in absolute sum. Both inequalities persist for all real $x\ge X$ by dividing by the highest comparison power. Here $\deg f\le k$ and $\deg g\le2k$.

If (1) held at an odd prime $x\ge X$, the same factorization modulo $x^{2k+1}$ as in Section 3 would give $s\equiv\pm[C]_{\le2k}(x)$ in that ring. Consequently one of $g(x)\pm s f(x)$ would be divisible by $x^{2k+1}$. The size test forces it to vanish. But then $R(x)=0$, contradicting strict dominance. Taking the square root before multiplying by $f$ avoids any coprimality requirement on $f(x)$.

The remaining odd primes below each cutoff are checked by exact integer square roots. The only hit is $x=5,k=1,s=4$, which fails the oddness requirement. No primality test on the large value $E$ is needed. Run with Python 3.12 using the command

~~~sh
python3 -B check.py
~~~

The auxiliary polynomials were found by searching for small integral coefficients after imposing integrality of the Taylor truncation. Weighting the $j$th coefficient of $f$ by $4096^j$ and the $j$th coefficient of $g$ by $4096^{\max(0,j-k)}$ favored control of the highest terms. The proof uses only the displayed polynomial properties, checked independently with exact integers and rational arithmetic.
