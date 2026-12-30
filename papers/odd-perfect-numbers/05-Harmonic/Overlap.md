# Forced overlap of divisor sums at distinct prime powers

**Jacob Sussman** · AI-assisted proof draft for review

For an odd integer $N>1$ write $k=\omega(N)$, $a_p=v_p(N)$ for each prime $p\mid N$, $S_a(X)=1+X+\cdots+X^a$, $S_p=S_{a_p}(p)$ and
$$
 T=\prod_{p\mid N} S_p=\sigma(N),\qquad M=\operatorname{lcm}_{p\mid N} S_p,
 \qquad D=\log(T/M).
$$
Thus $D$ measures the loss in log size on keeping only the largest contribution at each prime. Use natural logarithms.

**Theorem 1.** On any sequence of odd perfect numbers with $k\to\infty$,
$$
 \boxed{\quad D\ge (1/5-o(1))k\log k,\qquad
        D\ge (1/2-o(1))\log\tau(N).\quad}                       \tag{1}
$$
Let $R$ be the maximum rank of a Galois-equivariant linear map from the permutation module on $\prod_p\mu_{S_p}$ to that on $\mu_{2N}$ over $\mathbb Q_2$. Then
$$
          \log(2N/R)=(1-o(1))D,\qquad R/(2N)\le k^{-(1/5-o(1))k}. \tag{2}
$$
These are unconditional bounds. We use no logarithmic frame inequality, Vojta conjecture, $abc$ or Langlands assertion. The definition of $R$ and its exact formula are from [Fibre, Section 2](Fibre.md).

**Theorem 2.** More generally suppose all but $o(k)$ exponents of an odd number are even as $k\to\infty$. Write $T/N=U/V$ in lowest terms and set
$$
       C=\log\frac{T}{\gcd(N,M)},\qquad
       \Delta=\log\frac{N}{\gcd(N,M)}.
$$
Then
$$
             5C+2\log V\ge (1-o(1)) k\log k,\qquad
             \Delta\ge(1/7-o(1))k\log k.                         \tag{3}
$$
For odd harmonic numbers with $\tau(N)\equiv2\bmod 4$, this gives
$$
                         5D+7\log\tau(N)\ge(1-o(1))k\log k.        \tag{4}
$$
The distinction between $C$ and $D$ matters away from perfection. A factor of $T$ outside $N$ contributes to $C$ even if it occurs in just one row.

The main point is that little overlap would force many pairs of consecutive equations $S_a(x)=r y^b$ and $S_b(y)=s z^c$ with small $r,s$. We bound how many such pairs can occur. The exponents are allowed to grow. A determinant at infinity counts solutions on one range. A simultaneous Pell bound controls the number of ranges. The quadratic first row admits a separate argument using a binary form.

## 1. A count for two consecutive equations

**Lemma 3.** Let $X$ tend to infinity. Consider primes $x,y,z\ge X$ and positive even $a,b,c$ satisfying
$$
           S_a(x)=r y^b,\qquad S_b(y)=s z^c,\qquad r^3s^2\le X   \tag{5}
$$
with positive integer $r,s$. There are at most $X^{1+o(1)}$ distinct pairs $(x,y)$. Here and below the estimates are uniform in the displayed ranges.

First, $r>1$ by [Ljunggren's theorem as stated in Theorem NL(i)](https://journals.msp.org/mscand/article/download/659/658#page=1), since the only positive bases for a square with length at least three are 3 and 7. Also $n=a+1$ is prime. Otherwise write $n=m\ell$ with $\ell$ prime and $m>1$. In
$$
              S_a(x)= S_{m-1}(x)\, S_{\ell-1}(x^m)
$$
both factors exceed $r$. Hence $y$ divides both, so $x^m\equiv1\bmod y$ and $y=\ell$. The second factor has valuation one at $y$ by lifting the exponent, but exceeds $r\ell$ since $x^m>2r$ for large $X$. This is impossible. For any prime $u\mid r$ the order of $x$ modulo $u$ is $n$ or $1$, and in the latter case $u=n$. Thus $a<r$ and $a+1$ is a prime divisor of $u(u-1)$. This gives $O(\log(2r))$ choices of $a$. The same reasoning gives $s>1$, $b<s$, and $O(\log(2s))$ choices of $b$.

Fix $r,s,a,b$. Put $Z=z^{c/2}$, and retain the condition that $x,y$ are primes at least $X$. We allow $Z$ to be any positive integer in
$$
                       S_a(x)=r y^b,\qquad S_b(y)=s Z^2.         \tag{6}
$$
We prove the bound $r^2 s X^{o(1)}$ for $(x,y)$ with these parameters. It suffices because on dyadic blocks $r\asymp R_0$, $s\asymp S_0$ the count is then $\ll R_0^3 S_0^2 X^{o(1)}$, and there are $O(\log^2 X)$ blocks.

### 1.1. Controlling the range of heights when $a\ge4$

We use [Bérczes, Evertse and Győry, Proposition 3.12](https://arxiv.org/pdf/1301.7168#page=13), abbreviated BEG. We record the degree dependence. Let $L=\mathbb Q(\zeta)$ for a primitive $(a+1)$st root of unity and put
$$
              u_i=\sqrt{x-\zeta^i}\quad(1\le i\le3),\qquad
              K=L(u_1,u_2,u_3).
$$
The $u_i$ are algebraic integers, $[K:L]\le8$, $d=[K:\mathbb Q]\le8a$. We have
$$
                            \log |D_K|\ll a\log X                \tag{7}
$$
for the absolute discriminant. Indeed the discriminant of $L$ divides the discriminant of $S_a$, of absolute value $(a+1)^{a-1}$ by differentiation at the roots. Away from the primes over $2(a+1)r$ the linear factors $x-\zeta^j$ for $1\le j\le a$ are pairwise coprime locally, and their product $r y^b$ has even valuation. Each adjoining of a square root is therefore unramified there by BEG Lemma 3.4. At any other prime ideal $\mathfrak p$ of $L$, BEG Lemma 3.2 bounds the relative discriminant exponent by $8(1+v_{\mathfrak p}(\operatorname{lcm}(1,\dots,8)))$. Taking norms gives (7) by the tower formula.

With only the infinite places in the set of places, BEG Lemma 3.5 gives $\log^+ R_K\ll a\log X$ for the regulator, since $d=O(a)$ and $a\le X$. Apply their (3.14) to
$$
                       u_1^2-u_j^2=\zeta^j-\zeta,\quad j=2,3 .
$$
All three coefficients are one, both right sides are nonzero and distinct with logarithmic height at most $\log 2$, and the square root conditions are trivial. The set size is at most $d$, the two finite prime products in that estimate are one, and the logarithm of its constant $c_1$ is $O(d\log(2d))$. Thus $\log^+\max_i h(u_i)\ll a\log X$. Since $x=u_1^2+\zeta$ and $y^b\le S_a(x)\le 2x^a$,
$$
                        \log\log y\ll a\log X.                   \tag{8}
$$

When $a=b=2$, use instead
$$
                (4r y^2-3) S_2(y)=s\big((2x+1)Z\big)^2.
$$
The quartic on the left is squarefree, with two real and two nonreal roots. BEG Theorem 2.2 over $\mathbb Q$ with only the infinite place gives (8) since the degree is fixed and the logarithmic height of the data is $O(\log X)$.

### 1.2. An integral determinant on one height interval

Suppose $H\le\log y\le 5H/4$. By (8) it suffices in the cases just treated to use $O(a\log X)$ such intervals. On any nonempty one,
$$
                 H\ge\tfrac45\log X,\qquad
                 (b/a)H\ge\tfrac23\log X,
$$
by $a\log x\le\log r+b\log y$ and $r^3\le X$.

Put $m=10b$, $N_0=2am$ and $d_0=a/\gcd(a,b)$. Use the $N_0$ monomials
$$
   y^j x^i Z^l,\quad 0\le j<m,\quad 0\le i<a,\quad l=0,1.
$$
Their values at any $N_0$ points of (6) in this interval have determinant zero. To prove this write
$$
 x=r^{1/a}y^{b/a}f(w),\quad w=r^{-1/a}y^{-b/a},\qquad
 Z=s^{-1/2}y^{b/2}g(v),\quad v=1/y.
$$
Here $f$ is the analytic branch near 1 of
$$
       f=\left(\sum_{j=0}^a(w/f)^j\right)^{-1/a},
       \qquad g(v)=\left(\sum_{j=0}^b v^j\right)^{1/2}.
$$
Use branches taking value 1 at zero. For $|w|\le1/32$, on $|f-1|\le1/4$ the sum differs from 1 by at most $1/23$. Its indicated power differs from 1 by less than $1/4$. Rouché's theorem in the $f$ variable gives a unique simple solution in this disc and hence analytic dependence. For real positive small $w$ this gives the positive solution by monotonicity of $S_a$. Also $|f^i|\le 2$ for $0\le i<a$ by the equation, and $|g^l|\le2$ for $|v|\le1/32$.

The series for each monomial has terms with exponents of $y$ equal to
$$
           \gamma=t-\mu,\quad
           t=j+bi/a+bl/2\le m+2b,\qquad
           \mu=bu/a+v',\quad u,v'\ge0\ \text{integers}.
$$
By Cauchy's estimate the coefficients have absolute values at most $4r\,32^{u+v'}$. Because $\min(1,b/a)H\ge(2/3)\log X$, each term is bounded in absolute value by
$$
         4r\,2^{-u-v'}\exp\left(H\big(\tfrac54t-\tfrac78\mu\big)\right)
$$
for large $X$. Expand the determinant by multilinearity in its monomial columns. Repeated exponents give proportional columns. Distinct exponents belong to $d_0^{-1}\mathbb Z$ since $b$ is even, so their sum is at most
$$
       N_0(m+2b)-N_0(N_0-1)/(2d_0).
$$
In particular $\sum\mu\ge\sum t-N_0(m+2b)+N_0(N_0-1)/(2d_0)$. Summing the absolutely convergent expansions gives the determinant bound
$$
 N_0!(16r)^{N_0}
 \exp\left(HN_0\left[\tfrac54(m+2b)-\tfrac78\frac{N_0-1}{2d_0}\right]\right).
$$
Since $N_0/d_0\ge4m$, the bracket is at most $-2b$. Also $N_0=20ab\le20rs\le20X^{1/2}$. This bound is less than one, proving the integral determinant vanishes.

We verify that this gives $O(ab)$ points. The equation $S_a(x)-r y^b=0$ is irreducible over $\mathbb C$ by Eisenstein in $y$ at any simple root of $S_a(x)$. At any zero $y_0$ of $S_b$ the value $w_0=r y_0^b=r/y_0$ is nonreal. The polynomial $S_a(x)-w_0$ has a simple root. Otherwise its gcd with $S'_a$ has degree at least $a/2$, and the conjugate gcd is coprime to it with the same degree, impossible. At a simple root the first curve is unramified over $y_0$. Thus $S_b(y)/s$ has a simple zero in that function field, so adjoining $Z$ gives a quadratic extension. Over $\mathbb C(y)$ the joint field has degree $2a$ with basis $x^i Z^l$ as above.

Unless there are fewer than $N_0$ points, the determinant gives a nonzero linear combination of the monomials vanishing at all of them. Its field norm down to $\mathbb C(y)$ is a nonzero polynomial, since $x,Z$ are integral over $\mathbb C[y]$. Each conjugate has growth $O(|y|^{m+2b})$ at infinity by the two equations. Hence the norm has degree at most $2a(m+2b)$. It vanishes at each solution value of $y$ by specialization of the product over the roots, and $y$ determines the positive $x,Z$. This proves the count on one interval. Including all intervals costs $O(a^2b\log X)$, sufficient for our assertion.

### 1.3. A quadratic first row with $b\ge4$

Let $\omega$ be a primitive cube root of unity. In the Euclidean ring $\mathbb Z[\omega]$, $x-\omega$ has norm $r y^b$. The difference from its conjugate has norm 3. Since $y>3$ is prime and $y>r$, the prime $y$ splits and just one prime above $y$ divides $x-\omega$. Consequently
$$
              x-\omega=\alpha(u+v\omega)^b,\qquad
              \operatorname{Norm}(\alpha)=r,\quad u,v\in\mathbb Z .
$$
There are at most $6\tau(r)$ choices of $\alpha$ by unique factorization. The coefficient of $\omega$ on the right is an integral binary form $F(u,v)$ of degree $b$ taking value $-1$. It has distinct linear factors over $\mathbb C$, since it is a nonzero scalar times the difference of two nonzero multiples of the $b$th powers of independent linear forms.

Factor $F$ into primitive integral irreducibles, the content necessarily being one if solutions exist. If a factor has degree at least three it takes value $\pm1$. The [Bombieri–Schmidt bound for the Thue equation, recalled by Evertse on page 338](https://publi.math.unideb.hu/paper/592/download/10_5486_PMD_2000_2325.pdf#page=2), gives $O(b)$ possibilities. Otherwise choose two nonassociate factors. Each must take value $\pm1$, and the two resulting equations are coprime since their leading homogeneous parts are coprime. Bézout gives $O(1)$ possibilities. For each solution the equality in the ring determines $x$, and its norm determines $y$. Thus the count is $O(b\tau(r))$, also sufficient. This completes Lemma 3. $\square$

## 2. Charging the exceptions

We prove Theorem 2. For each $q\mid N$, put $b_q=\max_p v_q(S_p)$ and $e_q=\min(a_q,b_q)$. Assign $q^{e_q}$ to a row attaining the maximum, breaking ties arbitrarily, and assign nothing if $e_q=0$. Divide each $S_p$ by the product of its assignments, leaving a positive integer $r_p$. Then
$$
             \sum_p\log r_p=C,\qquad
             \sum_{q\mid N}(a_q-e_q)\log q=\Delta.
$$

Fix $0<\epsilon<1$ and put $X=k^{1-\epsilon}$, $h=\log X$. Call a row heavy if $r_p\ge X$ and write $C_1$ for the sum of $\log r_p$ on heavy rows. Call labels below $X$ or with odd exponent exceptional. There are $o(k)$ such labels. Only nonexceptional labels will be used in (5).

* At most $C_1/h$ rows are heavy. A nonexceptional row with no assignment has $r_p=S_p\ge X^2$, so there are at most $C_1/(2h)+o(k)$ rows with no assignment. Because there are at most $k$ assignments, the same bound holds for the number of rows with more than one.
* At most $(C_1+\log V)/h$ labels $q\ge X$ have $e_q<a_q$. Indeed the total of the missing weights $(a_q-e_q)\log q$ there is bounded by the total weight of unassigned copies at those primes plus the deficits $\max(0,a_q-v_q(T))\log q$. Unassigned copies at primes $\ge X$ occur only in heavy rows, and the deficits sum to at most $\log V$.
* Keep each nonexceptional, nonheavy row with exactly one assignment, provided the target $q$ is nonexceptional and $e_q=a_q$. Assignments to exceptional labels discard only $o(k)$ further rows. Every row with no assignment was already counted among the heavy or exceptional ones.

Consequently at most
$$
                   B_0=\frac{5C_1}{2h}+\frac{\log V}{h}+o(k)
$$
rows are discarded. The map sending a kept row to its target is injective. At least $k-2B_0$ kept rows $x$ have a kept target $y$. Let $z$ be the target of $y$. This gives (5) with $r=r_x$, $s=r_y$, apart from the final size restriction. By Lemma 3 only $X^{1+o(1)}=o(k)$ of these pairs can have $r_x^3r_y^2\le X$. Each of the others pays at least $h$ in $3\log r_x+2\log r_y$. Each kept row occurs at most once in each position, so
$$
            (k-2B_0-o(k))h\le 5(C-C_1).
$$
Substituting for $B_0$ and letting $\epsilon$ decrease proves the first inequality of (3). Since $\log V\le\Delta$ and $C=\Delta+\log(T/N)\le\Delta+O(k)$, the second follows.

For harmonic numbers $U\mid\tau(N)$, since $N\tau(N)/T$ is integral. Furthermore $C-D=\log(M/\gcd(M,N))\le\log U$ since $M\mid T$, and $\log V\le\log U$. The stated condition on $\tau(N)$ forces exactly one odd exponent. This proves (4). For odd perfect $N$, $T=2N$ has a single factor 2. Hence $V=1$, $C=D+\log2$ and exactly one exponent is odd by parity of $S_p$. This proves the first part of (1). $\square$

## 3. A separate bound from the number of divisors

Assume $N$ is odd perfect. Write $n_p=a_p+1$, and call the unique prime of odd exponent $E$. In the full factorization of each $S_p$, including 2, write $m_{pq}=v_q(S_p)$, $w_{pq}=m_{pq}\log q$. For each $q$ choose one maximizing entry. All other entries will be called omitted. Their weights sum to $D$.

Let $f(u)=\log(1+u)$ on the nonnegative reals. For any list of nonnegative weights define its excess by $\sum_i f(w_i)-f(\sum_i w_i)$. Merging entries cannot increase it since $(1+x)(1+y)\ge 1+x+y$. Let $F_p$ be the excess of row $p$. The column excesses are at most the sums of $f$ on their omitted entries by monotonicity. On subtracting total column excess from total row excess, the entry terms cancel. Every row has weight $\log S_p\ge a_p\log p$, which is its corresponding column weight. The extra column 2 gives
$$
              \sum_p F_p\le f(\log 2)+\sum_{\rm omitted} f(w_{pq}). \tag{9}
$$

For an ordinary row $p\ne E$ with $n_p$ composite, let $\ell$ be its smallest prime factor and $m=n_p/\ell\ge\sqrt{n_p}$. Split $S_p=AB$ where $A=S_{m-1}(p)$ and $B=S_{\ell-1}(p^m)$. As in Section 1 the only possible common prime is $\ell$, and if present it occurs once in $B$. Merge the weights at primes of $A$ into one group and all other weights into another. Their sums $u,v$ satisfy
$$
        u\ge (m-1)\log p,\qquad v\ge m(\ell-1)\log p-\log\ell .
$$
Thus
$$
 F_p\ge\log\frac{(1+u)(1+v)}{1+u+v}
       \ge \log(1+\min(u,v))-\log2\ge\tfrac12\log n_p-O(1).    \tag{10}
$$

Next fix $\eta>0$ and choose a constant $Q_0$ so large that $f(w)\le\eta w$ for $w\ge\log Q_0$. For ordinary rows with $n_p$ prime and $n_p>Q_0$, let $c_p$ be the squarefree part of $S_p$, so $S_p/c_p$ is a square. By Ljunggren's theorem $c_p>1$ apart from the single possibility $p=3,n_p=5$. Every prime dividing $S_p$ is at least $n_p$ by the order argument. In particular $\log n_p\le\log c_p$ outside this exception.

Exclude also the chosen row at column $E$. At a column $q\ne E,2$ the sum of the valuations is even. An odd valuation at the chosen row therefore requires an odd omitted valuation. Thus the number of odd valuations is at most twice the sum of omitted valuations. At $E$ every valuation under consideration is omitted. Consequently
$$
     \tfrac12\sum_{\substack{p\ne E\\ n_p\ {\rm prime}}}\log n_p
          \le \sum_{\substack{\rm omitted\\ q>Q_0}} w_{pq}+O_{Q_0}(k). \tag{11}
$$
Here the exceptional row chosen at $E$, as well as row $E$ itself when needed, costs $O(k)$ since [Nielsen's bound](https://mathdept.byu.edu/~pace/upper_bound_web.pdf) gives $N<2^{4^k}$ and $\log n_p=O(k)$. The smaller prime lengths together cost $O_{Q_0}(k)$.

Adding (9)–(11) and using $f(w)\le w$ at $q\le Q_0$ gives
$$
               \tfrac12\log\tau(N)\le(1+\eta)D+O_{Q_0}(k).
$$
By the first part of (1), $k=o(D)$. Letting $\eta$ decrease proves the second part.

## 4. Consequence for equivariant rank

For $q\mid 2N$ put $d_q=\sum_p m_{pq}-\max_p m_{pq}$. The exact formula of [Fibre, Theorem 1](Fibre.md) gives
$$
 \log(2N/R)=D-\sum_{q\mid 2N}\log(1+(1-1/q)d_q).
$$
As $d_2=0$ and $\sum_{q>2} d_q\le D/\log3$, concavity bounds the sum by $k\log(1+D/(k\log3))=o(D)$. This proves (2). $\square$

This rules out a family of odd perfect numbers with too little overlap. It does not rule out large overlap. Equality of the sizes of the two Galois sets has not supplied a lower bound on the rank of a map between them, so the estimate is compatible with perfection. There is no claim of priority, formal verification or peer review.

## Reproduction

The [Python checks](source/Overlap-source/verify.py) use the standard library. Run `python3 source/Overlap-source/verify.py` from the directory of this note. They test the assignment identities in both orders on 25,000 odd inputs and on 500 synthetic tables, including 1,365 successive pairs in total. The synthetic tables test only the accounting. Separate loops check 2,225 composite lengths, the determinant exponent margin for 40,000 pairs of even exponents and 4,410 Eisenstein norm identities. No finite test proves the asymptotic claims.
