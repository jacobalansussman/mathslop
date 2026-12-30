# A quadratic equation for the largest prime factor of an odd perfect number

**Jacob Sussman** · AI-assisted proof draft for review

Let $P$ denote the largest prime factor of an odd perfect number $N$. Put $L_1=\log N$ and $L_{j+1}=\log L_j$ for sufficiently large $N$. We propose two bounds.

**Theorem 1 (unconditional).** For some absolute $c>0$, for all sufficiently large odd perfect $N$,
$$
 \boxed{\displaystyle P^3\le N\exp\left[-c(L_2/L_3)^{1/4}\right].}             \tag{1}
$$
The earlier [rate estimate](../15-Circulation/RATE.md) gives $L_3/L_4$ in place of $L_2/L_3$. Here a single equation of degree two replaces a family of equations of varying degree.

**Theorem 2 (conditional).** Assuming the ordinary integer $abc$ conjecture,
$$
 \boxed{\displaystyle P\le N^{4/13+o(1)}.}                                   \tag{2}
$$
Equivalently, for each $\epsilon>0$ only finitely many odd perfect $N$ can have $P>N^{4/13+\epsilon}$. The hypothesis in Section 4 is unverified here. The conditional proof uses neither the quantitative estimate (1) nor a general logarithmic frame conjecture.

All estimates concern hypothetical odd perfect numbers of unrestricted factorization. Neither theorem proves finiteness or nonexistence. No priority claim is made.

## 1. Exact identities

Write $S_b(x)=1+x+\dots+x^b$ and $I(n)=\sigma(n)/n$. If $q=P$ occurs with exponent $d\ge2$, then $\sigma(q^d)$ is coprime to $q$ and divides $2N$. Thus $q^4\le q^{2d}<2N$, more than sufficient. Otherwise $q$ occurs once. Since $\sigma(N)=2N$ has 2-adic valuation one, every other exponent is even and exactly one other prime power $p^a$ has divisor sum divisible by $q$. Write
$$
 N=qp^a X,\qquad X=s^2,\qquad S_a(p)=mq,\qquad
 k=v_p(q+1),\qquad C=(q+1)/(2p^k).
$$
Then $k\le a$ by the equation for $N$, and $Cm$ is prime to $p$. Multiplicativity gives
$$
 p^{a-k}X=Cm\,\sigma(X),\qquad X=CmW,\qquad
 \sigma(X)=p^{a-k}W,\qquad W=\gcd(X,\sigma(X)).
 \tag{3}
$$
Indeed $Cm$ divides $X$ and $p\nmid X$. Consequently
$$
 \frac{N}{q^3}=\frac{q+1}{2q}\frac{m^2W}{p^k I(p^a)} .
 \tag{4}
$$

For $k>0$, $(p-1)mq=p^{a+1}-1$ gives $(p-1)m=1+t p^k$ for a positive integer $t\equiv-1\bmod p-1$. Hence $t\ge p-2$ and $p^k<2m$. The latter holds also for $k=0$. Put
$$
 R=6N/q^3,\qquad D=\log(2R),\qquad H=\log p .
$$
Since $I(p^a)<3/2$, (4) gives $mW<R$. In particular $R>1$.

The identity used in both arguments is
$$
 \boxed{2(p-1)p^k s^2-W((p-1)m-1)=W p^{a+1}.}                 \tag{5}
$$
Indeed $2p^k s^2=mW(q+1)$. The constant term on the left of (5) is strictly negative. This matters for applying an estimate that requires simple roots.

## 2. Controlling the prime $p$ unconditionally

We give a self-contained reduction to a published linear forms estimate, following [the rate argument, Sections 2–3](../15-Circulation/RATE.md). The short counting argument for the tail is included to specify all uniformity in the lengths. We claim
$$
                          H\ll D^4\log(2+D).                     \tag{6}
$$

Write $x^{b_x}\parallel X$ for each prime power and
$$
 n_x=b_x+1,\qquad S_{b_x}(x)=w_x p^{e_x},\qquad p\nmid w_x.
$$
By (3), $\prod_x w_x=W$. Let $U$ be the product of the components with $e_x=0$. Then $\sigma(U)\mid W$ and $U\le W$. Call a base $x$ with $e_x>0$ a supplier of $p$ in $X$. At most $\log W/\log2$ suppliers have $w_x>1$.

For $w_x=1$ the length $n_x$ is an odd prime dividing $p-1$. Indeed for any prime $\ell\mid n_x$, the sum $S_{\ell-1}(x)$ is a positive power of $p$. If $x\equiv1\bmod p$ then $\ell=p$ and binomial expansion gives valuation one, impossible by size. Otherwise $x$ has order $\ell$ modulo $p$, so every prime divisor of $n_x$ is this same $\ell\mid p-1$. If $n_x>\ell$, the complementary factor $S_{n_x/\ell-1}(x^\ell)>1$ is $n_x/\ell\bmod p$, nonzero. This is impossible.

For fixed such $\ell$, there are $O(\log Z)$ pure bases in $[Z,2Z)$ for $Z\ge3$. For $\ell<50$, count the possible exponents $e_x\le\ell\log(2Z)/\log p$, using monotonicity of $S_{\ell-1}$. For $\ell\ge50$, suppose there are two distinct bases $x,y$. Modulo $p^f$ for $f=\min(e_x,e_y)$, both are $\ell$th roots of unity and $p^f>Z^{\ell-1}$. All products $x^i y^j$ with $0\le i,j\le\lfloor\ell/5\rfloor$ are distinct as integers and smaller than $Z^{\ell-1}$ since $2Z<Z^2$. Their number exceeds $\ell$. This is impossible because each root modulo $p$ lifts uniquely at each step by the nonzero derivative. Summing the reciprocal weights over dyadic intervals and the at most $H/\log2$ lengths gives
$$
 \sum_{x>T,\ e_x>0}\log I(x^{b_x})
       \ll \frac{\log W+H\log T}{T}.
$$
Here $\log I(x^{b_x})\le1/(x-1)$, and we have included the suppliers with $w_x>1$.

Take $T=C_0(RH)^{10}$ with a sufficiently large absolute constant, making the last bound at most $1/(1000R^2)$. We may assume $p>1000R^2$, since otherwise (6) is immediate. There must be two suppliers at most $T$. Indeed if there were at most one, approximate $2=I(N)$ by $J=I(U)$ multiplied by $x/(x-1)$ for that one supplier if present. Its truncation costs at most $2/p$ in log size since $x^{n_x}>p$. Dropping $p,q$ costs at most $4/p$, so $|J-2|<1/(10R^2)$. Yet $I(U)<2$ gives $2-I(U)\ge1/U$. If $x>5R$, the extra factor increases $I(U)$ by at most $2/(x-1)\le1/(2R)$. For $x\le5R$, the odd numerator $\sigma(U)x$ forces a gap at least $1/(5R^2)$. Without this supplier the first gap suffices.

Take two such distinct primes with
$$
 x^n-1=A p^e,\quad y^j-1=B p^f,\quad
 A=(x-1)w_x,\quad B=(y-1)w_y .
$$
Set $V=\log(2TR)\ll D+\log(2H)$. Use [Matveev's estimate as stated by Yamada, Lemma 2.1](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=5). For a nonzero integer linear form in at most four logarithms of integers $z_i\ge2$, the negative log of its absolute value is at most a constant times $\log(2M)\prod_i\log(2z_i)$ for coefficients of modulus at most $M\ge1$. Put the largest logarithm last in the weighted version.

The form $n\log x-\log A-e\log p=-\log(1-x^{-n})$ lies in $(0,2x^{-n}]$. Since $e\le n\log x/H$, the estimate gives $n\ll VH\log(2nV)$ after dividing by $\log x$. Thus $\log(2n),\log(2e)\ll\log(2VH)$, first bounding $n$ by a fixed power using $\log t\ll\sqrt t$. The same holds for $j,f$. Eliminate $\log p$ to obtain
$$
 0<|fn\log x-f\log A-ej\log y+e\log B|\le 2(e+f)/p .
$$
Zero would force $(1-x^{-n})^f=(1-y^{-j})^e$, impossible by their reduced denominators. A second application gives $H\ll V^4\log(2VH)$. If $\log(2H)>D$, this bounds $H$ absolutely. Otherwise $H\ll D^4\log(2DH)$, which gives (6) by first bounding $H$ by a fixed power of $D$ and substituting back.

## 3. Fixed degree proves Theorem 1

Apply [Bérczes, Evertse and Győry, Theorem 2.3, equation (2.7), p. 730](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) to (5). In their notation the field is $\mathbb Q$, the set of places consists only of infinity, $n=2$, the multiplier is $W$, the unknown base is $p$, and the unknown exponent is $a+1$. The polynomial
$$
 f(T)=2(p-1)p^k T^2-W((p-1)m-1)
$$
has distinct roots and integral coefficients. We have $f(s)=W p^{a+1}$ with $p$ nonzero and not a root of unity. The field discriminant and finite-prime factor are one. Since $p^k<2m$ and $mW<R$, the joint log height of the coefficients and multiplier is at most $\log(4pR)$. The estimate gives
$$
                      a+1\le40^{80}(4pR)^{22}.                  \tag{7}
$$
Using $q\le S_a(p)<p^{a+1}$, we get $\log N\le\log R+3(a+1)H$. Hence $L_2\ll D+H\ll D^4\log(2+D)$. If $D<L_2$, use $\log(2+D)\ll L_3$. The case $D\ge L_2$ is immediate. Thus $D\gg(L_2/L_3)^{1/4}$, proving (1) after absorbing the constant in $D=\log(12N/q^3)$. $\square$

## 4. The conditional reduction to two exponents

For the remainder assume the following integer $abc$ inequality. For every $\epsilon>0$, positive coprime integers $A+B=C$ satisfy $C\ll_\epsilon\operatorname{rad}(ABC)^{1+\epsilon}$, where $\operatorname{rad}$ counts each prime once. When all log sizes are $O(\log N)$, this allows an additive $o(\log N)$ on the logarithmic scale, by first taking the upper limit and then $\epsilon\downarrow0$.

Suppose (2) fails. Pass to a sequence with $\log q/\log N$ tending to a limit strictly above $4/13$. The quantity $D/\log q$ then tends to a limit below $1/4$. The exponent of $q$ is one for all sufficiently large terms. We have $q>p$.

The three integers in
$$
 p^{a+1-k}+\frac{(p-1)m-1}{p^k}
        =(p-1)\frac{m(q+1)}{p^k}                               \tag{8}
$$
are positive and coprime. Indeed $v_p((p-1)m-1)=k$ by (8) before division, since $k\le a$ and $p\nmid m$. The radical of the rightmost factor $m(q+1)/p^k=2s^2/W$ is at most $2s$ as $W\mid s^2$. Thus $abc$ gives
$$
 (a+1-k)H\le H+((1-k)H+\log m)+H+\log(2s)+o(\log N).
$$
By (3), $\log X=(a-k)H+\log W+O(1)$, and by (4), $D=2\log m-kH+\log W+O(1)$. Substitution yields
$$
                  (a-4)H\le D+o(\log N).                       \tag{9}
$$
For $a\ge6$ the left side is at least $aH/3\ge(\log q-O(1))/3$, impossible. Pass to a fixed $a=2$ or $4$. Then $H\asymp\log N$.

Normalize all logs by $H$ along this countersequence. Pass to subsequences whenever necessary to take limits, writing
$$
 \mu=\lim\frac{\log m}H,\quad h=\lim\frac{\log W}H,\quad
 \Delta=\lim D/H=2\mu-k+h<\frac{a-\mu}{4}\le1.
$$
Here $k$ is fixed along a subsequence, and $p^k<2m$ gives $\mu\ge k$. Thus $k=0$, $\Delta=2\mu+h$, and $\mu+h<1$.

## 5. Suppliers of $p$

Use $U,x,b_x,n_x,e_x,w_x$ as in Section 2. There are at most $a$ suppliers since $\sum e_x=a$. Fix their number and their positive $e_x$ on a subsequence and let each $b_x$ be fixed or tend to infinity. Set
$$
 u=\lim\frac{\log U}H,\quad \lambda_x=\lim\frac{\log x}H,\quad
 v_x=\lim\frac{\log w_x}H,\qquad h=u+\sum_{e_x>0}v_x.
$$
The identity follows from $W=\sigma(U)\prod_{e_x>0} w_x$ and $1\le I(U)<2$. For suppliers,
$$
 \lambda_x=(e_x+v_x)/b_x,\qquad e_x-1\le\lambda_x,                \tag{10}
$$
with the quotient interpreted as zero for a growing exponent. Indeed $S_{b_x}(x)=p^{e_x}w_x$. Apply $abc$ to $x^{n_x}=1+(x-1)w_x p^{e_x}$, bounding the radical by $x(x-1)w_xp$. As $v_x<1$ and $b_x\ge2$, (10) leaves only $e_x=1$ or $e_x=2$ with $b_x=2$.

**Two suppliers contributing once.** For $e_x=e_y=1$ put $A=(x-1)w_x$, $B=(y-1)w_y$. Then
$$
              Bx^{n_x}-Ay^{n_y}=B-A\ne0.
$$
Equality of $A,B$ would give equal powers of distinct primes. Let $g$ be the common gcd of the three terms. After dividing by $g$, the radical is at most $xyAB|B-A|/g$, since $g\mid B-A$ and every prime on the left divides $xyAB$. The largest absolute term is at least $ABp/g$. Reordering into a positive sum and applying $abc$ cancels $AB/g$ on the logarithmic scale and gives
$$
 1\le\lambda_x+\lambda_y+
                 \max(\lambda_x+v_x,\lambda_y+v_y).            \tag{11}
$$
Two consequences will be used. For two exponents at least 4 with one at least 6, $v_x+v_y\ge2/9$. Indeed with $V=v_x+v_y$ the right side is at most $2/3+3V/2$ by (10). For both exponents at least 6 it is at most $1/2+4V/3$, so $V\ge3/8$. In the latter case also $\max(v_x,v_y)\ge1/3$ by substituting the maximum for both $v$'s.

**Small suppliers from abundancy.** For any subset $J$ of suppliers, approximate $I(N)=2$ by
$$
                  I(U)\prod_{x\in J}\frac{x}{x-1}.
$$
Its distance from 2 is at least $1/(U\prod_{x\in J}(x-1))$ because $\sigma(U)$ and all $x$ are odd. The error is $O(1/p+\sum_{x\notin J,\ e_x>0}1/x)$, as $q>p$, each retained $x^{n_x}>p$, and the number of suppliers is bounded. Hence
$$
 u+\sum_{x\in J}\lambda_x
       \ \ge\ \min\big(\{1\}\cup\{\lambda_x:e_x>0,\ x\notin J\}\big).
 \tag{12}
$$
In particular the smallest $\lambda$ is at most $u<1$. When all contributions are single, each $\lambda<1$ and the second smallest is at most $2u$ by keeping the first.

**Feedback through $q+1$.** Every supplier $x$ divides $q+1$. Otherwise $x^{b_x}\mid mW$ by (3), impossible since the normalized log of the component is $e_x+v_x\ge1>\mu+h$. When $e_x=1$, reducing $pw_x=S_{b_x}(x)$ modulo $x$ gives
$$
 x\mid 1+w_x+\cdots+w_x^{a-1}+(1+m)w_x^a,\qquad
                     \lambda_x\le a v_x+\mu .                  \tag{13}
$$
Indeed the displayed integer is congruent to $w_x^a(S_a(p)+m)=w_x^a m(q+1)$.

## 6. Quadratic rows and small orders

A quadratic row means $b_x=2$. There is at most one quadratic supplier of $p$ in $X$. Quadratic rows in $U$ are unrestricted here. Two with the same $e\in\{1,2\}$ have bases below $p^e$ with limiting log sizes at most $(e+h)/2<e$. The roots of $t^2+t+1$ modulo $p^e$ are paired by $t\mapsto-1-t$ for $p>3$, by simple lifting. Distinct bases would have $x+y+1\equiv0\bmod p^e$, impossible by size.

For one of each, write $S_2(z)=p^2 w_z$, $S_2(y)=p w_y$. Then
$$
                 2z+1=2cp\pm(2y+1)
$$
for a positive integer $c$ with normalized log at most $v_z/2+o(1)$, since $z\ge p$ and $y=o(p)$. Squaring gives
$$
              (w_z-c^2)p=w_y\pm c(2y+1).
$$
The right side has absolute value less than $p$ eventually because $v_z+v_y\le h<1$. It is nonzero because $w_y<y$ eventually by $v_y<\lambda_y$. This is impossible.

For each $b\in\{4,6\}$ there is also at most one supplier with exponent $b$. Two such bases would have order $b+1$ modulo $p$ for large $p$, as these lengths are prime and $p>b+1$. Their log sizes are strictly below $2/b$. For order 5 the possible relations between two nonidentity roots are equality, inversion, or one being the square of the other. For order 7 add cubing to this list. Indeed the powers $2,3$ and their inverses modulo 7 cover $2,3,4,5$. Inversion would give $xy\equiv1\bmod p$ with $1<xy<p$. Each other congruence becomes equality of integers below $p$, impossible for distinct primes.

## 7. Two short cases

If $a=2$, the single double contribution would have $\lambda\ge1$, impossible by (12) for the empty set. With two single contributions apply (12) to both and then (13) to get
$$
                 1\le u+\sum\lambda_x\le u+2(h-u)+2\mu
                   \le 2\Delta .
$$
This contradicts $\Delta<(2-\mu)/4$.

Let $a=4$ and suppose a double contribution comes from $z$. The two other suppliers $x,y$ contribute once and have exponents at least 4 with at least one at least 6 by Section 6. For $V=v_x+v_y$ we have $V\ge2/9$. As $\lambda_z\ge1$, (12) gives
$$
       1\le u+\lambda_x+\lambda_y\le u+5/12+V/4,
                  \qquad u+V\ge3/4 .
$$
Put $w=w_z$. Modulo $z$, $p^2w\equiv1$ and $S_4(p)+m\equiv0$. Multiplying the second relation by $w^2$ and squaring after isolating $pw(1+w)$ gives
$$
      z\mid [1+w+(1+m)w^2]^2-w(1+w)^2 .
$$
This integer is positive since $1+w+2w^2>\sqrt w(1+w)$ for $w\ge1$. Thus $1+v_z/2\le4v_z+2\mu$, giving
$$
             \Delta\ge3/4+(2-4\mu)/7+2\mu>1,
$$
another contradiction.

## 8. Four single contributions

Suppose $a=4$ and every contribution is single. If a quadratic supplier is present, set it aside. It has $\lambda\ge1/2$ and every other supplier has $\lambda<1/2$. If there is no quadratic supplier, keep a smallest $\lambda$ and set aside another supplier with $v\ge1/3$. This is possible because among the other three at least two have $b\ge6$, so (11) applies as above.

We claim that the three retained suppliers satisfy
$$
                 u+\sum_{\rm retained}v_i+\mu/4\ge4/5 .         \tag{14}
$$
They have exponents at least 4, with at most one each of 4 and 6. Let $i$ attain the minimum $\lambda_i=t$, so $t\le u$. Among the three at least one has $b\ge8$ and a different one has $b\ge6$. Thus $1>h\ge t+(8t-1)_++(6t-1)_+$ by (10), where $r_+=\max(r,0)$. In particular $t<1/5$.

Call the other two $j,k$. For either one, say $j$, use a lower bound $d_j\le b_j$ equal to 4 or 6, with at least one of $d_j,d_k$ equal to 6. If $\lambda_j+v_j\ge t+v_i$, (11) gives
$$
           v_j\ge B_{d_j}(t),\qquad B_d(t)=\frac{d-2-dt}{d+2}.
$$
In the other case (11) gives $v_i+v_j/d_j\ge1-2t-1/d_j$.

* If both comparisons are of the first kind, (13) gives $v_i+\mu/4\ge t/4$. The left of (14) is at least $5t/4+B_4(t)+B_6(t)=5/6-t/6\ge4/5$.
* If just $j$ is of the second kind, the bound is at least $1-t-1/d_j+B_{d_k}(t)$. The minimum over $0\le t\le1/5$ and the allowed pairs is $5/6$.
* If both are of the second kind, choose $d_j=6$. We have $v_j+v_k\ge2/9$. Thus the bound is at least $5/6-t+(5/6)(2/9)>4/5$.

This proves (14). Without a quadratic supplier the discarded $v\ge1/3$ gives an immediate contradiction to $\Delta<1$.

Let the discarded quadratic supplier now be $y$ and write $v=v_y$, $\lambda=\lambda_y=(1+v)/2$, $w=w_y$. By (14) and $\Delta<1$,
$$
      v+7\mu/4<1/5,\qquad v\ge(1-2\mu)/7                       \tag{15}
$$
where the second inequality follows from (13). We show $y^2\mid q+1$.

First $y\nmid m$ since $\mu<1/5$, and $y\nmid w$ by the defining sum. Also $y\nmid\sigma(U)$. Indeed two of the retained exponents are at least 6, giving $h\ge u+v+3/8$. If $u\ge\lambda$ then (15) would give
$$
 \Delta\ge2\mu+\lambda+v+3/8\ge 5/7+11\mu/7+3/8>1.
$$
Hence $u<\lambda$. Finally, if $y\mid w_j$ for a retained supplier $j$, let $V$ be the sum of the two remaining retained $v$'s. They have $V\ge2/9$, and one of their $\lambda$'s is at most $2u$ since $y$ is largest and the second smallest is at most $2u$ by (12). Each is at most $(1+V)/4$. Therefore (11) gives
$$
 1\le 2u+(1+V)/2+V,\qquad u+V\ge1/4+V/4\ge11/36.
$$
This forces $\Delta\ge2\mu+v+\lambda+11/36\ge5/7+11\mu/7+11/36>1$. We conclude $y\nmid mW$, and (3) gives the asserted square divisibility.

Expand $w^4(S_4(p)+m)$ modulo $y^2$ using $pw\equiv1+y$. It follows that
$$
 y\ \Big|\ \frac{1+w+w^2+w^3+(1+m)w^4}{y}+4+3w+2w^2+w^3.
$$
The quotient is integral by (13) and the sum is strictly positive. Thus
$$
                   \lambda\le\max(\mu+4v-\lambda,3v).
$$
The first term cannot reach $\lambda$, since that would give $1\le\mu+3v$, contrary to (15). The second forces $v\ge1/5$, also contrary to (15). This proves Theorem 2. $\square$

## 9. Scope and checks

The [standard-library checker](source/QuadraticCut-source/verify.py) tests local factorization data, the quadratic and modular identities, the pure-row counting threshold and the rational inequalities. The run checked 236 synthetic square completions, 2,446 single contributions, 24 double contributions and 48 root lifts, including deliberately composite values in polynomial tests. It assumes no example is perfect and cannot check a conjectural input or an asymptotic argument. Run with Python 3 using `python3 -B verify.py`.

Theorem 1 improves a decay factor, with no fixed saving on the exponent of $N$. Theorem 2 supplies a fixed saving under integer $abc$. Even accepting that hypothesis, the argument permits unbounded families with $\log P=o(\log N)$ and gives no contradiction for an isolated odd perfect number. The proofs are drafts for independent review and have not been formally verified.
