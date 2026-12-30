# A lower bound for the quadratic rank using only one abc inequality

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd and perfect. For $p\mid N$ write $a_p=v_p(N)$, $S_a(x)=1+x+\cdots+x^a$ and $S_p=S_{a_p}(p)$. Let $E$ be the unique prime with odd exponent. Write
$$
 k=\omega(N),\qquad S_p=c_p u_p^2\ (p\ne E),\qquad
 C=\#\{c_p:p\ne E\},\qquad r=\dim_{\mathbb F_2}\langle c_p:p\ne E\rangle
$$
where $c_p$ is positive squarefree and the span is in $\mathbb Q^\times/\mathbb Q^{\times 2}$. We always have $r\le C\le 2^r$.

**Theorem.** Assume that for positive coprime integers $A+B=D$,
$$
                       D\le K\,\operatorname{rad}(ABD)^{101/100} .   \tag{H}
$$
Then for every $\delta>0$,
$$
 k\ll_{\delta,K}(1+C)^{2+\delta},\qquad
 r\ge(1/2-o(1))\log_2 k .
$$
In particular, the ordinary divisor sums generate a multiquadratic extension via their square roots of degree at least $k^{1/2-o(1)}$. This recovers the leading coefficient in [Kernels, (3)](Kernels.md) without the logarithmic frame hypothesis. That result retains a sharper error term. We use (H) conditionally, with the [same verification status](https://math.mit.edu/~drew/abc/) as in Kernels.

The two main issues are the quartic and quadratic rows. We treat quartics by adding the contributions at ramified primes to those at infinity on a fixed elliptic curve. An appendix gives a second proof for every fixed even exponent at least four using integer determinants. For quadratics, a norm identity forces most indices of a real quadratic unit into a small set. A unit equation and a projection count handle the other indices.

## 1. Large exponents and the length seven threshold

In an ordinary row put $n=a_p+1$, $Y=p^n=1+cw$, $c=c_p$, $w=(p-1)u_p^2$. Use $P=\log p$, $R=\log w$, $W=\log c$. As in [Kernels, Lemma 3](Kernels.md), (H) gives
$$
      R\le (3+2n/101)P+O_K(1),\qquad nP=W+R+O(1).
$$
In particular $\log p\le W+O_K(1)$ for $n\ge5$.

Suppose two distinct ordinary rows with lengths $n,n'\ge7$ have the same $c$. Use primes on symbols for the second row and arrange $R\ge R'$. As in that lemma, the identity
$$
          Y(w'/g)-Y'(w/g)=(w'-w)/g,\qquad g=\gcd(w,w'),
$$
gives a coprime triple. The largest term is at least $cww'/g$. Use $\log\operatorname{rad} w\le(P+R)/2$ and the analogous primed estimate, and bound the log of the absolute difference by $R-\log g$. Thus (H) gives, dropping a nonpositive term involving $g$,
$$
                 W\le1.515(P+P')+0.515R-0.495R'+O_K(1).
$$
The unprimed part is at most
$$
 \frac{1.515+0.515(3+2n/101)}{n-3-2n/101}\,W+O_K(1)
                           \le 0.812W+O_K(1)
$$
by monotonicity for $n\ge7$. For the primed part use $R'\ge P'-O(1)$ and so $R'\ge W/(n'-1)-O(1)$. Substituting $P'=(W+R'+O(1))/n'$ gives
$$
       1.515P'-0.495R'\le \frac{1.020}{n'-1}W+O(1)
                         \le0.170W+O(1).
$$
This bounds $W$ and then both bases. Hence there are at most $C+O_K(1)$ rows of even exponent at least six.

## 2. A uniform count for a quartic

**Lemma.** Under (H), for each positive squarefree integer $c$, the number of primes $x$ with $S_4(x)=c u^2$ is $O_K(1)$, uniformly in $c$.

**Proof.** Write $W=\log c$. By Section 1,
$$
                \tfrac14 W-O(1)\le \log x\le W+O_K(1).
$$
We may take $W$ large. Work on the fixed smooth projective curve $\mathcal E$ with equation $v^2=S_4(x)$ over $\mathbb Q(\zeta)$ for a primitive fifth root $\zeta$. The double cover of the line has four simple branch points, hence genus one. Choose the origin $O=(\zeta,0)$. Negation is the hyperelliptic involution, since fibers of $x$ are linearly equivalent to $2O$. The function $f=1/(x-\zeta)$ is even of degree two with a double pole at $O$.

Take the absolute logarithmic height $h$ and write $H_{\mathcal E}=2\widehat h$ for twice the canonical height. By the [Néron–Tate height theorem, Silverman VIII.9.3](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=264), this is a nonnegative quadratic form and
$$
                   H_{\mathcal E}(P)=h(f(P))+O(1)=h(x(P))+O(1).
$$
The constants are fixed because the curve and functions are fixed, even as the points vary over $\mathbb Q(\zeta,\sqrt c)$.

Take $M$ distinct inputs with $H\le\log x_i\le H+W/100$, where $0<H\le 2W$. Use $P_i=(x_i,\sqrt c\,u_i)$ with positive $u_i$. For $i\ne j$,
$$
 H_{\mathcal E}(P_i-P_j)\ge
  2H+\sum_{\substack{q\mid c\\x_i\equiv x_j\bmod q}}\log q -O(1).      \tag{1}
$$

Here is the local argument. At each archimedean embedding all $P_i$ approach the same point at infinity in the coordinates $1/x,v/x^2$, since the sign of the image of $\sqrt c$ is common. The local parameter $1/x$ is $O(e^{-H})$. The analytic difference map thus gives a parameter at $O$ of size $O(e^{-H})$. The double pole contributes at least $2H-O(1)$ to the log of the absolute value of $f(P_i-P_j)$.

Outside a fixed finite set of primes the curve has smooth good reduction, the group law reduces, and $f$ is a unit times the inverse square of a local parameter along the origin. For instance the change $X=1/(x-\zeta)$, $Y=v/(x-\zeta)^2$ gives a nonsingular cubic $Y^2=X^4 S_4(\zeta+1/X)$ with $O$ at infinity and $X=f$. At every place above a good $q\mid c$ with $x_i\equiv x_j\bmod q$, the two integral points reduce to the same branch point, since $v_i,v_j$ reduce to zero. Their difference therefore reduces to $O$. The ramification index over $q$ is at most two after omitting 5, so the pole contributes at least $\log q$ with $|q|_q=q^{-1}$. The local degree weights sum to one above each rational place. Omitting the fixed bad primes costs $O(1)$ and proves (1).

For each $q\mid c$ there are at most four residues $x_i\bmod q$, so at least $M^2/8-M/2$ unordered pairs agree by Cauchy–Schwarz. Summing (1) and using the quadratic form gives
$$
\begin{aligned}
 M(M-1)H+(M^2/8-M/2)W-O(M^2)
 &\le\sum_{i<j}H_{\mathcal E}(P_i-P_j)\\
 &=M\sum_i H_{\mathcal E}(P_i)-H_{\mathcal E}\left(\sum_iP_i\right)\\
 &\le M^2(H+W/100)+O(M^2).
\end{aligned}
$$
Since $H\le 2W$, this bounds $M$ absolutely for large $W$. Boundedly many intervals cover the required range. $\square$

## 3. Counting the quadratic rows without a quadratic target

Put $T=\{E\}\cup\{p\ne E:a_p\ge6\}$ and $t=|T|\ll_K 1+C$. By Section 2 there are $O_K(1+C)$ quartic rows. Repeat [Kernels, Section 2](Kernels.md) with cutoff four. Discard all nonquadratic rows, all quadratic rows with any odd entry in a column outside $T$, and all quadratic rows sending a factor to a quartic column. The middle deletion costs at most $4r$ rows since a basis of the indicated parity columns covers their support. The last costs at most four times the number of quartic rows. Thus $D$, the total discarded count, is $O_K(1+C)$.

Let $L$ count the kept rows $x$ with no quadratic target. They have $S_2(x)=cu^2$ with $c,u$ supported on $T$. We claim
$$
                     L\ll_K (1+C)t\log(2t).
$$
Indeed applying (H) to $1+(x^3-1)=x^3$ gives
$$
                 \log c+\log\operatorname{rad}u
                       \ge (300/101-2)\log x-O_K(1)
$$
since the radical of the triple is at most $x^2 c\operatorname{rad}u$. For large $x$ at least one term on the left is $\ge\frac13\log x$. The first case allows $O(1)$ values of $x$ per $c$ by [Kernels, (11)](Kernels.md). In the second case retain primes $q\mid u$ with $\log q\ge(\log x)/(6t)$. They contribute at least $1/6$ to the sum of $\log q/\log x$. For fixed $c,q$ the successive values of $\log x$ retaining $q$ start at least at $\log q$, are separated by at least $\log q$ by the same spacing bound, and end by $6t\log q$. Their total contribution is $O(\log(2t))$ by the harmonic sum. This gives the claim.

Let $J$ denote the set of kept rows with a single quadratic target $y$ which is also kept. The target receives both copies from $x$ alone. As in [Kernels, (6)](Kernels.md),
$$
                         k-|J|\le 3D+2L .
$$
The map $x\mapsto y$ on $J$ is injective. At most $k-|J|$ elements of $J$ are missing from its image. If $x>3$ belongs to this image, it divides $w^2+w+1$ for some prime $w$, so $w$ has order three modulo $x$ and $x\equiv1\bmod3$.

It remains to treat pairs
$$
 x\equiv1\bmod3,\qquad y\text{ prime},\quad y\notin T,\qquad
 S_2(x)=c(uy)^2,\qquad S_2(y)=d z^2 ,
$$
with $c,u$ supported on $T$ and $c,d$ among the $C$ squarefree parts. We show that for each fixed $c$ and every $\delta>0$ the count is $O_\delta((1+t)^{1+\delta}+C)$. The rest of the argument uses no further height hypothesis.

## 4. A uniform fact about real quadratic units

Let $F$ be real quadratic and $\eta>1$ a totally positive unit of norm one in a chosen real embedding. For a rational prime $l$, let $f_l$ be the order of $\eta$ modulo a prime ideal over $l$. This is well defined since conjugation sends $\eta$ to $\eta^{-1}$ and interchanges the prime ideals if there are two.

There exists an absolute $n_0$ such that for each integer $n>n_0$ some rational prime $l\ge 5$ has $f_l=n$.

**Proof.** The trace of $\eta$ is an integer greater than two, so $\eta\ge(3+\sqrt5)/2$. For $n>1$, reciprocity of $\Phi_n$ and the cyclotomic factorization give
$$
 \log|N_{F/\mathbb Q}(\Phi_n(\eta))|
 =\varphi(n)\log\eta+
 2\sum_{j\mid n}\mu(n/j)\log(1-\eta^{-j})
 =\varphi(n)\log\eta+O(1).
$$
The absolute convergence of $\sum_{j\ge1}|\log(1-\eta^{-j})|$ is uniform under this lower bound for $\eta$.

If $\mathfrak l\mid\Phi_n(\eta)$ is above $l$, write $n=n' l^h$ with $l\nmid n'$. In characteristic $l$ the roots of $\Phi_n$ have order $n'$. Indeed, $X^{n'}-1$ is separable, and for $h>0$ the reduction of $\Phi_{n'l^h}$ equals $\Phi_{n'}^{\varphi(l^h)}$. Thus $n'=f_l$.

Suppose $h>0$. Use the additive valuation $v=v_{\mathfrak l}$ normalized to have value group $\mathbb Z$, so $v(l)\le2$. In the Möbius formula for $v(\Phi_n(\eta))$, the only contributing indices are $n$ and $n/l$, as indices must be divisible by $f_l$. Thus
$$
 v(\Phi_n(\eta))=v(\eta^n-1)-v(\eta^{n/l}-1)=v(l)
 \tag{2}
$$
for all sufficiently large $n$, uniformly in $F,\eta$. In fact the binomial theorem gives $v(w^l-1)=v(w-1)+v(l)$ if $(l-1)v(w-1)>v(l)$, and always $v(w^l-1)\ge v(w-1)+1$ if $v(w-1)\ge1$. For $l\ge5$ the strict inequality holds immediately. For $l=2,3$, the bound $f_l\le l^2-1$ ensures $h\ge3$ when $n>72$. Two preliminary powering steps then give $v(\eta^{n/l}-1)\ge3$, as required.

If there is no prime with $f_l=n$, (2) bounds the absolute norm by $\prod_{l\mid n} l^2\le n^2$. This contradicts the lower bound for large $n$, since $\varphi(n)\ge\sqrt{n/2}$ by the prime-power formula. Primes 2 and 3 have order at most 8, finishing the proof. $\square$

## 5. Restricting the index

For a pair remaining in Section 3 put $U=uy$, $A=2x+1$ and $\alpha=A+2U\sqrt c$. Since $x\equiv1\bmod3$, we have $v_3(S_2(x))=1$. Hence $3\mid c$, $3\mid A$ and $3\nmid U$. Also $2\nmid U$ since $S_2(x)$ is odd. Now
$$
 N_{F/\mathbb Q}(\alpha)=-3,\qquad F=\mathbb Q(\sqrt c).
$$
The element $\alpha^2/3$ is integral by the divisibilities just proved, has norm one, and is totally positive. With $\eta>1$ the generator of the totally positive units of $F$ in the positive embedding, the real quadratic unit theorem gives a positive integer $m$ such that
$$
 \frac{\alpha^2}{3}=\eta^m,\qquad
 N_{F/\mathbb Q}(\eta^m+1)=2+\eta^m+\eta^{-m}=\frac{16cU^2}{3}.
 \tag{3}
$$
For fixed $c$, the index $m$ determines $x$ since $\alpha>0$ and $\alpha-3/\alpha=2A$. It determines $U$ too, and hence $y$ as its only prime divisor outside $T$.

Let
$$
 \mathcal D=\{1,\ldots,n_0\}\cup\{f_l/2:l\in T,\ 2\mid f_l\}.
$$
We can count all $m\in\mathcal D$ immediately. Suppose $m\notin\mathcal D$. Section 4 gives a prime $l\ge5$ with $f_l=2m$. It divides $N_{F/\mathbb Q}(\eta^m+1)$, and is outside $T$. Thus $l=y$ and $f_y=2m$. More generally,
$$
 b\mid m,\quad b<m,\quad m/b\text{ odd}
 \quad\Longrightarrow\quad b\in\mathcal D.
 \tag{4}
$$
Indeed for $b>n_0$ a prime of order $2b$ divides the norm in (3) because $m/b$ is odd. It cannot equal $y$, so belongs to $T$.

If $m$ has no odd prime factor it costs $O(1)$ indices. Indeed even $m$ forces $\sqrt3=\alpha/\eta^{m/2}\in F$, hence $c=3$. In this case $\eta=2+\sqrt3$ by the smallest positive solution of the norm-one equation in $\mathbb Z[\sqrt3]$. Since $\alpha/\sqrt3=2U+(A/3)\sqrt3$ has even rational coefficient, $m/2$ is odd by reduction modulo two. Thus the only powers of two to consider are 1 and 2.

Fix an integer $s_0\ge2$ with $1/(s_0-1)\le\delta$. If $m$ has at least $s_0$ distinct odd prime factors, take the full prime powers belonging to its largest $s_0$ odd primes, in order of decreasing underlying prime, as a tuple. Write $z_0$ for the residual factor including the power of two. Delete any one of these $s_0$ coordinates and multiply the remainder by $z_0$. By (4) this gives a member of $\mathcal D$. From the result one can recover $z_0$ by removing its largest $s_0-1$ odd prime factors with full multiplicities. The remaining tuple after the deletion can likewise be recovered.

Let $D_{z_0}$ count the possible deletion outputs for this residual factor, pooling all deletion positions. Then $\sum_{z_0} D_{z_0}\le|\mathcal D|$. For a fixed residual factor every coordinate deletion projects the tuple set to at most $D_{z_0}$ possibilities, so the number of tuples is at most $D_{z_0}^{s_0/(s_0-1)}$. Indeed for a uniform tuple, expand each projected entropy in coordinate order by the chain rule. Conditioning on fewer coordinates only increases entropy, so the sum of the projected entropies is at least $s_0-1$ times the full entropy. This proves the stated bound by taking logarithms. Summing gives $O_\delta((1+t)^{1+\delta})$ indices.

## 6. The remaining cyclotomic factor

We are left with $m\notin\mathcal D$ having between one and $s_0-1$ distinct odd prime factors. First remove indices for which some rational prime $l$ dividing $N_{F/\mathbb Q}(\Phi_{2m}(\eta))$ has $f_l\ne 2m$. By Section 4,
$$
                        2m=f_l l^j,\qquad j\ge1.
$$
Since $\Phi_{2m}(\eta)$ divides $\eta^m+1$, this prime belongs to $T\cup\{2,3\}$ by (3) and $f_y=2m$. For $l=2$, the order is odd and at most 3, as the residue field has size two or four. The odd part of $m$ must therefore be 3 and $m/3\in\mathcal D$. For odd $l$ with $j=1$ the prime determines $m$. For odd $l$ with $j\ge2$, we have $m/l\in\mathcal D$, and $l$ is the largest odd prime factor of $m/l$. Indeed $f_l$ divides $l-1$ at a degree-one prime or $l+1$ at an inert prime by norm one, so $f_l/2<l$. These deletions together cost $O(1+t)$ indices.

Now every prime in the norm of $\Phi_{2m}(\eta)$ has order $2m$ and must equal $y$. This prime cannot divide the norm of another cyclotomic factor of $\eta^m+1$ by its order. Since $y\notin T$, $y\ge5$ and $y\nmid cu$, its exponent in (3) is exactly two. Reciprocity and positivity therefore give
$$
                   y=\eta^{-\varphi(2m)/2}\Phi_{2m}(\eta).
$$
Let $M$ be the product of the distinct odd primes dividing $m$ and put $V_j=\eta^{j/2}+\eta^{-j/2}$. Factoring $X^m+1$ and applying Möbius inversion on the odd divisors gives
$$
            y=\prod_{a\mid M} V_{m/a}^{\mu(a)}=\frac{A_+}{A_-},     \tag{5}
$$
where $A_\pm$ are the products with $\mu(a)=\pm1$. Indeed $\sum_{a\mid M}\mu(a)m/a=\varphi(2m)$, giving precisely the normalizing power.

## 7. Recovering the second input from a cycle

Fix $c,d$. Write $\beta=2y+1+2z\sqrt d$. We have $\beta-3/\beta-2=4y$. By (5),
$$
           \beta A_- -3\beta^{-1} A_- -2 A_- -4 A_+=0.            \tag{6}
$$
Expand each $A_\pm$ as a sum of powers of $\sqrt\eta$ with integer exponents of either sign, keeping repeated monomials as separate indexed terms. The number of terms is bounded in terms of $s_0$ because $M$ has fewer than $s_0$ prime factors. The terms of (6) lie in a fixed multiplicative group for each $c,d$, of absolutely bounded rank. Indeed $\beta$ is a unit outside 3 by the norm identity in [Kernels, Lemma 2](Kernels.md), and $\sqrt\eta$ is a unit. We can work with units outside 2 and 3 in $\mathbb Q(\sqrt c,\sqrt d,\sqrt\eta)$ of degree at most eight.

Partition (6) into minimal nonempty zero subsums. Within each such block, divide by the negative of one term and move that term across. This gives a nondegenerate unit equation. By [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2), the ratio of any two terms in the same block has only $O_{s_0}(1)$ possible values for this group. This includes blocks of size two where the ratio is fixed.

Write $A_-=\sum_i v_i$. Each negative term $-2v_i$ must share its block with some positive term $\beta v_j$, since all positive terms have that form. Choose one such $j$ for each $i$. The resulting directed map on a finite nonempty set of indices has a cycle. Multiplying the corresponding ratios $2v_i/(\beta v_j)$ along the cycle gives $(2/\beta)^b$ for a bounded positive length $b$. Thus there are $O_{s_0}(1)$ possible positive $\beta$, hence as many $y$. For fixed $c$, each gives $m=f_y/2$ and therefore $x$.

## 8. Conclusion

For each fixed $c$ the counts before (6) cost $O_\delta((1+t)^{1+\delta})$ independently of $d$. Section 7 adds $O_\delta(C)$ as $d$ varies. Summing over $c$ and using Section 3 gives
$$
       k\ll_{\delta,K} 1+(1+C)t\log(2t)+C(1+t)^{1+\delta}+C^2
                          \ll_{\delta,K}(1+C)^{2+\delta}.
$$
Now use $C\le2^r$, take the limit inferior of $r/\log_2 k$ along an unbounded sequence and let $\delta$ decrease to zero. This proves the theorem. $\square$

The count applies to all rows without a fixed bound on exponents, under (H). It supplies no upper bound matching the lower bound on rank. The [finite checks](source/Repulsion-source/verify.py) cover the rational coefficients, the quadratic recurrences, the deletion count the cycle identity and the determinant coefficient in the appendix. They are independent of any claim that an odd perfect number exists.

## Appendix. A determinant proof for every fixed even exponent at least four

Assume (H), so that $D\le K\operatorname{rad}(ABD)^{101/100}$ for coprime positive integers $A+B=D$. Here $\operatorname{rad}$ denotes the product of the distinct prime divisors. We give a second proof of the quartic estimate in Section 2 that also applies to higher degrees.

**Proposition.** Fix an even integer $a\ge4$ and put $S_a(X)=1+X+\cdots+X^a$. For each positive squarefree integer $c$, there are $O_{a,K}(1)$ integers $x\ge2$ such that
$$
                         S_a(x)=c u^2,\qquad u\in\mathbb Z_{>0}.
$$
For $c$ sufficiently large in terms of $a,K$, there are at most $10a$ such integers. Composite values of $x$ are allowed.

**Proof.** Write $W=\log c$ and $H=\log x$. We first bound the range of $H$. Apply (H) to $1+(x^{a+1}-1)=x^{a+1}$. Since $x^{a+1}-1=(x-1)c u^2$ and $\operatorname{rad}x\le x$, the radical of the triple is at most
$$
                  x(x-1)c u=\frac{x(x^{a+1}-1)}{u}.
$$
Thus $\log u\le (1+(a+1)/101)H+O_K(1)$. The inequalities $x^a\le S_a(x)<2x^a$ now give
$$
 \frac{W}{a}-O_a(1)\le H
 \le\frac{101W}{99a-204}+O_{a,K}(1)
 \le\frac{101W}{48a}+O_{a,K}(1).                              \tag{A.1}
$$
Indeed $aH\le W+2\log u$ and $99a-204\ge48a$ for $a\ge4$. Bounded $W$ therefore gives bounded $x$.

### Choosing a nonzero determinant

Put $d=a/2$, $L=5a$ and $m=2L-d+2$. Suppose there are more than $2L$ distinct solutions $x$. For each take $y=\sqrt c\,u>0$. Form a row by evaluating the following $m$ functions at $(x,y)$.
$$
             1,x,\ldots,x^L,\qquad y,xy,\ldots,x^{L-d}y .
$$
The resulting matrix has column rank $m$. Otherwise there are real polynomials $A,B$, not both zero, with $\deg A\le L$, $\deg B\le L-d$, such that $A(x)+B(x)y=0$ on every row. The polynomial $A^2-S_a B^2$ has degree at most $2L$ and is nonzero. Indeed $S_a$ has simple roots, so if $B\ne0$ the order of $S_a B^2$ at any root of $S_a$ is odd. This polynomial cannot vanish at more than $2L$ distinct inputs.

Choose $m$ rows giving a nonzero determinant $\Delta$, and write $x_i,y_i,u_i,H_i$ for their data.

### The archimedean upper bound

Put $t_i=1/x_i$. After dividing row $i$ by $x_i^L$, the columns are evaluations of fixed functions on $[0,1/2]$ of the forms
$$
              t^{L-j}\quad(0\le j\le L),\qquad
              t^{L-d-j}\sqrt{S_a(t)}\quad(0\le j\le L-d).
$$
Here $y_i=x_i^d\sqrt{S_a(t_i)}$ by reciprocity and the positive choice of $y_i$. All these functions have bounded derivatives through order $m-1$ on that interval, with bounds depending only on $a$.

The absolute value of the divided determinant is at most $O_a(1)\prod_{i<j}|t_i-t_j|$. To see this, in each column with function $f$ replace its $i$th entry by the divided difference $f[t_1,\ldots,t_i]$. This is a triangular row transformation with diagonal entries $1/\prod_{j<i}(t_i-t_j)$, by the leading coefficient in Lagrange interpolation. Each new entry has magnitude at most $\sup|f^{(i-1)}|/(i-1)!$ by repeated Rolle's theorem applied to $f$ minus the interpolating polynomial. The transformed determinant is therefore bounded in terms of $a$ alone.

Since $|t_i-t_j|\le \exp(-\min(H_i,H_j))$, we get
$$
 \begin{aligned}
 \log|\Delta|
 &\le L\sum_i H_i-\sum_{i<j}\min(H_i,H_j)+O_a(1)\\
 &=\frac{d-1}{2}\sum_i H_i+\frac12\sum_{i<j}|H_i-H_j|+O_a(1).
 \end{aligned}
$$
The sum of pairwise distances is at most $m^2/4$ times the range. Indeed after sorting the $H_i$, each consecutive gap occurs $j(m-j)$ times for some $1\le j<m$. By (A.1) the range is at most $53W/(48a)+O_{a,K}(1)$. Using $(d-1)/2\le a/4$ gives
$$
         \log|\Delta|\le
         \left(\frac{101m}{192}+\frac{53m^2}{384a}\right)W
                       +O_{a,K}(1).                              \tag{A.2}
$$

### Divisibility at the primes of $c$

Factor $\sqrt c$ from each of the $L-d+1$ columns involving $y$. The remaining determinant $\Delta_0$ is a nonzero integer, with $u_i$ in place of $y_i$. In particular $|\Delta|\ge|\Delta_0|$.

Fix a prime $q\mid c$. Group the rows by $x_i\bmod q$. There are at most $a$ groups because every residue is a root of the monic polynomial $S_a$ modulo $q$. Consider a group of size $s$ with common residue represented by the integer $b$. For every choice of $s$ columns, the resulting minor on these rows is divisible by
$$
                  q^{\,\sum_{j=0}^{s-1}\lfloor j/2\rfloor}.
$$
Indeed the binomial theorem expands each chosen column as an integral linear combination of the columns
$$
               (x_i-b)^j,\qquad u_i(x_i-b)^j
$$
on the group, with $j$ in the respective original degree ranges. By multilinearity we may discard terms with any repeated column. There are at most two available columns at each exponent $j$, and each contributes a factor $q^j$. This proves the divisibility, including when $S_a$ has repeated roots modulo $q$.

Expanding $\Delta_0$ by the groups of rows expresses it as a signed sum of products of these minors, one per group. Since $\sum_{j=0}^{s-1}\lfloor j/2\rfloor\ge s(s-2)/4$, the group sizes $s_b$ give
$$
       v_q(\Delta_0)\ge \frac14\sum_b s_b^2-\frac m2
                        \ge \frac{m^2}{4a}-\frac m2
$$
by Cauchy–Schwarz. Summing over $q\mid c$ and using squarefreeness yields
$$
      \log|\Delta|\ge\log|\Delta_0|
                      \ge\left(\frac{m^2}{4a}-\frac m2\right)W.   \tag{A.3}
$$

The coefficient of $W$ in (A.3) exceeds that in (A.2) by
$$
       m\left(\frac{43m}{384a}-\frac{197}{192}\right)
                        \ge\frac{29m}{768}>0,
$$
since $m=19a/2+2$. Thus more than $2L=10a$ solutions force $W$ to be bounded in terms of $a,K$. Applying (A.1) in that bounded range proves the uniform count. $\square$

For $a=4$ this supplies the bound used in Section 3. The dependence on $a$ in the proof leaves the separate argument in Section 1 necessary for the count across unbounded exponents.
