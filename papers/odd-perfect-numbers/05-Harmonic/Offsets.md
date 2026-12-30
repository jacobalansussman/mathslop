# Squarefree orders for the other suppliers of a large prime

**Jacob Sussman** · AI-assisted proof draft for review

A second supplier to a large prime gives a polynomial with a prescribed value at roots of unity. We show that certain powers in that value would prevent the polynomial from receiving the prime contributions it needs in turn. The number of distinct prime factors of the multiplicative order is unrestricted. The argument treats both irreducible and split cyclotomic polynomials.

## 1. Conditional result

Let $N>1$ be odd with $4\nmid\sigma(N)$. Write $D_N=N/\gcd(N,\sigma(N))$, $a_p=v_p(N)$, $n_p=a_p+1$, and say that $p\mid N$ supplies $q$ if $q\mid\sigma(p^{a_p})$. All row and column labels are primes. There is at most one label $E$ with odd exponent, called Euler when present. Then $E\equiv a_E\equiv1\bmod4$.

We assume the rational frame inequality [(F)](Jets.md#2-the-exact-height-input) and the chain and integral-element inputs listed in [OrderTransfer, Section 2](OrderTransfer.md#2-how-the-polynomial-identities-arise). We rely also on the arguments of that draft. We have not verified a proof of the [external frame input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). The local arguments below use ideas from [TwoOrders](TwoOrders.md). No formal verification or priority claim is intended.

**Theorem.** For each $\epsilon>0$ there exist $K,\delta>0$ and $N_0$ with the following property. Suppose $N>N_0$, $D_N<N^\delta$ and $q\mid N$ with $q\ge N^\epsilon$. Suppose $r$ supplies $q$ with $n=n_r>K$.

* If $q$ is the largest prime of $N$, **every other supplier $x$ of $q$ has squarefree multiplicative order modulo $q$**.
* More generally, if a second supplier $x<q$ has nonsquarefree order, it is ordinary ($x\ne E$ when $E$ exists), $a_x\ge8$, and $E$ exists with $2x^{a_x}\mid E+1$. For any fixed $\eta>0$ we can choose the constants so that also $x>(1-\eta)q$ in this case.

In particular this gives a squarefree-order restriction for $x<q$ without maximality for odd squares and for a growing Euler row. We make no assertion about the order of $r$ itself being squarefree. The theorem does not exclude orders with many distinct primes or imply a bound on the number of prime factors of $N$.

## 2. The polynomial form

Fix $\eta>0$ and suppose there is a sequence of violations with $K\to\infty$, $\delta\to0$, $N_0\to\infty$. Work on a nonprincipal ultrafilter with scale $H=\log N$. We summarize the consequences of [OrderTransfer, Sections 2–4](OrderTransfer.md#2-how-the-polynomial-identities-arise) that are used here.

* Put $Y=r^n=U^g$, $U=r^uT^h=r^{n/g}$ with fixed $g,h>0$, $u\ge0$, $(u,h)=1$, $T$ a power of $r$, $\log T\asymp H$ and $\log r=o(H)$. We have $g\mid n$ and $e=\operatorname{ord}_q U\mid g$. Every second supplier $x$ is a large label with $\log x\asymp H$, fixed $n_x$ and polynomial $X(T)$ of negligible coefficient heights on the log scale. Its order $d_x=\operatorname{ord}_q x$ divides both $2e$ and $n_x$. Thus $v_2(d_x)\le1$.
* The only possible growing supplier of $x$ is $r$, requiring $X\mid Y-1$. Each other supplier $y$ has $\log y\asymp H$ and fixed $n_y$. Its polynomial $P$ at a root $\theta$ of $X$ takes a value of order $\operatorname{ord}_x y>1$ dividing $n_y$. These claims use the comparison of two generations of paths, which does not require $q$ largest. The column at $x$ fills exactly to $a_x$.
* We specialize the identities to rational coefficients on a common set in the filter. A label polynomial taking a large prime value is irreducible there. All degrees used are fixed. If $B$ is the irreducible factor of $\Phi_e(U)$ with actual value divisible by $q$, then $X$ modulo $B$ is a signed power of $U$ of order $d_x$ at a root of $B$. We take the integral factors with positive leading coefficient described below.

Write the odd part of $e$ as $mD$ with $m$ odd squarefree and $D$ supported on its primes. We may assume $D>1$ since we are considering $d_x$ nonsquarefree. There are two forms for $B$. In each, write $B=A(W^D)$.

**Unsplit.** Take $W=U$ or $-U$ for odd or even $e$, respectively, and $A(z)=\Phi_m(z)$. Here $B=\Phi_e(U)$, used whenever irreducible. The value of $X$ at a root is $\sigma W^l$ for some $\sigma=\pm1$ and $0\le l<mD$.

**Split.** The only remaining case requires $e$ odd, $h$ even, $u$ odd, $r\mid m$ and $r\equiv1\bmod4$. Set $W=\sqrt r\,r^{(u-1)/2}T^{h/2}$, so $U=W^2$. For a primitive $m$-th root $\xi$, let $A(z)$ be one of the two monic polynomials with roots
$$
              \rho\,\chi(k)\xi^k,\qquad k\in(\mathbb Z/m\mathbb Z)^\times ,
              \qquad \rho=\pm1 ,
$$
with the same sign throughout, and $\chi$ the quadratic character modulo $r$. In this case $X$ at a root is $\sigma W^{2l}$ for $0\le l<mD$.

The split polynomials satisfy
$$
                 A(0)=1,\qquad A(z)A(-z)=\Phi_m(z^2).
$$
Indeed inverse pairs occur since $\chi(-1)=1$. The even coefficients are integers and the odd ones are in $\sqrt r\,\mathbb Z$, by the Galois action and the [quadratic Gauss sum](https://people.reed.edu/~jerry/361/lectures/kummer.pdf#page=2), as in [OrderTransfer, Section 6](OrderTransfer.md#6-one-odd-prime-in-the-order-split-case). Thus the two $A(W^D)$ are integral factors, irreducible since a root generates a field containing $\zeta_e$ via $U$ and has relative degree at least $h/2$ by the radical argument in Section 3 there. This accounts for the full degree $h\varphi(e)/2$ of each.

**The offset.** Divide $l$ in the unsplit case or $2l$ in the split case by $D$, obtaining quotient $k$ and remainder $j$. Since the odd part of $d_x$ is $mD/\gcd(l,mD)$, nonsquarefreeness gives $j>0$ and $a_x\ge8$. The signed remainder modulo $B$ is
$$
      R=\sigma W^j C(W^D),\qquad C(z)=\operatorname{rem}(z^k,A(z)).
$$
It has integral values. In the split case the coefficient of $z^t$ in $C$ is integral when $k-t$ is even and in $\sqrt r\,\mathbb Z$ otherwise, by monic division. Use $k+j$ even. Thus $R$ is divisible at the actual point by a power of $r$ tending to infinity, in either form, so $x$ cannot equal that value.

Now $x<q\le B(T)$ and the rule of OrderTransfer, Section 4, imply
$$
        X=B/Q+R,\quad Q=B(T)/q\text{ a positive odd integer},
        \qquad \log Q=o(H),\qquad x/q\to1.                              \tag{1}
$$
Indeed the degree bound gives $X=R+c_0B$, and $c_0\ne0$ forces $\log Q=o(H)$ by size. The number $c_0Q$ has negligible height and denominator dividing $q$, hence is integral. The inequalities $0<x<q$ and $R(T)=o(q)$ then force $c_0Q=1$. The oddness of $\Phi_e(U)$ follows from $m>1$ and $U$ odd.

Write $c=\gcd(j,D)$, $d=D/c\ge3$, $i=j/c$, $0<i<d$, $(i,d)=1$. Set $\lambda=1$ in the unsplit case and $\lambda=\sqrt r$ in the split case. Then $v=W^c/\lambda=\kappa T^b$ for an odd integer $\kappa$ equal to a signed power of $r$ (allow exponent zero) and $b=hc$ or $hc/2$, respectively. We have
$$
      QX=F(v),\qquad F(v)=f(\lambda v),\qquad
      f(z)=A(z^d)+\sigma Qz^i C(z^d).                                  \tag{2}
$$
Here $F$ is integral by parity, has constant one, degree $d\varphi(m)$ and odd leading coefficient. It is irreducible by irreducibility of $X$. For any root $\theta$ of $X$ put $\alpha=\kappa\theta^b$ and $K=\mathbb Q(\alpha)$. Then $[K(\theta):K]=b$ by degrees.

We shall show that $K$ contains neither a primitive fourth root of unity nor any nontrivial root of unity of odd order, and then exclude odd orders in $K(\theta)$.

## 3. Roots of unity in the first field

**A congruence at the actual prime.** If $p$ divides both $Q$ and $m$, then $q\equiv1\bmod p$ since $m\mid e\mid q-1$. The remainder $R(T)$ is nonzero modulo $p$. Indeed it agrees with a signed power of $W$ modulo $B$, and $p$ cannot divide $U$ since $p\mid B(T)\mid\Phi_e(U)$ and $\Phi_e(0)=1$. For the split case the division can be reduced in the ring of integers adjoining $\sqrt r$ at a prime above $p$. Thus
$$
                     x=q+R(T)\not\equiv1\pmod p.                      \tag{3}
$$
On the other hand $F$ has a simple root modulo $x$ at the actual integer $v$, by (2). Indeed the nonzero discriminant and the leading coefficient have log absolute value $o(H)$ since the degree is fixed and the coefficients have negligible height. Hence $K$ embeds in $\mathbb Q_x$ by Hensel lifting. A primitive $p$-th root there would reduce to an element of order $p$ modulo $x$ as $x>p$. This contradicts (3).

**All remaining primes.** Let $p\nmid\gcd(Q,m)$. We use reduction over an algebraic closure of the residue field. For the split case at $p=r$ first work over $\mathbb Q_r(\sqrt r)$ in the variable $z$, before dividing a lifted root by $\lambda$. At other primes $\lambda$ lies in an unramified extension, since $r\equiv1\bmod4$ in the split case. The reductions of $A$ and $C$ are coprime at every prime by the definition of $C$ and $A(0)=1$.

The multiplicities of roots of $A$ on reduction are one outside $m$ and between 1 and $p-1$ at $p\mid m$. Indeed $\Phi_m(z)\equiv\Phi_{m/p}(z)^{p-1}\bmod p$ at $p\mid m$. At odd primes the split factors divide $\Phi_m(z^2)$, and at 2 both reduce to $\Phi_m(z)$ by Frobenius. At the split base $p=r$ the two factors coincide modulo $\sqrt r$, so every root has multiplicity exactly $(r-1)/2$. In particular every multiplicity is prime to the residue characteristic.

For $p\mid Q$ we have $p\nmid m$, so $f$ reduces to a separable polynomial. For $p\mid d$ we have $p\nmid Q$, and the derivative reduces to $\sigma Q i z^{i-1}C(z^d)$, coprime to $f$. Otherwise, as in [TwoOrders, Section 3](TwoOrders.md#3-a-nonzero-offset), the algebra modulo $f,f'$ is generated by $y=z^d$ since $z^i=-A(y)/(\sigma Q C(y))$ and $(i,d)=1$. Inverses of units are polynomials in the units by finite dimensionality. In this algebra
$$
             d y(A'C-AC')-iAC=0.                                      \tag{4}
$$
The polynomial on the left has degree at most $2\varphi(m)-1$ and is nonzero. At each root of $A$ of multiplicity $t$ its vanishing order is exactly $t-1$. Because $A(y)$ is a unit, these factors can be cancelled after extending scalars to the algebraic closure of the residue field, which preserves the dimension of the quotient. Putting $n_0=\varphi(m)$ and writing $s$ for the number of distinct roots of $A$ on reduction gives
$$
                   \deg\gcd(f,f')\le n_0+s-1 .                         \tag{5}
$$

This is below two thirds of $\deg f=d n_0$. Thus there is a root of multiplicity at most two. At 2 there is a simple root since a double root in characteristic two contributes at least two to the gcd. At 3 there is a simple root because either $d=3$ and the reduction is separable, or $d\ge5$ and (5) is below half of $\deg f$. At the split base $p=r$ there is also a simple root, since $s\le n_0/2$.

Lifting a linear or quadratic factor corresponding to such a root after unramified residue extension gives a place of $K$ of ramification index at most two by Hensel factorization. At the split base we used a quadratic extension first but then a simple root. The place obtained at 2 or 3 is unramified. Therefore $K$ cannot contain a primitive $p$-th root for these odd $p$, by total ramification of index $p-1$ in the prime cyclotomic field, and cannot contain a primitive fourth root by ramification at 2. Together with (3), this proves that $K$ has only the roots of unity $\pm1$.

## 4. A congruence that rules out odd-order roots after lifting

Suppose $K(\theta)$ contains a root of unity of odd prime order. We first show one of $\alpha$ and $-\alpha$ must be square modulo 4 in the product of the integer rings of $K$ above 2. The argument extends [TwoOrders, Section 5](TwoOrders.md#5-zero-offset-and-even-order) without needing a real embedding of $K$.

Let $\mathcal C$ be the union of cyclotomic fields. Since $\theta^b=\alpha/\kappa\in K$, $K\mathcal C(\theta)$ over $K\mathcal C$ is Galois with group of order $w\mid b$ acting by multiplication by $w$-th roots of unity. Put $\beta=\theta^w$, $s=b/w$. Then
$$
         L=K(\theta)\cap K\mathcal C=K(\beta),\qquad [L:K]=s.
$$
Indeed $\beta\in K\mathcal C$, and independence of $1,\ldots,\theta^{w-1}$ over $K\mathcal C$ gives the intersection by grouping powers. The degrees follow from $[K(\theta):K]=b$. As $L/K$ is abelian and $K$ contains no root of odd prime order, $s$ is a power of two. Otherwise for an odd prime $p\mid s$, the degree $p$ extension generated by $\beta^{s/p}$ over $K$ would be Galois and hence contain a primitive $p$-th root. The degree of this root of unity over $K$ would divide both $p$ and $p-1$, a contradiction. We have $s>1$ by the assumed odd-order root.

Put $a=\alpha/\kappa$. Both $\alpha$ and $a$ are units above 2 since $F$ has odd leading and constant coefficients.

* If $s=2$, $K(\sqrt a)=L$ is generated by the assumed odd-order root, so is unramified above 2. In every nonsplit completion choose an integral element $c_0$ upstairs of trace one by lifting from the residue field and dividing by a unit. Then $\operatorname{Tr}(c_0\sqrt a)$ differs from $\sqrt a$ by an element divisible by 2 upstairs, and its square is congruent to $a$ modulo 4. The congruence descends since the two elements being compared are downstairs. At split places $a$ is already square.
* If $4\mid s$, take $z=\beta^{s/4}$. Then $K(z)/K$ is abelian of degree four with $z^4=a$. The automorphism sending $z$ to $-z$ fixes $\sqrt{-1}$ by commuting with one sending $z$ to $\sqrt{-1}\,z$. Its fixed field is both $K(z^2)$ and $K(\sqrt{-1})$ since $\sqrt{-1}\notin K$. Hence $-a$ is square in $K$.

Since $\kappa$ is odd, it is congruent to a fixed sign modulo 4. Thus $\eta\alpha$ is square modulo 4 for a single sign $\eta$ at all places over 2.

Let $G$ be $F$ divided by its leading coefficient, monic over $\mathbb Z_2$ of even degree. For an element whose square is $\eta\alpha$ modulo 4 let $J$ be the characteristic polynomial of its multiplication on the product of the local integer rings over $\mathbb Z_2$. Taking determinants gives
$$
                    G(\eta z^2)\equiv J(z)J(-z)\pmod4 .
$$
Modulo 2 this implies $G\equiv J$ by Frobenius. Replacing $J$ by $G$ in the product preserves the congruence modulo 4 by expanding the two cross terms. Thus
$$
                    G(\eta z^2)\equiv G(z)G(-z)\pmod4 .                 \tag{6}
$$

**Separating the powers.** Equation (2) gives $G(z)=P(z^d)+z^i S(z^d)$ for $P,S\in\mathbb Z_2[z]$. Modulo 2, $P=\Phi_m$ is nonconstant and squarefree, and $S$ is coprime to $P$ as the reduction of $C$ up to units, with $\lambda$ reducing to 1. Since $d$ is odd and greater than one with $(i,d)=1$, the three classes $0,i,2i$ modulo $d$ are distinct. The left side of (6) uses only the first and last classes. The middle class of the right side therefore requires
$$
                P(-y) S(y)+(-1)^i P(y) S(-y)\equiv0\pmod4 .
$$
For the coefficient of $y^j$ with $j\equiv i\bmod 2$, each contributing product of coefficients is multiplied by $2$ or $-2$. Thus the reduction of $PS$ has zero coefficients in all those degrees. A polynomial in characteristic two supported in just one parity of degrees has all its nonzero roots of even multiplicity, being a square or the variable times a square. This contradicts the simple nonzero roots contributed by $P$. No root of unity of odd prime order lies in $K(\theta)$.

## 5. The second column

If $X\mid Y-1$ then at $\theta$, $W$ is a root of unity. This would make $\lambda^2\alpha^2$ a root of unity in $K$, hence $\pm1$ by Section 3, impossible since $[K:\mathbb Q]=d\varphi(m)>2$ and $\lambda^2$ is rational. Every supplier of $x$ therefore has fixed length and its order at $x$ must be two by Section 4. Only the Euler prime $E$ can do this, so $x$ is ordinary and $E$ supplies all $a_x$ copies. Since $x>n_E$ and $E\equiv-1\bmod x$, the identity
$$
 \sigma(E^{a_E})=(E+1)(1+E^2+\cdots+E^{a_E-1})
$$
gives $x^{a_x}\mid E+1$. The parenthesis is $n_E/2$ modulo $x$. Thus $2x^{a_x}\mid E+1$ by oddness. With (1) and $a_x\ge8$ this proves the general alternative and contradicts maximality when $q$ is largest. The assumed sequence of violations cannot exist. $\square$

For a largest target, the common coordinate in OrderTransfer now puts every additional supplier in the subgroup generated by $-1$ and $U^D$ modulo $q$. In the polynomial construction only $j=0$ remains. The auxiliary order $e$ can still be divisible by high prime powers. The new restriction applies to the orders of the additional suppliers.

**Corollary.** For a largest target with a second supplier, writing $m$ for the odd squarefree radical above, the upper bound of OrderTransfer sharpens to
$$
                    a_q\le m-\varphi(m)/2+2 ,
$$
and to $m-\varphi(m)+2$ in the unsplit case. Indeed $l=DL$ for $0\le L<m$. In the unsplit case $L<\varphi(m)$ would make the remainder just the signed power, an odd integer that cannot equal the large prime $x$ or its even difference from $q$. In the split case the same holds for $2L<\varphi(m)$. The admissible exponents give at most one ordinary prime less than $q$ each, since an ordinary supplier has odd order and that fixes the sign once the exponent is fixed. Count the growing row and at most one additional Euler supplier, and use multiplicity one for all suppliers as in OrderTransfer.

## 6. Checks

The [companion checker](source/Offsets-source/verify.mjs) runs with `node verify.mjs` and uses no dependencies. The V8 run tested 944 signs in (6), 2,714 local degree bounds including 208 tests at the split base 5, and 192 residue examples for (3). The split tests construct both factors using integer arithmetic in $\mathbb Z[\sqrt5]$. When adjoining a prime $p$ to the conductor they substitute $z^p$ in the old factor and divide by the old factor with sign multiplied by $\chi(p)$, as follows directly from the signed root sets. The finite tests check selected polynomial and congruence calculations. They do not establish the height input, the passage to path polynomials or the uniform result.

The theorem still permits all additional suppliers to have squarefree order, as well as large targets supplied entirely by bounded rows. It leaves the case of no prime as large as a fixed power of $N$ untouched.
