# Removing a large prime factor from the conductor tests

**Jacob Sussman** · AI-assisted proof draft for review

The two tests of [Conductor](Conductor.md) concern integer polynomials indexed by an odd squarefree integer $m$. There is a recursion when one prime factor of $m$ is sufficiently large compared with the others together. In particular a finite list of exclusions gives infinitely many exclusions with an unbounded number of distinct prime factors. The polynomial argument uses no conjecture on heights. Its application to odd perfect numbers remains conditional.

## 1. Polynomial statement

Let $m$ be odd and squarefree with at least two prime factors, $A=\Phi_m$, $T=\varphi(m)$. For $T<k<m$ put
$$
                       R=z^k\bmod A,\qquad \deg R<T.
$$
Use one of the following monic polynomials $f$.

* **Unshifted.** Require $R(0)\ne0$, $R(1)$ odd and $c=\operatorname{lc}(R)=\pm1$. Take $f=cR$.
* **Shifted.** Require $R(1)$ even. Take $f=A+\lambda R$ with an odd integer $\lambda$.

Call $m$ admissible if some such polynomial passes one of the following tests, where $l=\deg f$.

1. At an odd prime $p$, $f$ is $z^v$ times a $(p-1)$-st power over $\mathbb F_p$ for some $v\ge0$. In the shifted case require $p\nmid\lambda$.
2. For some $\eta=\pm1$,
$$
                   \eta^l f(\eta z^2)\equiv(-1)^l f(z)f(-z)\pmod4.       \tag{1}
$$

Test 1 deliberately ignores the multiplicity at zero. This weakens the necessary power test in Conductor so that the induction need only track nonzero roots. Equivalently, the reversed polynomial $z^l f(1/z)$ must be a $(p-1)$-st power, with no requirement that $p-1\mid l$. Test 2 is unchanged. The parameter $\lambda$ in each test is free apart from the indicated restrictions. A pass does not establish a prime-value or divisibility assertion.

**Theorem 1.** Let $n>1$ be odd and squarefree, $t=\varphi(n)$ and $P$ prime with $P\nmid n$. If
$$
                              P>200t,                                \tag{2}
$$
then admissibility of $m=nP$ requires that $n$ be composite and admissible. The same test passes at $n$, with the same odd prime or the same sign.

The constant is chosen for the degree bounds in the proof. It is not meant to estimate the smallest sufficient threshold.

**Consequence.** Start from any odd prime, or any odd squarefree integer already excluded by the tests. Append any finite number of prime factors, satisfying (2) at each step. Every resulting composite fails both tests. Section 7 checks the starting values for this enlarged test.

## 2. The two forms of the remainder

Write $B=\Phi_n$, $Y=z^P$, so that $A=B(Y)/B(z)$ and $T=(P-1)t$. The polynomial $B$ is reciprocal of even degree $t$, with constant one and linear coefficient $-\mu(n)=\pm1$ by the cyclotomic product formula. Put $C_s(y)=y^s\bmod B(y)$. Write
$$
                    f=\delta A+\lambda R
$$
where $\delta=1$ in the shifted case and $\delta=0,\ \lambda=c$ otherwise.

**Interior.** For $k=sP+j$ with $0\le j<P-t$, we have $t\le s<n$ and
$$
                           R=z^j C_s(Y).                               \tag{3}
$$
Indeed the displayed polynomial has degree below $T$ and the correct residue. In the unshifted case $j=0$ by the constant term requirement. We can immediately descend to $n$ with $f_0=\lambda C_s$ in that case. The same coefficient and parity conditions hold, and $s=t$ is impossible since $C_t(1)=1-B(1)$ is even ($B(1)$ is one or an odd prime). Thus $n$ is composite. The nonzero root multiplicities of $f_0$ persist under substitution of $z^P$, except in characteristic $P$ where they are multiplied by $P$, coprime to $P-1$. Thus test 1 descends by monicity and unique factorization. Congruence (1) descends by substitution since $P$ is odd. In all remaining interior cases $\delta=1$ and
$$
                 B(z) f(z)=B(Y)+\lambda z^j B(z) C_s(Y).                 \tag{4}
$$

**Near a multiple of $P$.** The rest are $k=sP-u$ with $1\le u\le t$ and $t\le s\le n$. Write $C=C_s$, $c_0=C(0)$ and $B_{<u}$ for the terms of $B$ of degree less than $u$. We have
$$
 z^uR=C(Y)-c_0 B_{<u}(z)A(z).
$$
Indeed $A(z)B(z)=B(Y)\equiv1\bmod z^u$, so the division by $z^u$ is exact. The degree and residue give the assertion. In particular
$$
 \begin{aligned}
 z^u B(z)f(z)&=D(z) B(Y)+\lambda B(z) C(Y),\\
 D(X)&=\delta X^u-\lambda c_0 B_{<u}(X).
 \end{aligned}                                                         \tag{5}
$$
In the unshifted case $c_0=\pm1$. If zero, $R$ has zero constant term, and otherwise the leading term of the right side of the remainder formula comes from $c_0 B_{<u} A$, since $\deg C(Y)\le(t-1)P<T$. Use $|\operatorname{lc}(R)|=1$.

## 3. The exceptional proportional case

Work modulo $p$ in test 1, and first modulo 2 in test 2. In (5) the polynomial $D$ is nonzero, by its leading term in the shifted case and by its constant term otherwise. It is proportional to $B$ only if
$$
                 \delta=1,\quad u=t,\quad L=1+\lambda c_0=0
$$
in the relevant field. Then $s>t$ since $k>T$. For prime $n$ the only possibility is $s=n$, with $C=1$ and $R(1)=2-n$ odd, impossible. For composite $n$, $B(1)=1$, so $R(1)=C(1)$ is even and $s=n$ is again impossible. Hence $t<s<n$.

Set $f_0=B+\lambda C$ and $J=\lambda(C-c_0 B)$. Over the integers
$$
                z^t f(z)=J(Y)+L z^t B(Y)/B(z),\qquad J=f_0-LB.
$$
If $L=0$ modulo $p$, test 1 descends to $f_0$ by the nonzero root argument of Section 2. This explains the allowance for $v$ in test 1.

In test 2, $L$ is even. Multiplication of $f$ by $z^t$ preserves (1) with the same signs since $t$ and $T$ are even. On multiplying the expressions for $z^t f(z)$ at $z$ and $-z$, the terms linear in $L$ cancel modulo 4, since their factors agree modulo 2, and the quadratic term vanishes. Thus
$$
 \big[J(\eta Y^2)-J(Y)J(-Y)\big]B(\eta X^2)
       + L X^{2t} B(\eta Y^2)\equiv0\pmod4
$$
at $X=z$, $Y=z^P$, after clearing the monic denominators (which can be cancelled). This is a polynomial identity in $X,Y$ since the $X$-degree is below $P$. The constant term in $X$ kills the bracket, then the leading term of $B(\eta Y^2)$ gives $4\mid L$. Consequently $J\equiv f_0\bmod4$, proving descent with the same sign.

## 4. The sign test

For $F=z^v B(z) f(z)$ with $v\ge0$, equation (1) gives, for a sign $\epsilon$,
$$
 F(z) F(-z) B(\eta z^2)
        \equiv\epsilon F(\eta z^2) B(z) B(-z)\pmod4.                     \tag{6}
$$
First take (4) with $5t<j<P-5t$, $v=0$. In (6) the terms with exponents lying in $j+[0,3t]$ modulo $P$ come only from the mixed product on the left. The other terms lie in $[0,2t]$ or $2j+[0,4t]$ modulo $P$. Cancelling $\lambda z^j B(\eta z^2)$ from the vanishing mixed product and separating $X=z$ and $Y=z^P$ gives
$$
 B(X) C_s(Y) B(-Y)+(-1)^j B(-X) C_s(-Y)B(Y)\equiv0\pmod4 .
$$
The constant and linear terms in $X$ force $2C_s(Y)B(-Y)=0$ modulo 4. This is impossible, as $C_s$ is coprime to $B$ over every field by reduction of $y^s$.

In the remaining cases write
$$
  z^v B(z) f(z)=F(z,z^P),\qquad
  F(X,Y)=D(X) B(Y)+\lambda E(X) C(Y).                                   \tag{7}
$$

| Case | $v$ | $D$ | $E$ | $C$ |
|---|---:|---|---|---|
| (4) with $0\le j\le5t$ | $0$ | $1$ | $X^j B$ | $C_s$ |
| (4) with $u=P-j\le5t$ | $u$ | $X^u$ | $B$ | $Y C_s$ |
| (5) | $u$ | as in (5) | $B$ | $C_s$ |

Here $\deg_X F\le6t$. Equation (6) is an identity in $X,Y$ modulo 4 because the $X$-degrees are at most $14t<P$, with $-z$ acting by $(-X,-Y)$ and $\eta z^2$ by $(\eta X^2,\eta Y^2)$. The right side uses only even powers of both variables. Thus the odd-odd part of $F(X,Y) F(-X,-Y)$ vanishes modulo 4, since $B(\eta X^2)$ is even in $X$ and monic.

Write $F=F_{00}+X F_{10}+Y F_{01}+XY F_{11}$ with the four coefficients in $X^2,Y^2$. The odd-odd part is $2XY\det(F_{ij})$. Modulo 2 this forces the matrix to have determinant zero. But (7) writes the matrix as a product, whose determinant is $\lambda$ times the product of the two determinants of the even and odd coefficient vectors of $(D,E)$ and $(B,C)$. Neither determinant vanishes. Indeed, a zero determinant would make the corresponding quotient a rational function in the square of the variable. Over $\overline{\mathbb F}_2$, $C/B$ has simple poles because $B$ is squarefree and coprime to $C$. The quotient $D/E$ has a simple pole at some root of $B$ since $B$ does not divide $D$, after excluding Section 3. This finishes test 2.

## 5. Multiple roots after substitution

For test 1 let $K=\overline{\mathbb F}_p$. We use the following degree estimate. Suppose $F(X,W)$ over $K$ has degrees at most $a,b$ respectively, $F(X,0)\ne0$ as a polynomial, and
$$
                         F(z,z^M)=z^v B(z) f(z)
$$
where $v\ge0$ and every nonzero root of $f$ is multiple. Put $\mathcal D=X\partial_X+M W\partial_W$. Suppose $M>a$. If an irreducible factor $G$ of $F$ of $W$-degree $d>0$ and $X$-degree $e$ does not divide $\mathcal D F$, then
$$
                              M d\le e+2t+2(ad+be).                             \tag{8}
$$

Indeed the resultant $R_0(X)=\operatorname{Res}_W(G,\mathcal D F)$ is nonzero, has degree at most $ad+be$ by the resultant determinant, and is a polynomial combination of its two arguments. At a nonzero root of $G(z,z^M)$ of multiplicity $h$, let the multiplicity for $F(z,z^M)$ be $d'\ge h$. If $d'\ge2$ then $(\mathcal D F)(z,z^M)$ has multiplicity at least $d'-1$ by differentiation, so $R_0$ has multiplicity at least $\min(h,d'-1)\ge h/2$. Otherwise $h=d'=1$ and the root belongs to $B$. But $G(z,z^M)$ has degree at least $Md$ and order at zero at most $e$, by separation of the powers of $W$ and $G(X,0)\ne0$. Counting nonzero roots with multiplicity gives (8).

**The cases near the endpoints.** Use (7), now allowing $j$ or $P-j$ up to $P/9$ in the first two rows. The degrees are at most $a=\lfloor P/9\rfloor+t$, $b=t$ and $M=P>a$. Outside Section 3 the quotient $D/E$ is nonconstant over $K$. Also $C/B$ is separable, since the multiplicities at the roots of $B$ are 1 when $p\nmid n$ and $p-1$ otherwise, and $C$ is coprime to $B$. Thus $F$ is squarefree as a polynomial in $Y$ over $K(X)$. Indeed a multiple root would be a critical point of $C/B$, constant over $K$, with value the transcendental function $-D/(\lambda E)$. The polynomial has positive $Y$-degree and $F(X,0)\ne0$ by nonproportionality.

If the required factor did not exist, $F$ would divide $\mathcal D F$ in $K(X)[Y]$, so $\mathcal D F$ would be a scalar multiple of $F$ over $K(X)$. When $p=P$ this forces $(D/E)'=0$, impossible since $D/E$ is nonconstant of degree less than $P$. Otherwise, project onto the quotient of $K[Y]$ by the span of $B,C$ and extend scalars to $K(X)$. Since $D/E$ is nonconstant, the two classes of $YB'$ and $YC'$ would both vanish. Write $YB'=a_0 B+b_0 C$.

If $p\mid n$, evaluation at a repeated root of $B$ forces $b_0=0$, and the constant and linear coefficients of $B$ give a contradiction. If $p\nmid n$, take a primitive $n$-th root $\xi$. At $\xi$ and its inverse, $C$ has the values of $Y^i$ for $i=s$ or $s+1$. The coefficient $b_0$ is nonzero by simplicity. Reciprocity gives $\xi B'(\xi)=-\xi^t \xi^{-1} B'(\xi^{-1})$, hence $\xi^{t-2i}=-1$, impossible for odd $n,p$. This proves the existence of the required factor $G$.

In its function field, $B(Y)/C(Y)=-\lambda E(X)/D(X)$, a nonconstant function of respective degrees $t$ and at most $a$. The tower law over the common function gives $et\le da$, since the field degrees over $K(X)$ and $K(Y)$ are $d$ and $e$ respectively. Here the degree of a rational function equals its field extension degree including in positive characteristic. Indeed for coprime numerator and denominator $P_1,P_2$, the polynomial $P_1(X)-wP_2(X)$ is irreducible over $K(w)$ by linearity in $w$ and primitivity. Therefore (8) gives
$$
                  P\le a/t+2t+4a\le P/2+6t+1 ,
$$
contrary to (2).

## 6. Interior powers

It remains to treat (4) with $P/9<j<P-P/9$. The residues of $i j$ for $0\le i\le8$ on a circle of circumference $P$ have two neighbors at distance at most $P/9$. Taking their difference and removing a common divisor gives
$$
     b j=aP+c,\qquad 1\le b\le8,\quad |c|\le P/9,\quad
     0<a<b,\quad \gcd(a,b)=1.                                          \tag{9}
$$
The strict inequalities follow from the bounds on $j$ and $P-j$.

Write $P=bM+r$ with $0\le r<b$, $j=aM+d_0$, so $bd_0-ar=c$. Introduce
$$
 \begin{aligned}
  Y=X^r W^b,\qquad Z=X^{d_0}W^a,\qquad u=\max(0,-d_0),\\
  F(X,W)=X^u\big(B(Y)+\lambda Z B(X) C_s(Y)\big).
 \end{aligned}
$$
Then $F(X,0)=X^u$, $F(z,z^M)=z^u B(z) f(z)$.

**An irreducible factor.** Over $K(X)$ each root in $W$ is nonzero and has $C_s(Y) B(Y)\ne0$. It satisfies
$$
       U(Y)=V(X),\qquad
       U(Y)=\frac{B(Y)^b}{Y^a C_s(Y)^b},\qquad V(X)=(-\lambda)^b X^c B(X)^b ,
$$
so $Y$ is nonconstant, as $V$ has a zero at every root of $B(X)$. A repeated root would, on applying $W\partial_W$ and eliminating $Z$, give
$$
            bY(B'C_s-BC_s')-a B C_s=0
$$
at this $Y$. This polynomial over $K$ is nonzero. If $p\mid b$ use $p\nmid a$, and otherwise compare orders at any root of $B$, whose multiplicity is prime to $p$. Thus $F$ is squarefree in $W$.

Some irreducible factor $G$ of $F$ in $K[X,W]$ of positive $W$-degree does not divide $\mathcal D F$. Otherwise as in Section 5, $\mathcal D F$ is proportional to $F$ over $K(X)$, with multiplier $u$ by the term of $W$-degree zero. But the $W$-degrees of the two summands lie in disjoint classes $0,a$ modulo $b$. Any nonzero coefficient from the second summand is a nonzero scalar times a monomial in $X$ times $B(X)$, so it has two adjacent nonzero powers of $X$. Their weights for $\mathcal D$ differ by one and cannot both equal $u$ in $K$.

**Counting after eliminating $W$.** Put $d=\deg_W G$. In the field $E=K(X)[W]/(G)$ of degree $d$ over $K(X)$ take the irreducible relation $G_0(X,Y)$ for $Y=X^r W^b$. Then $\deg_Y G_0\le d$ and
$$
 e=\deg_X G_0\le [E:K(Y)]
   =d\,\frac{\deg V}{\deg U}\le d(1+|c|/(bt)).
$$
Indeed $\deg U=bt$ by coprimality and $a<b$, and $\deg V\le bt+|c|$. The tower law applies over $K(U(Y))=K(V(X))$. By Gauss's lemma $G$ divides $G_0(X,X^r W^b)$, so $\deg_X G\le e+rd$. Moreover
$$
 \deg_X G\le\deg_X F\le bt+|d_0|\le bt+P/(9b)+b<M .
$$
For the last inequality use $b\le8$, $t\ge2$ and $P>200t$, giving $b^2t+b^2+b<8P/9$.

Consider the polynomial of degrees at most $(t,2t)$
$$
 \begin{aligned}
    M_0(X,Y)&= P Y B(X)(B'(Y)C_s(Y)-B(Y)C_s'(Y))\\
       &\quad -(j B(X)+XB'(X))B(Y)C_s(Y) .
 \end{aligned}
$$
Under $Y=X^r W^b$ we have
$$
 X^u M_0(X,Y)\equiv B(X) C_s(Y)\,\mathcal D F(X,W)\pmod{F(X,W)}
$$
in the Laurent ring in $X$, by direct differentiation using $\mathcal D Y=P Y$ and $\mathcal D Z=j Z$. The right side is nonzero in $E$ by choice of $G$. Thus $G_0$ does not divide $M_0$ and $\operatorname{Res}_Y(G_0,M_0)$ is nonzero of degree at most $2te+td$ in $X$.

For a nonzero root of $G(z,z^M)$ with multiplicity $h$, $G_0(z,z^P)$ vanishes to order at least $h$. The displayed identity gives order at least $h-1$ for $M_0(z,z^P)$, and at least one if $h=1$ and $B(z)\ne0$ there, since $f$ has no simple nonzero roots. As in (8), the number of nonzero roots with multiplicity is at most $2(2te+td+t)$. It is at least $Md-e-rd$ by separation of powers of $W$. Dividing by $d$, multiplying by $b$ and using $r\le b-1$ gives
$$
 \begin{aligned}
  M &\le r+1+8t+(4+1/t)|c|/b,\\
  P &\le b^2+(8t+1)b+(4+1/t)|c|-1\\
    &\le64t+71+P/2 .
 \end{aligned}
$$
This contradicts $P>200t$ for $t\ge2$. Theorem 1 follows. $\square$

## 7. Starting values and scope

No $f$ in Section 1 can reduce to a monomial $z^l$ at a prime allowed in test 1. Otherwise $\Phi_m$ divides $z^l-\lambda z^k$ modulo $p$. Put $m'=m/\gcd(m,p)$. Evaluating at a primitive $m'$-th root and its inverse gives $m'\mid k-l$ since $m'$ is odd. If $p\mid m$, the roots have multiplicity $p-1\ge2$ in $\Phi_m$, so differentiation gives $p\mid k-l$ too. Thus $m\mid k-l$, impossible. A nonzero root therefore exists and we need only $p\le l+1$.

The [checker](source/LargeFactor-source/verify.mjs) extends the [Conductor calculation](Conductor.md#5-exhaustion-through-1155). It computes the actual degree $d$ of the reversal modulo $p$, requires $p-1\mid d$ and uses the same coefficient recurrence with degree bound $d/(p-1)$. If $p-1\nmid l$, only a vanishing constant term in $f$ can help. For a shift there is at most one such residue of $\lambda$, found by the extended Euclidean algorithm. For the unshifted case we test only if $p\mid R(0)$. The new inverse calculations use inputs of magnitude at most 1155, well within exact integer range.

Run `node verify.mjs`. The V8 run covered all 54 odd squarefree $m\le1155$ with at least three prime factors, including 1,887 unshifted and 11,212 shifted positions. It rejected all 48,622 sign and residue tests, all 5,901,543 original odd-prime tests and the 159,252 extra tests. This finite calculation supplies starting values. The proof in Sections 2–6 handles the unbounded recursion separately.

**Application.** Under the assumptions of [Conductor, Section 1](Conductor.md#1-conditional-result), its first alternative can be restricted further by excluding every $m$ obtained by the recursion from these starting values or from a single odd prime. Indeed the nonsplit construction supplies an admissible polynomial even for the stricter original tests. The [rational height input](Jets.md#2-the-exact-height-input) and the full path construction remain assumptions of the application. The spacing condition concerns prime factors of an auxiliary order, not prime divisors of $N$ directly. It leaves orders that fail the recursion, split cases and configurations without the specified large prime and growing supplier unresolved.
