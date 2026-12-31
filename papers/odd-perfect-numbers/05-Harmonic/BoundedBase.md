# A bounded base or a bounded exponent for suppliers of the largest prime

**Jacob Sussman** · AI-assisted proof draft for review

Suppose the largest prime $q$ is at least a fixed positive power of $N$ and occurs to exponent greater than one. Under the stated inputs we show that **no supplier of $q$ can have both its base and its exponent tend to infinity**. This applies to every supplier without any hypothesis on the factorization of its exponent plus one. The bound is ineffective.

The new step excludes any cofactor sharing a prime with the auxiliary order's odd part. At this prime we obtain a residue field small enough to force the exponent of a particular monomial to be a multiple of the prime. An intersection count then takes account of branches through repeated roots, and a coefficient comparison handles the sign test.

## 1. Conditional theorem

We assume the hypotheses and arguments in [UnitCofactor, Section 1](UnitCofactor.md#1-statement-and-the-setting-for-a-contradiction), notably the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input), the path inputs in [OrderTransfer](OrderTransfer.md#2-how-the-polynomial-identities-arise) and the preceding proof drafts. We rely also on [CofactorSize](CofactorSize.md) for the numerical restriction below. The [external frame input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) has not been independently established here. Sections 3–5 give the polynomial argument independently of these assumptions.

Write $a_p=v_p(N)$, $n_p=a_p+1$, $D_N=N/\gcd(N,\sigma(N))$. A supplier of $q$ is a prime $r\mid N$ such that $q\mid\sigma(r^{a_r})$.

**Theorem 1.** Under the stated inputs, for each $\epsilon>0$ there are $K,N_0,\delta>0$ such that for odd $N>N_0$ with $4\nmid\sigma(N)$ and $D_N<N^\delta$, if its largest prime $q$ satisfies $q\ge N^\epsilon$ and $a_q>1$, every supplier $r$ of $q$ satisfies
$$
                           \min(r,n_r)\le K.                             \tag{1}
$$
Moreover when $n_r>K$, write for the common $g\mid n_r$, $g\le K$, of UnitCofactor
$$
           w=n_r/g,\qquad e=\operatorname{ord}_q(r^w),\qquad
           m=\prod_{\substack{p\mid e\\p\ \mathrm{odd\ prime}}}p .
$$
The choice can be made so that at least one of the following holds.

* The possible split exception has $r\mid m$, $r\equiv1\bmod4$ and $\operatorname{ord}_q r$ odd.
* We have $w=aP$ for $a\le K$ and a prime $P$ outside $e$, with $r\le K$, $q=\Phi_{eP}(r^a)$, $\gcd(\Phi_e(r^a),m)=1$ and at least 21 distinct primes dividing $m$.

Indeed [UnitValues, Section 6](UnitValues.md#6-the-bounded-cofactor) takes $P$ outside $e$ in the second case, and the formula for $q$ follows by cyclotomic factorization. The lower bound of 21 is from CofactorSize. Both cases imply $r\le K$ since in the first case $m\mid e\mid g$. Thus in the countersequence proof of UnitCofactor we need only eliminate
$$
            L\mid\gcd(Q,m),\qquad Q=\Phi_e(r^w)/q,\qquad m=ML           \tag{2}
$$
for a prime $L$ in the nonsplit case. This will in particular exclude the alternative $Q=L$. Here $M$ is odd squarefree with at least two prime factors.

## 2. Two places of the supplier field

Write $e=L^i e'$ with $L\nmid e'$. We have $L\ne r$ by $\Phi_e(0)=1$. The order of $r^w$ modulo $L$ is $e'$ by $\Phi_e=\Phi_{e'}^{\varphi(L^i)}$ in characteristic $L$. Thus $M\mid L-1$, so $L\ge2M+1$. The quotient
$$
                  \frac{(r^w)^{e'L^i}-1}{(r^w)^{e'L^{i-1}}-1}
$$
has valuation one at $L$ by the binomial theorem for the geometric sum, and is divisible by $\Phi_e(r^w)$. Thus $v_L(Q)=1$.

Fix another supplier $x$ of $q$ on the filter. Use the notation and second-generation inputs of [UnitCofactor, Section 1](UnitCofactor.md#1-statement-and-the-setting-for-a-contradiction), now before imposing unit cofactor. Set
$$
 \begin{gathered}
        t=\varphi(M),\quad B=\Phi_M,\quad
        A=\Phi_m=B(z^L)/B(z),\quad T_1=\deg A=t(L-1),\\
        T_1<k<m,\qquad R=z^k\bmod A,\qquad
        f=A+\lambda R,\qquad \lambda=\sigma Q,\quad\sigma=\pm1 .
 \end{gathered}
$$
Here $Q$ is fixed and odd on the filter by [UnitValues, Theorem 3](UnitValues.md#5-conditional-application-to-the-largest-prime). Let $T_0$ denote the actual integer value of the path variable $T$, a power of $r$. We have
$$
        V=\kappa T_0^b,\qquad q=A(V)/Q,\qquad x=q+\sigma R(V),
        \qquad x/q\to1,\qquad f(V)=Qx
$$
with $\kappa$ a signed power of $r$ and $b$ a fixed positive integer. The polynomial $f(\kappa T^b)$ is irreducible over $\mathbb Q$. Write $F=\mathbb Q(\theta)$ for the field of one of its roots.

**At $L$.** This polynomial has $L$-adic unit leading coefficient, and its actual value has valuation one. Make it monic over $\mathbb Z_L$ and translate by $T_0$. Modulo $L$ it has the form $Z^h H(Z)$ with $h>0$, $H(0)\ne0$. Lift the coprime factors by Hensel's lemma. The lifted factor reducing to $Z^h$ is Eisenstein because the other factor has unit constant and the product has constant of valuation one. A root of this factor gives a place of $F$ with residue field $\mathbb F_L$. This works also if $L\mid b$.

**At $x$.** The same polynomial has a simple root $T_0$ modulo $x$, since $x$ tends to infinity and cannot divide the nonzero discriminant of the fixed $f$ or $b\kappa T_0$. Thus $F$ embeds in $\mathbb Q_x$. But $q\equiv1\bmod L$ by $L\mid e$, while $x\equiv1+\sigma V^k\not\equiv1\bmod L$ since $L\mid A(V)$ and $V$ is a unit at $L$. Hence $\zeta_L\notin F$ by reduction at $x$.

It follows by reduction at the place over $L$ that all roots of unity in $F$ have orders dividing $L-1$. Put $l$ equal to the odd part of $L-1$. Each ordinary supplier of $x$ gives a distinct nonidentity odd-order root in $F$, and every supplier contributes once by the second-generation inputs. With at most one Euler supplier this gives $a_x\le l\le (L-1)/2$. The order of $x$ modulo $q$ divides $a_x+1<L$ and equals the order of $\sigma \xi^k$ for a primitive $m$-th root $\xi$. Hence $L\mid k$.

Write $k=sL$ and $C(y)=y^s\bmod B(y)$. We have
$$
             R(z)=C(z^L),\qquad
             B(z)f(z)=B(z^L)+\lambda B(z) C(z^L).                        \tag{3}
$$
Indeed $A$ divides $B(z^L)$ and $(t-1)L<T_1$. Notice that $C$ is coprime to $B$ over every field.

## 3. The polynomial exclusion and both signs

**Theorem 2.** Let $M$ be odd squarefree and composite, $L$ a prime with $M\mid L-1$. Let $B,t,C,f$ be as in (3), allowing arbitrary $s\ge0$ and any odd integer $\lambda$. Neither of the following can hold.

* For a sign $\eta$, $f(\eta z^2)\equiv f(z)f(-z)\bmod4$.
* For an odd prime $p\mid L-1$ with $p\nmid\lambda$, $f$ is a $(p-1)$-st power modulo $p$.

To see why this suffices for Theorem 1, [Conductor, Section 4](Conductor.md#4-two-tests-on-f) requires one of these conditions. In the first-field alternative the prime $p$ comes from $\zeta_p\in F$ and so divides $L-1$. Also $p\nmid\lambda$ by that argument. Reversal is harmless since $p-1$ divides the degree in the power case, and the sign test is written here before reversal in even degree. We now work purely with the polynomials.

Write
$$
           U(X,Y)=B(Y)+\lambda B(X) C(Y),\qquad Y=z^L,\quad X=z .
$$
Since $M$ is odd, $B(z)B(-z)=B(z^2)$. The first test requires
$$
    U(z,Y)U(-z,-Y)
        \equiv B(\eta Y^2)\frac{B(z^2)}{B(\eta z^2)}
                    +\lambda B(z^2) C(\eta Y^2)\pmod4                  \tag{4}
$$
as a power series, with unit constant in the denominator.

For $\eta=1$, this is an identity in independent variables $X,Y$ since all $X$-degrees are at most $2t<L$. The coefficient of $X$ gives
$$
                C(Y)B(-Y)-C(-Y)B(Y)\equiv0\bmod4
$$
using the linear coefficient $-\mu(M)=\pm1$ of $B$. In odd degrees each term of the difference has a factor $\pm2$, so $CB$ has only even powers modulo 2. This contradicts the simple roots contributed by $B$, squarefree modulo 2 and coprime to $C$.

For $\eta=-1$ compare the coefficient in degree $2(M-1)$. We have $2t<2(M-1)<L$ since $M$ is composite and odd. Hence the left side and the last summand of (4) have zero coefficient there. In the middle expression only the constant of $B(-Y^2)$ matters. But
$$
                \frac{B(u)}{B(-u)}\equiv1+2u B'(u)/B(u)\pmod4 .
$$
The coefficient in degree $M-1$ of $uB'(u)/B(u)$ is $-\mu(M)$ by logarithmic differentiation of the cyclotomic product, since $\gcd(M-1,M)=1$. Thus the coefficient in question is 2 modulo 4, a contradiction.

## 4. The power test away from $M$

Work over $k_0=\overline{\mathbb F}_p$ and suppose the second test passes. Put $\mathcal D=X\partial_X+L Y\partial_Y$. First suppose $p\nmid M$. Then $2pM\mid L-1$ since $p$ is odd, and $L\ge6M+1$.

Over $k_0(X)$, $U$ is squarefree in $Y$ since $B/C$ is separable by simplicity of the roots of $B$. A multiple root would be a constant critical point of $B/C$ mapping to the nonconstant $-\lambda B(X)$. Also $U(X,0)$ is a nonzero polynomial. There is an irreducible factor $G$ of positive $Y$-degree not dividing $\mathcal DU$. Otherwise $U$ divides $\mathcal DU$ by squarefreeness, with scalar multiplier $Lt$ from the leading $Y$-coefficient. The terms in $X^t$ and $X^{t-1}$ have coefficients that are nonzero scalar multiples of $C(Y)$ since $B$ is reciprocal with linear coefficient $\pm1$. Comparing them in the proposed identity gives two incompatible Euler weights differing by one.

Write $g=\deg_Y G$ and $a=\deg_X G$. We have $g=a$, since in the function field of $G$ both sides of $B(Y)/C(Y)=-\lambda B(X)$ have rational function degree $t$ in their own variables. Apply the tower law over the common function as in [LargeFactor, Section 5](LargeFactor.md#5-multiple-roots-after-substitution). Neither variable is constant by the equation and coprimality. Now $U(z,z^L)=B(z)f(z)$ and all nonzero roots of $f$ are multiple. The resultant estimate (8) of that section with both degree bounds $t$ gives
$$
                Lg\le g+2t+4tg,\qquad L\le 1+6t<1+6M.
$$
This is impossible.

## 5. The power test at a prime of $M$

Let $p\mid M$, $n=p-1$, $D=\Phi_{M/p}\bmod p$, $d=t/n$, $c=\deg C$ over $k_0$. Thus $B=D^n$, $D$ is squarefree of degree $d$, and $0\le c<t$. We have
$$
                    U=D(Y)^n+\lambda D(X)^n C(Y).
$$
Again $U$ is squarefree over $k_0(X)$ in $Y$. This time $B/C$ is separable since each zero has multiplicity $n$, prime to $p$. Each irreducible factor has equal degrees in the two variables by the same tower argument, and can be chosen monic in $Y$ since $U$ is monic. Let $G$ be the product of the factors not dividing $\mathcal DU$, and write $g$ for either degree of $G$.

**Branches over a zero of $D$.** Let $D(\alpha)=0$. For each $\beta$ with $D(\beta)=0$ there are $n$ power series solutions $Y=\phi(X)$ to $U=0$ at $X=\alpha$ with $\phi(\alpha)=\beta$. Indeed substitute $Y=\beta+(X-\alpha)Z$ and divide by $(X-\alpha)^n$. At $X=\alpha$ the equation becomes
$$
             D'(\beta)^n Z^n+\lambda D'(\alpha)^n C(\beta)=0,
$$
which has $n$ distinct nonzero roots. They lift uniquely and give distinct slopes. These $nd=t$ series exhaust the roots in $Y$.

On each branch,
$$
             (\mathcal DU)(X,\phi)=(L\phi-X\phi')U_Y(X,\phi).
$$
Here $U_Y(X,\phi)$ has order exactly $n-1$ in $X-\alpha$, by the first term of $U$ and the nonzero slope. For a branch from a factor dividing $\mathcal DU$ one must have $\phi'(\alpha)=L\beta/\alpha$. At most one slope per $\beta$ works, so
$$
                                 g\ge t-d .                             \tag{5}
$$

**The resultant.** Use the polynomial
$$
 \begin{aligned}
  H(X,Y)={}&nLYD(X)D'(Y)C(Y)-nXD'(X)D(Y)C(Y)\\
           &\quad -LYD(X)D(Y)C'(Y).
 \end{aligned}
$$
On $U=0$ we have
$$
          D(Y)^n H=D(X)D(Y) C(Y)\,\mathcal DU ,                          \tag{6}
$$
an identity modulo $U$ by multiplication. No factor of $G$ divides $H$, by (6) and the fact that both coordinates are nonconstant. Thus
$$
       R_0(X)=\operatorname{Res}_Y(G,H)\ne0,\qquad
                          \deg R_0\le(2d+c)g .                           \tag{7}
$$
Also $G(z,z^L)$ has degree $Lg$ by monicity and $g<L$.

**Away from the zeros of $D$.** At a root $z_0$ of $G(z,z^L)$ of multiplicity $h$ with $D(z_0)\ne0$, the other two factors $D(z_0^L)$ and $C(z_0^L)$ in (6) are nonzero by $U=0$ and coprimality. The multiplicity $h'$ for $U(z,z^L)=D(z)^n f(z)$ is a positive multiple of $n$, since the power test passes. The Euler derivative $(\mathcal DU)(z,z^L)$ vanishes to order at least $h'-1$, including at zero. Equation (6) therefore gives the same lower bound for $H(z,z^L)$. By the polynomial combination identity for the resultant,
$$
                 \operatorname{ord}_{z_0}R_0\ge\min(h,h'-1)
                                          \ge (n-1)h/n.                 \tag{8}
$$

**At $D(\alpha)=0$.** For each of the $g$ branches of $G$, let $h_\phi$ be the order of $\phi(X)-X^L$ at $\alpha$, possibly zero. This is finite since $G(X,X^L)$ is a nonzero polynomial. The order of $L\phi-X\phi'$ is at least $\max(0,h_\phi-1)$ by subtracting the solution $X^L$ of that linear equation. From (6), using that $D(X)$ and $D(\phi)$ have order one, we obtain
$$
        \operatorname{ord}_\alpha H(X,\phi)
                  \ge 2-n+(n-1)+\max(0,h_\phi-1)=\max(1,h_\phi).
$$
This counts a zero even on every branch with no contact. Because $G$ is monic, the order of $R_0$ is the sum over the branches of $G$. The sum of $h_\phi$ is the multiplicity of $\alpha$ for $G(X,X^L)$. At most $n$ branches per $\alpha$ have positive contact, since they must pass through the single value $\beta=\alpha^L$.

Sum over all $d$ choices of $\alpha$ and use (8) elsewhere. After counting the $dg$ compulsory zeros, at most $nd=t$ units of contact have already been counted. In particular
$$
             dg+\frac{n-1}{n}(Lg-t)\le\deg R_0\le(2d+c)g .
$$
By (5) and $c\le t-1$,
$$
     L\le \frac tg+\frac n{n-1}(d+c)
       \le\frac{n+1}{n-1}t\le\frac n{n-1}M\le 2M ,
$$
since $p=n+1$ divides $M$. This contradicts $L\ge2M+1$. Theorem 2 follows, and with Section 2 this proves Theorem 1. $\square$

## 6. Scope

For a hypothetical odd perfect number we have $D_N=1$ and $4\nmid\sigma(N)$. In any sequence of such numbers with $q\ge N^\epsilon$, $a_q>1$ and some $n_r$ tending to infinity for a supplier of $q$, Theorem 1 permits passage to a subsequence with the **same prime $r$**. In the nonsplit case the length $n_r$ on a further subsequence is a fixed multiple of a varying prime, and the remaining cofactor is coprime to $m$. No assertion is made that the nonsplit or split alternatives are impossible.

This leaves open, in particular, sequences in which every supplier of $q$ has bounded exponent, sequences with $a_q=1$, and sequences with $\log q=o(\log N)$. The result is asymptotic and does not exclude isolated solutions.

## 7. Reproducible checks

The [checker](source/BoundedBase-source/verify.mjs) tests Theorem 2 on $(M,L)=(15,31),(21,43),(15,61),(35,71),(15,211)$. It uses all $0\le s<M$ since $y^M\equiv1\bmod B$, both odd residues for $\lambda$ modulo 4, both signs, and every nonzero residue of $\lambda$ modulo every odd prime of $L-1$. It constructs the cyclotomic polynomials by exact division and the remainders by multiplication by $y$ and reduction, checking the return to 1. It then uses the direct coefficient tests from [LargeFactor](LargeFactor.md#7-starting-values-and-scope) on the reversal. In particular, for the power test with reversed polynomial $h^{p-1}$ of constant one it checks necessary coefficient identities from $h^{p-1}h=h(z^p)$ over $\mathbb F_p$ with $h(0)=1$.

Run `node verify.mjs`. The V8 run rejected all 404 sign combinations, 788 power tests at primes dividing $M$ and 90 power tests at primes outside $M$ across 101 positions. The degrees are at most 1680, the coefficients of the separate cyclotomic and remainder arrays are checked to be at most 1000 in absolute value, and all multipliers before the modular reductions are at most 211 in absolute value. The dot products and their subsequent scalar combinations stay below $2^{53}$. This checks a sample of the polynomial conclusion, without verifying any height input or any passage to the polynomial construction.
