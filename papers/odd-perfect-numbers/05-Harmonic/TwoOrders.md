# Two odd primes in the order of a large target

**Jacob Sussman** · AI-assisted proof draft for review

The [preceding note](OrderTransfer.md) studies the largest prime $q$ of an odd integer $N$ in the setting of Section 1, when $q\ge N^\epsilon$ and some $r^{a_r}\parallel N$ with large exponent supplies $q$ through $q\mid\sigma(r^{a_r})$. It forces two distinct odd prime factors in an auxiliary multiplicative order. We exclude the case of exactly two when the associated cyclotomic polynomial is irreducible, including arbitrary powers of the two primes. A test modulo 4 is useful when a root field has a real place but the field obtained on adjoining a radical might have none.

## 1. Statement and inputs

Write $D_N=N/\gcd(N,\sigma(N))$, $a_p=v_p(N)$ and $n_p=a_p+1$. Assume the same inputs as [OrderTransfer, Section 2](OrderTransfer.md#2-how-the-polynomial-identities-arise), including [(F)](Jets.md#2-the-exact-height-input) and the results in [Branches](Branches.md) and [Local](Local.md) cited there. The [external frame formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is used conditionally. We also rely on the arguments of OrderTransfer as a proof draft. No formal verification or priority claim is made.

**Theorem.** Fix $\epsilon>0$. There are $K,\delta>0$ and $N_0$ such that for any odd $N>N_0$ with $4\nmid\sigma(N)$ and $D_N<N^\delta$, the following holds. Let its largest prime factor $q$ satisfy $q\ge N^\epsilon$ and $a_q>1$. Suppose $r$ supplies $q$ with $n=n_r>K$. The common $g\mid n$, $g\le K$ in [OrderTransfer, Theorems 1 and 2](OrderTransfer.md#1-the-restrictions) can be chosen so that $e=\operatorname{ord}_q(r^{n/g})$ satisfies one of the following.

* At least **three distinct odd primes** divide $e$.
* Exactly two distinct odd primes divide $e$, one is $r$, $r\equiv1\bmod4$, and $\operatorname{ord}_q r$ is odd.

In particular, the first alternative is forced when the base prime $r$ tends to infinity along any sequence of examples with $n\to\infty$, $q\ge N^\epsilon$ and $\log D_N=o(\log N)$. The three bounded primes then divide both $q-1$ and $n$. This is a restriction on a particular class of incoming arrows. Neither their existence in an odd perfect number nor a contradiction in the remaining alternatives is established.

**Setup.** Follow the countersequence and polynomial construction in OrderTransfer, with $K\to\infty$, $\delta\to0$, $N_0\to\infty$. We keep its notation
$$
     Y=r^n=U^g,\qquad U=r^u T^h,\qquad (u,h)=1,\qquad T=r^{\lfloor n/b_0\rfloor}
$$
for fixed $g,u,h,b_0$ on the filter. The coordinate $T$ is exponentially large on the scale $H=\log N$. We use its positive real branch when evaluating inequalities. Prime labels of log size comparable with $H$ on the chosen paths are polynomials in $T$ over the field of rationals of log height $o(H)$ along the filter. We use the following consequences of Sections 2–4 and 6 of OrderTransfer.

1. There is a second supplier $x<q$, with polynomial $X$ irreducible also at rational specializations on the filter by prime evaluation. We have $X(T)>0$ for $T>r^{-u/h}$ and $X(r^{-u/h})\ge0$. All roots satisfy $|T|_2\le1$ and all satisfy $|T|_2=1$ if $x$ is the Euler prime.
2. A growing supplier of $x$ must be $r$ and requires $X\mid Y-1$. Every other supplier $y$ is a large label $P$ on a path. For each root $\theta$ of the specialized $X$, $P(\theta)$ is a root of unity of order $\operatorname{ord}_x y>1$ dividing $n_y$. Only the possible Euler supplier has even order and that order is not divisible by 4. The column at $x$ fills to exactly $a_x$.
3. If $x/q\to1$, each large supplier contributes once, and if all their orders divide $M$ at most $M-1$ such suppliers exist. If only order two is possible and $X\nmid Y-1$, the sole possible supplier is Euler and would have $X^{a_x}\mid P+1$.

By Theorem 2 of OrderTransfer, $e$ has at least two distinct odd prime factors. Suppose there are exactly two, $a<b$. Write the odd part of $e$ as $abD$ where $D$ is supported on $a,b$ and may be one. If the second alternative in the theorem fails, [OrderTransfer, Section 3](OrderTransfer.md#3-transferring-multiplicative-orders) gives irreducibility of $\Phi_e(U)$ in $T$ at the specializations. Put
$$
       Z=U\text{ for odd }e,\qquad Z=-U\text{ for even }e,\qquad
       A(z)=\Phi_{ab}(z),\quad B=A(Z^D)=\Phi_e(U).
$$
For even $e$, $r$ is the Euler prime and every other supplier is ordinary. Write $\phi=(a-1)(b-1)$.

## 2. The remainders

We have $q\mid B$ at the actual point. At any root of $B$ the polynomial $X$ equals a signed power of $Z$, with the choice fixed across the roots by irreducibility. Write the sign as $\sigma=\pm1$ and the exponent as $kD+j$ with $0\le k<ab$, $0\le j<D$. The negative sign requires $x$ Euler. The odd part of $\operatorname{ord}_q x$ is $abD/\gcd(kD+j,abD)$. Set
$$
        R_k(z)=\operatorname{rem}(z^k,A(z)),\qquad R=\sigma Z^jR_k(Z^D).
$$
By [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers) we have either
$$
 \begin{array}{ll}
 X=R, & R(T)\text{ odd and positive},\\
 X=B/Q+R, & R(T)\text{ even and negative},\quad Q=B(T)/q\text{ a positive odd integer}.
 \end{array}                                                          \tag{1}
$$
The parity and signs refer to the actual point. In the second case $\log Q=o(H)$ and $x/q\to1$. The first case cannot have $j>0$, by divisibility by the large prime power $U^j$. For $k<\phi$ the remainder is an odd signed power, impossible in both cases.

For $k=\phi+l$ we use
$$
 \frac1{A(z)}=\frac{(1-z^a)(1-z^b)}{(1-z)(1-z^{ab})}.
$$
Through degree $a+b-2$ the coefficients are $+1$ up to $a-1$, zero from $a$ through $b-1$, and $-1$ thereafter. Reversal gives the following three ranges, writing $S_i(z)=1+\cdots+z^i$.

| Range | $R_k(z)$ | $R_k(1)$ | Leading sign |
|---|---|---:|---|
| $0\le l\le a-2$ | $z^k-S_l(z)A(z)$ | $-l$ | $+$ |
| $a-1\le l\le b-1$ | $-z^i S_{a-2}(z^b)$, $i=l-a+1$ | $1-a$ | $-$ |
| $b\le l\le a+b-2$ | $(1-S_i(z)A(z))/z^{i+1}$, $i=a+b-2-l$ | $-i$ | $-$ |

Indeed in the first range the next coefficient of $1/A$ is one, giving degree $\phi-1$. In the middle range $k=b(a-1)+i$, so the formula follows from $\Phi_a(z^b)\equiv0\bmod A$ and $i\le b-a$. In the final range $k=ab-1-i$ and $S_iA\equiv1\bmod z^{i+1}$, giving degree $\phi-1$. We use $A(0)=A(1)=1$ and $A(z)=1-z+O(z^3)$ at zero.

**Bounding $Q$.** Whenever the second case of (1) occurs we have $Q<b$. In the middle range odd $e$ is impossible since a negative leading term requires $\sigma=+1$ and $X$ is then negative at $U=1$. For even $e$, evaluation at $U^D=2^{1/b}=t$ gives
$$
              Q\le \frac{(2^a+1)(t+1)}{U^j t^i(2^{a-1}-1)(t^a+1)}
              <3,                                                     \tag{2}
$$
so $Q=1$. Here $R$ is negative on this branch for all $U>1$ by its formula and leading sign.

In the first range $l$ must be even by parity, so $l\le a-3$. At $z=\pm2$,
$$
 \frac{R_k(z)}{A(z)}=
 \frac{1+z^{l+1}(-z^{-a}-z^{-b}+z^{-a-b}+z^{-ab})/(1-z^{-ab})}{z-1}.
$$
The correction to one in the numerator has absolute value less than $2/5$ since $a\ge3$, $b\ge a+2$ and $l+1\le a-2$. Thus the sign agrees with the leading term, and $|R_k(z)|/A(z)>1/5$. In the last range $i$ must be even, and
$$
             \frac{R_k(z)}{A(z)}=\frac{1/A(z)-S_i(z)}{z^{i+1}}.
$$
At $z=\pm2$ we have $A(z)>16$ from the product formula and $|S_i(z)/z^{i+1}|\ge1/3$. Once again the sign agrees with the leading term and the ratio in absolute value exceeds $1/5$. Evaluating $X$ at $U^D=2$ therefore gives $Q<5\le b$ in either outer range.

## 3. A nonzero offset

Suppose $j>0$. Put $c=\gcd(j,D)$, $d=D/c\ge3$ and $i=j/c$, so $0<i<d$ and $(i,d)=1$. Then
$$
              QX=f(Z^c),\qquad
              f(z)=A(z^d)+\sigma Q z^i R_k(z^d).
$$
The monic polynomial $f$ has degree $d\phi$, constant one and is irreducible after specialization by irreducibility of $X$.

We bound the smallest root multiplicity of $f$ over $\overline{\mathbb F}_p$ for each prime $p$. First $p=a$ cannot divide $Q$. Indeed modulo $a$ the polynomial $A(z)$ equals $\Phi_b(z)^{a-1}$, and no residue modulo $a$ has order $b$. Also $b\nmid Q$ by Section 2. Thus for $p\mid Q$ the reduction $A(z^d)$ is separable. For $p\mid d$ the derivative is $\sigma Q i z^{i-1}R_k(z^d)$ modulo $p$, coprime to $f$ since $A$ and $R_k$ are coprime in every characteristic.

For $p\nmid dQ$, in the quotient by $f$ we recover $z$ from $y=z^d$ and $z^i=-A(y)/(\sigma Q R_k(y))$. All denominators are units, and inverses of units in a finite dimensional algebra are polynomials in those units. Thus the quotient by $f,f'$ is generated by $y$ with relation
$$
                  d y(A'R_k-AR_k')-iAR_k=0 .
$$
This polynomial is nonzero. At a root of $A$ the multiplicity in $A$ is 1 or $p-1$ by the reductions at $a,b$. Neither is divisible by $p$, so the derivative term has strictly lowest vanishing order there. Hence
$$
              \deg\gcd(f,f')\le 2\phi-1 .
$$
This is strictly below two thirds of $\deg f$, so some root has multiplicity at most two. At $p=2$ it even forces a simple root since a double root in characteristic two contributes at least two to the gcd. At $p=3$ there is a simple root as well. Indeed for $d\ge5$ the bound is below half the degree, and if $d=3$ we have already checked separability there.

Let $\theta$ be a root of $X$, $K=\mathbb Q(Z(\theta)^c)=\mathbb Q(\theta^{hc})$. Thus $K$ has a place of ramification index at most two over each prime and an unramified place over 2 and 3. To see the first assertion, pass locally to an unramified extension splitting the reduction and lift the entire factor of multiplicity at most two by Hensel factorization. Adjoining a root of this lifted factor then has degree at most two. Irreducibility of $f$ identifies this place with one of $K$.

We detail the radical argument for this weaker ramification information. The field $K$ contains no root of unity of odd prime order $p$, since the cyclotomic field of that order has index of ramification $p-1$ at $p$, and at 3 there is an unramified place. By irreducibility $[K(\theta):K]=hc$. As in [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers), let $\mathcal C$ be the union of the cyclotomic fields. The intersection
$$
                     L=K(\theta)\cap K\mathcal C
$$
is $K(\theta^w)$ for $w=[K\mathcal C(\theta):K\mathcal C]$ and is abelian of degree $m=hc/w$ over $K$, containing all $m$-th roots of unity. The proof that $m$ is a power of two uses only the absence of odd prime-order roots in $K$. Indeed any odd $p\mid m$ would give a Galois radical extension of degree $p$ over $K$, forcing the $p$-th roots of unity into $K$.

Now $K'=K(\zeta_m)$ has degree $\varphi(m)$ over $K$ by the unramified place at 2 and total ramification of the $2$-power cyclotomic field there. Thus $[L:K']\le2$. Adjoining $\zeta_m$ does not increase ramification at odd primes. If $L$ contains a primitive odd prime-power root of order $p^s$, then $\varphi(p^s)\le4$ by taking an extension of the selected place above $p$. This allows only 3 or 5, and the two cannot coexist. Adjoining $\zeta_3$ to $K'$ requires a quadratic extension ramified over the selected place at 3. Adjoining $\zeta_5$ also requires an extension of degree at least two by ramification at 5, but is unramified at 3. These tests use the usual total ramification of prime-power cyclotomic fields, obtained from the Eisenstein polynomial $\Phi_{p^s}(1+z)$.

Consequently the odd parts of all orders at $x$ divide a single number among $1,3,5$. The growing row cannot supply $x$, since $X\mid Y-1$ would make $Z(\theta)^c$ a root of unity in $K$ of degree $d\phi>1$, whereas $K$ has only $\pm1$ by its unramified places at 2 and 3 and its ramification bounds elsewhere. There are at most four ordinary suppliers, by the residue count with odd orders, and at most one Euler supplier. Each contributes once. But for some odd prime $p\mid d$, the odd part of $\operatorname{ord}_q x$ is divisible by $p^2$, since $p\mid D/c$ and $p\nmid j/c$. Thus $a_x\ge8$, a contradiction.

## 4. Zero offset and odd order

Now $j=0$. First suppose $e$ odd, so $Z=U$. Set $W=U^D$. In the first range of the table, $X=R$ requires positive sign, and $X(1)$ in the $W$ variable would be $-l$, impossible for $l>0$ by positivity and impossible for $l=0$ by parity. In the shifted case $X=B/Q+R$, the negative sign is required. Then $x$ must be Euler, yet the constant $1/Q+1$ is even at 2 and the leading coefficient is a 2-adic unit. Thus some root has absolute value below one at 2, a contradiction. The middle range only admits the shifted case by parity, already excluded in Section 2.

In the last range the unshifted case must have $X=-R_k(W)$ and $i$ odd. Its constant is $-1$ and its value at $W=1$ is $i>0$. It has a positive root with $0<W<1$, so $X\nmid Y-1$. Every other supplier must take value $-1$ there, impossible since $x$ itself must be Euler.

In the shifted case of the last range we have $\sigma=+1$ and $i$ even. Positivity at $W=1$ requires $1/Q-i\ge0$, hence $i=0$. Evaluating at $W=2$ gives $Q<2A(2)/(A(2)-1)<3$, hence $Q=1$. Thus
$$
                     X=A(W)+(1-A(W))/W .
$$
As a polynomial in $W$ this has constant 2 and linear coefficient $-1$. It has a root in $\mathbb Q_2$ of valuation one by Hensel lifting at zero. Lifting this root further through $W=r^{uD} T^{hD}$ gives a totally ramified extension of degree $hD$ by Eisenstein, with residue field $\mathbb F_2$. The root has positive valuation, excluding $X\mid Y-1$. No root of unity of nontrivial odd order exists in this local field, since reduction is injective on such roots. Hence only an Euler supplier is possible. This contradicts $X^{a_x}\mid P+1$, as $\deg P\le\deg X$ and $ab\mid n_x$ in this last case.

## 5. Zero offset and even order

Here $Z=-U$, $r$ is Euler, $x$ is ordinary, $\sigma=+1$ and every supplier other than $r$ is ordinary as well. The first range has negative leading sign after substitution, so requires the shift. The constant $1/Q-1$ is even at 2 and the leading coefficient is a 2-adic unit. This contradicts the fact that all roots of $X$ have absolute value one at 2, since there is no Euler label on the fixed-exponent paths from $r$.

We use a fact for the remaining two ranges. Let $\alpha$ be a positive real root of the relevant irreducible polynomial in the variable $Z^D$ and put $K=\mathbb Q(\alpha)\subset\mathbb R$. Let $\theta^m=-\alpha/r^{uD}$ with $m=hD$ so that $Z(\theta)^D=\alpha$. We have $[K(\theta):K]=m$ by prime-value irreducibility. Here the positive root will lie in $(0,1)$, excluding $X\mid Y-1$. Therefore the value of a supplier in $K(\theta)$ has nontrivial odd order and a suitable power gives a root of unity of odd prime order.

As in Section 3 the intersection $L=K(\theta)\cap K\mathcal C$ is $K(\beta)$, $\beta=\theta^{m/s}$ with $[L:K]=s$ a power of two, and contains the $s$-th roots of unity. We have $s\ge2$ because $K$ is real. Put $a_0=-\alpha/r^{uD}$. Then one of the following holds.

* If $s=2$, $K(\sqrt{a_0})=L$ is generated over $K$ by an odd-order root of unity, and so is unramified at every place above 2.
* If $4\mid s$, we have $-a_0$ square in $K$. Indeed $K(\beta^{s/4})/K$ is abelian of degree four. Write $z=\beta^{s/4}$. It contains $i=\sqrt{-1}$ since all conjugates of $z$ occur. The automorphism sending $z$ to $-z$ fixes $i$, by commuting with one sending $z$ to $iz$. Its fixed field is both $K(z^2)$ and $K(i)$, since $K$ is real. Hence $a_0$ and $-1$ represent the same square class.

**Last range.** In the table $R_k$ has odd degree $\phi-1$ and negative leading sign before substitution. Therefore $X=R_k(Z^D)$, with $i$ odd in the table. This polynomial in $Z^D$ has constant one and value $-i$ at one, so we can take $\alpha$ as required. The field $K$ has odd degree and $\alpha$ is an algebraic unit. Since $m$ is even and $D$ odd, $h$ is even and $u$ odd. The norm of $a_0$ has odd valuation at $r$, which excludes the second possibility above. In the first, $L/K$ ramifies at some place over $r$ by the same odd valuation of the norm. Thus any odd prime-order root generating $L$ must have order $r$. But $[K(\zeta_r):K]$ is divisible by 4 since $[K:\mathbb Q]$ is odd and $r\equiv1\bmod4$. This excludes the last range.

**Middle range.** The shift is required and $Q=1$ by (2). The integer $i=l-a+1$ in the table is odd since the remainder has to be negative at large negative argument. Thus $1\le i\le b-a$. We have $X=f(Z^D)$ with
$$
            f(z)=A(z)-z^i S_{a-2}(z^b).
$$
Here $f(0)=1$ and $f(1)=2-a<0$. We can again take a root $\alpha\in(0,1)$.

In either possibility for $s$, one of $\alpha,-\alpha$ must be a square modulo 4 in the product of the local integer rings of $K$ above 2. Indeed $r\equiv1\bmod4$. In the unramified quadratic case, at a nonsplit place choose a local integer $c$ of trace one, possible by the surjective residue trace and scaling by a unit. Then $\operatorname{Tr}(c\sqrt{a_0})$ differs from $\sqrt{a_0}$ by an element of twice the local integer ring upstairs since the conjugate of $\sqrt{a_0}$ is its negative. Their squares agree modulo 4. A split place or an actual square needs no extension.

We give the polynomial consequence explicitly. Let $\eta=\pm1$ and suppose $\eta\alpha\equiv w^2\bmod 4$ in this product. Write $g$ for the monic characteristic polynomial over $\mathbb Q_2$ of multiplication by $w$ on $K\otimes\mathbb Q_2$, with coefficients in $\mathbb Z_2$. Taking determinants over the integral lattice, and using the even degree $\phi$, gives
$$
                     f(\eta z^2)\equiv g(z)g(-z)\pmod4 .
$$
Modulo 2 this implies $g\equiv f$ by Frobenius. Replacing $g$ by $f$ on the right preserves the product modulo 4 because the two cross terms after writing $g=f+2h$ cancel modulo 4. Thus
$$
                     f(\eta z^2)\equiv f(z)f(-z)\pmod4 .               \tag{3}
$$

For $i=1$ the linear and quadratic coefficients of $f$ are $-2,0$. The coefficients of $z^2$ in (3) are then $\pm2$ and $-4$, impossible. For $i>1$ the same comparison with coefficients $-1,0$ forces $\eta=1$. Since $ab$ is odd, $A(z)A(-z)=A(z^2)$. Up through degree $i+1$ the correction to $A(z^2)$ on the left is zero. On the right it is $z^i(A(z)-A(-z))$ through that degree, with coefficient $-2$ at $z^{i+1}$. This contradicts (3).

All cases with exactly two odd prime factors and irreducible $\Phi_e(U)$ have been excluded, completing the conditional argument. $\square$

## 6. Reproducible checks

Run the [companion JavaScript](source/TwoOrders-source/verify.mjs) with `node verify.mjs`. It uses no dependencies. The recorded V8 run covered all 45 pairs of distinct odd primes up to 31, checking 1,377 remainders, 804 outer-range evaluations, 528 predicted failures of the congruence (3) and 540 substitutions of powers. For selected nonzero offsets it also tested 768 finite-field reductions. The counts describe overlapping algebra checks. They do not establish the asymptotic argument or its inputs.

The conditional conclusion leaves open the split case with two odd primes, orders with three or more distinct odd primes, and integers outside the specified assumptions on the largest prime and its suppliers.
