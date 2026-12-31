# A split supplier with no shift forces the base five

**Jacob Sussman** · AI-assisted proof draft for review

In [UnitValues](UnitValues.md) an unshifted polynomial label was excluded in the nonsplit case. Here we consider the split case. We show that an unshifted label requires the base prime $r=5$. Even then its first field must contain $\sqrt5$, the larger field must acquire fifth roots of unity, and the first field must satisfy a square-class condition. We do not establish that such labels exist.

The arguments involve a signed Galois action and a reduction at the splitting prime. Simply adjoining square roots as in the nonsplit calculation would introduce a fourth root of $r$ which need not be cyclotomic.

## 1. Setup and result

Use the conditional path construction of [OrderTransfer, Sections 2–4](OrderTransfer.md#2-how-the-polynomial-identities-arise), the [squarefree order restriction](Offsets.md) and the [integrality observation](Conductor.md#2-reaching-a-primitive-integral-polynomial). In particular we assume the rational frame inequality [(F)](Jets.md#2-the-exact-height-input). The [external input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) and these arguments are not independently verified here.

Write $a_p=v_p(N)$, $n_p=a_p+1$, $S_i(z)=1+\cdots+z^i$, and say $p\mid N$ supplies $q$ when $q\mid S_{a_p}(p)$. We work on the countersequence filter of OrderTransfer, with odd $N\to\infty$, $4\nmid\sigma(N)$, $N/\gcd(N,\sigma(N))=N^{o(1)}$, largest prime $q\ge N^\epsilon$ for fixed $\epsilon>0$, $a_q>1$, and a supplier $r$ with $n_r\to\infty$. Use the common $g$ there. Assume the factor selected at $q$ is split, and write
$$
   e=\operatorname{ord}_q(r^{n_r/g})=mD,\qquad
   U=r^u T^h,\qquad U(T_0)=r^{n_r/g},\qquad Z=(r^{u/h}T)^b,\quad b=hD/2 .
$$
Here $e$ is odd, $m$ is its squarefree radical, $r\mid m$, $r\equiv1\bmod4$, $h$ is even, $u$ odd and $(u,h)=1$. The parameters are fixed on the filter. The actual $T_0$ is a growing power of $r$. Put
$$
    \lambda=\sqrt r,\qquad \kappa=r^{(uD-1)/2},\qquad
    Z=\lambda\kappa T^b,\qquad t=\varphi(m),\qquad E=\mathbb Q(\lambda).
$$

Let $\xi$ be a primitive $m$-th root, $\chi$ the Legendre symbol modulo $r$, and $\rho$ one fixed sign. By [Offsets, Section 2](Offsets.md#2-the-polynomial-form) the relevant factor is $B(T)=A(Z)$ with
$$
  A(z)=\prod_{\omega\in\Omega}(z-\omega),\qquad
  \Omega=\{\rho\chi(a)\xi^a:a\in(\mathbb Z/m)^\times\},\qquad
  A(z)A(-z)=\Phi_m(z^2).
$$
It is reciprocal with constant 1. Its even coefficients are integers and its odd coefficients lie in $\lambda\mathbb Z$. The two factors are exchanged by conjugating $\lambda$. Write $Q=B(T_0)/q$.

Take any other supplier $x$ of $q$. By squarefreeness of its order and the remainder rule in OrderTransfer, the possible labels are
$$
      X(T)=\sigma R(Z),\qquad\text{or}\qquad X(T)=B(T)/Q+\sigma R(Z),
      \qquad R(z)=z^{2k}\bmod A(z),\quad 0\le k<m,\quad \sigma=\pm1.    \tag{1}
$$
Indeed the power of $U$ giving its signed residue has exponent divisible by $D$, since its order has odd part dividing $m$. The remainder has the same coefficient types as $A$ by monic division, hence is integral at the actual argument.

**Conditional result.** Suppose $X$ is the first label in (1), and put $f=\sigma R$, $l=\deg f$. For a root $\theta$ of $X$ at a rational specialization on the filter, put
$$
         \alpha=\kappa\theta^b,\qquad K=\mathbb Q(\alpha),\qquad
                         F=\mathbb Q(\theta).
$$
Then $r=5$, $b$ is even, and
$$
     \sqrt5\in K,\qquad \zeta_5\notin K,\qquad
     K(\zeta_5)=K(\sqrt\alpha)\subseteq F,\qquad
     \frac{\alpha}{-(5+\sqrt5)/2}\in K^{\times2}.                        \tag{2}
$$
Here $\zeta_5$ denotes a primitive fifth root. The roots of unity in $F$ have orders dividing 10. In particular the orders modulo $x$ of all its suppliers belong to $\{2,5,10\}$. No claim is made on the second label of (1).

## 2. A necessary root of unity

The label $X$ is irreducible over $\mathbb Q$ and has positive leading coefficient by the path inputs. We have $0<l<t$, $2k\ge t$, and $f(0)\ne0$, since a zero constant or a pure positive power would give a prime divisible by the fixed $r$ at the actual evaluation. Use [Conductor, Section 2](Conductor.md#2-reaching-a-primitive-integral-polynomial) in the variable $r^{u/h}T$. Since $Z$ is its $b$-th power, every root of $f$ is integral. Thus dividing $f$ by its leading coefficient gives an integral polynomial over $E$. As $Z(T_0)$ is integral, the fixed leading coefficient divides $x$ in the integers of $E$ for arbitrarily large primes $x$. It is therefore a unit. The coefficient types imply that $l$ is even and $f$ monic. Hence
$$
        F_0(v)=\lambda^{-l} f(\lambda v)\in\mathbb Z[1/r][v]
$$
is the monic minimal polynomial of $\alpha$ by irreducibility of $X$, and $[F:K]=b$.

The real polynomial $f$ cannot be proportional to $z^l f(1/z)$. Otherwise $f(\omega)=\sigma\omega^{2k}$ on $\Omega$ and closure under inversion give $\omega^{4k-l}$ constant there. Since $l$ is even, comparing the indices 1 and 2 gives $m\mid 4k-l$, so $m\mid 2k-l/2$. Modulo a prime above 2 the $t$ points in $\Omega$ are distinct primitive $m$-th roots. Thus $f(z)-z^{l/2}$ vanishes at all of them in the residue field, impossible since it is monic of degree $l<t$.

By the path argument, $r$ supplying $x$ would require $X\mid U^g-1$. That would put all roots of $f$ on the unit circle and make $f$ reciprocal up to sign, which was just excluded. Each supplier $y$ of $x$ therefore has a label $Y$ of degree at most $bt$ with $Y(\theta)$ of order $\operatorname{ord}_x y>1$. We claim $F$ contains a nonidentity root of unity of odd order.

If not, the only possible supplier has order two and must be the unique Euler prime of odd exponent. Its label $Y$ satisfies $X^{a_x}\mid Y+1$ as in [Conductor, Section 3](Conductor.md#3-an-odd-order-root-is-necessary), since the column at $x$ is filled and $-1$ is a simple root of $S_{a_y}$. The degree comparison
$$
       bt=\deg B\le a_x\deg X\le\deg Y\le bt
$$
uses $B\mid S_{a_x}(X)$. Hence $S_{a_x}(f)$ is proportional to $A$, by injectivity of substitution. Here $x$ is ordinary and $a_x\ge2$ is even. For any nonreal $(a_x+1)$-st root of unity $\zeta$, all roots of $f-\zeta$ lie on the unit circle. This polynomial must be proportional to its conjugate reversal. The multiplier is nonreal by the constant and leading coefficients, so all intermediate real coefficients vanish. Also $|f(0)-\zeta|=1$, giving $f(0)=\pm1$ since it is a nonzero integer and $\zeta$ is nonreal. This makes $x=Z(T_0)^l\pm1$ even, a contradiction.

## 3. The first field away from the base

We show that $K$ contains neither $i$ nor a primitive $p$-th root of unity for an odd prime $p\ne r$.

In either case let $J_1$ be the cyclotomic field asserted to lie in $K$, with degree $d$. The conjugates $b_a$ of the monic minimal polynomial of $\alpha$ over $J_1$ multiply to $F_0$ by the norm identity, have degree $s=l/d$ and are distinct. Index them by the automorphism of exponent $a$ on the generating root. Set
$$
                   B_a(z)=\lambda^s b_a(z/\lambda).
$$
These are monic factors of $f$ and hence have integral coefficients. At every $\omega\in\Omega$ their values are units since the product is $\sigma\omega^{2k}$. For any such factor define
$$
 u_{B_a}(\omega)=\frac{B_a(\omega)}{\overline{B_a(\omega)}},
 \qquad \widetilde B_a(z)=z^s\overline{B_a}(1/z),
$$
with the bar on a polynomial denoting coefficient conjugation. Each $u$ is a root of unity since it is a unit in a cyclotomic field and every conjugate has absolute value one.

For a cyclotomic automorphism $\gamma$ of the compositum of $J_1$ and $\mathbb Q(\xi)$, let $\epsilon_\gamma=\gamma(\lambda)/\lambda$ and let $v$ be its exponent on the generator of $J_1$. Then
$$
     (\gamma B_a)(z)=\epsilon_\gamma^s B_{va}(\epsilon_\gamma z),\qquad
     \gamma(u_{B_a}(\omega))=u_{B_{va}}(\epsilon_\gamma\gamma(\omega)).
$$
The signed action on the arguments is transitive on $\Omega$ by the quadratic Gauss sum description of $\lambda$.

For $J_1=\mathbb Q(i)$ the two $b_a$ are integral at 2 since $F_0$ is. Their coefficients are congruent modulo 2 there, hence so are the scaled factors. Thus $u_{B_1}/u_{B_{-1}}$ is a root of unity congruent to one modulo 2. It is a sign, since a nontrivial odd part survives reduction and $i-1$ has valuation $1/2$ in the normalization $v_2(2)=1$. Inverting a sign has no effect, so transitivity makes it constant on $\Omega$.

For $J_1=\mathbb Q(\zeta_p)$ with odd $p\ne r$, write $\pi=\zeta_p-1$. At $p$ the coefficients of the $b_a$ are integral and $\lambda$ is a unit. Expanding in powers of $1+\pi$ as in [UnitValues, Section 2](UnitValues.md#2-a-root-of-unity-in-the-first-field) gives $B_a=B'+a\pi C'\bmod\pi^2$ with common polynomials $B',C'$ over the integers of $E$ localized at $p$. This uses the integral basis of the prime cyclotomic field. For any indices $a,j$ the ratio $u_{B_a}/u_{B_j}$ reduces to 1 at a chosen prime above $p$, so has $p$-power order. The compositum has squarefree conductor dividing $\operatorname{lcm}(m,p)$, so cannot contain a primitive $p^2$-th root by the degree formula. Expanding the ratio at $\omega$ gives
$$
     1+(a-j)\pi\left(\frac{C'(\omega)}{B'(\omega)}
                  +\frac{C'(\omega^{-1})}{B'(\omega^{-1})}\right)
                    \pmod{\pi^2}.
$$
The denominators are units. Comparison with $(1+\pi)^c$ first for one distinct pair, then for the others, gives $u_{B_a}/u_{B_j}=\zeta_p^{c_\omega(a-j)}$ with the same $c_\omega\bmod p$ for all pairs. The signed action multiplies the exponent on both sides by $v$, so $c_\omega$ is constant by transitivity.

Thus for each $a\ne j$ there is a constant $\nu$ such that
$$
                    B_a\widetilde B_j-\nu B_j\widetilde B_a
$$
vanishes on $\Omega$. It has degree at most $2s\le l<t$, hence vanishes identically. Coprimality forces $B_a$ proportional to its conjugate reversal. Multiplying over $a$ makes $f$ proportional to its reversal, a contradiction.

## 4. A place at the base

**Lemma.** There exists a place of $K$ at $r$ whose ramification index $e_0$ is $2\bmod4$ and for which $\alpha$ has integer-normalized valuation $-e_0/2$.

Reduce over $E$ at $\lambda=\sqrt r$, and put $n=m/r$, $B_0(y)=\Phi_n(y)\bmod r$, $d_0=\varphi(n)$, $a=(r-1)/2$. In characteristic $r$,
$$
   A(z)\equiv B_0(z^2)^a,\qquad f(z)\equiv H(z^2),\qquad
                H(y)=\sigma(y^k\bmod B_0^a).
$$
Indeed the two signed factors coincide after reduction and their product is $B_0(z^2)^{r-1}$, so monicity determines the common reduction. The polynomial $H$ has degree $l/2<ad_0$ by monicity. It has nonzero constant because $f(0)\equiv x\bmod r$ at the actual evaluation and $x\ne r$.

We claim $H$ has a root of odd multiplicity over $\overline{\mathbb F}_r$. Otherwise $H=h^2$ there. By logarithmic differentiation of the congruence $h^2\equiv\sigma y^k\bmod B_0^a$,
$$
                 B_0^{a-1}\mid 2y h'-k h.
$$
The polynomial $h$ is coprime to $B_0$ and $\deg h<ad_0/2\le(a-1)d_0$ since $a\ge2$. Hence the derivative expression vanishes. The nonzero constant gives $r\mid k$ and $H(y)=H_1(y^r)$ with $2\deg H_1<d_0$. At all primitive $n$-th roots $u$ we have $H_1(u)=\sigma u^{k/r}$ by the permutation $u\mapsto u^r$. Let $j=\deg H_1$. Then
$$
               y^j H_1(y)H_1(1/y)-y^j
$$
vanishes at all $d_0$ such roots. Its degree is smaller than $d_0$, so it vanishes identically. This forces $H_1$ to be a monomial and, by the nonzero constant, a constant. That contradicts $\deg H=l/2>0$.

Choose a root of $H$ of odd multiplicity. It is nonzero, so a square root of it has the same odd multiplicity in the reduction of $f$. After extending $\mathbb Q_r(\lambda)$ by a finite unramified extension containing the required residue, lift the corresponding primary factor by Hensel's lemma. Its degree is odd, so it has an irreducible factor of odd degree. The field generated by one root $z_0$ of that factor over the enlarged local field has absolute ramification index twice an odd number. The root is a unit and $z_0/\lambda$ is a root of $F_0$. In the subfield generated over $\mathbb Q_r$ by $z_0/\lambda$ the absolute index therefore divides twice an odd number and is even by the valuation $-1/2$. This gives the required place, proving the lemma. $\square$

In particular $\zeta_r\notin K$, since $4\mid r-1$ and $r$ is totally ramified in the prime cyclotomic field. Together with Section 3 this leaves only $\pm1$ in $K$.

## 5. The radical lift

Let $\mathcal C$ denote the union of the cyclotomic fields and set $L_1=F\cap K\mathcal C$. We have $[F:K]=b$ and $\theta^b=\alpha/\kappa$. By the radical lemma in [FiniteOrders, Section 9](FiniteOrders.md#9-uniform-bounds-for-two-generations-of-suppliers), writing $v=[L_1:K]$ gives
$$
                 v\mid b,\qquad L_1=K(\theta^{b/v}),\qquad
                 (\alpha/\kappa)^2\in K^{\times v},
$$
since the only roots of unity of $K$ are $\pm1$. Also $L_1/K$ is abelian and contains $\mu_v$, by normality and the full degree of the binomial. Every prime $p\mid v$ satisfies $\zeta_p\in K$. Indeed $K(\theta^{b/p})/K$ is abelian of degree $p$, so contains $\zeta_p$, whose degree over $K$ divides both $p-1$ and $p$. It follows that $v$ is a power of two.

At the place of Section 4 the valuation of $\alpha/\kappa$ is odd, since $\kappa$ is a rational power of $r$ with integer exponent. Therefore $v\mid2$. By Section 2 there is a new root of odd prime order, so $v=2$ and
$$
                        L_1=K(\sqrt{\alpha/\kappa})
$$
ramifies at this place. Any root of unity of order prime to $r$ generates an unramified extension there and must already belong to $K$. Thus $L_1$ contains $\zeta_r$. The absolute ramification index at the chosen place upstairs is $2e_0$, divisible by four but not by eight. Since $r-1\mid2e_0$, it has exactly two factors of two counted with multiplicity.

We next rule out any odd prime factor of $r-1$. More generally suppose a real cyclic field $J_1\subset K$ of odd prime degree $p$ is contained in $\mathbb Q(\zeta_{r^2})$. As this cyclotomic field has degree $r(r-1)$, we have $p\mid r-1$ or $p=r$. Form the $p$ monic conjugate factors of $F_0$ over $J_1$ and scale them by $\lambda$ as in Section 3, to give monic factors of $f$ of degree $s=l/p$. We show that the coefficients of any two such scaled factors differ by elements of valuation strictly greater than $1/(r-1)$, with the normalization $v_r(r)=1$.

Indeed $J_1$ is totally ramified at $r$. Its ramification degree $p$ is odd, so $\lambda$ is outside $J_1$. Each coefficient at distance $j$ below the leading term has the form $\lambda^j a$ with $a\in J_1$, integral after scaling. If $j$ is even, this is an integer of the local field $J_1$ at $r$ in the sense of its valuation ring. Its conjugates differ by elements of valuation at least $1/p$. If $j$ is odd the valuation of the scaled coefficient is at least $1/(2p)$, since the valuation of $a$ is in $(1/p)\mathbb Z$. For $p\mid r-1$ both bounds suffice as $4p\mid r-1$.

If $p=r$, an automorphism of $J_1$ acts trivially on every quotient of successive powers of the local maximal ideal, including the quotients for negative integer powers of that ideal. In detail, the residue of the quotient of the conjugate of a uniformizer by the uniformizer defines a homomorphism from a group of order $r$ into $\mathbb F_r^\times$, necessarily trivial. Units also have unchanged residues. Thus $v_r(\gamma a-a)\ge v_r(a)+1/r$ for nonzero $a$ and every such automorphism $\gamma$. For integral elements of valuation zero one can subtract a rational integer with the same residue first. The resulting lower bounds for differences of scaled coefficients are $2/r$ in even positions and $3/(2r)$ in odd positions. Both exceed $1/(r-1)$.

Since all scaled factors take unit values on $\Omega$, their $u$-ratios as in Section 3 are roots of unity differing from one by valuation greater than $1/(r-1)$. Such a root is one, since roots of order prime to $r$ inject under reduction and $v_r(1-\zeta_{r^a})=1/\varphi(r^a)$ for primitive roots. As $2s<t$, the final degree comparison of Section 3 forces reciprocity of $f$, impossible. This excludes $J_1$.

If an odd prime $p$ divides $r-1$, the unique degree-$p$ subfield of $\mathbb Q(\zeta_r)$ is real. It lies in $L_1$, hence in $K$ since its degree is odd and $[L_1:K]=2$. This contradicts the exclusion just proved. We obtain $r-1=4$, so $r=5$. Likewise $\zeta_{25}\in L_1$ would put the real degree-five subfield of $\mathbb Q(\zeta_{25})$ inside $K$. Thus the orders in $F$ divide 10.

Finally $[K(\zeta_5):K]=2$ implies that $K$ contains the unique quadratic subfield $\mathbb Q(\sqrt5)$ of $\mathbb Q(\zeta_5)$. Now $\kappa$ is a square in $K$. For $\zeta_5=e^{2\pi i/5}$ one has $(\zeta_5-\zeta_5^{-1})^2=-(5+\sqrt5)/2$. Equality of the two quadratic extensions of $K$ gives (2), as claimed. $\square$

## 6. A finite exclusion at five

We now give three necessary tests for the remaining $r=5$ case, independently of the size of $Q$. First, taking norms of the square class in (2) gives
$$
      5^{-l/2} f(0)=N_{K/\mathbb Q}(\alpha)\in 5^{l/2}\mathbb Q^{\times2}.
$$
Thus $f(0)$ is a positive integer square. Second, $x\equiv1\bmod5$. Indeed the fixed irreducible $X$ has a simple root modulo $x$ at $T_0$ for large specializations, since denominators and discriminant are fixed and $x\to\infty$. Thus $F$ embeds in $\mathbb Q_x$ and contains $\zeta_5$, forcing $5\mid x-1$. Hence $f(0)\equiv1\bmod5$.

Third, $K(\sqrt\alpha)/K$ is unramified above 2 by (2). Also $\alpha$ is integral there as $F_0$ is monic over $\mathbb Z_2$. At a nonsplit place above 2 take a local integer $c$ upstairs of trace one, using surjectivity of residue trace and dividing by a unit. Then $\operatorname{Tr}(c\sqrt\alpha)$ differs from $\sqrt\alpha$ by a multiple of 2 upstairs, so its square agrees with $\alpha$ modulo 4, also downstairs. At split places the square root is already present. As in [Conductor, Section 4](Conductor.md#4-two-tests-on-f), we get
$$
                      F_0(v^2)\equiv F_0(v)F_0(-v)\pmod4.               \tag{3}
$$
In detail, on the product of integer rings over 2 let $H$ be the characteristic polynomial of multiplication by such a square root modulo 4. Then $F_0(v^2)\equiv H(v)H(-v)\bmod4$ by determinants and even degree. Modulo 2, Frobenius gives $H\equiv F_0$. Substituting $H=F_0+2G$ shows that the product is unchanged modulo 4 on replacing $H$ by $F_0$.

The [checker](source/SplitUnits-source/verify.mjs) runs with `node verify.mjs`. For every odd squarefree $m=5n\le4095$, it computes one $A$ by Newton sums. Choose the sign $\rho$ making the odd sums $\sqrt5\,\chi(j)c_n(j)$, where $c_n(j)$ is the Ramanujan sum. This formula follows by separating indices modulo 5 and $n$ and using the quadratic Gauss sum, absorbing the fixed character of $n$ into $\rho$. Even sums are $c_m(j)$. It computes the remainders by successive multiplication by $z$ and reduction and checks the return to 1. It suffices to test $t\le 2k<2m$.

Remove $\sqrt5$ from the odd-degree coefficients of the even-power remainders. After choosing $\sigma$ for monicity, the resulting array gives $F_0$ modulo 4, as all powers of 5, including negative ones, are 1 modulo 4. The other choice of $\rho$ replaces $F_0(v)$ by $F_0(-v)$, so both signs on the left of (3) are checked. Before the reduction to small residues the separate polynomial coefficient magnitudes after this removal are checked to be below $10^7$. Newton sums have magnitude at most $t$, so their accumulations are bounded by $5t^2\cdot 10^7<2^{53}$, and the single reduction products by $5\cdot10^{14}$. Squareness is checked with an integer product after rounding.

| Stage | Count |
|---|---:|
| Odd squarefree orders divisible by five through 4095 | 279 |
| Even exponents $t\le 2k<2m$ | 374,469 |
| Positive even remainder degree and unit leading coefficient up to sign | 39,835 |
| Odd evaluation | 926 |
| Positive square constant after normalization | 130 |
| Constant also 1 modulo 5 | 130 |
| Passing (3) with either choice of factor | 0 |

These are Node run counts. The computation excludes the unshifted split case through this cutoff under the stated path assumptions. It says nothing about larger orders at five or about shifted labels. In particular the bounded cofactor argument for the shifted case should not be applied to this unshifted label.
