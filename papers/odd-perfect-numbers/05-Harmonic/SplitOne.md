# Excluding the unit cofactor in the split case

**Jacob Sussman** · AI-assisted proof draft for review

We rule out the first alternative in [SplitOrders, Section 6](SplitOrders.md#6-conditional-application-to-shifted-labels) under its arithmetic assumptions. The same radical would have to represent a cubic character at two places above $r$. The required valuations agree modulo three, while the character requires opposite nonzero residues.

Together with [FiniteOrders](FiniteOrders.md) and SplitOrders this gives **absolute finite lists of polynomial forms for two generations of suppliers** in the stated regime. A prime parameter still grows through these forms. No list is explicitly computed. The result does not prove finiteness or nonexistence of odd perfect numbers.

## 1. Hypotheses and notation

Use the countersequence argument and conditional inputs of [OrderTransfer](OrderTransfer.md#2-how-the-polynomial-identities-arise), [SplitUnits](SplitUnits.md#1-setup-and-result) and [SplitOrders](SplitOrders.md#6-conditional-application-to-shifted-labels), including the rational frame inequality [(F)](Jets.md#2-the-exact-height-input). We have not independently verified the [external input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) or the full chain of earlier drafts.

Write $a_p=v_p(N)$, $n_p=a_p+1$, $D_N=N/\gcd(N,\sigma(N))$. Say $p\mid N$ supplies $q$ if $q\mid\sigma(p^{a_p})$. On the filter $N$ tends to infinity through odd integers, $4\nmid\sigma(N)$, $D_N=N^{o(1)}$, the largest prime $q\mid N$ satisfies $q\ge N^\epsilon$ for fixed $\epsilon>0$, $a_q>1$, and $r$ supplies $q$ with $n_r\to\infty$. There is at least one other supplier $x$ of $q$. Every supplier contributes once to $q$.

Suppose we are in the split construction. With the common divisor $g$ of $n_r$ chosen there, put $w=n_r/g$ and $e=\operatorname{ord}_q(r^w)=mD$, where $e,w$ are odd and $m=\operatorname{rad}(e)$. We have $r\mid m$, $r\equiv1\bmod4$. By [SplitOrders, Section 9](SplitOrders.md#9-ruling-out-the-unshifted-case-without-an-order-cutoff), $r-1$ has an odd prime divisor, so $r\ge13$, and every $x\ne r$ supplying $q$ has a shifted label.

Use the rational path coordinate
$$
 U=r^uT^h,\quad T_0=r^{(w-u)/h},\quad Z=Z(T)=\lambda\kappa T^b,\quad
 h\text{ even},\quad (u,h)=1,\quad b=hD/2,
$$
with growing integer $T_0$ and $Z(T_0)=r^{wD/2}$. Put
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

Fix one such $x\ne r$ and use the even exponent convention of SplitOrders. There are a sign $\sigma$ and an even $k$ with $t\le k<2m$ such that
$$
 R=z^k\bmod A,\quad f=A+\sigma Q R,\quad X(T)=f(Z(T))/Q,\quad
 x=X(T_0),\quad x/q\to1 .                                               \tag{1}
$$
Here $Q$ is odd, prime to $r$ and fixed on the filter. In fact $Q\equiv1\bmod r$ by the two alternatives of SplitOrders, Section 6. For a root $\theta$ of the irreducible path label $X$ at rational specialization put
$$
 \alpha=\kappa\theta^b,\quad K=\mathbb Q(\alpha),\quad F=\mathbb Q(\theta),
 \qquad F_0(v)=\lambda^{-t}f(\lambda v)\in\mathbb Z[1/r][v].
$$
Then $F_0$ is monic irreducible, $[K:\mathbb Q]=t$ and $[F:K]=b$. The value $f(0)$ is a unit at $r$ by $f(Z(T_0))=Qx$.

As in [SplitOrders, Section 7](SplitOrders.md#7-no-shared-prime-in-the-shifted-case), reciprocity of $f$ up to sign would imply $m\mid 2k-t$ by evaluation at $\omega,\omega^{-1}$. But $2k-t$ is a positive multiple of four below $4m$. Thus $r$ cannot supply $x$, since that would force all roots onto the unit circle by the path identity. The following consequences there do not require any prime shared by $Q,m$.

* Each of the $a_x$ suppliers $y$ of $x$ contributes once and has a rational polynomial label $Y(T)$ of degree at most $bt$, with $Y(\theta)$ of order $\operatorname{ord}_x y>1$ dividing $n_y$. These roots are distinct since the residues of the odd primes $y\le q<2x$ are distinct. At most one supplier has even order, since at most one prime has odd exponent.
* $F$ has a nonidentity root of odd order. Indeed if $x$ has odd exponent then all its suppliers have even exponent. Otherwise $a_x\ge2$.
* The order of $x$ modulo $q$ divides $a_x+1$ and has odd part $m/\gcd(m,k)>1$ by (1). In fact $Z(T_0)^2$ has order $m$ modulo $q$, and $0<k<2m$ is even.

**Claim.** The cofactor $Q$ cannot equal one. We first exclude $\zeta_r\in F$ for either cofactor case.

## 2. Ramification at the base

Write $n=m/r$, $a=(r-1)/2$, $d=\varphi(n)$ and $P_0(y)=\Phi_n(y)\bmod r$. Reducing at $\lambda$ gives
$$
 A(z)\equiv P_0(z^2)^a,\qquad f(z)\equiv H(z^2),\qquad
 H(y)\equiv\sigma y^{k/2}\pmod{P_0^a}.
$$
The first identity follows by comparing the two monic factors of $\Phi_m(z^2)$ after reduction. Here $\deg H=ad$ and $H(0)\ne0$.

We cannot have $yH'-(k/2)H=0$. Indeed this would force $r\mid k$ by the constant term, and $H(y)=H_1(y^r)$ with $j=\deg H_1>0$ and $2j<d$. At every primitive $n$-th root $v$ we get $H_1(v)=\sigma v^{k/(2r)}$, since raising to $r$ permutes these roots. Thus $y^j H_1(y)H_1(1/y)-y^j$ vanishes at all $d$ roots. Its degree is too small, and an identity is impossible by its constant term.

For $\ell=2,3$ or any odd prime $\ell\mid r-1$, $H$ is not an $\ell$-th power over the algebraic closure. Otherwise write $H=h_0^\ell$. Differentiation shows that
$$
      P_0^{a-1}\mid yH'-(k/2)H .
$$
Cancel $h_0^{\ell-1}$, coprime to $P_0$. The remaining degree is at most $ad/\ell<(a-1)d$, contradicting nonvanishing.

Choose a root of multiplicity prime to $\ell$. Its square roots retain that multiplicity. Over a finite unramified extension of $\mathbb Q_r(\lambda)$ containing the required residue, lift the primary factor of the reduction of $f$ by Hensel's lemma. Some irreducible factor has degree prime to $\ell$. Its root $z_0$ is a unit, and $z_0/\lambda$ gives a place of $K$ with valuation of $\alpha$ equal to $-1/2$ in the normalization giving $r$ value one. The absolute ramification index $e_0$ is even and divides twice a number prime to $\ell$. Thus for $\ell=2$ we can choose a place with $e_0\equiv2\bmod4$, and for each indicated odd $\ell$ a place with $\ell\nmid e_0$.

In integer normalization we have
$$
                     \operatorname{ord}(\alpha/\kappa)=-e_0uD/2.       \tag{2}
$$
At the first place this is odd. Whenever the valuation is prime to $\ell$, all ramification indices up to $F$ absorb the full $\ell$-part of $b$, since $\theta^b=\alpha/\kappa$. If $K\subseteq J\subseteq F$ and $J/K$ is unramified at that place, sum the local degrees up to $F$ above any one place of $J$ there. They all contain that full part, so it divides $[F:J]$. Hence $\ell\nmid[J:K]$.

## 3. Opposite valuations in a cyclotomic extension

Let $\mathcal C$ be the union of the cyclotomic fields. By the radical lemma of [FiniteOrders, Section 9](FiniteOrders.md#9-uniform-bounds-for-two-generations-of-suppliers),
$$
      L=F\cap K\mathcal C,\quad v=[L:K]\mid b,\qquad
      L=K(\theta^{b/v}),\qquad (\alpha/\kappa)^{|\mu(K)|}\in K^{\times v}.
$$
Here $\mu(K)$ is the group of roots of unity in $K$. The extension $L/K$ is abelian. Each prime $p\mid v$ gives a Galois subextension $K(\theta^{b/p})/K$ of degree $p$. It contains $\zeta_p$, which therefore lies in $K$ since its degree over $K$ divides both $p$ and $p-1$.

Suppose $\zeta_r\in F$. Choose an odd prime $p\mid r-1$. The degree-$p$ subfield $J$ of $\mathbb Q(\zeta_r)$ is totally ramified at $r$, so it cannot be contained in $K$ by Section 2. Thus $KJ/K$ has degree $p$, so $p\mid v$ and $E_p=\mathbb Q(\zeta_p)\subset K$. The prime $r$ splits completely in $E_p$.

**Every prime of $E_p$ over $r$ has a place of $K$ above it with $p\nmid e_0$.** To prove this, factor $F_0$ into the $p-1$ conjugates $b_i$ of the monic minimal polynomial of $\alpha$ over $E_p$. Their product equals $F_0$ by the norm identity. Put $s=t/(p-1)$, $B_i(z)=\lambda^s b_i(z/\lambda)$. The $B_i$ are integral monic factors of $f$. At a fixed embedding at $r$, the coefficients at odd distance $j$ from the leading term have positive valuation, since they are integral and of the form $\lambda^j c$ with $c\in E_p$ of integer valuation. Since $f(0)$ is a unit at $r$, so is each $B_i(0)$. If $s$ were odd, this coefficient would have positive valuation by the preceding argument. Thus $s$ is even. Reduction gives $B_i(z)\equiv h_i(z^2)$ with $\deg h_i=ad/(p-1)$ and $H=\prod h_i$.

If $h_i=h_0^p$, then $h_0^{p-1}$ divides $yH'-(k/2)H$. Cancel it as in Section 2. The remaining degree is at most $ad(1-1/p)<(a-1)d$ since $4p\mid r-1$ gives $a\ge2p$. This is impossible. Thus each factor has a root of multiplicity prime to $p$ after reduction. The Hensel argument of Section 2 applied to each $B_i$ gives the asserted places, since the $b_i$ correspond precisely to the different embeddings of $E_p$ into $\mathbb Q_r$.

**Uniqueness of the degree-$p$ extension.** Write $p^i\parallel v$. The degree-$p^i$ subextension generated by $\beta=\theta^{b/p^i}$ is cyclic. Indeed, some automorphism sends $\beta$ to $\zeta_{p^i}\beta$ and acts on the root of unity by an exponent $c\equiv1\bmod p$. Its $j$-th iterate has multiplier exponent $1+c+\cdots+c^{j-1}$, of $p$-adic valuation $v_p(j)$ by lifting the exponent. Thus its order is $p^i$. As $L/K$ is abelian and the remaining degree is prime to $p$, we have
$$
                         KJ=K(\theta^{b/p}).
$$

**Contradiction.** Diagonalize a generator of $\operatorname{Gal}(E_pJ/E_p)$, taking an eigenvector $z_1$ with eigenvalue a primitive $p$-th root. Thus $\delta=z_1^p\in E_p$ and $E_pJ=E_p(z_1)$. Complex conjugation commutes with the generator, so $z_1\overline{z_1}\in E_p$, giving $\delta\bar\delta\in E_p^{\times p}$. At conjugate primes of $E_p$ above $r$, the valuations of $\delta$ are opposite modulo $p$ and nonzero. Indeed $J$ is totally ramified there, whereas a valuation divisible by $p$ would allow removal of a $p$-th power locally, leaving a unit whose $p$-th roots generate unramified extensions by $p\ne r$.

Over $K$, the powers $1,z_1,\ldots,z_1^{p-1}$ are an eigenbasis with distinct eigenvalues. The element $\theta^{b/p}$ is an eigenvector outside $K$, so
$$
                    \alpha/\kappa=\delta^j c_1^p,\qquad
                 1\le j<p,\qquad c_1\in K^\times .
$$
At each prime $\mathfrak p$ of $E_p$ above $r$ use the place of $K$ just constructed. Its relative index is $e_0$ since $r$ splits in $E_p$. Taking valuations, dividing by $e_0$ modulo $p$ and using (2) gives
$$
                   -uD/2\equiv j\operatorname{ord}_{\mathfrak p}(\delta)
                         \pmod p .
$$
This contradicts the two opposite nonzero residues. Thus $\zeta_r\notin F$, regardless of $Q$.

## 4. Unit values when the cofactor is one

Assume $Q=1$ through Section 6. We prove that the only possible odd prime order in $F$ is three, and that $\zeta_3\in K$.

For an abelian field $J\subset K$ form the conjugate factors $B_i$ as in Section 3 with $s=t/[J:\mathbb Q]$. Every $B_i(\omega)$ for $\omega\in\Omega$ is a unit since their product is $\sigma\omega^k$. Use
$$
 u_i(\omega)=B_i(\omega)/\overline{B_i(\omega)},\qquad
 B_i^*(z)=z^s B_i(1/z),\qquad \widetilde B_i=\overline{B_i^*}.
$$
All the $u_i$ are roots of unity by integrality and absolute value one under every embedding of the abelian compositum. For an automorphism $\gamma$ of that compositum write $\epsilon_\gamma=\gamma(\lambda)/\lambda$. The signed action on the arguments is $\omega\mapsto\epsilon_\gamma\gamma(\omega)$, transitive by the Gauss sum for $\lambda$, and $\gamma B_i(z)=\epsilon_\gamma^s B_{\gamma i}(\epsilon_\gamma z)$ with the automorphism applied to the coefficients on the left.

If $u_i/u_j=\nu$ is constant on $\Omega$ for $i\ne j$, then
$$
                    B_i\widetilde B_j-\nu B_j\widetilde B_i
$$
vanishes there. If $2s<t$ this is an identity. The same holds for $2s=t$ when $J$ is real and $\nu=1$, since it then vanishes also at 1. Coprimality forces $B_i$ proportional to $\widetilde B_i$. This propagates to all factors by the signed action. Their product $f$ would be reciprocal up to sign, which is impossible.

We apply this test three times.

1. If $J=\mathbb Q(\zeta_p)$ for an odd prime $p\ne r$, the expansion of [SplitUnits, Section 3](SplitUnits.md#3-the-first-field-away-from-the-base) gives $u_i/u_j=\zeta_p^{c(i-j)}$ with $c$ independent of $\omega$ and indices given by exponents on $\zeta_p$. Indeed the coefficients before scaling are integral at $p$, the scaling is by a unit, and the compositum has squarefree conductor. Reduction forces a $p$-th root, comparison modulo $(\zeta_p-1)^2$ makes its exponent linear in $i-j$, and the signed action makes the slope constant. The expansion uses only the unit values and coefficient action above. Hence $p=3$ by the degree test.
2. A real quadratic $J$ ramified at any $p\ge5$, $p\ne r$, is impossible. At $p$ the integral conjugate coefficients before scaling differ by elements of valuation at least $1/2$ with $v_p(p)=1$, by total ramification. This holds after scaling and for the conjugated factors. Thus $u_i/u_j$ differs from 1 by valuation greater than $1/(p-1)$ and must equal 1. Here roots of unity of order prime to $p$ inject into the residue field, and $v_p(1-\zeta_{p^a})=1/\varphi(p^a)$.
3. The real cubic subfield of $\mathbb Q(\zeta_9)$ is likewise impossible. It is totally ramified at 3 and the differences in question have valuation at least $2/3>1/2$. In fact after subtracting an integer with the same residue, each integral coefficient has valuation at least $1/3$. The group acts trivially on the first quotient of the maximal ideal by its square since its order is three and $\mathbb F_3^\times$ has order two. Scaling is by a unit. In particular $\zeta_9\notin K$.

By Section 3 every prime divisor of $v$ is now 2 or 3. For an odd prime $p$ with $\zeta_p\in F$ we know $p\ne r$, so $K(\zeta_p)/K$ is unramified above $r$ and has odd degree by Section 2. For $p=3$ this already implies $\zeta_3\in K$. For $p\ge5$ the degree is greater than one, so $3\mid v$ and again $\zeta_3\in K$. The quadratic Gauss subfield of $\mathbb Q(\zeta_p)$ lies in $K$ by odd relative degree. For $p\equiv1\bmod4$ this gives $\sqrt p\in K$, and for $p\equiv3\bmod4$ it gives $\sqrt{-p}\in K$, hence $\sqrt{3p}\in K$ using $\sqrt{-3}\in K$. Both violate the real quadratic exclusion. Since some odd prime order must occur, the assertion follows.

## 5. A signed polynomial in characteristic three

We need a coefficient fact. Let $M$ be odd and squarefree, $r\mid M$, $3\nmid M$, with $r\ge13$ as before. Reduce either $A_{M,\pm1}$ at a prime above three to $G(z)$ of degree $s=\varphi(M)$. Then **each exponent class modulo three has a nonzero coefficient**.

Indeed degrees $0,1,s-1,s$ have nonzero coefficients by reciprocity and the quadratic Gauss sum. It suffices to consider $s\equiv1\bmod3$ and show that $G''\ne0$, which gives class 2. In this case all primes of $M$ are 2 modulo 3, so in particular $r\equiv-1\bmod3$.

Assume $G''=0$. Write
$$
              -zG'/G=\sum_{j\ge1} p_j z^j .
$$
The $p_j$ are the power sums of the roots by reciprocity. Differentiating the series gives
$$
               (j-1)p_j=\sum_{i=1}^{j-1}p_i p_{j-i}.                  \tag{3}
$$
For even $j$, $p_j$ is the reduction of the Ramanujan sum $c_M(j)$. For odd $j$, $p_j$ is the reduction of $\pm\lambda\chi(j)c_{M/r}(j)$ with fixed sign by separating the indices modulo $r$ and $M/r$. Here $c_n(j)=\prod_{p\mid n,\ p\mid j}(p-1)\prod_{p\mid n,\ p\nmid j}(-1)$ for squarefree $n$. Thus $p_1^2=p_3^2=-1$, $p_2=p_4=p_6$, and $p_5\ne0$ since $r>5$ and the possible factor $5-1$ is nonzero modulo three. Equation (3) at 2 gives $p_2=-1$. At 6 it gives $1=2p_1p_5+2-1$, impossible. This proves the fact.

## 6. The Eisenstein field and the final count

Let $B,\bar B$ be the two scaled factors over $\mathbb Q(\zeta_3)$, $s=t/2$ and $c=B(0)$. As in [UnitCofactor, Section 5](UnitCofactor.md#5-the-eisenstein-field), we have
$$
                    B B^*=\nu z^s+c A,\qquad \nu\in\mu_6 .            \tag{4}
$$
In detail, $f(\omega)f(\omega^{-1})=1$ gives $u_B/u_{\bar B}=(B(\omega)B(\omega^{-1}))^2\in\mu_3$ by Section 4. Thus the product inside the square belongs to $\mu_6$. It is constant under the signed action fixing $\zeta_3$, since the sign multipliers on the two factors cancel. If $3\nmid m$ that action is transitive. Otherwise the two orbits distinguished by indices modulo three are exchanged by inversion, leaving the product unchanged. This gives (4) by degree and the constant term.

Suppose $m=3M$. Work in the residue field at a prime above three, using subscript 0. The signed factor identity of [SplitOrders, Section 6](SplitOrders.md#6-conditional-application-to-shifted-labels) gives $A_0=G^2$ for $G$ the reduction of $A_{M,\rho\chi(3)}$. Indeed
$A_{M,\rho}(z^3)=A_{M,\rho\chi(3)}(z)A_{m,\rho}(z)$ and Frobenius acts on $\lambda$ by $\chi(3)$. We have $B_0=\bar B_0$ by total ramification in the Eisenstein field and identical scaling. Hence
$$
                    B_0^2=f_0\equiv\sigma z^k\pmod{G^2}.
$$

We have $c_0\ne0$. Otherwise (4) makes $B_0$ monomial, giving $G^2\mid z^t-\sigma z^k$. Comparing values at inverse signed roots of $G$ gives $M\mid k-t$, since $k-t$ is even and the squares of these roots have order $M$. Differentiating gives $3\mid k-t$. Hence $2m\mid k-t$ and $k=t$, $\sigma=1$. This makes $f=z^t$ already in characteristic zero, contrary to $f(0)\ne0$.

Differentiate the congruence modulo $G^2$, use coprimality of $B_0$ with $G$, and compare leading terms. We get
$$
            z B_0'-(k/2)B_0=(s-k/2)G .
$$
The left side misses the class $k/2$ modulo three. By Section 5 the right side must be zero. Since $c_0\ne0$, both $k/2$ and $s$ vanish modulo three and $B_0$ and its reversal are cubes. This contradicts (4), whose right side has nonzero linear coefficient after reduction. We have proved $3\nmid m$.

Now $\zeta_9\in F$ would give the cubic extension $K(\zeta_9)/K$ by Section 4. Thus $3\mid b=hD/2$. Since $3\nmid m$, we have $3\nmid D$, so $3\mid h$ and $3\nmid uD$. At the place with $3\nmid e_0$ from Section 2, (2) is prime to three. This rules out the cubic extension, which would be unramified at $r$.

It follows that every supplier of $x$ of odd order has order three. At most two such suppliers occur, along with at most one of even order. Thus $a_x\le3$, while $\operatorname{ord}_q x\mid a_x+1$ has nonidentity odd part dividing $m$. That would require $3\mid m$, a contradiction. **This excludes $Q=1$.** $\square$

## 7. Uniform bounds for both constructions

**Conditional corollary.** Assume the inputs of Section 1 and [FiniteOrders, Section 9](FiniteOrders.md#9-uniform-bounds-for-two-generations-of-suppliers), including the earlier nonsplit analysis. There exist absolute constants $C,\gamma>0$ and a finite list of rational polynomials with the following property. For every $\epsilon>0$ there are $K_*,N_0,\delta>0$. For odd $N>N_0$ with $4\nmid\sigma(N)$ and $D_N<N^\delta$, suppose the largest prime $q\mid N$ satisfies $q\ge N^\epsilon$ and $a_q>1$. Suppose $r$ supplies $q$ with $n_r>K_*$. Then one can choose $g\mid n_r$, $g\le K_*$, so that with
$$
     e=\operatorname{ord}_q(r^{n_r/g}),\quad m=\operatorname{rad}(\operatorname{oddpart}(e)),
     \quad D=\operatorname{oddpart}(e)/m
$$
the following hold.

* $n_r=gaP$ with $P$ prime outside $ga$. The data $r,a,e,m,D,Q$ are bounded by $C$, where $Q>1$ is the cofactor of the appropriate construction. In the nonsplit case $q=\Phi_{eP}(r^a)$ and $Q=\Phi_e(r^a)$. In the split case $q=A_{mP,\rho}(r^{aD/2})$ and $Q=A_{m,\rho\chi(P)}(r^{aD/2})$.
* For each other supplier $x$ of $q$ we have $a_q,a_x\le C$ and $0<q-x<q^{1-\gamma}$. Every supplier $y$ of $x$ satisfies $y\ge q^\gamma$ and $\operatorname{ord}_x y\le C$.
* For each such $x$, some positive integer $v\le C$ gives $q,x$ and all these $y$ as values of polynomials from the list at a common argument. This is $r^{\lfloor DaP/v\rfloor}$ in the nonsplit case and $r^{\lfloor (DaP-1)/(2v)\rfloor}$ in the split case.

**Proof.** Use the countersequence argument with $K_*,N_0\to\infty$ and $\delta\to0$ for fixed $\epsilon$. The nonsplit conclusions are those of FiniteOrders. For the split construction, Sections 1–6 and [SplitOrders, Sections 6–9](SplitOrders.md#6-conditional-application-to-shifted-labels) leave only the displayed formula with $P\to\infty$ and absolute finite choices of $r,a,e,m,D,k,Q$ and the signs. Here $a$ is the bounded factor of $w$ in SplitOrders, distinct from the temporary notation of Sections 2–3. The common $g$ is fixed on the filter. At each actual argument there are at most $2m$ possible labels for $x$, and $a_q$ is one more than their occupied count. The gap follows from $\deg R<t$ in (1) by taking $\gamma$ small enough for this finite list.

We adapt the last step of FiniteOrders to the scaled coordinate. With $L,v$ as in Section 3 let $d_1=|\mu(K)|$. The fields $K$ belong to a finite list since $F_0$ does. At any place of $K$ over $r$ of absolute index $e_0$ we have (2), since $f$ is monic integral with unit constant at $r$. Taking valuations in the radical lemma gives
$$
             2v\mid d_1 e_0 uD,\qquad 2v\mid hD,\qquad
             2v\le d_1 e_0 D ,
$$
using $(u,h)=1$. Hence $v$ is absolutely bounded even though $h$ need not be. Put $c_0$ equal to the least nonnegative residue of $(uD-1)/2$ modulo $v$ and set
$$
          W(T)=r^{((uD-1)/2-c_0)/v}T^{b/v},\quad
          \eta=W(\theta),\qquad \alpha=r^{c_0}\eta^v .
$$
Then $W(T_0)=r^{\lfloor (DaP-1)/(2v)\rfloor}$ since $h\mid aP-u$ and $v\mid b$. Also $L=\mathbb Q(\eta)$ of degree $tv$. The equation $F_0(r^{c_0}\eta^v)=0$ gives a finite list of possibilities for $\eta,L$. The polynomials for $q,x$ in $W$ are rational by the coefficient types and have degree $tv$.

The $a_x$ roots $Y(\theta)$ from Section 1 are distinct and belong to $\mu(L)$. This bounds $a_x$ and the orders. Write each root as $H_0(\eta)$ with $H_0$ rational of degree below $tv$, from a finite list. Since $\deg Y\le bt=\deg X$, irreducibility gives
$$
                         Y(T)=H_0(W(T))+c_2 X(T)
$$
for a rational constant $c_2$. As in FiniteOrders this constant is zero or a leading-coefficient ratio of logarithmic height $o(\log x)$ by the path input. For a common denominator $B_0$ of the finite list of $H_0$, evaluation gives $B_0 c_2 x\in\mathbb Z$, hence $B_0 c_2\in\mathbb Z$ since $x$ is a growing prime exceeding the denominator of $c_2$. Since $H_0(W(T_0))=o(x)$ and $0<y\le q\sim x$, discreteness gives $0\le c_2\le1$ eventually. This proves the finiteness of the list. Each polynomial giving a growing $y$ has positive degree, so taking $\gamma$ also below all the finitely many $1/(tv)$ gives $y\ge q^\gamma$. This completes the countersequence proof. $\square$

**Scope.** No absolute bound on $g$ or on $a_y$ is proved. The condition $q\ge N^\epsilon$ can fail along a hypothetical sequence for every fixed $\epsilon>0$. The cases $a_q=1$ and bounded lengths for all suppliers of $q$ also lie outside this result. Even within the hypotheses, finiteness of forms permits infinitely many prime arguments.

## 8. Checks

The [companion script](source/SplitOne-source/verify.mjs) uses plain JavaScript and can be run with `node verify.mjs`. The recorded V8 run gives the following counts.

| Test | Instances |
|---|---:|
| Signed factors meeting all three exponent classes, both signs included | 184 |
| Of these, degree one modulo three, including $M=r=29$ | 54 |
| Signed factor square reductions at three | 64 |
| Reductions at the base with nonzero constant | 10,107 |
| Additional degree comparisons for odd primes dividing $r-1$ | 11,263 |
| Exponent normalizations for the variable $W$ | 15,628 |

The script constructs signed polynomials by Newton sums with a formal square root and integer arithmetic. At the base it checks the stronger bound $\deg\gcd(H,yH'-(k/2)H)\le d$ by finite-field polynomial division. This bound also follows from Section 2 since $P_0^{a-1}$ divides the nonzero derivative expression and is coprime to $H$. A $p$-th power factor $h_i$ as in Section 3 would contribute degree at least $ad/p>d$ to this gcd. The checks test identities on examples, without verifying the general field arguments or the path assumptions.
