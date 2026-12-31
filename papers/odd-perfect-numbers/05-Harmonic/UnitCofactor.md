# Two simultaneous suppliers exclude a unit cofactor

**Jacob Sussman** · AI-assisted proof draft for review

In [UnitValues](UnitValues.md) a second supplier to the largest prime $q$ was forced to have the form $x=q+\sigma R(V)$ in the nonsplit construction. We exclude the case $q=\Phi_m(V)$, with no restriction on the number or spacing of the prime factors of the auxiliary order $m$. The argument counts the suppliers of $x$ and ultimately uses two of them together. The single-gap estimate in [UnitValues, Section 7](UnitValues.md#7-why-the-short-interval-does-not-contradict-the-single-gap-bound) does not suffice.

**Status.** The number-field calculations in Sections 2–5 are algebraic. The application is conditional on the rational logarithmic frame bound [(F)](Jets.md#2-the-exact-height-input), the divisor-path and integral-element results in [OrderTransfer, Section 2](OrderTransfer.md#2-how-the-polynomial-identities-arise), and the chain of arguments through [Conductor](Conductor.md) and [UnitValues](UnitValues.md). We have not established the [external frame input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) here. This draft does not prove nonexistence of odd perfect numbers.

## 1. Statement and the setting for a contradiction

Write $a_p=v_p(N)$, $n_p=a_p+1$ and $D_N=N/\gcd(N,\sigma(N))$. A prime $p\mid N$ supplies $q$ if $q\mid\sigma(p^{a_p})$. We use the word Euler for the unique prime of odd exponent when present.

**Theorem 1 (conditional).** For each $\epsilon>0$ there are $K_*,N_0,\delta>0$ with the following property. Suppose $N>N_0$ is odd, $4\nmid\sigma(N)$ and $D_N<N^\delta$. Suppose its largest prime $q$ satisfies $q\ge N^\epsilon$ and $a_q>1$, and $r$ supplies $q$ with $n_r>K_*$. There is a choice of the common $g\mid n_r$, $g\le K_*$ of [UnitValues, Theorem 3](UnitValues.md#5-conditional-application-to-the-largest-prime) with the following sharpened alternatives. Write
$$
  w=n_r/g,\quad e=\operatorname{ord}_q(r^w),\quad
  m=\prod_{\substack{p\mid e\\p\ \mathrm{odd\ prime}}}p,\quad
  D=(\text{odd part of }e)/m .
$$
Either the possible split exception holds ($r\mid m$, $r\equiv1\bmod4$ and $\operatorname{ord}_q r$ odd), or
$$
          Q=\Phi_e(r^w)/q>1
$$
and one of the following holds.

* $Q$ is the largest prime $L$ of $m$, with $m/L\mid L-1$.
* $w=aP$ for a prime $P$, $r,a\le K_*$, and $Q=\Phi_e(r^a)$.

Thus if $r>K_*$, the largest prime $L$ of $m$ is forced and $m/L\mid L-1$. The result concerns an available common choice of $g$, without asserting the same alternatives for arbitrary divisors of $n_r$.

**Reduction.** Continue the proof by countersequence in UnitValues with $K_*,N_0\to\infty$ and $\delta\to0$. By its Sections 5–6 we need only exclude $Q=1$ in the nonsplit construction on that filter. Here $m$ is odd and squarefree with at least three prime factors. Take any other supplier $x$ of $q$, which exists since $r$ supplies once. With $A=\Phi_m$, $t=\varphi(m)$ and $s=t/2$ we have
$$
 \begin{gathered}
  t<k<m,\quad R(z)=z^k\bmod A(z),\quad f=A+\sigma R,\quad \sigma=\pm1,\\
  q=A(V),\quad x=f(V),\quad x/q\to1,\qquad
  V=(-1)^{e+1}r^{wD}.
 \end{gathered}                                                        \tag{1}
$$
Here $s$ is even, $\deg R<t$, $R(1)$ is even and $f$ is monic irreducible over $\mathbb Q$. We use $\sigma$ as a sign when written without an argument. The order $d_x$ of $x$ modulo $q$ is the order of $\sigma\xi^k$ for primitive $m$-th roots $\xi$, so $d_x>2$ and $d_x\mid a_x+1$.

At rational specializations write the path label of $x$ as
$$
 X(T)= f(\kappa T^b),\qquad b=hD,\qquad
 \kappa=(-1)^{e+1}r^{uD},\qquad (u,h)=1 .
$$
The actual $T$ is a power of $r$ with exponent tending to infinity and the integers $u,h,D$ are fixed on the filter. Put $W=r^{u/h}T$, so the argument of $f$ is $(-1)^{e+1}W^b$. The polynomial $X$ is irreducible. Take a root $\theta$ and set
$$
 \alpha=\kappa\theta^b,\quad K=\mathbb Q(\alpha),\quad
 F=\mathbb Q(\theta),\quad [F:K]=b,\quad
 E=K\cap\mathcal C,
$$
where $\mathcal C$ is the union of the cyclotomic fields. Every prime of $D$ divides $m$.

We recall the specific second-generation inputs.

* By [Conductor, Section 3](Conductor.md#3-an-odd-order-root-is-necessary), $r$ does not supply $x$ and $F$ contains a nontrivial root of unity of odd order.
* By [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers), exactly $a_x$ distinct primes $y$ supply $x$, each once. Their rational labels $Y(T)$ have degree at most $bt$, and $Y(\theta)$ is a root of unity of order $\operatorname{ord}_x y>1$ dividing $a_y+1$. By the [integrality observation](Conductor.md#2-reaching-a-primitive-integral-polynomial) in the variable $W$, each label divided by its leading coefficient in $W$ has algebraic integer coefficients. Indeed all its roots are integral. Its leading coefficient is positive by positivity on the path.
* The labels, considered modulo $X$ at $\theta$, give the actual residues modulo $x$ after evaluation. More precisely any identity modulo $X$ used below becomes the corresponding congruence, since the rational coefficients and clearing denominators in the path construction have negligible log height compared with $\log x$. In particular, distinct suppliers give distinct roots in $F$. Equal roots would imply equal residues modulo $x$, impossible for two distinct odd primes in $(0,2x)$ since $q/x\to1$.

## 2. The cyclotomic subfield of $K$

We use $H^*(z)=z^{\deg H}H(1/z)$, $\widetilde H=\overline H^*$, and $u_H(\xi)=H(\xi)/\overline{H(\xi)}$ for a nonzero value at a root of unity. The bar on a polynomial conjugates its coefficients. As in [UnitValues, Section 1](UnitValues.md#1-unit-values), $f$ is not reciprocal and $u_H(\xi)$ is a root of unity whenever $H(\xi)$ is a unit in a cyclotomic field. Every monic factor of $f$ over $\mathcal C$ takes unit values at the primitive $m$-th roots, by $f(\xi)=\sigma\xi^k$ and integrality.

**Lemma 2.** $E$ is rational or imaginary quadratic.

Otherwise the maximal real subfield of $E$ contains a real cyclic field $J$ of prime degree $\ell$, since $E/\mathbb Q$ is abelian. Let $B$ be the monic minimal polynomial of $\alpha$ over $J$ and let $\tau$ generate its Galois group on coefficients. The $\ell$ distinct conjugates of $B$ multiply to $f$ and have degree $t/\ell$. The ratio $u_B(\xi)/u_{\tau B}(\xi)$ is a root of unity.

At each rational prime $p$ ramified in $J$, the ramification is total by prime degree. The ratio reduces to one, so its order is a power of $p$. There is a ramified prime by the discriminant bound for number fields. If two primes ramify the ratio is one. For a single ramified prime we show the same using valuations normalized by $v_p(p)=1$.

* For $\ell\ne p$, tame ramification gives $\ell\mid p-1$. Differences of conjugate integral coefficients have valuation at least $1/\ell>1/(p-1)$, except possibly $\ell=2,p=3$. No real quadratic field ramifies only at 3 by the quadratic discriminant formula.
* For $\ell=p$ odd the valuation is at least $2/p>1/(p-1)$. The residue of the image of a uniformizer divided by that uniformizer gives a homomorphism from inertia to $\mathbb F_p^\times$, trivial for a group of order $p$. Every integral element is locally a rational integer plus an integral multiple of the uniformizer, and inertia fixes the residue field, giving the claim.
* For $\ell=p=2$ the only real quadratic possibility is $\mathbb Q(\sqrt2)$, with coefficient differences divisible by $2\sqrt2$.

The bounds apply to the difference of the ratio from one since its denominators are units. A nonidentity root of $p$-power order has difference from one of valuation at most $1/(p-1)$ by the cyclotomic polynomial at 1. Thus the ratio is one.

Consequently $B\widetilde{\tau B}-(\tau B)\widetilde B$ vanishes at every primitive $\xi$. Its degree is at most $t$ and it also vanishes at 1 since $J$ is real. It is identically zero. Coprimality forces $B$ proportional to its reversal, hence $f$ reciprocal. This contradiction proves the lemma. $\square$

## 3. A quadratic subfield prevents a square root

**Lemma 3.** If $E$ is imaginary quadratic, then $\sqrt\alpha\notin K\mathcal C$.

Suppose such a square root exists. Write $f=B\overline B$ over $E$ with $B$ monic of degree $s$. Choose monic $g$ of degree $s$ over $\mathcal C$ with $B(z^2)=g(z)g(-z)$ as in [UnitValues, Section 3](UnitValues.md#3-a-square-root-after-adjoining-cyclotomic-fields). Indeed one may choose a square root on each orbit over $\mathcal C$ since it belongs to the field of its square over $\mathcal C$. The factors are coprime and $s$ is even. Then $H=g\overline g$ gives $f(z^2)=H(z)H(-z)$.

For $J=g,\overline g,H$ at primitive $\xi$, the ratio $\tau_J(\xi)=u_J(\xi)/u_J(-\xi)$ is a sign, since the values are units and the ratio is a root of unity congruent to one modulo 2 in the integer ring. For $H$ the sign is constant in $\xi$ by the proof in UnitValues, which uses only the rational polynomial $f$ and reduction of $H,\overline H$ to $f$ at primes above 2. It holds also at degree $t$.

For an even-degree $J$ define
$$
          C_J(z)=J(z)\widetilde J(-z)-J(-z)\widetilde J(z).
$$
This is odd of degree less than $2\deg J$, and vanishes at both $\xi$ and $-\xi$ whenever $\tau_J(\xi)=1$. For $J=H$ the sign cannot be $+1$, as then $C_H$ would vanish at $2t$ points and be identically zero. Coprimality of $H(z),H(-z)$ would give $H$ proportional to $\widetilde H$, forcing reciprocity of $f$.

Now $\tau_g(\xi)\tau_{\overline g}(\xi)=-1$. For at least $t/2$ primitive roots the same one of $g,\overline g$ has sign $+1$. Its $C_J$ therefore has at least $t$ distinct roots and degree less than $2s=t$. Again $J$ is proportional to $\widetilde J$, which by multiplication with its conjugate forces the same for $H$. This proves the contradiction. $\square$

## 4. Odd-order roots in the radical extension

Put $L=F\cap K\mathcal C$, $v=[L:K]$. The radical argument of [Offsets, Section 4](Offsets.md#4-a-congruence-that-rules-out-odd-order-roots-after-lifting) gives
$$
          v\mid b,\qquad L=K(\theta^{b/v}),\qquad \mu_v\subset L .
$$
Indeed if $j=[K\mathcal C(\theta):K\mathcal C]$, its Galois group acts through $\mu_b$, so $j\mid b$ and $\theta^j\in K\mathcal C$. Expand an element of $F$ in powers of $\theta$ over $K$ and group exponents modulo $j$. Independence of $1,\ldots,\theta^{j-1}$ over $K\mathcal C$ gives $L=K(\theta^j)$, of degree $v=b/j$. Normality over $K$ gives all $v$-th roots of unity. For each prime $p\mid v$ the degree $p$ extension $K(\theta^{b/p})$ is likewise abelian over $K$ and contains $\mu_p$. Hence $\zeta_p\in K$ since its degree over $K$ divides both $p$ and $p-1$.

Let $l>1$ denote the odd part of the number of roots of unity in $F$. They all belong to $L$.

* If $E=\mathbb Q$, $v$ is a power of two. Linear disjointness with cyclotomic fields gives $\varphi(vl)\le v$ and hence $l=3$, $v\ge2$. Moreover $L=K(\mu_{3v})$ by equality of degrees.
* If $E$ is imaginary quadratic then $v$ is odd by Lemma 3, since even $v$ gives $\sqrt{\alpha/\kappa}\in L$ and $\sqrt\kappa\in\mathcal C$. If $v=1$, $l>1$ forces $E=\mathbb Q(\zeta_3)$. For $v>1$ the same follows from any prime dividing $v$. Thus $v$ is a power of three. For primes $p\ge5$ the fields $E$ and $\mathbb Q(\zeta_p)$ are disjoint by coprimality of conductors. Then $[K(\zeta_p):K]=p-1$ is even, so no such prime divides $l$. We will show that $l=3$ here as well.

In particular the only remaining obstacle to $l=3$ is a ninth root of unity when $E=\mathbb Q(\zeta_3)$.

## 5. The Eisenstein field

**Lemma 4.** When $E=\mathbb Q(\zeta_3)$, we have $3\nmid m$ and $\zeta_9\notin F$.

**An identity over $E$.** Let $B$ be the monic minimal polynomial of $\alpha$ over $E$, $c=B(0)$, $f=B\overline B$. There is an $\omega\in\mu_6$ with
$$
                         B B^*=\omega z^s+c A.                         \tag{2}
$$
By [UnitValues, Section 2](UnitValues.md#2-a-root-of-unity-in-the-first-field), $u_B(\xi)/u_{\overline B}(\xi)$ is a fixed member of $\mu_3$. This ratio equals $(B(\xi)B(\xi^{-1}))^2$, since $f(\xi)f(\xi^{-1})=1$. Thus $B(\xi)B(\xi^{-1})\in\mu_6\subset E$. The value is constant by transitivity on the primitive roots over $E$ if $3\nmid m$. If $3\mid m$, there are two orbits distinguished by $\xi^{m/3}$, interchanged by inversion, which leaves the value unchanged. This proves (2) by degree and the constant term.

For each rational prime $p$, $c$ is a unit at some prime above $p$. Otherwise both $B$ and $\overline B$ would reduce to monomials by (2) and its conjugate, giving $f\equiv z^t\bmod p$. This is impossible by the argument of [LargeFactor, Section 7](LargeFactor.md#7-starting-values-and-scope). Indeed $\Phi_m$ would divide $z^t-\sigma z^k$ modulo $p$. Evaluation at inverse primitive roots of order $m/\gcd(m,p)$ gives $m/\gcd(m,p)\mid k-t$, and if $p\mid m$, differentiation at those roots of multiplicity $p-1\ge2$ gives $p\mid k-t$ too. Thus $c$ is a unit at the unique prime above 3 and at the inert prime 2.

**Excluding $3\mid m$.** Write $\pi=\zeta_3-1$ and use subscript 0 for reduction modulo $\pi$. Suppose $m=3M$. Put $D_0=\Phi_M\bmod3$ of degree $s$, so $A\bmod3=D_0^2$. We have $B_0^2\equiv\sigma z^k\bmod D_0^2$ by (1). Differentiating the difference, multiplying by $z$ and using coprimality of $B_0,D_0$ gives
$$
                  zB_0'-(k/2)B_0=(s-k/2)D_0                            \tag{3}
$$
by comparison of leading terms.

If the right side were nonzero, $D_0$ would miss the entire class of exponents $k/2$ modulo 3. Its constant, linear, penultimate and leading coefficients are all nonzero by squarefreeness of $M$ and reciprocity. They cover all three classes except when $s\equiv1\bmod3$. Then every prime of $M$ is $2\bmod3$ since $s=\varphi(M)$, and we only need a nonzero term of degree $2\bmod3$. If $\mu(M)=-1$, the quadratic coefficient is one from the factor $(1-z)^{-1}$ in the cyclotomic product. If $\mu(M)=1$ use the smallest prime $p$ of $M$, where the product agrees with $(1-z)/(1-z^p)$ through degree $p$. Thus (3) has zero right side. Since $B_0(0)\ne0$ this forces $k\equiv s\equiv0\bmod3$ and $B_0$ is a cube. Then $B_0B_0^*$ is a cube, contrary to the nonzero linear coefficient of $c_0 A$ in (2).

**A ninth root would force a cube.** Suppose $\zeta_9\in F$. The extension $L/K$ of degree $v=3^i$ is cyclic. Indeed let $\beta=\theta^{b/v}$. An automorphism sending $\beta$ to $\zeta_v\beta$ acts on $\zeta_v$ by an exponent $a\equiv1\bmod3$ as $\zeta_3\in K$. Its $j$-th iterate multiplies $\beta$ by $\zeta_v^{1+a+\cdots+a^{j-1}}$. The exponent has 3-adic valuation $v_3(j)$ by the lifting-the-exponent identity (also immediate for $a=1$). Thus the automorphism has order $v$.

Since $E=\mathbb Q(\zeta_3)$, $K(\zeta_9)$ has degree three over $K$ and must equal the unique cubic subextension $K(\theta^{b/3})$. A generator of its Galois group acts diagonally on $1,\zeta_9,\zeta_9^2$ with distinct eigenvalues. Since $\theta^{b/3}$ is an eigenvector outside $K$, cubing gives
$$
               \alpha=\kappa\zeta_3^\delta w_0^3,\qquad
                     w_0\in K,\quad\delta\in\{1,-1\}.                  \tag{4}
$$
Here $3\mid b$ but $3\nmid D$ since $3\nmid m$. Thus $3\mid h$ and $3\nmid uD$. As $s$ is even,
$$
                   c=N_{K/E}(\alpha)
                     =\kappa^s\zeta_3^{\delta s}N_{K/E}(w_0)^3 .
$$
Take a prime above $r$ where $c$ is a unit. The valuation of $\kappa$ there is $uD$ or $2uD$, prime to three. Therefore $3\mid s$. In particular $c$ is a cube in $E$, hence the cube of an Eisenstein integer by integrality.

**Reduction at 3 and at 2.** For the $s$ conjugates $\alpha_j,w_j$ over $E$ in (4) let $e_i$ denote the $i$-th elementary symmetric function. Locally above 3 we have
$$
              e_i(\alpha_j)\equiv
          \kappa^i\zeta_3^{\delta i} e_i(w_j)^3\pmod{3}.                \tag{5}
$$
This holds even if $w_j$ have denominators at 3. In the expansion of the cube every mixed product has coefficient divisible by 3. Multiplication by $\kappa^i$ makes each product integral there since $v(w_j)\ge-v(\kappa)/3$ at each extension of the valuation. This also proves integrality of the right side in the local ring of $E$.

If $r=3$, normalize $v_\pi(\pi)=1$. A nonzero right side has valuation $2i uD+3v_\pi(e_i(w_j))$, nonnegative and nonzero modulo 3 when $3\nmid i$. Thus every coefficient in degree $s-i$ with $3\nmid i$ vanishes modulo $\pi$. Since $3\mid s$, $B_0$ is a cube, again impossible by (2).

If $r\ne3$, the $e_i(w_j)$ are integral locally at 3. Their cubes reduce to rational residues modulo $\pi^2$, since $\mathcal O_E/(3)=\mathbb F_3[\pi]/(\pi^2)$. By (5) and $3\mid s$,
$$
          B\equiv B_0+\delta\pi(sB_0-z B_0')\pmod{\pi^2}.
$$
Write $\omega=\epsilon_0\zeta_3^a$ with $\epsilon_0=\pm1$, $0\le a<3$. Comparing coefficients of $\pi$ in (2), recalling that $c$ is a cube, gives over $\mathbb F_3$
$$
       \delta z\big(B_0(B_0^*)'-B_0' B_0^*\big)=\epsilon_0 a z^s .
$$
Divide by $B_0^2$ in $\mathbb F_3[[z]]$. The coefficient of $z^s$ in $z(B_0^*/B_0)'$ is zero since $3\mid s$. As $B_0(0)\ne0$, we obtain $a=0$ and $\omega=\pm1$.

Finally $c$ is a unit at 2 and a cube, so reduces to 1 in $\mathbb F_4$. Equation (2) at 1 gives $B(1)^2=\omega+c$ because $A(1)=1$. This vanishes modulo 2, contradicting oddness of $f(1)=B(1)\overline{B(1)}$. Lemma 4 follows. $\square$

## 6. Exactly two suppliers and the base prime 3

By Sections 4–5, $l=3$. Thus an ordinary supplier of $x$ has order three. At most two such primes can occur because the two primitive cube roots give at most two distinct residues. There is at most one Euler supplier. If $x$ itself were Euler it would have at most two suppliers, hence $a_x=1$ by oddness, impossible since $d_x>2$ divides $a_x+1$. Therefore $a_x$ is even and at most three. We have proved
$$
                    a_x=2,\qquad d_x=3,\qquad 3\mid m.
$$
Indeed $d_x\mid 2m$. This rules out $E=\mathbb Q(\zeta_3)$ by Lemma 4. By Section 4, $E=\mathbb Q$ and $L=K(\mu_{3v})$ with $v\ge2$ a power of two.

**A quadratic twist.** The quadratic subextension $K(\sqrt{\alpha/\kappa})$ of $L/K$ comes from a quadratic subfield of $\mathbb Q(\mu_{3v})$ by linear disjointness. Hence
$$
                \alpha=C w_1^2,\qquad w_1\in K,
$$
where $C$ is a signed squarefree integer. Indeed two nonsquares generating the same quadratic extension differ by a square in the base field, and one can absorb the rational $\kappa$ into the square class.

We show $C=-1$. Take $H$ monic of degree $t$ with roots $\sqrt C$ times the $t$ conjugates of $w_1$ corresponding to the conjugates of $\alpha$. Then $f(z^2)=H(z)H(-z)$ by evenness of $t$. The roots are integral and the coefficients in even degrees are integers, those in odd degrees in $\sqrt C\,\mathbb Z$. For the latter, a rational multiple of $\sqrt C$ which is integral has denominator one by squaring and squarefreeness. Put $c_H=H(0)\in\mathbb Z$.

The uniform sign for $H$ is $-1$ by the argument of Section 3, which in this step needs no quadratic subfield of $K$. Hence for $J(z)=H(z)\widetilde H(-z)$ we have $J(z)+J(-z)=0$ at all $\pm\xi$. As this polynomial has degree at most $2t$, comparison at zero gives
$$
            J(z)=c_H A(z^2)+\sqrt C\,z P(z^2),\qquad P\in\mathbb Z[z].
$$
Multiplication at $z,-z$ gives, with $y=z^2$,
$$
                f(y)f^*(y)=c_H^2 A(y)^2-C y P(y)^2 .
$$
At $\xi$ this gives $-C P(\xi)^2=\xi^{t-1}$. The right side is a unit, forcing $|C|=1$. If $C=1$, taking a square root of $\xi^{t-1}$ inside $\mu_m$ would put $\sqrt{-1}$ in the odd conductor field $\mathbb Q(\xi)$, impossible. Thus $-\alpha$ is a square in $K$. We have also shown $f(0)=c_H^2$.

**Recovering $r$.** Since $v$ is even, $b=hD$ is even, and $D$ is odd. Hence $uD$ is odd. The field $K(\sqrt{\alpha/\kappa})$ equals $K(\sqrt{-\kappa})$, where the rational square class of $-\kappa$ is represented by $\pm r$. As $E=\mathbb Q$, disjointness with the cyclotomic fields gives
$$
                  L\cap\mathcal C=\mathbb Q(\mu_{3v}).
$$
For example one may apply the degree formula to any finite cyclotomic field containing $\mu_{3v}$. Thus $\mathbb Q(\sqrt{\pm r})$ lies in $\mathbb Q(\mu_{3v})$. The odd prime $r$ ramifies in the quadratic field, so $r\mid 3v$ and $r=3$. Since 3 cannot be Euler, $n_r$ and $e$ are odd. Now $V=W^b$ and $\kappa=3^{uD}$.

## 7. Using both suppliers at once

Let $Y_1,Y_2$ denote the labels of the two suppliers of $x$, with actual prime values $y_1,y_2$. At least one supplier is ordinary. Relabel to make it the first. Order two is impossible for the second, as the first positive odd integer congruent to $-1$ modulo $x$ is $2x-1>q$ for sufficiently large specializations. Its order is therefore three or six, since the Euler exponent is $1\bmod4$ if present.

Choose $S(z)\in\mathbb Q[z]$ of degree less than $t$ representing a square root of $-1/\alpha$ in $K$. The polynomial
$$
           J(W)=\sqrt3\,W^{b/2}S(W^b)
                =3^{(uD+1)/2}T^{b/2}S(3^{uD}T^b)
$$
is rational in $T$, has degree below $bt$ and squares to $-3$ at $\theta$. Since $X$ is irreducible with root $\theta$ and the supplier degrees are at most $bt$, we have identities
$$
       Y_i=c_i X+\frac{\epsilon_i}{2}(-1+\delta_i J(W)),\qquad
           \epsilon_1=1,\quad \epsilon_2,\delta_1,\delta_2\in\{1,-1\}.       \tag{6}
$$
Here $\epsilon_i=1$ denotes order three. The coefficient $c_i$ is zero or the positive ratio of leading coefficients in $T$, rational of log height $o(\log N)$.

In fact $0\le c_i\le1/2$. If $c_i>0$ then $Y_i/c_i$ is monic in $W$ with integral coefficients by the path integrality input. Its constant term $f(0)-\epsilon_i/(2c_i)$ gives $1/(2c_i)\in\mathbb Z$. Also, whenever $(c_1\pm c_2)x$ is an integer, $c_1\pm c_2$ is an integer for sufficiently large specializations, since its denominator divides the prime $x$ while its log height is $o(\log x)$.

Suppose $\epsilon_2=-1$. If $\delta_1=\delta_2$ then $y_1+y_2=(c_1+c_2)x$, which would be a positive even multiple of $x$ with multiplier at most one. Otherwise $y_2-y_1=1+(c_2-c_1)x$, so $c_2-c_1$ is an integer of absolute value at most $1/2$, giving an impossible difference of one. Thus $\epsilon_2=1$. The residues are distinct, so the signs $\delta_i$ are opposite. Consequently
$$
                    y_1+y_2+1=(c_1+c_2)x ,
$$
which forces $c_1=c_2=1/2$.

Now $2Y_1=f(W^b)-1+\delta_1\sqrt3\,W^{b/2}S(W^b)$ is monic in $W$ with algebraic integer coefficients. The two exponent classes modulo $b$ are disjoint. Thus $\sqrt3$ times every rational coefficient of $S$ is integral, forcing $S\in\mathbb Z[z]$. Then $\alpha^{-1}=-S(\alpha)^2$ is integral, so $f(0)=\pm1$. As $f(0)=c_H^2$ in the notation for $H(0)$ in Section 6, the value must be $+1$.

Returning to $T$ in (6) gives $2Y_1\in T^{b/2}\mathbb Z[T]$. At the actual evaluation, $T$ is a growing power of 3. Therefore $3\mid y_1$, impossible for a large prime supplier. This contradiction proves Theorem 1. $\square$

**What remains.** At $Q>1$, $f(\xi)$ is no longer a unit. The conjugation ratios in Sections 2–3 need not be roots of unity. The proof leaves both nonunit alternatives, the split case and the other possible distributions of prime sizes and exponents unresolved.

## 8. Finite checks

The [checker](source/UnitCofactor-source/verify.mjs) runs with `node verify.mjs`. It uses only small integers and performs three checks.

* Construct $\Phi_M$ modulo 3 by successive monic divisions for all 911 odd squarefree $5\le M\le3003$ coprime to 3. Each has nonzero terms in all three exponent classes, as used in (3).
* For all monic $B_0$ in degrees 3, 6 and 9 over $\mathbb F_3$ with nonzero constant, check both signs of the first-order product against the derivative identity of Section 5. If the expression has only the middle coefficient, it vanishes. This covers 27,252 products.
* For primes $x\le3003$ with $x\equiv1\bmod3$ check the odd representatives of primitive third and sixth roots against the sign and size tests after (6). There were 416 representatives of primitive third roots and 196 ordered pairs passing the sum cutoff. They are not required to be prime. The integrality argument after the sum cutoff is essential.

The counts are from a V8 run. These checks do not establish the field lemmas, the path inputs or the global conclusion about odd perfect numbers.
