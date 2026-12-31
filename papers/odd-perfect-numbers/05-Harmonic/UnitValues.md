# A unit obstruction and a short interval for the other suppliers

**Jacob Sussman** · AI-assisted proof draft for review

The two supplier polynomials in [Conductor](Conductor.md) lead to quite different sizes. An unshifted remainder could give a prime much smaller than the largest prime $q$. A shifted remainder gives a prime close to $q$. We rule out the entire unshifted case in the nonsplit construction, with no separation condition on the factors of the order. The argument compares polynomial factors at inverse and opposite roots of unity.

Sections 1–4 are independent of any height conjecture. Sections 5–6 use unverified inputs and the earlier polynomial construction. The result does not establish nonexistence of odd perfect numbers.

## 1. Unit values

Let $m>1$ be odd and squarefree, $t=\varphi(m)$, $t<k<m$. Let $f\in\mathbb Z[z]$ be monic irreducible of degree $1\le l\le t$, with $f(0)\ne0$ and $f(1)$ odd. Suppose
$$
                      f(\xi)=\lambda \xi^k,\qquad \lambda=\pm1             \tag{1}
$$
for primitive $m$-th roots $\xi$. Write $\alpha$ for a root of $f$, $K=\mathbb Q(\alpha)$ and $\mathcal C$ for the union of the cyclotomic fields.

**Theorem 1.** The following hold.

* If $K$ contains a primitive $p$-th root for an odd prime $p$, then $2l/(p-1)\ge t$.
* If a square root of $\alpha$ belongs to $K\mathcal C$, then $l=t$.

In particular, for $l<t$ neither is possible. The first conclusion still excludes every $p\ge5$ for $l=t$.

**Two observations.** First $f$ cannot be proportional to its reversal. Evaluation at 1 makes the proportionality factor one. For odd degree reciprocity forces a root at $-1$, excluded by irreducibility and $f(1)$ odd. For even degree (1) at inverse roots gives $m\mid 2k-l$, impossible since $0<2k-l<2m$ and $2k-l$ is even.

Second, if $v$ is an algebraic unit in a cyclotomic field, $v/\overline v$ is a root of unity. Indeed the quotient is integral and all its conjugates have absolute value one since the Galois group is abelian. Its powers have bounded degree and uniformly bounded coefficients in their monic minimal polynomials by the elementary symmetric functions. Two powers must agree. For $b$ of degree $s$ put
$$
       \widetilde b(z)=z^s\overline b(1/z),\qquad
       u_b(\xi)=b(\xi)/\overline{b(\xi)},
$$
where the bar on a polynomial conjugates coefficients. Thus $\widetilde b(\xi)=\xi^s\overline{b(\xi)}$.

## 2. A root of unity in the first field

Suppose $\zeta_p\in K$ is primitive. Over $E=\mathbb Q(\zeta_p)$, let $b_1$ be the monic minimal polynomial of $\alpha$. Its conjugates $b_a$ indexed by $\zeta_p\mapsto\zeta_p^a$, $a\in\mathbb F_p^\times$, multiply to $f$ by the tower law for norms and are distinct by separability. They have degree $s=l/(p-1)$ and integral coefficients in $E$. By (1), every $b_a(\xi)$ is a unit, so each $u_{b_a}(\xi)$ is a root of unity.

We claim that for fixed $a,b$ the ratio
$$
                        u_{b_a}(\xi)/u_{b_b}(\xi)                       \tag{2}
$$
is independent of $\xi$. We give one argument whether or not $p\mid m$. Set $\pi=\zeta_p-1$. Since $\mathcal O_E=\mathbb Z[\zeta_p]$, we have
$$
            b_a=B+a\pi C\bmod\pi^2
$$
for the same $B,C\in\mathbb Z[z]$ and all $a$, by expanding powers of $1+\pi$. Conjugating coefficients changes $a$ to $-a$. Fix a prime above $p$ in the compositum of $E$ and $\mathbb Q(\xi)$. The root of unity (2) reduces to 1 there, so its order is a power of $p$. Since $\operatorname{lcm}(m,p)$ is squarefree it belongs to $\mu_p$. Indeed the cyclotomic field for this least common multiple cannot contain $\zeta_{p^2}$, by comparing degrees after adjoining it.

In the local ring $B(\xi)$ and $B(\xi^{-1})$ are units. Expanding (2) modulo $\pi^2$ gives
$$
              1+(a-b)\pi
              \left(\frac{C(\xi)}{B(\xi)}
                       +\frac{C(\xi^{-1})}{B(\xi^{-1})}\right).
$$
Comparison with $\zeta_p^j\equiv1+j\pi\bmod\pi^2$ shows that (2) equals $\zeta_p^{c_\xi(a-b)}$ for one $c_\xi\in\mathbb F_p$ independent of $a,b$. Indeed, cancel $\pi$ in the congruence and reduce at the chosen prime, taking one distinct pair first. Any automorphism acting by exponent $v$ on $\zeta_p$ sends $a,b$ to $va,vb$ and commutes with conjugation. Hence $c_{\tau\xi}=c_\xi$ for every such automorphism $\tau$. Transitivity proves the claim.

Choose $a\ne b$ and denote the ratio by $\rho$. The polynomial
$$
                 b_a\widetilde b_b-\rho b_b\widetilde b_a
$$
vanishes at all $t$ primitive roots and has degree at most $2s$. If $2s<t$, it is zero. Since $b_a,b_b$ are coprime, $b_a$ divides $\widetilde b_a$ and is therefore proportional to it. This holds for every $a$, so $f$ is proportional to its reversal, a contradiction.

## 3. A square root after adjoining cyclotomic fields

Suppose $\sqrt\alpha\in K\mathcal C=\mathcal C(\alpha)$. Then
$$
                   f(z^2)=(-1)^l b(z)b(-z)                              \tag{3}
$$
with $b$ monic of degree $l$ over $\mathcal C$ and $b(z),b(-z)$ coprime. To see this, for each orbit of roots of $f$ under automorphisms fixing $\mathcal C$ choose one square root of a representative and transport it around that orbit. Each choice is well defined because a square root belongs to the field of the representative over $\mathcal C$, by transport from $\alpha$. The chosen roots give $b$ with algebraic integer coefficients. The two sets are disjoint since $f(0)\ne0$.

At every primitive $\xi$ of order $m$, $b(\xi)$ and $b(-\xi)$ are units by (1), (3) and oddness of $m$. Therefore
$$
                       \tau_b(\xi)=u_b(\xi)/u_b(-\xi)
$$
is a root of unity congruent to 1 modulo 2 in the full integer ring of a cyclotomic field. It is $1$ or $-1$. Indeed its order is a power of two by reduction. If divisible by four, a primitive fourth root would be congruent to 1 modulo 2, impossible since $(1\pm i)^2=\pm2i$.

**Why the sign is uniform.** Fix a prime above 2 in a finite cyclotomic field containing all the choices of $b$ and $\xi$. Write $\bar b$ for coefficient conjugation as above. Expanding the two ratios of values modulo 4 gives
$$
 \frac{\tau_b(\xi)-1}{2}
       \equiv \frac{\xi b'(\xi)}{b(\xi)}
          +\frac{\xi^{-1} \bar b'(\xi^{-1})}{\bar b(\xi^{-1})}
$$
in the residue field. Indeed $b(-z)=b(z)-2zb'(z)\bmod4$, and the minus sign from inverting one ratio disappears in characteristic two. Reducing (3) and its conjugate gives
$$
                      b(z)^2=\bar b(z)^2=f(z)^2
$$
in that residue field, hence $b$ and $\bar b$ both reduce to $f$. This determines the sign independently of the choice of $b$, since the two possible left sides are 0 and $-1$. Now $\tau_{\gamma b}(\gamma\xi)=\gamma(\tau_b(\xi))=\tau_b(\xi)$ for every automorphism $\gamma$ of the finite cyclotomic field. Independence of $b$ and transitivity make the sign constant over the primitive $\xi$.

Put $\rho=(-1)^l\tau_b(\xi)$. The polynomial
$$
             b(z)\widetilde b(-z)-\rho b(-z)\widetilde b(z)
$$
vanishes at every $\xi$ and $-\xi$ as $\rho^2=1$. These are $2t$ distinct points. If $l<t$, its degree is smaller than $2t$, so it vanishes identically. Coprimality gives $b\mid\widetilde b$. Multiplying the resulting proportionalities at $z$ and $-z$ and using (3) makes $f$ proportional to its reversal, again a contradiction. This proves Theorem 1. $\square$

## 4. Radical extensions

**Corollary 2.** Assume (1) and $l<t$. Suppose $\theta^b=\alpha/\kappa$ where $\kappa\in\mathbb Q^\times$, $b\ge1$, and $[K(\theta):K]=b$. Then $K(\theta)$ contains no nontrivial root of unity of odd order.

Indeed Theorem 1 excludes odd prime-order roots in $K$. If there is such a root in $K(\theta)$, let $w=[K\mathcal C(\theta):K\mathcal C]$. This extension is Galois with group a subgroup of $\mu_b$ via the action on $\theta$. Thus $w\mid b$ and $\theta^w\in K\mathcal C$. We have $w<b$, since the odd prime-order root generates a nontrivial intermediate field over $K$ contained in $K\mathcal C$, reducing the degree after extension of scalars.

Write $s=b/w$. For any prime $p\mid s$, $K(\theta^{b/p})/K$ has degree $p$ by the assumed degree $b$ and is contained in $K\mathcal C$, an abelian extension of $K$. Hence it is Galois and contains $\zeta_p$. For odd $p$ this would put $\zeta_p$ in $K$, since $[K(\zeta_p):K]$ divides both $p$ and $p-1$. Thus $s>1$ is a power of two, and $\sqrt{\alpha/\kappa}\in K\mathcal C$. Every square root of a nonzero rational belongs to $\mathcal C$ by the quadratic Gauss sum for odd primes and $\sqrt2=\zeta_8+\zeta_8^{-1}$. This contradicts the second part of Theorem 1. $\square$

## 5. Conditional application to the largest prime

Assume the inputs and arguments through [Conductor, Sections 1–3](Conductor.md#1-conditional-result), in particular the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) and the path and integral-element inputs of [OrderTransfer](OrderTransfer.md#2-how-the-polynomial-identities-arise). We have not established those inputs here. The [external statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) specifies the frame formulation.

For odd $N>1$ with $4\nmid\sigma(N)$, write $a_p=v_p(N)$, $n_p=a_p+1$, $D_N=N/\gcd(N,\sigma(N))$. A prime $p\mid N$ supplies $q$ if $q\mid\sigma(p^{a_p})$.

**Theorem 3 (conditional).** For every $\epsilon>0$ there are $K_*,N_0$ and $\delta,\gamma>0$ as follows. Suppose $N>N_0$, $D_N<N^\delta$, and the largest prime $q\mid N$ satisfies $q\ge N^\epsilon$, $a_q>1$. Suppose $r$ supplies $q$ and $n_r>K_*$. For a common $g\mid n_r$ of [OrderTransfer](OrderTransfer.md#1-the-restrictions) with $g\le K_*$, put
$$
        e=\operatorname{ord}_q r^{n_r/g},\qquad
        m=\prod_{\substack{p\mid e\\p\ \mathrm{odd\ prime}}}p.
$$
One can choose this $g$ so that either the possible split exception below holds or **every** other supplier $x$ of $q$ satisfies
$$
                  0<q-x<q^{1-\gamma}.                                 \tag{4}
$$
The possible split exception requires $r\mid m$, $r\equiv1\bmod4$ and $\operatorname{ord}_q r$ odd. In particular $r>K_*$ rules it out. In the nonsplit case there is an integer $Q$ with $1\le Q\le K_*$, common to the other suppliers, such that
$$
      Q q=\Phi_m(V),\qquad V=(-1)^{e+1} r^{(n_r/g)D},
      \qquad D=\frac{\text{odd part of }e}{m}.
$$

**Proof.** If the assertion fails, take the countersequence and filter of Conductor with $K_*,N_0\to\infty$ and $\delta,\gamma\to0$. Use the simultaneous choice of $g$ in that construction. The split case already satisfies the exception. In the nonsplit case $m$ is fixed with at least three prime divisors. The polynomial $\Phi_e(r^{n_r/g})=\Phi_m(V)$ has the indicated cofactor $Q$, since $4\nmid e$ by $4\nmid \sigma(N)$ and the parity of the Euler exponent. There is another supplier because $r$ contributes once while the column at $q$ is filled and $a_q>1$. The number of other suppliers is bounded since $a_q\le1/\epsilon$.

For any such $x$, [Conductor, Sections 2–3](Conductor.md#2-reaching-a-primitive-integral-polynomial) gives $t=\varphi(m)$, $t<k<m$, $R(z)=z^k\bmod\Phi_m(z)$ and one of two polynomial labels, where $\sigma=\pm1$ is a sign.
$$
              X=\sigma R(V),\qquad\text{or}\qquad
              X=\Phi_m(V)/Q+\sigma R(V).
$$
At a root $\theta$ of $X$, the field $\mathbb Q(\theta)$ must contain a nontrivial odd-order root of unity. In this paragraph $V=\kappa T^b$ in the path variable $T$, with $\kappa\in\mathbb Q^\times$. In the first case $f=\operatorname{lc}(R) R$ satisfies all the hypotheses of Theorem 1 with $l<t$, including $\operatorname{lc}(R)=\pm1$ by the integrality argument of Conductor. Taking $\alpha=V(\theta)$ we have $[\mathbb Q(\theta):\mathbb Q(\alpha)]=b$ by irreducibility of the specialized label and its degree $bl$. This contradicts Corollary 2.

Thus $x=q+\sigma R(V)$ at the actual evaluation for every other supplier. As $x<q$, the polynomial $\sigma R((-1)^{e+1}y)$ is negative for all sufficiently large real $y$. Fix one such $y>1$. At the positive real $T$ giving $V=(-1)^{e+1}y$, the path label is positive by [OrderTransfer, equation (4)](OrderTransfer.md#2-how-the-polynomial-identities-arise). Consequently
$$
                    Q<\frac{\Phi_m((-1)^{e+1}y)}
                                  {|R((-1)^{e+1}y)|}.
$$
The right side is fixed on the filter, so $Q$ is bounded. At the actual evaluation $|V|\to\infty$, $q\asymp |V|^t$ and
$$
               q-x=O(|V|^{t-1})=O(q^{1-1/t}).
$$
Since $t$ is fixed on this filter, this proves (4) for its $\gamma\to0$ simultaneously for all the finitely many suppliers. This contradicts the countersequence. The constants are ineffective. $\square$

## 6. The bounded cofactor

After increasing $K_*$ and adjusting the cutoffs in Theorem 3, one may further require that in the nonsplit case, with $w=n_r/g$, at least one of these holds.

1. $Q=1$.
2. $Q=L$, the largest prime of $m$, and $m/L\mid L-1$.
3. $w=aP$ for a prime $P$, with $r,a\le K_*$ and $Q=\Phi_e(r^a)$.

Continue the countersequence argument, so $e,Q$ are fixed and $w$ tends to infinity. If $P\mid w$ is a prime outside $e$, write
$$
        Qq=\Phi_e(r^{w/P})\,\Phi_{eP}(r^{w/P}).
$$
The second factor tends to infinity since $\varphi(eP)\log(r^{w/P})=(1-1/P)\varphi(e)w\log r$. Here $\log\Phi_d(y)=\varphi(d)\log y+O(1)$ uniformly for $y\ge2$, by the product formula and convergence of $\sum_{i\ge1}|\log(1-2^{-i})|$. Consequently $q$ divides the second factor and the first is bounded by $Q$. Thus $r$ and $a=w/P$ are bounded and $P\to\infty$. No fixed prime divides the second factor eventually. Indeed, modulo a prime $d$, every root of $\Phi_j$ has exact order $j/d^{v_d(j)}$ by the cyclotomic product formula in that characteristic. For fixed $d$ that order would be divisible by $P$ for large $P$, which is impossible in $\mathbb F_d^\times$. Hence the first factor is all of $Q$, giving case 3.

Otherwise every prime of $w$ divides $e$, and $v_L(w)\to\infty$ for some prime $L\mid e$ on the filter. For each prime $d\mid Q$, the order of $r^w$ modulo $d$ is $e/d^{v_d(e)}$, which cannot have any $L$-part since $d$ is fixed. Thus $d=L$. If $Q>1$, $L$ is odd since $Q$ is odd, and $m/L\mid L-1$ by the order calculation. This makes $L$ the largest prime of $m$. Write $e=L^i e'$ with $L\nmid e'$. The factor $\Phi_e(y)$ divides $(y^{e'L^i}-1)/(y^{e'L^{i-1}}-1)$. At $y=r^w$, the power $y^{e'L^{i-1}}$ is 1 modulo $L$, so this geometric sum has valuation one by binomial expansion for odd $L$. Therefore $Q=L$, giving case 2.

**Scope.** [LargeFactor](LargeFactor.md) excludes certain conductors completely. The present argument applies to every nonsplit conductor, including those outside that recursion, but still permits the shifted label. Even if the inputs hold, there is no general contradiction here to several distinct primes lying in (4). The case of a largest prime with only bounded-exponent suppliers and the case with no prime of size $N^\epsilon$ both remain open.

## 7. Why the short interval does not contradict the single-gap bound

In Section 5 let $d$ be the order of $\sigma \xi^k$ at a primitive $m$-th root $\xi$, and put $L=\deg R$. Here $d\ge3$ since $0<k<m$ and $m$ is odd. In the polynomial construction $d$ is the order of $x$ modulo $q$. Thus $q\mid\Phi_d(x-q)$, the cyclotomic version of the single-pair estimate in [Gaps](Gaps.md). With $d$ fixed this requires $q-x\gg q^{1/\varphi(d)}$. One might hope to contradict this using (4). But the exponents always satisfy
$$
             \frac1{\varphi(d)}<\frac Lt<1,\qquad
                          q-x\asymp q^{L/t}                              \tag{5}
$$
along the fixed polynomial family. The single-pair estimate has room to spare.

Indeed $\Phi_m$ divides $\Phi_d(\sigma R)$ over $\mathbb Q$. In particular $L>0$ and $\varphi(d)L\ge t$. If equality held, all roots of $\sigma R(z)-\zeta$ for a primitive $d$-th root $\zeta$ would have modulus one. The polynomial would be proportional to its conjugate reversal with a nonreal multiplier, since its leading coefficient is real and constant coefficient nonreal. Every intermediate coefficient is real, hence must vanish. Thus $R(z)=a z^L+c$ for integers $a\ne0,c$. If $c=0$, evaluating at $\xi$ and $\xi^{-1}$ forces $m\mid k-L$, impossible. Otherwise $|a\xi^L+c|=1$ fixes the real part of $\xi^L$ as $\xi$ varies. The powers $\xi^L$ run over all primitive roots of their order $m/\gcd(m,L)$ by reduction of units. There are at most two such points, so their odd order greater than one must be three. Now $3\mid m$ and $L\ge m/3$, giving $\varphi(d)L\ge 2m/3>t$ since $m$ is squarefree with another prime factor. This proves strictness. The size assertion follows from $q\asymp |V|^t$ and $q-x=|R(V)|$.

This addresses only the lower bound from one difference. It says nothing about whether many simultaneous difference equations and all their other divisibility constraints are compatible.

**Check of the degree inequality.** The [finite check](source/UnitValues-source/gaps.mjs) uses the cyclotomic and remainder recurrences from [Conductor](Conductor.md). For squarefree $m$, $\varphi(d)$ is the product of $p-1$ over primes $p\mid m$ not dividing $k$ for either sign. The V8 run checked all 41,478 positions $t<k<m$ for the 278 odd squarefree composites through 1155. The minimum of $\varphi(d)L/t$ was $766/764$ at $m=1149$, $k=766$. This checks the degree inequality alone, including conductors excluded on other grounds. Run `node gaps.mjs` with no external dependencies.

In fact the ratio can approach one in the polynomial problem even with three prime factors. Take $m=3w$ where $w$ is the product of two distinct primes greater than three both tending to infinity, and $k=2w$. Then $t=2\varphi(w)>w$ eventually, and $R=-1-z^w$ by evaluating at primitive roots. Thus $\varphi(d)L/t=w/\varphi(w)\to1$. This example makes no claim of satisfying the positivity, prime-value or divisibility hypotheses of Section 5.
