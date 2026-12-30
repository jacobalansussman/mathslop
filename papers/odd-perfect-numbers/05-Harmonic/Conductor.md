# Two polynomial tests at a squarefree conductor

**Jacob Sussman** · AI-assisted proof draft for review

The [squarefree-order argument](Offsets.md) restricts the multiplicative orders of the additional suppliers of a large target to squarefree numbers. In the nonsplit case we now give two necessary tests at the remaining squarefree modulus. They involve only integer polynomials. They are independent of the base prime, the sizes of the powers removed, and the auxiliary degree in the path parameter. One of the tests works for every possible integer cofactor of the large target by checking finitely many residues.

## 1. Conditional result

Use [OrderTransfer, Theorems 1 and 2](OrderTransfer.md#1-the-restrictions) with the same assumptions, including the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) and the earlier path and integral-element results. We rely on the proof drafts [OrderTransfer](OrderTransfer.md), [TwoOrders](TwoOrders.md) and [Offsets](Offsets.md). The [external frame formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) remains conditional here. The calculation below is an exact finite check of polynomial exclusions. It does not verify these inputs.

Let $N$ be odd, $4\nmid\sigma(N)$, $D_N=N/\gcd(N,\sigma(N))$ and $a_p=v_p(N)$. For $p\mid N$, write $n_p=a_p+1$ and say $p$ supplies $q$ if $q\mid\sigma(p^{a_p})$.

**Theorem.** For each $\epsilon>0$ there exist $K,\delta>0$ and $N_0$ with the following property. Suppose $N>N_0$ with $D_N<N^\delta$. Let the largest prime $q$ of $N$ satisfy $q\ge N^\epsilon$ and $a_q>1$. Suppose $r$ supplies $q$ with $n=n_r>K$. The common $g\mid n$, $g\le K$, of OrderTransfer can be chosen so that, writing
$$
          e=\operatorname{ord}_q(r^{n/g}),\qquad
          m=\prod_{\substack{p\mid e\\p\text{ odd prime}}}p,
$$
at least one of the following holds.

* The integer $m$ has at least three prime factors and $m>1155$.
* At least two primes divide $m$, one is $r$, $r\equiv1\bmod4$, and $\operatorname{ord}_q r$ is odd.

The second alternative includes the possible split case. In particular if $r>1155$ the product of distinct bounded odd primes common to $n$ and $q-1$ must exceed 1155. The theorem is ineffective in the size cutoff on $N$. It leaves the split case, larger conductors and the other possible size distributions of prime powers open.

## 2. Reaching a primitive integral polynomial

Suppose there is a countersequence with $K\to\infty$, $\delta\to0$, $N_0\to\infty$ and use the filter and construction of OrderTransfer. Put $H=\log N$. We only need the nonsplit case, since a split requires the second alternative. Use the same common $g$ from that polynomial construction throughout all three preceding arguments. Their proofs give the following facts for this compatible choice.

* The integer $m$ is fixed on the filter and has at least three prime factors by TwoOrders. Write the odd part of $e$ as $mD$. Take $Y=r^n=U^g$, $U=r^u T^h$, $(u,h)=1$, $T$ the odd integer $r^{\lfloor n/b_0\rfloor}$ of log size comparable to $H$. All displayed exponents other than $n$ and $\lfloor n/b_0\rfloor$ are fixed and $\log r=o(H)$.
* Set $V=U^D$ for odd $e$, $V=-U^D$ otherwise. Put $A(z)=\Phi_m(z)$, $t=\varphi(m)$ and $B=A(V)$. Then $B$ is irreducible in $T$ at the rational specializations, $q$ divides its value and $Q=B(T)/q$ is an odd positive integer. Fix a second supplier $x<q$, which exists because $r$ contributes once. The [zero-offset conclusion](Offsets.md) puts its residue at a root of $B$ in the form $\sigma V^k$, $\sigma=\pm1$, $0\le k<m$. The negative sign requires $x$ to be the Euler prime.
* Put $R(z)=z^k\bmod A(z)$, the remainder of degree below $t$. The polynomial label $X$ of $x$ is irreducible after specialization and either
$$
          X=\sigma R(V),\quad R(1)\text{ odd},
          \qquad\text{or}\qquad
          X=B/Q+\sigma R(V),\quad R(1)\text{ even}.                     \tag{1}
$$
In the second case $\log Q=o(H)$ and $x=q+\sigma R(V)$. For $k<t$ both cases are impossible by parity and the signed pure power value, as in [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers).
* If $r$ supplies $x$ then $X\mid Y-1$. All other suppliers $y$ of $x$ have label polynomials $P$ of degree at most $\deg_T B$ since $y\le q\le B(T)$. For each root $\theta$ of $X$, $P(\theta)$ has order $\operatorname{ord}_x y>1$ dividing $n_y$. The column at $x$ is filled to multiplicity $a_x$. Since $x$ is also a supplier of $q$, we have $B\mid S_{a_x}(X)$ with $S_a(z)=1+\cdots+z^a$.

Here and below, inequalities on degrees use dominance of the leading term as in OrderTransfer. We keep the finite labels, path divisibilities and degrees after specializing on a common set in the filter.

**An integrality observation.** In the first case of (1), $R$ has nonzero constant term, since otherwise $x$ is divisible by the large power $U^D$. Also the leading coefficient of $R$ is $\pm1$. To prove the latter assertion, put $W=r^{u/h}T$ so $U=W^h$. In this variable every root of every label along a path from $Y$ has absolute value at most one at every finite place. Indeed this holds for the first label by division into $W^{hg}-1$. If it holds for $P$, the leading coefficient has absolute value at least one there. To see this, evaluate at the actual integral $W$. At a place away from the prime value of $P$, that value is a unit, giving the claim by factoring $P$. At a place over that prime the original leading coefficient in $T$ is a unit by its negligible height, and $r$ is also a unit since $\log r=o(H)$. Consequently $|P|>1$ outside the disk, so no zero of $S_a(P)$ is there. This proves the induction. The argument is at rational specializations with the single coordinate rescaling in an algebraic closure.

Every root of $R$ is therefore an algebraic integer, by lifting through $V=\pm W^{hD}$. Prime evaluation makes $R$ primitive, since a fixed nonunit content would divide $x$ tending to infinity. This proves the leading coefficient claim by integrality of the monic polynomial with the same roots.

## 3. An odd-order root is necessary

Take
$$
           f(z)=c R(z),\quad c=\operatorname{lc}(R)=\pm1,
        \qquad\text{or}\qquad f(z)=A(z)+\sigma Q R(z)
$$
in the two respective cases of (1). This is a monic integral polynomial, irreducible by that of $X$, and $f(1)$ is odd. Let $l=\deg f$, $1\le l\le t$.

First, $f$ cannot be cyclotomic. The linear possibilities are excluded by parity. A nonlinear cyclotomic polynomial would be reciprocal of even degree. Evaluating at a primitive $m$-th root $\xi$ and using $f(\xi)$ equal to a nonzero rational multiple of $\xi^k$ gives $m\mid2k-l$. But $0<2k-l<2m$ and $2k-l$ is even whereas $m$ is odd. Thus $r$ cannot supply $x$, since $X\mid Y-1$ would give a root of unity for $V$.

At a root $\theta$ of $X$, the field $\mathbb Q(\theta)$ must contain a nontrivial odd-order root of unity. Otherwise the only possible supplier of $x$ has order two and is Euler. Then $x$ is ordinary, with $a_x\ge2$ even, and that sole supplier $P$ satisfies $X^{a_x}\mid P+1$ as in OrderTransfer. Comparing degrees with $B\mid S_{a_x}(X)$ gives
$$
       \deg_T B\le a_x\deg_T X\le\deg_T P\le\deg_T B .
$$
This excludes the shifted case in (1). In the first case equality implies $S_{a_x}(\sigma R(z))$ is proportional to $A(z)$, since substitution of $V$ is injective. Take a nonreal $(a_x+1)$-th root of unity $\zeta$. All roots of $\sigma R(z)-\zeta$ then have modulus one. This polynomial is proportional to its conjugate reversal. The multiplier is nonreal by its real leading coefficient and nonreal constant term, so every intermediate coefficient must vanish since the intermediate coefficients are real. Moreover $|\sigma R(0)-\zeta|=1$ as the leading coefficient has modulus one. The nonzero integer $R(0)$ must have absolute value one, since $\zeta$ is nonreal. Thus $R(1)$ is even, a contradiction.

**The case $k=t$.** Here $R=z^t-A$ and only the shifted case occurs by parity since $A(1)=1$. For $\sigma=-1$ the label $X$ has 2-adically even constant $1/Q+1$ and odd leading coefficient in $T$. Hence some root is strictly inside the 2-adic unit disk, impossible for an Euler label by [OrderTransfer, Section 6](OrderTransfer.md#6-one-odd-prime-in-the-order-split-case). For $\sigma=1$, $Q=1$ gives a pure power. For $Q>1$ the constant of $X$ is negative and its leading coefficient positive. A real root contradicts the necessary odd-order root of unity in its field. We may therefore assume $t<k<m$.

## 4. Two tests on $f$

Let $\alpha=V(\theta)$ and $K_0=\mathbb Q(\alpha)$. Put $b=hD$, $\kappa=\pm r^{uD}$ so $\alpha=\kappa\theta^b$. By degree, $[K_0(\theta):K_0]=b$. Write $g(z)=z^l f(1/z)$ so $g(0)=1$. At least one of the following tests must pass.

1. For some odd prime $p$ with $p-1\mid l$, $g$ is a $(p-1)$-st power modulo $p$.
2. For some $\eta\in\{1,-1\}$ we have
$$
                g(\eta z^2)\equiv g(z)g(-z)\pmod4 .                    \tag{2}
$$

**Proof.** If $K_0$ contains a primitive odd prime-order root $\zeta_p$, then $p-1\mid l$. The polynomial $f$ is the product of the $p-1$ conjugates of the monic minimal polynomial of $\alpha$ over $\mathbb Q(\zeta_p)$. Their coefficients are algebraic integers since $\alpha$ is integral. At the totally ramified prime above $p$ all conjugates have the same reduction, over $\mathbb F_p$. Reversing proves test 1. In the shifted case it suffices to try $\sigma Q$ nonzero modulo $p$. If $p\mid Q$ and $p\nmid m$, the reduction $A$ is separable, impossible. If $p\mid Q$ and $p\mid m$, [Offsets, Section 3](Offsets.md#3-roots-of-unity-in-the-first-field) applies directly. Indeed $x\equiv1+\sigma V^k\not\equiv1\bmod p$, while $f$ has a simple root modulo $x$ by negligible coefficient heights and $f(V)=Qx$. Thus $K_0$ embeds into $\mathbb Q_x$, precluding $\zeta_p$.

Assume instead $K_0$ has no such root of unity. By Section 3 above and the radical argument of [Offsets, Section 4](Offsets.md#4-a-congruence-that-rules-out-odd-order-roots-after-lifting), the intersection $L=K_0(\theta)\cap K_0\mathcal C$ with the compositum with all cyclotomic fields is $K_0(\beta)$, where
$$
            s=[L:K_0]\ge2,\qquad s\text{ is a power of two},\qquad
            \beta^s=\alpha/\kappa .
$$
Indeed $s\mid b$ and $\beta=\theta^{b/s}$. If $s=2$ the quadratic extension is generated by an odd-order root, hence unramified above 2. If $4\mid s$ and $\sqrt{-1}\notin K_0$, the abelian quartic argument there gives $-\alpha/\kappa$ square in $K_0$.

For completeness suppose $4\mid s$ and $\sqrt{-1}\in K_0$. The extension $L/K_0$ is abelian and contains $\zeta_s$. An automorphism sending $\beta$ to $\zeta_s\beta$ acts on $\zeta_s$ by an exponent $u\equiv1\bmod4$. Its $j$-th iterate multiplies $\beta$ by $\zeta_s^{1+u+\cdots+u^{j-1}}$. The sum has 2-adic valuation $v_2(j)$, by splitting off factors $1+u^k$ of valuation one at each doubling. Thus the automorphism has order $s$. The cyclic extension has a unique quadratic subextension, which must lie inside the nontrivial subextension generated over $K_0$ by any new odd prime-order root of unity. Again the quadratic subextension generated by $\sqrt{\alpha/\kappa}$ is unramified above 2.

In each case $\eta\alpha$ for some fixed sign is a square modulo 4 in the product of the integer rings of $K_0$ above 2. This follows from the trace argument of Offsets using $\kappa$ odd. It applies to nonunits as well since the square root of an integral element is integral and elements congruent modulo 2 have squares congruent modulo 4. For clarity, if $J$ is the characteristic polynomial of multiplication by a square root modulo 4, the determinant identity is
$$
          \eta^l f(\eta z^2)\equiv(-1)^l J(z)J(-z)\pmod4 .
$$
Reducing modulo 2 gives $J\equiv f$ by Frobenius, so the product is unchanged modulo 4 on replacing $J$ by $f$. Reversal gives precisely (2) for either parity of $l$. This proves the disjunction. $\square$

## 5. Exhaustion through 1155

The [checker](source/Conductor-source/verify.mjs) enumerates odd squarefree $m$ from 3 through 1155 having at least three prime factors. It constructs $A$ by successive exact divisions using $\Phi_{pv}(z)=\Phi_v(z^p)/\Phi_v(z)$ for $p\nmid v$. It checks each remainder by the recurrence of multiplication by $z$ and reduction by the monic $A$, including the endpoint check at $z^m$. The first case of (1) is screened by $R(0)\ne0$, $|\operatorname{lc}(R)|=1$ and $R(1)$ odd. The second uses $R(1)$ even and allows every odd residue for $\sigma Q$ modulo 4 and every nonzero residue modulo each tested odd prime. These choices can vary independently, enlarging the search.

Test 2 is checked directly by multiplying coefficients through each even degree. The paired cross terms can all be taken with positive sign since the difference after doubling is divisible by 4. For test 1, if $g=H^{p-1}$ over $\mathbb F_p$ we can normalize $H(0)=1$, and we must have
$$
                         g(z)H(z)=H(z^p).
$$
This determines the coefficients of $H$ in order because $g(0)=1$. Any nonzero required coefficient beyond degree $l/(p-1)$ rejects the test. The checker requires rejection by degree $l$ and would stop with the parameters if this did not happen. Only primes through $l+1\le m$ are needed.

All operations use integers in the exact range of JavaScript numbers. The script enforces absolute coefficient bounds of 1,000 on the cyclotomic and remainder arrays. Each division update adds products of size at most $10^6$, at most 1,156 per slot. In the power test, the dot products have at most 1,156 terms of absolute value at most $1155\cdot1000$, followed by a scalar of size at most 1,155. In the modulo 4 test the coefficients to be multiplied have absolute value at most 2,000. All intermediate bounds are below $2^{53}$.

Run `node verify.mjs` with no external dependencies. The recorded V8 run gave the following counts.

| Item | Count |
|---|---:|
| Squarefree conductors | 54 |
| Unshifted positions screened | 1,887 |
| Shifted positions screened | 11,212 |
| Sign and residue combinations for (2) | 48,622 |
| Odd-prime and residue tests | 5,901,543 |
| Surviving positions | 0 |

Thus with the stated inputs, the nonsplit countersequence cannot have $m\le1155$. This proves the conditional theorem. The two tests remain necessary at every larger nonsplit conductor. The computation gives no argument that all larger conductors fail them.

### Independent calculation

A [second checker](source/Conductor-source/replay.mjs) uses the Möbius product for $A$ and a truncated reciprocal series for the remainders. It checks the signed determinant congruence before reversal, multiplying coefficients directly. For the odd-prime test it uses two different necessary conditions for $f$ to be a $(p-1)$-st power modulo $p$.

* At each element of $\mathbb F_p$ the value must be 0 or 1. The checker uses a sample of up to 15 elements, sufficient for a rejection as soon as a value lies outside that pair.
* Writing $f=h^{p-1}$ gives $h^{p-2}\mid\gcd(f,f')$, including when the derivative is zero. Thus the gcd must have degree at least $l-l/(p-1)$. The checker performs Euclidean division until the bound fails or the gcd is reached.

Run `node replay.mjs`. In the separate V8 calculation all counts from the table matched. The point test rejected 5,882,416 prime and residue combinations, and the gcd test rejected the remaining 19,127. No candidate reached the end of both tests. The second calculation checks the same mathematical reduction using a different implementation. It does not independently establish the reduction itself.
