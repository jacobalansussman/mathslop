# Shifted primes in different supplier branches

**Jacob Sussman** · AI-assisted proof draft for review

Two distinct primes $z,t$ in the positive levels of the trees of [Predecessors](Predecessors.md) have
$$
                       \log\gcd(z-1,t-1)=o(H).
$$
This applies to fixed paths in the same tree or different trees. We use the restriction to narrow the possible sources of repeated copies near the largest prime. In the original number $N$, the relevant remaining suppliers have prime powers of log size much greater than $\log P$ but exponents smaller than every fixed positive power of $P$, where $P$ is the largest prime factor.

All arithmetic conclusions assume the rational frame inequality [(F)](Jets.md#2-the-exact-height-input), used as a hypothesis from [this formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). We have not verified its proof. We use [Predecessors, Sections 2–5](Predecessors.md#2-the-local-statement) including its geometric dependencies.

## 1. Local separation

Use a scale $H\to\infty$ on a nonprincipal ultrafilter. Write $\Omega$ for the rational sequences of logarithmic height $O(H)$ and $F$ for the subfield of height $o(H)$. A label is an odd prime with $0<\lambda_x=\lim\log x/H\le1$. Put $S_j(X)=1+X+\cdots+X^j$. A root $x$ has $\lambda_x=1$ and
$$
              \log\operatorname{rad} S_a(x)=(a-1)H+o(H)
$$
for some fixed $a\ge1$. A path backwards from a root moves from $w$ to $z$ when $w\mid S_b(z)$ for a fixed positive even $b$. Write $z\to w$ for this divisibility. By Predecessors every encountered label has normalized log one.

**Theorem 1.** Under (F), if $z$ and $t$ are distinct labels reached after positive finite numbers of steps from roots, then
$$
                          \log\gcd(z-1,t-1)=o(H).                  \tag{1}
$$
There is also an individual estimate
$$
           \log\big((z-1)/\operatorname{rad}(z-1)\big)=o(H).
$$
In fact, let $z\to w$ and $t\to r$ be their last steps. For any nonzero $U,V\in F[X]$, the common log weight of their values outside the two parent primes satisfies
$$
     \sum_{\ell\notin\{w,r\}}
       \max(0,\min(v_\ell(U(z)),v_\ell(V(t))))\log\ell=o(H).        \tag{1a}
$$
Polynomial degrees are fixed on the filter. We use reduced rational values and count positive valuations. When $U=V=X-1$ the parent primes contribute nothing by the order test, so (1a) implies (1).

The distinction between roots and later labels in (1) is important. For the roots themselves Section 3 gives a bound on the number sharing a large divisor after shifting.

### A new supplier and the earlier field

Let $A$ be any field built by [Predecessors, Section 3](Predecessors.md#3-keeping-the-height-estimate-when-adding-a-supplier), and $z\to w$ a new transcendental supplier, $w$ in the earlier locus with $\lambda_w=1$. Put $\partial=w\partial_z$ over $A$. The normalized last slot of [Predecessors, Lemma 3](Predecessors.md#4-the-last-supplier-is-a-polynomial-parameter) gives
$$
                   d(\partial u)\le2d(u)+o(H),\qquad
             \log^+|\partial u|\le\log^+|u|+o(H),                  \tag{2}
$$
for $u\ne0$ algebraic over $A(z)$ with nonzero derivative, where $d$ is the log denominator. The second bound follows by replacing the last slot only at infinity. The baseline last determinant there is $w/z$, with log absolute value $o(H)$.

If $g\in\Omega^\times$ is algebraic over $A$ with $d(g)=o(H)$, we claim
$$
               \sum_{\ell:\ v_\ell(g)>0}v_\ell(z-1)\log\ell=o(H). \tag{3}
$$
Adjoin $g$ to the base as a regular coordinate without inverting it. At primes of positive valuation of both $g$ and $z-1$, use $z-1$ in the last slot. None is $w$, since $w\mid S_b(z)$ and $w\mid z-1$ together would give $w\mid b+1$. Thus the determinant gain is $v_\ell(z-1)\log\ell$. At primes in the marked support the possible charge is already included in the prefix cost. Elsewhere, resolve $g=0$ as well and choose a vanishing base parameter at the integral lift. The regularity of every divided base form gives an extra $\log\ell$ as in Predecessors, paying the charge. The exceptional primes from coefficients and denominators have total log radical $o(H)$, so one can allow their entire charge and use the ordinary adapted projective charts there. Equation (3) follows by (F). Applying the replacement at all prime divisors of $z-1$ while allowing the radical charge gives the individual estimate of Theorem 1.

For (1a) we need the following variant, valid for every nonzero $U\in F[X]$,
$$
      \sum_{\substack{\ell\ne w\\v_\ell(g)>0}}
                  \max(0,v_\ell(U(z)))\log\ell=o(H).                 \tag{3a}
$$
First take a nonconstant squarefree polynomial. Use $U(z)$ instead of $z-1$ and note that $w$ is a unit at each selected prime. The total loss from $U'(z)$ is negligible by a Bézout identity between $U$ and $U'$. More precisely, use the replacement only with positive gain, so the loss at each positive valuation is at most the positive part of the minimum of the two valuations. The sum of these minima with log weights is bounded by the log of a common denominator of the Bézout coefficients. For a general $U$ use its finitely many distinct irreducible factors with fixed multiplicities, absorbing the small scalar. The same proof by selecting at any set of primes of negligible log radical shows that those primes contribute only $o(H)$ to the positive valuations of $U(z)$ outside $w$.

## 2. Proof of Theorem 1

Suppose (1a) fails on a filter, necessarily with both polynomials nonconstant. Build the first path up to the label just before $z$, calling its field $A$ and its last label $w$. Then $z\to w$ is transcendental over $A$. Write $y$ for the second root and $t\to r$ for the last step of the second path.

Starting now from $A(z)$, adjoin $y$ and follow the second path. If any of its supplier steps is transcendental, that property propagates through $t$ by Predecessors, Lemma 3. But then (3a) at this last step with the earlier regular value $U(z)$ and last polynomial $V$ contradicts the assumed common divisor. Hence every label and cofactor of the second path is algebraic over $A(z,y)$.

We need $z$ to remain transcendental over $A(y)$. Otherwise $y$ is transcendental over $A$ and algebraic over $A(z)$. Apply the polynomial argument of [Predecessors, Section 5](Predecessors.md#5-separating-the-trees). Indeed all the second path coordinates are now algebraic over $A(z)$ with negligible log denominator. They are polynomials in $z$ over algebraic base constants, and $y=Q(z)$ is nonconstant and everywhere positive because of the first even-exponent supplier of $y$. With $f_y=S_a$ witnessing the root condition, the comparison in [Predecessors, (7)](Predecessors.md#5-separating-the-trees) gives
$$
               \frac{\partial y}{f_y(y)/\operatorname{rad} f_y(y)}
                           \in F^\times .
$$
Thus $f_y(y)/\partial y$ has negligible log denominator. Polynomiality forces $Q'\mid f_y(Q)$, impossible at a positive minimum of $Q$. This proves the needed transcendence.

Now $t$ must be transcendental over $A(y)$, since otherwise (3a) for $z$ over $A(y)$ applies with $g=V(t)$. In using that base, add $y$ by the root or algebraic construction as appropriate. The second path, when built over $A(y)$, must therefore have a first transcendental supplier step. There can be only one. Two would give transcendence degree at least two by propagation, whereas every label is algebraic over $A(y,z)$. Thus all steps before $t$ are algebraic over $A(y)$. Adjoin them, including $r$, to this base. Call the resulting field $B$. We have $z$ transcendental over $B$ and $t$ algebraic over $B(z)$ but transcendental over $B$. The same $\partial=w\partial_z$ kills $B$.

At $r$ use the last slot $S_c(t)$ witnessing the arrow $t\to r$. Its derivative polynomial $S_c'(t)$ is a unit there. The prefix frames for $B$ pay the charge at $r$, by the adapted chart at the regular coordinate $r$ if needed. This remains true if $r=w$. A net gain of even $\log r$ is impossible, so
$$
                        v_r(\partial t)\ge v_r(S_c(t))\ge1.
$$
Since $\partial t\ne0$, (2) implies that $\partial t=e r$ for some $e\in F^\times$. Indeed $\partial t$ has negligible log denominator and log absolute value at most $H+o(H)$, and $\log r=H+o(H)$.

Put $b_0=wt-er z$. Its derivative is zero. It is algebraic over $B$, since differentiating the minimal polynomial of $z$ over $B(b_0)$ would contradict separability if $b_0$ were transcendental. Its log denominator is negligible. Consider
$$
             g=\operatorname{Res}_X\big(U(X),
                   w^{\deg V} V((er X+b_0)/w)\big).
$$
This belongs to an algebraic extension of $B$ in $\Omega$ and has negligible log denominator. If nonzero, outside the primes of denominators of the polynomial coefficients the common prime divisors in (1a) divide $g$, by the polynomial resultant identity evaluated at $z$. The primes of the denominators have negligible log radical and contribute negligibly by the observation after (3a). Thus (3a) contradicts failure of (1a).

It follows that $g=0$. In an algebraic closure of a real closure of $\Omega$ there are roots $\xi,\theta$ of $U,V$, respectively, with
$$
                          w(t-\theta)=er(z-\xi).                   \tag{3b}
$$
If $\xi$ is nonreal, subtract the conjugate identity to see that $er/w$ is algebraic over $F$. Hence $er/w\in F$ by relative algebraic closure and $r=w$ by the valuation at $w$. If $\xi$ is real, extend that valuation to the algebraic closure. It is trivial on nonzero elements algebraic over $F$, and $z-\xi$ is a unit there. Otherwise $S_b(\xi)$ would vanish in the residue field even though $S_b(\xi)\ne0$ by positivity, since $w\mid S_b(z)$. The left side of (3b) has strictly positive valuation, so again $r=w$.

We now have $t=e z+d_0$ with $d_0=\theta-e\xi\in F$, again by relative algebraic closure. Here $e>0$, since $z,t$ have normalized log one and $d_0$ has negligible height. Reduce at $w$. The residues $\zeta,\nu$ of $z,t$ are nonidentity roots of unity of odd orders with $\nu=e\zeta+d_0$. This equality is in an algebraic extension of $F$, since $F$ embeds in the residue field. In an algebraic closure of the real closure of $F$, conjugation takes the two roots of unity to their inverses. Thus
$$
                    e=(\nu-\nu^{-1})/(\zeta-\zeta^{-1})
$$
is algebraic over $\mathbb Q$, and so is $d_0$. Both are rational since they are rational sequences annihilated by fixed rational polynomials.

In $\mathbb C$ all conjugates of $\zeta$ now lie on both circles $|X|=1$ and $|eX+d_0|=1$. If it has at least three conjugates the circles coincide, so $e=1,d_0=0$. Otherwise $\zeta$ is a primitive cube root, as its order is odd and nontrivial. Then $\nu$ is also a primitive cube root since it has degree at most two and nontrivial odd order. Of the two choices $\zeta,\zeta^{-1}$ only the first allows $e>0$, giving $e=1,d_0=0$ once again. This would give $t=z$, a contradiction. $\square$

### When a parent can contribute

For $t\to r$ at positive depth and **any** label $w$ in the trees distinct from $t,r$, we have $v_w(V(t))=0$ for $0\ne V\in F[X]$. For positive-depth $w$ this is (1a) with the identity polynomial at $w$. In particular if the two parents in (1a) are different and neither is the opposite endpoint, neither parent contributes any common weight.

Here is a proof when $w$ is a root. Suppose $v_w(V(t))>0$. Build $w$ first and follow the other path from its root $y$ to $t$. By (3a) with earlier coordinate $w$, no supplier step can be transcendental, since that property would propagate to $t$ and $w\ne r$. Thus the path field is algebraic over $F(w,y)$. Single-path independence forces depth one, $y=r$, and $w,y$ independent. Consequently $w$ is algebraic over $F(y,t)$ and transcendental over $F(y)$.

By Predecessors, Lemma 3 applied to the supplier $t\to y$, write $w=Q(t)$ with $Q$ nonconstant over algebraic base constants. Since $V(t)/w$ has negligible log denominator, the same lemma gives $Q\mid V$ as polynomials. With $f_w=S_a$ as in the root condition and $R_w=f_w(w)/\operatorname{rad}f_w(w)$, the comparison in Predecessors, (7) gives
$$
                          y Q'(t)/R_w\in F^\times .
$$
Thus $Q'\mid f_w(Q)$ by the same polynomiality argument as before. Write $Q=C T$ with $T$ monic. Its roots are algebraic over $F$ by $Q\mid V$, so $T\in F[X]$ by relative algebraic closure. If $\deg T\ge2$, evaluation at a root of $T'$ gives $C T(\alpha)$ a root of $f_w$. It is nonzero. Thus $C$ is algebraic over $F$ and belongs to $F$, contradicting $\lambda_w=\lambda_t=1$ since then $\lambda_w=\deg T$.

We are left with $w=C(t-h)$ for $h\in F$. At $y$, $t-h$ is a unit since $y\mid S_c(t)$ with $c$ even and $S_c(h)\in F^\times$. So $v_y(C)=0$. The relation $yC/R_w\in F^\times$ gives $v_y(R_w)=1$ and negligible log denominator for $C$. Its normalized log absolute value is zero, so $C\in F^\times$. Now both $S_c(X)$ and $f_w(C(X-h))$ are squarefree over $F$. Their least common multiple is squarefree and has derivative a unit at its root modulo $y$, by Bézout. Factoring that least common multiple over $F$ into distinct irreducibles, at most one factor can vanish at $t$ modulo $y$. Since both polynomials vanish there, their valuations at $t$ are the same. The first has valuation one by Predecessors, Theorem 2, whereas $y\mid R_w$ requires the second to have valuation at least two. This contradiction proves the assertion.

## 3. A uniform order bound within the trees

Use the setting of [Predecessors, Section 1](Predecessors.md#1-an-estimate-on-the-scale-of-the-largest-prime). Thus $N$ is odd with at most one prime of odd exponent, $P$ its largest prime, $H=\log P\to\infty$, $L=\log N$, and $\log(N/\gcd(N,\sigma(N)))=o(L)$. Write $a_p=v_p(N)$, $W_p=a_p\log p$, $n_p=a_p+1$, $S_p=S_{a_p}(p)$ and $m_{pq}=v_q(S_p)$.

Take any sequence $\delta\to0$. Fix $A\ge1$, $C>1$ and $h\ge1$. Start with the primes
$$
 \mathcal R_{\delta,A}=\{x\mid N:\ x\text{ prime},\ a_x\le A,\
 \log x\ge(1-\delta)H,\
 \log\operatorname{rad} S_x\le(a_x-1+\delta)H\}.
$$
Take all their suppliers backwards through depth $h$, keeping only steps whose supplier $z$ has even exponent and $W_z\le CH$. Denote the union of the levels from zero to $h$ by $\mathcal V$. By [Predecessors, Section 6](Predecessors.md#6-cutting-off-the-trees-and-summing-the-costs) their exponents are uniformly bounded along the sequence, all their log sizes are $(1+o(1))H$, and every choice of a fixed path gives the local setting of Theorem 1 on a filter with fixed data.

**Proposition 2.** Under (F), for every fixed $\gamma>0$ there is a bound along the sequence on
$$
                    \#\{x\in\mathcal V:\ x\equiv1\bmod d\}
                     \qquad(d\ge P^\gamma),                       \tag{4}
$$
uniform over integers $d$ in this range. At positive depths combined this count is at most one eventually.

**Proof.** A failure at positive depths would give two paths contradicting Theorem 1 on a filter. For roots, suppose we can take unbounded sets for a common $d$ at each index in a subsequence. We may choose two roots $x,y$ algebraically independent over $\mathbb Q$ in the sequence field by interpolation as in [Predecessors, Section 7](Predecessors.md#7-three-disjoint-costs). Indeed the Cartesian square of a growing set eventually lets us avoid the zeros of the product of any fixed finite list of nonzero polynomials in two variables. Increase this list slowly through an enumeration. Fix the two root exponents on the filter.

For either root $x$, put $f=S_{a_x}$. Set $J(X)=(X-1)f(X)$. With derivation $x\partial_x$, use $x$ at infinity. At each finite prime dividing $J(x)$ take $J(x)$ only if it gives a positive log determinant gain, retaining $x$ otherwise. The polynomial $J$ is squarefree with nonzero constant, so the total log determinant gain is at least
$$
                    \log f(x)+\log(x-1)-O_A(1).
$$
Indeed the loss is truncated at the smaller of the valuations of $J(x)$ and $xJ'(x)$, with total log weight bounded by the fixed resultant of $J$ and $XJ'$. Elsewhere use $x$. The separate charge at this coordinate is at most
$$
           \log x+\log\operatorname{rad} f(x)
                   +\log\operatorname{rad}(x-1)
              \le \log f(x)+\log(x-1)+o(H).
$$
The individual radical bound is saturated for $f(x)$ by the root hypothesis. Also the one-slot inequality (F) with these choices forces
$\log((x-1)/\operatorname{rad}(x-1))=o(H)$.
Thus $\log\operatorname{rad} d\ge\gamma H-o(H)$. In the joint diagonal frame of $x,y$ every prime of $d$ is charged only once instead of twice. This contradicts (F), proving (4). $\square$

## 4. Removing the largest exponents from the boundary count

**Theorem 3.** Under (F), for fixed $\epsilon>0$ and the trees of Section 3,
$$
        \sum_{q\in\mathcal V}m_{pq}\log q=o(W_p)
           \quad\text{uniformly over }p\mid N,\ n_p\ge P^\epsilon.  \tag{5}
$$

**Proof.** Set $n=n_p$. Repeated copies beyond the first in $S_p$ have total log weight $o(W_p)$ by [Predecessors, Section 7](Predecessors.md#7-three-disjoint-costs), uniformly since $n\to\infty$. For any prime $q\mid S_p$ the multiplicative order $d$ of $p$ modulo $q$ divides $n$, and $d\mid q-1$. The case $d=1$ is allowed.

For each $d<n^{1/2}$ the product of distinct primes of that order divides $p^d-1$, so their combined log weight over small orders is at most $\tau(n)n^{1/2}\log p$. For each $d\ge n^{1/2}\ge P^{\epsilon/2}$ the number of such primes inside $\mathcal V$ is bounded by Proposition 2 with $\gamma=\epsilon/2$. This costs at most $K\tau(n)H$ for a fixed $K$ independent of $p,n$. Both costs are $o(W_p)$ since $H\le(\log n)/\epsilon$ and $\tau(n)=n^{o(1)}$. For the last estimate, for each $\alpha>0$ use $b+1\le l^{\alpha b}$ for all sufficiently large primes $l$ and exponents $b\ge1$, and bound the finitely many other ratios $(b+1)/l^{\alpha b}$ by constants depending on $\alpha$. This proves (5). $\square$

Define a more restricted quantity than $s$ in Predecessors,
$$
 \begin{split}
 s_0={}&\lim_{\epsilon\downarrow0}\lim_{\eta\downarrow0}
               \lim_{C\to\infty}\limsup_N\frac1L
            \sum_{\substack{p,q\mid N:\ W_p>CH,\ n_p<P^\epsilon\\
                         \log q\ge(1-\eta)H,\ m_{pq}=1}}\log q ,
 \end{split}
$$
where $p,q$ are prime and the three outer limits exist by monotonicity. Write
$$
 R_{\delta,A}=\sum_{x\in\mathcal R_{\delta,A}}W_x,\qquad
 M_\delta=\sum_{\substack{p,q\mid N:\ \log q\ge(1-\delta)H\\m_{pq}\ge2}}
                          m_{pq}\log q .
$$

**Corollary 4.** Under (F), for every fixed $A$,
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\limsup_N R_{\delta,A}/L\le\min(s_0,1/2),\qquad
 \lim_{\delta\downarrow0}\limsup_N M_\delta/L\le\min(s_0,1/3).}        \tag{6}
$$
In particular both limits vanish if for some fixed $C_1,\epsilon_1>0$ the total weight of $p$ with $W_p>C_1 H$ and $n_p<P^{\epsilon_1}$ is $o(L)$. Exponents at least $P^{\epsilon_1}$ may still carry substantial weight.

**Proof.** Use [Predecessors, Sections 6–7](Predecessors.md#6-cutting-off-the-trees-and-summing-the-costs). If $H/L$ is bounded below both estimates already vanish by [Strict](Strict.md). Otherwise work along a subsequence with $H=o(L)$ and $\delta\to0$. At fixed $h,C,\eta,\epsilon$ the contribution to the missing copies at levels below $h$ from $n_p\ge P^\epsilon$ is $o(L)$ in log weight by summing (5). The unique possible odd-exponent input below the cutoff costs at most $CH$, and deficits cost at most $\log D$. The remaining suppliers outside the trees' cutoff have $W_p>CH$, $n_p<P^\epsilon$. Their repeated contributions cost at most $\epsilon_C L$ with $\epsilon_C\to0$ by the uniform growing-exponent estimate. Every included column has $\log q\ge(1-\eta)H$ eventually.

Consequently the discounted count of missing copies in Predecessors gives an upper bound for $R_{\delta,A}/L$ by the normalized sum defining $s_0$ at these fixed parameters, plus $2^{1-h}+\epsilon_C+o(1)$. First take upper limits, then let $h$ and $C$ grow and $\eta,\epsilon$ decrease in the indicated order. This proves the bound by $s_0$. Repeated contributions at the top from each fixed bounded range of exponents have their suppliers among the roots with a possibly enlarged threshold tending to zero. The contribution from larger exponents tends uniformly to zero as the range grows, giving the other bound by $s_0$. The remaining constants follow directly from Predecessors. $\square$

## 5. An estimate for an arbitrary divisor sum

There is a related estimate without a largest prime, a tree, or the perfection equations. For a fixed squarefree polynomial $G\in\mathbb Z[X]$ with $G(0)G(1)\ne0$ define
$$
                  \rho_G(q)=\log\frac{|G(q)|}{\operatorname{rad} G(q)}
$$
when $G(q)\ne0$. Set $\rho_G(q)=0$ at its finitely many prime zeros.

**Theorem 5.** Assume (F). For every fixed $\epsilon>0$, as $n\to\infty$, uniformly in the prime $p$,
$$
 \boxed{\displaystyle
   \sum_{\substack{q\ {\rm prime}:\
       \log n+\rho_G(q)>(1+\epsilon)\log q}}
       v_q(S_{n-1}(p))\log q=o(n\log p).}                           \tag{7}
$$
For example for fixed $b\ge1$, take $G=S_b$. Apart from an exceptional part of negligible log weight, prime factors $q$ of $S_{n-1}(p)$ satisfy
$$
          \log\operatorname{rad} S_b(q)
                   \ge (b-1-\epsilon)\log q+\log n .
$$
This improves the ordinary one-variable radical estimate where $\log n$ is a significant part of $\log q$.

**Proof.** We first show that for any fixed $\alpha>0$, uniformly in $X\to\infty$ and positive integers $d$, only boundedly many primes $q\le X$ satisfy
$$
      d\mid q-1,\qquad
      \log d+\rho_G(q)>\log q+\alpha\log X.                          \tag{8}
$$
Otherwise select a fixed $k>1/\alpha$ primes $q_i$ from growing sets, algebraically independent over $\mathbb Q$ in the sequence field at scale $\log X$, as in Section 3 using $k$ variables. We can omit the zeros of $G$. Put $J(X)=(X-1)G(X)$. For each Euler derivation in $q_i$ take $q_i$ at infinity. At finite primes use $q_i$ unless $J(q_i)$ has positive valuation and its slot gives a strictly positive log determinant gain, in which case use $J(q_i)$. The polynomial $J$ is squarefree with nonzero constant. The determinant gains at least
$$
                 \sum_i\log|(q_i-1)G(q_i)|-O_{k,G}(1)
$$
by the fixed resultant of $J$ and $XJ'$ as in Section 3. The joint charge is at most
$$
       \sum_i\left(\log q_i+\log\operatorname{rad} G(q_i)\right)
             +\log d+\sum_i\log((q_i-1)/d).
$$
In particular the common integer $d$ need not be squarefree. This gives
$$
                 \sum_i(\log d+\rho_G(q_i)-\log q_i)
                         \le \log d+o(\log X)
$$
by (F), a contradiction since $d<X$. This proves (8).

Now $\rho_G(q)\le(1+o(1))\log q$ as $q\to\infty$, by the same positive-gain choice with $G$ alone for nonconstant $G$. A constant gives this bound immediately. Choose a fixed $B>\max(1,2/\epsilon)$. No $q>n^B$ violates the desired inequality for large $n$. The distinct primes $q<n^{1/2}$ have total log weight $O(n^{1/2}\log n)$. Repetitions beyond the first at all primes together cost $o(n\log p)$ by the sparse estimate for $p^n-1$, uniformly in $p$.

For the remaining distinct prime factors split by order $d\mid n$. Fix $\kappa=\min(1/4,\epsilon/4)$. The orders $d<n^{1-\kappa}$ contribute at most $\tau(n)n^{1-\kappa}\log p=o(n\log p)$. At the larger orders any violating prime satisfies
$$
             \log d+\rho_G(q)>\log q+(\epsilon/2-\kappa)\log n.
$$
Use (8) with $X=n^B$ and $\alpha=(\epsilon/2-\kappa)/B$. For each order only boundedly many such primes remain, costing $O_{G,\epsilon}(\tau(n)\log n)$ altogether. This proves (7). $\square$

The same argument bounds the joint excess at $q-1$ and $G(q)$. In (7) one may replace $\log n+\rho_G(q)$ by
$$
                  \log\operatorname{rad} n+\rho_{(X-1)G}(q).
$$
Indeed in (8) make the analogous change with $d$. For the new charge bound, the support of $\operatorname{rad} d$ occurs in every $J(q_i)$, so its log size is saved $k-1$ times from the sum of individual log radicals of $J(q_i)$. This gives the same contradiction. Use the one-variable bound with $J$ for the upper cutoff, and $\log(\operatorname{rad} n/\operatorname{rad} d)\le\log(n/d)$ at the larger orders.

## 6. Checks and scope

The [finite checks](source/Shifted-source/verify.mjs) use exact integers. The script computes 1,344 Sylvester resultants for rational affine substitutions in even-exponent geometric sums and verifies 14,784 divisibilities by common factors of paired evaluations. It also tests 6,519 prime incidences grouped into 5,146 order classes, and 753 instances of the joint support estimate. It includes 24 tests in which the derivative valuation at 3 exceeds the polynomial valuation. For $S_2(X)$ and $X=(3^k-1)/2$ with $k\ge2$, $v_3(S_2(X))=1$ while $v_3(S_2'(X))=k$. This is why the original slot must remain available in Sections 3 and 5 and in the corresponding calculation of Predecessors, Section 7. These are checks of finite steps only. They do not establish the height hypothesis, the geometry or any asymptotic assertion.

This narrows the exceptional range in the estimate of [Predecessors](Predecessors.md). The intermediate range is nonempty as a matter of scales. For example a length of order $(\log P)^2$ can exceed every constant multiple of $\log P$ and still have logarithm $o(\log P)$. This is an example of relative growth rates, with no assertion that the lengths occur in an odd perfect number. The bounds still allow most prime logs to be small relative to $H$ and allow columns filled by distinct suppliers. This research draft has not been formally verified or peer reviewed.
