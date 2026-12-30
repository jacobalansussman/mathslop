# Detecting a returning prime with small sets of factors

**Jacob Sussman** · AI-assisted proof draft for review

Assume the rational logarithmic frame hypothesis [(F)](Jets.md#2-the-exact-height-input) from the [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). We have not audited a proof of that input. We use the relative curve argument of [Rays, Lemma 3](Rays.md#3-a-relative-curve-argument).

A group of primes on a directed cycle can be constrained by other numbers with no graph relation to them. The test is whether a polynomial in those numbers can vanish modulo a prime in the group without vanishing identically. The polynomial, its degree and the number of variables can all change from test to test.

## 1. The result

Use the field $\Omega$ of rational sequences of logarithmic height $O(H)$ at a scale $H\to\infty$ on a nonprincipal ultrafilter. Write $F$ for the relatively algebraically closed subfield of height $o(H)$. For $A\subseteq\Omega$ let $\operatorname{acl}(A)$ denote the elements of $\Omega$ algebraic over $F(A)$. A large prime $q$ has $\lambda_q=\lim(\log q)/H$ positive and finite. The valuations at $q$ of any fixed nonzero element of $\Omega$ are bounded, so they give an integer valuation, trivial on $F$.

For a fixed finite tuple $t$ of nonzero elements put
$$
            c(t)=\lim H^{-1}\sum_{\ell:\ \exists i,\ v_\ell(t_i)\ne0}
                          \log\ell .
$$
This is a union of prime supports of numerators and denominators. Say $t$ detects $q$ if $v_q$ is nontrivial on $F(t)$. When $c(t)<\lambda_q$, all entries are units at $q$. Detection then means that some polynomial over $F$ has nonzero value at $t$ but vanishes modulo $q$. This follows by writing a rational function of nonzero valuation as a quotient. Equivalently the residue tuple has strictly smaller transcendence degree over $F$. The dimension drops because a proper closed subset of an integral affine variety has smaller dimension.

Let the labels be distinct large odd primes with fixed positive exponents $a_p$ at their respective positions, at most one odd. Write $p\to q$ for $q\mid S_{a_p}(p)$, where $S_a(X)=1+\cdots+X^a$.

**Theorem 1.** Suppose
$$
                     p_0\to p_1\to\cdots\to p_r,\qquad r\ge1
$$
is a fixed walk, allowing $p_r=p_0$. Let $M=\operatorname{acl}(M)$ be a subfield of $\Omega$. If for every $\epsilon>0$ there is a finite tuple $t$ in $M$ with $c(t)<\epsilon$ detecting both $p_0$ and $p_r$, then
$$
                            p_0,\ldots,p_{r-1}\in M.             \tag{1}
$$
In particular if $M$ omits any label of a strongly connected component containing a nonempty cycle, then for each $q$ in that component some $\epsilon(M,q)>0$ satisfies
$$
            t\text{ in }M,\quad c(t)<\epsilon(M,q)
                     \quad\Longrightarrow\quad v_q|_{F(t)}=0.    \tag{2}
$$
Take the walk from $q$ through the omitted vertex and back to $q$. A singleton with no edge has no such walk.

**Corollary 2.** Let a strongly connected component contain an infinite set of labels of finite transcendence degree over $F$, with a sequence of distinct members whose $\lambda$ tend to zero. Then those members generate the entire component up to algebraic extension, even after discarding finitely many. More precisely every tail of the sequence has the same transcendence degree as the component.

To prove this, take the descending algebraic closures in $\Omega$ of the fields of the tails. Their finite transcendence degrees stabilize, so the fields themselves stabilize. Fix one label in a stabilized tail. Bases from arbitrarily far out have bounded size and total normalized log tending to zero. The fixed label is algebraic over each basis, hence its valuation is nontrivial on that basis field since a trivial valuation stays trivial in algebraic extensions. Apply (2) to the stabilized field.

Thus in the concentrated situation of [Rays, Section 7](Rays.md#7-what-this-implies-for-a-concentrated-sequence), **every infinite subset** of a component of finite transcendence degree has that full degree. If the component has infinite transcendence degree, every finite-rank subfield over $F$ contains only finitely many of its labels. No edges between the members of the subset are required.

## 2. Descending fields and one fixed curve

Choose detecting tuples $t^{(n)}$ in $M$ with $c(t^{(n)})<2^{-n}$. Put
$$
       K_n=\operatorname{acl}\left(\bigcup_{m\ge n}t^{(m)}\right),
               \qquad K_*=\bigcap_n K_n .
$$
Each is relatively algebraically closed in $\Omega$ and contained in $M$. Any finite selection of entries from level $n$ onwards costs at most $2^{1-n}$ in the limit, regardless of the number selected.

Suppose an input of the walk is outside $M$. The transcendence degree of each prefix of the list of inputs over $K_n$ is nondecreasing with $n$ and bounded, hence constant eventually. For all sufficiently large $n$ the last transcendental adjunction is the same input $y$. Let $b$ be the list of earlier inputs, possibly empty. The final edge is still available even when $y$ is the last input.

Here is why equations can be fixed even though the fields shrink. Over $K_n$ the affine locus of the whole list of inputs is geometrically integral, by relative algebraic closure and characteristic zero. For $m\ge n$ large the base change of the locus over $K_m$ to $K_n$ contains the locus over $K_n$ and has the same dimension. Thus they agree. For one fixed term order the reduced Gröbner bases coincide, by uniqueness and invariance under extension of the coefficient field. Their finitely many coefficients belong to $K_*$. The same holds for the prefix before $y$. Take the field $K_0'$ generated over $F$ by all these coefficients. The two loci over $K_0'$ have the stabilized dimensions, since their defining bases still generate the ideals after extending to $K_n$ and the equations vanish on the actual sequences.

Shorten the suffix from $y$ to the endpoint $p_r$ to remove repetitions while keeping at least one edge. If $y=p_r$, keep a nonempty simple return from $y$. Otherwise take a simple path. Write $z$ for the inputs of this shortened path including $y$, and the integral cofactors between successive inputs. Do not include the moving cofactor used to introduce $y$ below. The field
$$
                      E=K_0'(b,z)
$$
has transcendence degree one over $K_0'(b)$. This follows from the two dimensions and transcendence of $y$ over $K_n(b)$ for large $n$. Let $K$ be the relative algebraic closure of $K_0'(b)$ in $E$. It is finite over $K_0'(b)$. On the smooth projective geometrically integral curve of $E/K$ mark the poles of all $z$ and of $1/y$. These marks are fixed. In particular both zero and infinity for $y$ are removed.

## 3. Realizing the fixed curve at small cost

At each large $n$ take a finite tuple $u$ of entries from the tail starting at $n$, including all of $t^{(n)}$, such that the compositum $F(u)K_0'$ is algebraic over $F(u)$. This is possible by the finite list of coefficients. Both endpoint valuations are detected and $c(u)\le2^{1-n}$. Take $n$ so large that $u$ consists of units at both endpoints.

Start with $u$ and the inverses of its entries. On the affine locus the wedge of the logarithmic differentials of a transcendence basis selected from $u$ is a nonzero regular top form with at most logarithmic poles at infinity. Adjoin the finitely many coefficients of $K_0'$ by algebraic steps after scaling, and later the generators of $K$ once $b$ has been adjoined. Here scaling means multiplying by nonzero elements of the available coordinate ring to get a monic equation over it. The resulting coordinate has denominator supported on the same primes as the earlier denominators up to a set of log radical $o(H)$, by the monic equation and the small heights of its finitely many coefficients from $F$. It stays integral at the two endpoint primes. Scaling does not change the field generated over the preceding field.

Use a nonzero polynomial value $A(u)$ detecting $p_0$ and another $G(u)$ detecting $p_r$. Coefficients lie in $F$. Adjoin the first input $p_0$ by including $A(u)/p_0$ as well, then proceed along the arrows with their cofactors. The moving initial quotient introduces no denominator prime at $p_0$ since $v_{p_0}(A(u))\ge1$. The same assertion holds at $p_r$ when the two endpoints agree. The construction is by divisor steps as in [Rays, Section 2](Rays.md#2-height-cost-of-puncturing-the-starting-coordinate). It works for regular functions with rational sequence values by exactly the residue argument there.

Denote the base just before adjoining $y$ by $B$ and its logarithmic top form by $\beta$. Include the scaled generators of $K$ in this base. Its field is algebraic over $F(u,b)$, so $y$ is still transcendental over it. Adjoin $y$ with its cofactor, then use the shortened path. Since $E/K$ is geometrically integral of dimension one and $y$ remains transcendental, the total field is the base change of the fixed curve field to $F(B)$. On a compatible resolution over the affine loci the generic interior avoids all the marks. In particular the cofactor relation for $y$ makes it a unit on the generic fiber even if the earlier output is the moving $A(u)$.

If the fixed curve has positive log canonical degree, apply [Rays, Lemma 3](Rays.md#3-a-relative-curve-argument) with this $\beta$. It gives two logarithmic pluricanonical forms of fixed degree $m$ with the same ratio $R\in E$ transcendental over $F$ at every level. The height argument of [Rays, (3)](Rays.md) uses projective charts at the primes supporting $u$ in place of the single starting prime. The other denominator supports are already covered up to negligible cost. Thus
$$
                     \lim h(R)/H\le m c(u)\le m2^{1-n}.
$$
Sending $n$ to infinity contradicts $R\notin F$. The curve has genus zero and precisely two marks, since the nonconstant $y$ has both zeros and poles.

Write $\partial=y\,d/dy$ over $K$, equivalently over each base field $F(B)$ after extension. For each $w\in E$ we have
$$
              d(\partial w)\le2d(w)+o(H),\qquad
              v_{p_r}(\partial w)\ge v_{p_r}(w),                 \tag{3}
$$
where $d$ is log denominator, $d(0)=0$ and valuations of zero are infinite. For clarity, the base chart and whole chart in [Rays, Section 4](Rays.md#4-coming-back-to-the-ray) now have combined initial truncation cost at most $(c(u)+o(1))H$, using the union of supports. Substituting $w$ after the base chart where $\partial w$ has poles therefore gives the first bound with extra cost $c(u)H$ before taking $n\to\infty$. At $p_r$ resolve also the zero divisor of the base function $G(u)$. Good reduction there holds for each fixed level, since all coordinates of the base are integral at $p_r$, including the inverses of $u$, and all fixed coefficients are small. One vanishing local parameter gives a determinant gain covering the single charge. A pole of $\partial w/w$ there would cost at least $\lambda_{p_r}$ in normalized log, impossible as soon as $c(u)<\lambda_{p_r}$. This is the second bound. The derivatives in (3) are always those of the fixed field $E$.

Over algebraically closed base constants take the parameter $v$ with $y=v^e$ on this twice-punctured line, choosing the positive root for the sequence embedding. Every entry of $z$ is a Laurent polynomial in $v$. Its individual terms are projections by rational polynomials in $\partial$ and have negligible log denominator by (3), since all entries of the **fixed** tuple $z$ are integers. This is why we omitted the moving initial cofactor. Starting at $S_{a_y}(v^e)$, whose constant is one, the two lowest terms of any next divisor and cofactor multiply to a nonzero element of $F$. They therefore both have negligible height, so both belong to $F$ and have exponent zero. Each output again has nonzero constant by positivity for an even exponent. If an odd exponent occurs after $y$, its input divides an everywhere positive even-exponent output and has constant sign over the real closure, hence positive constant. This is precisely the sign argument in [Rays, Section 4](Rays.md). The last output is divisible by $p_r$. Its projection onto its nonzero constant is still divisible there by (3), contradicting triviality of the valuation on $F$. This proves (1) and (2). $\square$

## 4. A separation result with no return hypothesis

A sparse integer has log radical $o(H)$. Let $A,B$ be two fixed finite tuples of positive sparse integers, with no prime in common between the two tuples at specialization. Suppose two large primes $p,q$ satisfy
$$
              p\mid P(A),\qquad q\mid Q(B)
$$
for nonzero integer values of polynomials over $F$. Then under (F) **there is no directed path from $p$ to $q$**, even allowing a path of length zero.

First note that a large prime cannot have nontrivial valuation on both $F(A)$ and $F(B)$. Choose multiplicative bases modulo $F^\times$ from the subgroups generated by the two tuples, allowing quotients. Their union is independent modulo $F^\times$ by the disjoint supports, hence algebraically independent over $F$ by [Jets, Lemma 3](Jets.md). All these coordinates are units at a large prime and jointly have negligible log radical. If both valuations were nontrivial, in each block take a polynomial of minimal degree giving a nonzero value vanishing at the prime. A partial derivative is a unit by minimality. Replace the two corresponding slots in the logarithmic frame at that prime. The block determinant gains at least twice the prime log against one charge, contradicting (F). This also proves the assertion for length zero.

For positive length apply Theorem 1 with $M=\operatorname{acl}(A,B)$ and $t=(A,B)$. All inputs along the path are in $M$. We verify that they are actually in $\operatorname{acl}(A)$.

Indeed let $w$ be any large prime in $M$ dividing a nonzero integer $C\in\operatorname{acl}(A)$. Both $w$ and $C/w$ have negligible log denominator. By [Local, Theorem 1](Local.md) each is a finite sum of terms whose fixed powers are monomials in the two multiplicative bases times elements of $F^\times$. Over an algebraic closure take common roots of both bases, embedding these expressions into a Laurent polynomial ring over algebraically closed constants. The root variables are algebraically independent. The product $C$ involves only the first block, by the same result applied to $A$. Consequently $w$ has only one exponent vector in the second block, since the width in any one variable is additive in products. Thus for some fixed positive $m$,
$$
                       w^m=U V,\qquad U\in\operatorname{acl}(A),
                 \qquad V\text{ a Laurent monomial in the }B\text{ basis}.
$$
Here $U=w^m/V$ lies in $\Omega$.

Every nonzero member of $\operatorname{acl}(A)$ has total absolute valuation weight $o(H)$ on the support of the chosen $B$ basis. For rational functions of the first basis this follows from [Local, (3)](Local.md#2-projecting-onto-monomials), applied with the joint basis. All first-block weights vanish on that support. Passing to algebraic elements follows by comparing two terms of least valuation in a polynomial equation, bounding absolute valuations by the sum of the absolute coefficient valuations. As $w$ is a unit at every prime supporting $B$, the same estimate holds for $V$, supported entirely there. Hence $V\in F^\times$ by its height, and $w\in\operatorname{acl}(A)$.

Start this observation at $C=P(A)$ and repeat with the successive outputs. The last output is in $\operatorname{acl}(A)$ and has positive valuation at $q$. This forces nontrivial valuation on $F(A)$, contrary to the first paragraph since $q\mid Q(B)$. $\square$

## 5. An arithmetic consequence on finite cycles

For an ordinary integer $m>0$ let $\operatorname{rad}(m)$ be the product of its distinct prime divisors.

**Theorem 3.** Assume (F). Fix positive integers $k,A$. Suppose $p$ is on a directed cycle of at most $k$ distinct odd primes with exponents at most $A$, at most one odd. As before, an edge $x\to y$ requires $y\mid S_{a_x}(x)$. There is a constant $\delta_{k,A}>0$ such that for **all** positive integers $u,v,w$,
$$
                  u-v=wp\quad\Longrightarrow\quad
                  \log\operatorname{rad}(uvw)\ge\delta_{k,A}\log p.        \tag{4}
$$
No bound on the three integers is assumed. In particular $\operatorname{rad}(p+1)\ge p^{\delta_{k,A}}$, and only finitely many Mersenne primes can lie on these cycles. Taking $u=p+c$, $v=c$, $w=1$ gives the same lower bound for $\operatorname{rad}(c(p+c))$ at every positive shift $c$.

**Proof.** Otherwise take a sequence with the log radical $o(\log p)$. We must have $p\to\infty$ after passage to a subsequence since $u>1$. At scale $H=\log p$ every cycle vertex is large. Indeed $\log y\le A\log x+\log2$ along an edge, and there are bounded paths in both directions. Pass to a fixed cycle and exponent list.

Eventually $p$ divides none of $u,v,w$. Divide out $g=\gcd(u,v)$, which divides $w$ since $p\nmid g$. Retain the letters for the resulting triple, so $u,v$ are coprime. We have $\log u=O(H)$. For completeness if $\log u/H$ were unbounded take scale $H'=\log u$ on a subsequence with $H=o(H')$. Both $z=u/v$ and $z-1=wp/v$ would be sparse there. Since $h(z)=H'$, this contradicts [Jets, Lemma 3](Jets.md#3-denominators-of-derivatives). The two quantities would be multiplicatively dependent modulo small constants, impossible for a nonconstant $z$ and $z-1$ as rational functions of $z$.

At scale $H$ the triple now lies in $\Omega$ and is sparse. The prime $p$ is detected by this tuple, since $p=(u-v)/w$. Applying (1) to the cycle from $p$ back to $p$ puts all cycle labels in $\operatorname{acl}(u,v,w)$. The integral cofactors on its edges are there too.

By [Local, Corollary 2](Local.md), represent the labels and cofactors as finite sums of sparse monomials. Choose a multiplicative basis modulo $F^\times$ for the subgroup generated by the individual terms and $u,v,w$, changing signs to choose positive representatives. Independence over $F$ by [Jets, Lemma 3](Jets.md) makes all the equations Laurent polynomial identities in these basis variables, with coefficients in $F$. In particular
$$
                       U-V=W P
$$
where $P$ represents $p$, and $U,V,W$ are monomials with positive coefficients. The exponent vectors of $U,V$ must differ. Otherwise $p$ would itself be sparse.

Specialize this finite list of identities to rational coefficients preserving all specified signs and the positive values of the labels at the actual positive parameter point. On the positive real torus every vertex polynomial whose predecessor has even exponent is nowhere zero, since it divides an everywhere positive geometric sum. Such a polynomial is positive throughout by continuity and connectedness. If there is an odd-exponent vertex, its own predecessor has even exponent, so its polynomial is positive too. Its output is consequently positive throughout, giving the same conclusion for its successor. Thus $P$ is nowhere zero on this torus. But two positive monomials with distinct exponent vectors agree somewhere on it, by varying a coordinate where the exponents differ. This contradicts $U-V=WP$. $\square$

The same proof works when $p$ on the right is replaced by any nonempty product of cycle labels, with arbitrary positive multiplicities there and the lower bound measured against any one participating prime. After removing the gcd, use the bounded number of comparable prime logs in the argument with $H'$, and detect any participating prime via $u-v$. The bound $\log u=O(H)$ then bounds every multiplicity in the product, allowing passage to a fixed list. Every factor is positive on the torus.

## 6. Multiplicative relations over a field missing one label

Let $C$ be an infinite strongly connected component with $\sum_{p\in C}\lambda_p<\infty$. Let $M=\operatorname{acl}(M)$ omit at least one of its labels. If **either** $M$ or $F(C)$ has finite transcendence degree over $F$, then there is a finite subset $D\subset C$ such that
$$
           \prod_{p\in C}p^{e_p}\in M
              \quad\Longrightarrow\quad e_p=0\quad(p\notin D) .             \tag{5}
$$
The integers $e_p$ have finite support but no fixed size bound.

Indeed suppose the subgroup of such exponent vectors has infinite support in total. It has infinite rational rank, since a finite rational basis would have finite joint support. Hence we can choose nonzero vectors with pairwise disjoint supports by taking successive kernels of the projections onto the finitely many previously used coordinates. Let $m_n$ be their monomials. The fields $\operatorname{acl}(m_n:n\ge N)$ are decreasing and have bounded finite transcendence degree, hence stabilize. Take a prime $q$ in a support after stabilization. Its valuation on the stable field is nontrivial. For every later tail a finite basis chosen from that tail detects $q$ by algebraicity. But its joint cost is at most the sum of the $\lambda_p$ in all the remaining supports, which tends to zero by disjointness. This contradicts (2).

For example, if $F(C)$ has finite transcendence degree, fix any nonzero $F$-derivation $D_0$ of that field. The family $D_0p/p$ outside a finite subset is linearly independent over $\mathbb Q$. Indeed take $M$ to be the relative algebraic closure of the kernel. It must omit a label since the derivation kills algebraic extensions of its constants. Clearing the denominators of any rational linear relation yields (5) by logarithmic differentiation.

In the concentrated setting of [Rays, Corollary 4](Rays.md#7-what-this-implies-for-a-concentrated-sequence), every positive position lies on a fixed finite cycle of fixed exponents in the limit. Thus (4) applies to each such position with a constant that may depend on its cycle. In particular no such position can be occupied by Mersenne primes along the filter. Neither (4) nor (5) gives uniformity in an increasing number of steps or in the omitted label and field.

## 7. Finite checks and limits

For instance the cycle $3\to11\to19\to127\to3$ has outputs $121,133,381,16257$ for exponents $4,2,2,2$. Its last prime satisfies $\operatorname{rad}(127+1)=2$. Thus even on this small graph it would be wrong to replace finiteness of Mersenne exceptions with their absence.

The [script](source/Contacts-source/verify.py) enumerates exponent-labelled directed simple cycles through at most four distinct odd primes up to 1000 with exponents in $\{1,2,4,6\}$ and at most one odd exponent. It finds 75 cycles on 38 distinct primes, including the Mersenne primes $3,7,31,127$. It also checks 20,158 primitive reductions in Section 5 and 400 Laurent width calculations in Section 4.

These tests do not verify the height input or the asymptotic arguments. A finite cycle of divisibilities need not come from any perfect number. The simultaneous valuation equations and the unrestricted odd perfect number question remain open here. This research draft has not been peer reviewed or formally verified.
