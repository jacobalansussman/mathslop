# Divisor chains with arbitrarily small starting primes

**Jacob Sussman** · AI-assisted proof draft for review

We assume the rational logarithmic frame hypothesis [(F) in Jets, Section 2](Jets.md#2-the-exact-height-input). The [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is explicit. We have not audited a proof. We also use the relative pluricanonical theorem of Kovács and Patakfalvi and stable pointed curves.

Consider a chain extending indefinitely backwards, with each prime dividing the divisor sum at the prime just before it. The starting cost in a height argument can tend to zero with the choice of how far back to start. But a curve constructed over the starting data can change with that choice. We give a way to keep two differential forms fixed under these changes. It leads to an algebraic restriction on an entire strongly connected component, with no bound on branching.

## 1. Results

As in [Branches](Branches.md), use a nonprincipal ultrafilter and a scale $H\to\infty$. Let $\Omega$ be the field of rational sequences of logarithmic height $O(H)$ and $F$ its subfield of height $o(H)$. By the rational root bound $F$ is relatively algebraically closed in $\Omega$. A large prime is a sequence of odd rational primes $p$ with $\lambda_p=\lim(\log p)/H>0$ and finite. Write $S_a(X)=1+X+\cdots+X^a$.

Give distinct large primes fixed positive exponents $a_p$ at their respective positions. At most one is odd. Draw $p\to q$ when $q\mid S_{a_p}(p)$ along the filter. All paths and divisibilities used at once are finite.

**Theorem 1.** Assume (F). Suppose a strongly connected component contains a backwards ray
$$
                    \cdots\to x_2\to x_1\to x_0,\qquad
                          \inf_{i\ge j}\lambda_{x_i}=0
                          \quad\text{for all }j.                 \tag{1}
$$
The vertices of a ray are distinct. For every $j$, every label of the component is algebraic over $F(x_i:i\ge j)$. Thus any two such rays in the component, even after removing arbitrary finite initial segments, generate fields with the same relative algebraic closure in $\Omega$.

In particular, if a ray has finite transcendence degree $r$ over $F$, the whole component has that same degree. Each tail contains $r$ labels over which the whole component is algebraic. In general the degree could be infinite. A polynomial dependence over $F$ always involves just finitely many labels with coefficients of log height $o(H)$.

**Theorem 2.** Suppose further that the ray, after dropping an initial segment, satisfies
$$
              x_{i-1}=S_{a_{x_i}}(x_i)/c_i,\qquad
                    c_i\in F,\quad c_i\in\mathbb Z_{>0}
                   \text{ at specialization}.                    \tag{2}
$$
Then every label in the component belongs to $\bigcup_t F[x_t]$, taking the union from the start of (2). In fact so does **every** element of $\Omega$ of log denominator $o(H)$ algebraic over this tail.

Moreover, **no ray satisfying (2) can have eventually constant exponents**. This conclusion puts no common-divisor or size condition on the exponents elsewhere, and requires no conservation of the output weights. The proof finds a single nonarchimedean disk that confines the zeros of all prime polynomials reached along any proposed finite return.

## 2. Height cost of puncturing the starting coordinate

Take the affine locus over $F$ of a finite tuple of integer sequences of height $O(H)$, also allowing the inverse of one starting prime $x$. Resolve properly over the affine locus, then compactify smoothly with simple normal crossings boundary $D$. On this model $X$, let $s_0,s_1$ be nonzero sections of $m(K_X+D)$ over $F$. Then
$$
                     \lim h(s_1/s_0)/H\le m\lambda_x .           \tag{3}
$$
Here $h$ is rational logarithmic height. Indeed, repeat [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality). On good integral charts use unit parameters. Use the adapted projective charts at infinity, the exceptional primes from the small coefficients and the prime $x$. The local coefficient errors still sum to $o(H)$ by the homogeneous chart identities there. The truncation cost is at most $\log x+o(H)$ since each prime is charged only once. Descending the data and appending small basis coordinates gives (3) by (F). This proof applies to each fixed tuple separately.

Starting with $x,x^{-1}$, successively adjoin a divisor $z$ of an earlier nonzero regular function $C$ and the integral quotient $C/z$. The wedge $\beta$ of $d\log x$ and the $d\log z$ for the transcendental steps is a nonzero logarithmic top form on a compatible model. This is the residue argument in [Branches, Section 3](Branches.md#3-adding-a-divisor). Over the affine locus the pole at $z=0$ disappears because its image is over $C=0$, where the previous top form restricts to zero. At algebraic steps pull back the earlier form. On the projective boundary the wedge has at most logarithmic poles.

We need (3) for a **fixed ratio** even when the construction of the base with its form $\beta$ grows. The next section supplies that ratio.

## 3. A relative curve argument

Let $K/F$ be finitely generated, $F$ relatively algebraically closed in $K$, and let $C/K$ be a smooth projective geometrically integral curve with a reduced finite marking $P$ (a set of geometric points defined collectively over $K$). Assume $2g(C)-2+\deg P>0$.

**Lemma 3.** There are two nonzero rational relative $m$-fold differentials $\alpha_0,\alpha_1$ on $C$ for some $m>0$, with quotient transcendental over $F$, having the following property.

Let $B$ be smooth projective over $F$ with $K\subseteq F(B)$, and $\beta$ a nonzero top form regular on an open $B^\circ$, with at most logarithmic poles along its simple normal crossings complement. Work on a smooth projective model $Z$ of $F(B)(C)$ with a morphism to $B$. Let $Z^\circ$ be an open over $B^\circ$ with simple normal crossings complement, whose generic fiber avoids the marks. Then
$$
                     \beta^{\otimes m}\wedge\alpha_i             \tag{4}
$$
are sections of $m(K_Z+(Z\setminus Z^\circ))$, with the boundary taken reduced. The notation means wedging the base form into each tensor factor. The quotient in the lemma need not vary along the fiber.

**Construction.** Over a finite Galois extension $K'/K$ the marked curve extends to a stable pointed family $\mathcal C\to B'$ over a smooth projective model of $K'$, with disjoint marked sections $P'$. Indeed first split the marks and use the [proper stack of stable pointed curves](https://sites.math.washington.edu/~jarod/moduli-versions/moduli-1-31-23.pdf#page=217), with a finite surjective cover by a scheme (Laumon–Moret-Bailly, Theorem 16.6, as in [Kovács–Patakfalvi, Corollary 6.19](https://sites.math.washington.edu/~kovacs/2013/papers/Kovacs_Patakfalvi__Projectivity.pdf)). Lift the generic point after a finite field extension. Take a Galois closure and resolve the graph of the resulting rational map from a projective model to that proper scheme, using Chow's lemma if needed. The family is projective by relative ampleness of the marked dualizing bundle.

There are two sections of a common positive power of the invertible sheaf
$$
                    \omega_{\mathcal C/B'}(P')
$$
with ratio transcendental over $F$. To see this, resolve the total space, taking the strict transforms of the sections as boundary and leaving the smooth marked locus alone. Apply [Kovács–Patakfalvi, Definition 9.1 and Theorem 9.9](https://sites.math.washington.edu/~kovacs/2013/papers/Kovacs_Patakfalvi__Projectivity.pdf#page=50) with $M=0$. The resolved total space and the base are smooth projective, the pair is simple normal crossings, and the generic marked curve has positive log canonical degree. Thus the relative log canonical divisor has Iitaka dimension at least one. The original total space is normal. It is a local complete intersection, smooth off the relative nodes, and those nodes have codimension at least two since the generic fiber is smooth. So sections upstairs give sections of the indicated bundle by restriction off the exceptional locus and extension in codimension two. These statements can be made over the relative algebraic closure of $F$ in $K'$. For the geometric theorem descend finite data to characteristic zero fields finitely generated over $\mathbb Q$, embed in $\mathbb C$, and use base change for global sections. The models are geometrically integral over the enlarged constants.

Write the sections as $a_0,a_1$ on the generic curve. Form
$$
                      \prod_{\sigma\in\operatorname{Gal}(K'/K)}
                               (\sigma a_0+T\sigma a_1).
$$
Its coefficients descend to rational relative pluriforms on $C$. Take the constant term and one other nonzero coefficient whose ratio to it is transcendental over $F$. Such a coefficient exists since otherwise $a_1/a_0$ would be algebraic over $F$ by the elementary symmetric functions. Call the common new tensor degree $m$.

**Checking (4).** At a prime divisor of $Z$ pass to an extension of its discrete valuation after adjoining $K'$. All calculations here are geometric, in residue characteristic zero. Each conjugate family is proper over $F$ after viewing the constant field extension as finite, so the generic point under consideration has a center on it. Locally a generator of the marked relative dualizing sheaf has a representative by an ordinary differential at a smooth unmarked point, $dt/t$ at a mark, and $du/u$ at a node with étale local equation $uv=b$ over the base. The last description follows by hypersurface adjunction, dividing $du$ by the partial derivative with respect to $v$. For an étale chart at a nonsplit node one may take a further finite extension lifting the center and use the total ramification index below. These representatives are taken modulo base differentials, which vanish upon wedging with $\beta$. Regular coefficients at the center have nonnegative valuation. Thus in logarithmic differentials at the extended divisor every relative factor has order at least zero. The same holds for the pullback of $\beta$.

For precision, logarithmic order of an $m$-fold top differential uses $d\pi/\pi$ in place of $d\pi$ in the local basis at a uniformizer $\pi$. It is ordinary order plus $m$. Logarithmic order multiplies by the ramification index $e$ under finite extension, by the uniformizer formula and separability on residue fields. Hence order at least zero descends, as required along the boundary.

At an interior divisor whose image on $B$ has proper closure, take a smooth local parameter of $B$ vanishing along that closure at its generic point. Its valuation upstairs is at least $e$. Its ordinary differential therefore has order at least $e$ in the logarithmic basis upstairs. Since $\beta$ is regular at this center, wedging supplies order at least $me$ in (4), giving ordinary regularity downstairs. Finally at a divisor dominating $B$ inside $Z^\circ$ the generic point is away from the marked points on the generic curve. The relative sections are regular there. This proves the lemma. $\square$

## 4. Coming back to the ray

Fix $j$ and a finite walk from $x_j$ through a prescribed vertex and back to $x_j$. Start over $F(x_i:i\ge j)$ and adjoin the walk labels successively, including their integral cofactors in the preceding outputs. If a transcendental step exists, take the last one $y$. Let $B_\infty$ denote the field of the tail and the walk before $y$. Shorten the walk from $y$ back to $x_j$ to a simple path by deleting loops. Write $z$ for the tuple of $y$, its cofactor and the subsequent inputs and cofactors along this path. We can include the final quotient at $x_j$ as well. Then $B_\infty(z)$ has transcendence degree one over $B_\infty$, and $y$ is a nonconstant unit on the affine curve of these coordinates over that field.

We justify that the geometric generic curve of this last part has genus zero and at most two punctures. For each $t\ge j$ use as finite base the construction in Section 2 starting with $x_t,x_t^{-1}$, following the ray down to $x_j$, then the walk up to but excluding $y$. Write $B_t$ for its function field over $F$. These fields increase to $B_\infty$, and $B_t(z)/B_t$ has transcendence degree one for all sufficiently large $t$ by finite generation of the algebraic equations.

Choose one such $t_0$ and set $E=B_{t_0}(z)$. Let $K$ be the relative algebraic closure of $B_{t_0}$ in $E$, a finite extension. Use the smooth complete curve over $K$ with function field $E$, marking exactly the poles of the coordinates $z$. Every $B_t$ for $t\ge t_0$ may be enlarged to $B_t K$ at no additional starting cost. In fact multiply generators of $K$ by nonzero elements of the original affine coordinate ring to make them integral over it. For this step use the coordinate ring **without** the inverted starting prime, which has the same fraction field. The scaled generators have log denominator $o(H)$ by the monic equations, as the coefficients use integer coordinates and finitely many elements of $F$. Multiplication by further nonzero integers in $F$ clears those denominators. Adjoin the resulting integer coordinates by algebraic steps, pulling back the top form. Since $y$ stays transcendental over $B_t K$, the field $B_t(z)$ is the base change of the curve field to $B_t K$. Indeed the curve is geometrically integral over $K$, and any extra relation on this curve after base extension would lower the dimension to zero.

Suppose its log canonical degree is positive. Use Lemma 3 for this one fixed marked curve. In (4) take the enlarged base model of $B_t K$ with the form of Section 2, and resolve the total locus compatibly, keeping $z$ as affine coordinates. The interior maps to the base interior by using proper resolutions over the affine loci, and its generic fiber avoids the marks since all $z$ are regular there. One can first resolve over the affine loci, then resolve the graph over the projective base and the boundary without changing the smooth interior. The two sections obtained have the **same** ratio $R\in E$ for every $t$. By (3),
$$
                        \lim h(R)/H\le m\lambda_{x_t}
$$
for every sufficiently large fixed $t$. Now (1) gives $R\in F$, a contradiction. Thus $2g-2+s\le0$ for $s$ geometric marks. The unit $y$ requires at least two marks, so $g=0$ and $s=2$.

Consequently over algebraically closed base constants the open curve has parameter $u$ with $y=u^b$, $b\ge1$, and each coordinate in $z$ is a Laurent polynomial in $u$. Here and below take the component and embedding given by the sequences and choose a positive root $u$ in a real closure, extending it to an algebraic closure. Put $\partial=y\,d/dy$ killing the base, extended by separability. Each individual Laurent term of any coordinate is obtained by a rational polynomial in $\partial$, by interpolation on the distinct eigenvalues $k/b$ of $u^k$. In particular it belongs to $E$.

We record the two local facts needed for these projections. For $w\in E$ and $d(w)$ the log of its reduced denominator, with $d(0)=0$,
$$
       d(\partial w)\le 2d(w)+o(H),\qquad
       v_{x_j}(\partial w)\ge v_{x_j}(w)\quad(w\ne0).            \tag{5}
$$
Use each fixed $t>t_0$ and the argument of [Branches, Lemma 3](Branches.md#3-adding-a-divisor). On the whole walk locus use charts adapted to the logarithmic top form $\beta\wedge d\log y$, regular over the affine locus by the divisor construction. Here we can use the original base over $B_t$ and omit the enlargement by $K$. The steps after $y$ are algebraic, and $\partial$ restricts to the same derivation on $E$ at every level. The chart determinants relative to this form have total negative log part $o(H)$ and the charges cost at most $\log x_t+o(H)$. The same holds on the base relative to $\beta$.

Where $|\partial w|_v>1$ at finite primes, replace the whole chart by the base chart followed by $w$ if $\partial w\ne0$. The determinant is the base determinant times $\partial w/w$. Dividing by $w$ pays any extra charge at zeros, and at poles the loss including charge is at most twice the log pole size. Since the union of the two initial charge sets costs at most $\log x_t+o(H)$, (F) gives the first inequality with extra cost $\log x_t$. Take normalized limits and use (1).

At $x_j$ resolve the base also along the zero divisor of the regular coordinate $x_j$. Use a local parameter vanishing there with the other parameters translated to units. Properness gives an integral lift since $x_t$ is a unit there and all fixed small data have good reduction at this large prime. The top form $\beta$ is regular there, so the base frame gains at least $\log x_j$, covering the one truncation charge. Following it by $w$ at this prime would therefore contradict (F) if $\partial w/w$ had a pole there, on choosing a fixed $t$ with $\lambda_{x_t}<\lambda_{x_j}$. This proves (5), with zero derivatives interpreted in the usual way.

All Laurent terms of the integral coordinates thus have log denominator $o(H)$ by iteration. The first output $S_{a_y}(u^b)$ has constant term one. When a polynomial with nonzero constant in $F$ is factored into two Laurent polynomials of this kind, the two lowest terms multiply to that constant. They individually have negligible log height by the denominator bound, so lie in $F^\times$. As $\partial$ kills them, both exponents are zero. This argument applies successively to the divisors and cofactors in the path. Each input after $y$ is a nonconstant polynomial with constant in $F^\times$, since its actual height is positive on our scale.

Each output continues to have nonzero constant in $F$. For even exponent this follows from positivity on the real line. If the unique odd exponent occurs at $y$, its output still has constant one. If it occurs later, its input divides an even-exponent output, which is strictly positive everywhere in the real closure. The input has real coefficients there by dividing each projected term by its power of $u$. It has no real zero and is positive at the actual parameter, so its constant is positive.

Project the last output onto its nonzero constant by a rational polynomial in $\partial$. The output is divisible by $x_j$, so (5) forces its constant to have positive valuation there, impossible for a nonzero element of $F$. There was no transcendental step. This proves Theorem 1. $\square$

## 5. Descent through the polynomials

Discard enough of the ray that (2) holds throughout and all its exponents are even. Reindex. Write $f_i(X)=S_{a_{x_i}}(X)/c_i$. Let $w$ be algebraic over the ray with $d(w)=o(H)$. It is algebraic over $F(x_t)$ for all sufficiently large $t$. The degrees
$$
                     [F(x_t,w):F(x_t)]
$$
are nonincreasing and stabilize at $n$. Consider the normalized smooth complete curve of each pair $(x_t,w)$ over $F$. By [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality), it has genus zero with at most two geometric points where either coordinate has a pole. Indeed its affine locus has log Kodaira dimension at most zero, and there is at least one puncture. Each curve is geometrically integral. Beyond stabilization the next curve is the normalized base change of this one along $x_t=f_{t+1}(x_{t+1})$. The minimal polynomial of $w$ remains irreducible on that extension since its degree is unchanged.

Suppose $n>1$. The projection to $x_t$ has at least one finite branch value and at most $2n-2$ by Riemann–Hurwitz, since infinity contributes at most $n-1$. Above any simple preimage of a branch value the pulled-back cover is still ramified by étale base change. Every new branch value lies over an old one, as an étale morphism stays étale after base change.

Work in an algebraic closure of a real closure of the ordered field $F$. For each even $a$, the critical points of $S_a$ are simple with distinct values by [Circuits, Section 6](Circuits.md). Thus every finite fiber has at least $a-2$ simple points. At most one point in a fiber of $f_i$ is positive real by strict increase. A value outside the positive real axis has no real preimage by positivity. It therefore has at least two simple nonreal preimages, including in degree two since the quadratic critical value is positive. Accordingly one branch value outside the positive real axis would give unboundedly many branch values on successive levels.

A positive real branch value also gives a simple preimage outside that axis if the next degree is at least four or if the next degree is two and the value is noncritical. The remaining possibility is that the entire finite branch set is the single critical value of the next quadratic. The next curve must still have a finite branch value, necessarily $-1/2$. This also gives a contradiction. Hence $n=1$.

Now $w$ is a rational function of $x_t$. A finite pole persists at **every** preimage under substitution, including a multiple one. The same argument produces at least two finite poles eventually, in addition to the pole of the coordinate at infinity. This contradicts the two-puncture bound. Hence $w\in F[x_t]$, proving the polynomial assertion.

## 6. A disk excluding returns

Suppose the exponents in (2) are eventually constant. After dropping an initial segment and reindexing, the common exponent is even and every step has the form
$$
                       x_{i-1}=\Phi_\ell(x_i)/c_i,\qquad
                            c_i=\ell k_i,\quad k_i\equiv1\bmod\ell .       \tag{6}
$$
Indeed the length must be prime $\ell$. A composite length would give at least two nonconstant cyclotomic factors of positive normalized log size, and after removing a single prime the cofactor could not be small. Every $x_i$ is $1\bmod\ell$ as a large prime divisor of $\Phi_\ell(x_{i+1})$. Lifting the exponent gives one factor $\ell$ in each output, and all other prime factors are $1\bmod\ell$ by the order condition. This proves (6).

Take any finite path from $x_0$ to $x_1$. Every vertex on the path is in the component. By Sections 4–5, for some fixed $t\ge2$ every vertex and every integral cofactor on this path is a polynomial over $F$ in $x_t$. Indeed each cofactor is algebraic by the quotient identity. Increase $t$ as needed and use the explicit iterates of (6) for the two endpoints. Since $x_t$ is transcendental over $F$, the path divisibilities hold as polynomial identities.

Specialize all these finitely many identities to rational coefficients, retaining degrees, positive integer $c_i$ satisfying (6), and values equal to the actual large primes for the vertex labels at $T_*=x_t$. Every vertex polynomial is nonconstant by its positive log size, and its value at $T_*$ is an $\ell$-adic unit. Use an extension of the $\ell$-adic valuation with $v(\ell)=1$.

Put $d=\ell-1$. Every root $\alpha$ of the polynomial for $x_0$ has
$$
       v(\alpha-1)=r_t,\qquad
       r_0=0,\qquad r_{i+1}=(1+r_i)/d,\qquad
       r_i=(1-d^{-i})/(d-1).
$$
Every root of the polynomial for $x_1$ has valuation of its difference from 1 equal to $r_{t-1}$. For the calculation, as in [Forests, Lemma 1](Forests.md#1-irreducibility-through-a-sequence-of-small-cofactors), solve $\Phi_\ell(1+U)=\ell k_i z$ starting at $z=0$. If $v(z-1)=r<1/(d-1)$, the constant after subtraction has valuation $1+r$ as $r<1$, all intermediate coefficients have valuation at least 1 and the leading coefficient is 1. The line from $(0,1+r)$ to $(d,0)$ lies strictly below the intermediate points. This gives $v(U)=(1+r)/d$ for every root. The recursion applies throughout.

Consider the closed disk
$$
                           \mathcal D=\{T:v(T-1)\ge r_t\}.
$$
It contains $T_*$ and all zeros of the polynomial for $x_0$, and excludes every zero of the polynomial for $x_1$. If a nonconstant vertex polynomial $P$ has all zeros in $\mathcal D$, then at every $T$ outside it
$$
            |P(T)|_\ell=|P(T_*)|_\ell
              \prod_{P(\alpha)=0}
                  \frac{|T-\alpha|_\ell}{|T_*-\alpha|_\ell}>1 ,           \tag{7}
$$
counting multiplicities. Each ratio is strictly above one by the ultrametric inequality. Hence $S_a(P(T))\ne0$ there for **any** positive $a$, by dominance of the leading term. Every polynomial factor of that output has all its zeros in the disk. Induction along the path now puts the zeros of the polynomial for $x_1$ inside $\mathcal D$, a contradiction. This proves Theorem 2. $\square$

## 7. What this implies for a concentrated sequence

Take an unbounded sequence of odd integers $N$ with at most one odd exponent. Put $L=\log N$, $W_p=a_p\log p$ and suppose
$$
                   \log\big(N/\gcd(N,\sigma(N))\big)=o(L).
$$
This includes odd perfect numbers and odd harmonic numbers with $\tau(N)\equiv2\bmod4$, by [Forks, Section 1](Forks.md). Order the prime powers by decreasing $W_p$. Take limits of their shares at every fixed position, padding by zeros. Suppose the positive limits sum to one. This last condition, called tightness here, says that for each accuracy a bounded number of prime powers captures all but that fraction of the log size.

**Corollary 4.** Assume (F) and tightness. At scale $H=L$ every positive position has a fixed exponent on the filter. Its label is a large prime. Each strongly connected component on these positions is infinite and Theorem 1 applies to every backwards ray in it. In particular the following assertions hold.

* On every backwards ray there are infinitely many changes of exponent or infinitely many steps for which the remaining cofactor has positive normalized log size.
* Fix any even $a\ge2$. Keep only edges $p\to q$ with $a_p=a$ and $\log(S_a(p)/q)=o(L)$. Each weakly connected component of these edges is **finite**. There is no asserted uniform size bound.
* If any backwards ray consists eventually of steps with cofactor of negligible log size, the field of its whole component over $F$ has transcendence degree one and is not finitely generated.

**Proof.** The balance argument in [Forks, Section 6](Forks.md#6-conservation-and-the-chain-of-predecessors) through the exact filling of each column uses only tightness and the negligible denominator. In brief, the reduced numerator has log size $o(L)$ by the harmonic sum bound. In the countable limit the entries $\lim v_q(S_{a_p}(p))\log q/L$ have both row and column sums equal to the corresponding normalized weights. There is no missing mass by tightness. Each positive edge lies on a finite cycle, by summing over the set reachable from its target. Starting at a growing exponent on a cycle and stopping at the next such exponent would violate [Branches, Theorem 1(1)](Branches.md), so all positive positions have fixed exponents. Each now has only finitely many suppliers and the valuations fill its column exactly. A finite component would then give a product of prime powers dividing its own divisor sum with abundancy strictly between one and two.

Each vertex has arbitrarily long simple backwards paths in its component by strong connectivity, infinitude and finite incoming degree. Finite branching gives an infinite ray. Along any ray $\lambda_{x_i}\to0$ by summability. Theorems 1 and 2 therefore apply. For the second assertion, along a kept edge $\lambda_q=a\lambda_p$ and each vertex has at most one such successor. Every forward path ends since the sizes are bounded. Adjacent vertices lead to the same endpoint, so an infinite weak component would give an infinite backwards ray ending there, contradicting Section 6.

For the last assertion Theorems 1 and 2 put all the labels in the increasing union of polynomial rings, so the field of the component is exactly the union of their fraction fields. Every inclusion is strict by the degree of $f_i$. A finite list of generators would lie at one finite level. $\square$

## 8. A differential test using all the exits

For completeness there is a second test of algebraic extensions in the same concentrated setting. It does not require a ray of any special type. For a finite nonempty set $U$ of vertices in one component put
$$
 M_{ij}=v_{p_j}(S_{a_i}(p_i)),\quad
 T_i=S_{a_i}(p_i)\prod_{j\in U}p_j^{-M_{ij}},\qquad
       b_U=\lim\sum_{i\in U}\log T_i/L,\qquad i,j\in U .
$$
The field $E=F(p_i:i\in U)$ is finite over $F(t_1,\ldots,t_s)$ for any maximal algebraically independent subset $t$ of the $T_i$ over $F$. Indeed the matrix
$$
             \operatorname{diag}\left(p_i S'_{a_i}(p_i)/S_{a_i}(p_i)\right)-M
$$
tends to $\operatorname{diag}(a_i)-M$, invertible since no nonempty subset fills all its columns internally. For the latter statement normalize the columns by $a_j$ to obtain a substochastic matrix. From every column one can reach a loss in the column evolution, so a power contracts all column sums strictly. Relative differentiation over $F(T_i:i\in U)$ now gives zero for every $dp_i$, proving the assertion. This is the finite Jacobian argument of [Jets, Lemma 4](Jets.md).

**Proposition 5.** At any $q=p_j$ in $U$ with $\lambda_q>b_U$, the discrete valuation $v_q$ on $E$ has residue transcendence degree $s-1$ over $F$, and its restriction to $F(t)$ has value group $\mathbb Z$. Write $D_k=t_k\partial/\partial t_k$ extended to $E$ by separability. These derivatives preserve the valuation ring, and
$$
        \min_k v_q(D_k q)=0,\qquad
        \min_k v_q(D_k p_i)=M_{ij}-1\quad(M_{ij}>0).              \tag{8}
$$
Along finite exhaustions of the component $b_U\to0$ by balance and summability, so any prescribed finite list of columns eventually passes the threshold.

**Proof.** Valuations at $q$ are bounded for each nonzero element on this scale, so define integer valuations on the field, trivial on $F$. The logarithmic frame of $t$ has determinant one and truncation cost at most $b_U L+o(L)$. All $t_k$ are units at $q$. Append small coefficient slots as usual. For any $f$ integral at $q$ use either $f$ or $f+1$ as a unit in slot $k$ there. A pole of $D_k f$ would give a gain at least $\log q$, impossible under (F).

There is a polynomial relation over $F$ on the residues of $t$, since a trivial valuation on $F(t)$ could not extend nontrivially to a finite algebraic extension. Take a nonzero relation $G$ of minimal degree. Some partial derivative is a unit at $q$ by minimality in characteristic zero. Substituting $G(t)$ in the corresponding slot at $q$ gains $v_q(G(t))\log q$ before one charge. Thus $v_q(G(t))=1$. This also gives the value group assertion.

If the residue transcendence degree were less than $s-1$, there would be two polynomial relations with independent gradients on the residues. Indeed the gradients span the kernel in the presentation of the differentials of the residue tuple's field over $F$, in characteristic zero. Replacing two slots using a nonzero minor gives at least $2\log q$ against one charge. This is again impossible. The residue extension on passing to $E$ is algebraic.

Write $G(t)=q u$ with $u$ a unit. Differentiation shows that some $D_k q$ is a unit. Now differentiate $S_{a_i}(p_i)=q^{M_{ij}}c$ with $c$ a unit at $q$. Since $S_{a_i}$ is squarefree with fixed nonzero discriminant, $S'_{a_i}(p_i)$ is a unit there. The two derivative assertions follow, taking the same $k$ with $D_k q$ a unit. $\square$

## 9. Checks and limits

The [finite checks](source/Rays-source/verify.py) use exact arithmetic for 424 shifted Newton polygons of whole compositions, the discriminants for twelve even exponents, and 602 examples of the valuation calculation in (8), including twelve with a repeated factor. The Jacobian examples use two formal exit coordinates. They test the local differentiation rule independently of the global graph hypotheses. The script also verifies a two-way pair of actual prime divisibilities to illustrate why unrestricted finite returns cannot be excluded by the disk calculation alone.

The height estimate in Section 2 is used at each fixed depth before sending the starting cost to zero. No uniformity in the constants of (F) as the number of variables grows has been assumed. The result does not exclude a component with many large cofactors, a sequence with a diffuse part of its log size, or a single finite odd perfect number. Compare the [first-return estimates](../14-Global-Incompatibility/RETURNS.md) for the finite graph, which address probabilities at prescribed times. This draft has not been formally verified or peer reviewed.
