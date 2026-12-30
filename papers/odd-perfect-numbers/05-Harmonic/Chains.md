# Transcendence of products along chains of geometric sums

**Jacob Sussman** · AI-assisted proof draft for review

Write $S_a(x)=1+x+\cdots+x^a$ and $I_a(x)=S_a(x)/x^a$.

**Theorem 1.** Take any finite nonempty collection of infinite sequences of integers $x_{i,j}\ge2$ tending to infinity, with
$$
 x_{i,j+1}=\frac{S_{a_{i,j}}(x_{i,j})}{r_{i,j}},
 \qquad a_{i,j}\in\mathbb Z_{\ge2},\qquad
 r_{i,j}\in\{1,\ldots,R\}.
 \tag{1}
$$
Here $R$ is any fixed positive integer. Then
$$
             \boxed{\displaystyle
                  \prod_i\prod_{j\ge0} I_{a_{i,j}}(x_{i,j})
                         \ \text{is transcendental}.}
$$
The exponents need not be bounded or periodic. No primality, disjointness or independence assumption is made on the sequences.

For example, if all $r_{i,j}=1$ and the labels are distinct primes, these products are limits of the abundancy $\sigma(n)/n$ for products of exact prime powers. A finite collection of such infinite chains cannot supply a missing rational factor in the equation for a perfect number.

## 1. Outline

At a point in a chain, multiply its remaining product by its current label $x$. This quantity starts as $x+1+O(1/x)$ and has approximations to every fixed order in $1/x$. On taking one step it is multiplied by $x^{a-1}/r$.

If the entire product were algebraic, we could obtain long lists of states consisting of several current labels and one extra algebraic number. The extra number would approximate the product of these remaining quantities extremely well. The labels might themselves satisfy polynomial relations. We do the approximation on their algebraic locus, using its dimension to count the coefficients to cancel. This forces an algebraic dependence of the extra coordinate on the labels.

There are only finitely many irreducible components to track. Returning to a component forces a rational function on the label variety to satisfy a multiplicative identity. A zero of the multiplier along one coordinate gives a contradiction by tracing its preimages. The argument needs only a return of the algebraic component. The sequences themselves can keep changing their exponents.

## 2. Partial products and gaps

It suffices to prove the theorem after deleting any finite prefix of each chain, since the removed factors are nonzero rational numbers. We may thus suppose $x_{i,j+1}\ge x_{i,j}^{3/2}$ throughout by (1). The products converge since $1<I_a(x)\le x/(x-1)$. On a single chain suppress $i$, write its full product as $\Lambda_i$, and put
$$
 D_j=\frac{x_j}{\prod_{h<j} I_{a_h}(x_h)},\qquad
 Z_j=x_j\prod_{h\ge j} I_{a_h}(x_h)=\Lambda_i D_j .
$$
These satisfy
$$
 D_{j+1}=D_j\, x_j^{a_j-1}/r_j,\qquad
                Z_{j+1}=Z_j\, x_j^{a_j-1}/r_j .
 \tag{2}
$$
The rational $D_j$ has logarithmic height $O(\log x_j)$, where the height of a rational is the logarithm of the larger absolute reduced numerator or denominator. Indeed its denominator divides $\prod_{h<j}r_h\le R^j$, and $D_j\le x_j$.

If $x=x_j$ and $y=x_{j+1}$, a useful approximation to the full product is
$$
             B_{i,j}=\frac{x}{D_j}\frac{x}{x-1},
             \qquad h(B_{i,j})=O(\log x).
$$
It satisfies
$$
                    1<\Lambda_i/B_{i,j}\le1+O(1/y).
 \tag{3}
$$
For the upper estimate use $\prod_{h>j}I_{a_h}(x_h)=1+O(1/y)$ by the growth of the labels. For strictness put $a=a_j$, $r=r_j$. The quotient is at least
$$
                (1-x^{-a-1})(1+1/y)
                 =1+\frac{r(x-1)-1}{x^{a+1}},
$$
and there are further factors greater than one.

We use a logarithmic scale on which unusually large jumps can be treated by (3). Set $t_{i,j}=\log\log x_{i,j}$ and $d_i(t)=\min_j |t_{i,j}-t|$. Choose a sequence $t_s\to\infty$ such that each $d_i(t_s)$ is bounded or tends to infinity, and minimize the number $m$ of bounded ones among all such sequences. This is possible by subsequences and finiteness of the collection. Call the $m$ chains active and the others inactive.

Let $4L_s$ be the minimum of $t_s$ and all inactive distances at $t_s$, taking just $t_s$ if there are no inactive chains. Then $L_s\to\infty$. There is a constant $C>1$ such that
$$
             d_i(t)\le C\qquad
     (i\text{ active},\ |t-t_s|\le 2L_s)
 \tag{4}
$$
for all large $s$. Otherwise choose such points with the distance to one active chain tending to infinity. All inactive distances still tend to infinity there, and a further subsequence would reduce $m$.

For each inactive chain take its last label before $t_s$ and form the approximation (3). Write $B_s$ for the product of these approximations, or 1 for the empty product. The same preceding labels work throughout $|t-t_s|\le L_s$. For $H=e^t$ on that interval,
$$
 h(B_s)=o(H),\qquad
     \left|\frac{\prod_{i\ \mathrm{inactive}}\Lambda_i}{B_s}-1\right|
                           =O_M(e^{-M H})\quad\text{for every fixed }M>0.
 \tag{5}
$$
Indeed the preceding logarithms are at most $e^{t_s-4L_s}$ and the following ones at least $e^{t_s+4L_s}$.

Suppose $\Lambda=\prod_i\Lambda_i$ is algebraic. If $m=0$, then $B_s<\Lambda$ by (3), and (5) contradicts the elementary Liouville bound for approximating a fixed algebraic number by unequal rationals. This bound follows by evaluating its integer minimal polynomial at the approximant and clearing its denominator. Hence $m\ge1$.

## 3. Long lists with finitely many possible transitions

On $[t_s-L_s,t_s+L_s]$ take equally spaced points $t$ starting at the left end with spacing $2C+2$. At each such point take in every active chain the first label with $t_{i,j}\ge t$. Its scale is in $[t,t+2C]$ by (4) at $t+C$. Denote these labels by $X=(X_1,\ldots,X_m)$, relabeling active chains. Write $D_i,Z_i$ for (2) at the chosen indices and form the state $(X,Y)$ where
$$
                 Y=\frac{\Lambda}{B_s}\prod_{i=1}^m D_i.
$$
The following properties hold uniformly as the list index $s$ tends to infinity.

* $H=e^t\to\infty$ and $H\le\log X_i\le cH$ with $c=e^{2C}$.
* $Y$ lies in the fixed number field $K=\mathbb Q(\Lambda)$. Each conjugate is bounded by $\exp(c_0 H)$ in absolute value, and an integer at most $\exp(c_0 H)$ clears its algebraic denominator, for a fixed $c_0$. These bounds follow from (2) and (5).
* For every fixed $M>0$ one has
$$
                  Y=\left(\prod_i Z_i\right)(1+O_M(e^{-M H})).
 \tag{6}
$$
* Each transition between successive states is a polynomial map
$$
       (X,Y)\longmapsto (P_1(X_1),\ldots,P_m(X_m),G(X)Y).
 \tag{7}
$$
In each coordinate at least one step is taken. Only boundedly many steps are taken because consecutive scales differ by at least $\log(3/2)$. Each exponent in these steps is bounded since $\log x_{j+1}\ge a_j\log x_j-\log R$ and the ratio of the two endpoint logarithms is bounded. There are therefore only finitely many possible maps (7). The $P_i$ are compositions of $S_a/r$. The polynomial $G$ is the product, over all steps in all coordinates, of the partial composition up to the step raised to $a-1$ and divided by $r$, by (2). For the first step the partial composition is the identity. In particular $G$ vanishes wherever any $X_i=0$. These properties persist for any nonempty composition of transitions.

Each list has length tending to infinity. For each fixed number of future steps, the choices of exponents and divisors in those individual chain steps come from a finite set whenever at least that many transitions remain.

## 4. Returning to a component

Use Zariski closures over $\overline{\mathbb Q}$. For each $l\ge1$ take the closure of all states in lists $s\ge l$ with at least $l$ transitions remaining. These closed sets decrease and thus stabilize at a nonempty closed set $W$. Choose an irreducible component $W_0$ of maximum dimension. There is a sequence of states in $W_0$ with $s$ and the number of remaining transitions tending to infinity that is generic on $W_0$, meaning that every proper closed subset contains at most finitely many terms. Indeed for every sufficiently large $l$ the defining states are dense in the part of $W_0$ away from all other components. Enumerate its proper closed subsets over the countable field and successively avoid the first $l$.

After a diagonal subsequence every fixed number of future transitions, including their individual steps, is eventually fixed. Each fixed forward shift of this sequence is still in $W$ eventually and is generic on the closure of the image of $W_0$ under the corresponding map. This image closure has the same dimension. The coordinate polynomials $P_i$ are nonconstant, so the old $X_i$ are algebraic over the new ones, and $Y$ is recovered from the new last coordinate and the old $X$ by division by a generically nonzero polynomial. The multiplier is nonzero on the actual states. Thus each image closure is again a component of maximum dimension. Two of these components coincide by finiteness.

Start the sequence at the earlier occurrence and denote its component by $W'$. There is now a map (7) obtained from a positive number of transitions taking $W'$ dominantly to itself. Let $V$ be the closure of its projection to the label coordinates, and $d=\dim V$. Then $P=(P_1,\ldots,P_m)$ maps $V$ dominantly to itself. It acts by a finite morphism since each coordinate is integral over the subring generated by the images, by the univariate equations with constant nonzero leading coefficients. Every coordinate is nonconstant on $V$ since it goes to infinity on the selected sequence.

## 5. Forcing algebraic dependence

We prove that $Y$ on $W'$ is algebraic over $\overline{\mathbb Q}(V)$. Select $d$ algebraically independent label coordinates $X_I$. For a positive integer $N$ consider all $(N+1)^{d+1}$ monomials
$$
                    X_I^\gamma Y^j,\qquad
              0\le\gamma_i\le N,\quad 0\le j\le N .
 \tag{8}
$$
We show that a nontrivial combination vanishes on $W'$.

For any prescribed constant $B>0$, each expression in (8) along the chosen sequence is approximated, with error $O_N(e^{-BNH})$, by a Laurent polynomial in the $X_i$ with all exponents between $-C_B N$ and $C_B N$, where $C_B$ is independent of $N$. Here and below $N$ is fixed before going far out on the sequence.

To verify this use (6) and approximate each $Z_i^j$ separately. On the single chain, the function of $x$ given by $x^j$ times the $j$th power of the first $h$ remaining abundancy factors is a rational function over $\mathbb Q$ with leading term $x^j$ at infinity. For fixed $h$ the corresponding steps have stabilized. The omitted factors contribute relative error $O_{N,h}(x^{-(3/2)^h})$ by the growth of the sequence. Choose an integer $J>(B+c(d+m)+3)N$ of order $O_B(N)$ and then $h$ with $(3/2)^h>J$. Truncating that rational function at $J$ terms below its leading power gives error $O_N(x^{j-J})$ including the tail. In the product the leading sizes cost at most $\exp(c(d+m)NH)$, giving the asserted error. The fixed coefficients of the Laurent polynomials can depend on $N$.

On $V$ all these approximants span a space of dimension $O_{V,B}(N^d)$ over $\overline{\mathbb Q}$. Indeed multiply them by one common monomial to obtain polynomials of degree $O_{m,B}(N)$ and use the Hilbert polynomial of the projective closure of $V$. Multiplication by that monomial is injective on the function field. For sufficiently large $N$ we can therefore cancel the approximants identically on $V$ by a nonzero linear combination. The coefficients of this combination can be chosen **rational**. In fact $V$ is defined over $K$ by density of $K$-points, and more specifically it is the closure of a sequence of integral label tuples. At any fixed degree the equations for vanishing on these tuples are linear over $\mathbb Q$. Their rank is unchanged on extending scalars. Clear denominators to get integer coefficients.

Call the resulting combination of the actual monomials $F(X,Y)$. Its size on the sequence is $O_N(e^{-BNH})$. We spell out the choice of $B$ so this implies exact vanishing. Let $k_0=[K:\mathbb Q]$. If $u\le e^{c_0 H}$ clears the algebraic denominator of $Y$, then $u^N F(X,Y)$ is an algebraic integer. At any other embedding its size is at most
$$
                O_N(1)\exp((dc+2c_0)NH).
$$
At the distinguished embedding its size is $O_N(1)\exp((c_0-B)NH)$. Take $B> c_0+(k_0-1)(dc+2c_0)+1$ before choosing $N$. The norm has absolute value less than 1 eventually, so the combination vanishes. Genericity gives $F=0$ on $W'$. Its coefficients as a polynomial in $Y$ do not all vanish on $V$ because $X_I$ are algebraically independent. This proves the claimed dependence.

## 6. A zero with infinitely many preimages

Let $A(X,T)$ be the monic minimal polynomial of $Y$ over $\overline{\mathbb Q}(V)$ of degree $b\ge1$. Its constant coefficient $R_0(X)$ is nonzero since the actual $Y$ are positive. Dominance of the return map on $W'$ gives $A(P(X),G(X)Y)=0$ there. Dividing by $G^b$ gives a monic equation of degree $b$, so it is the same minimal polynomial. Comparing constant terms gives
$$
                    R_0(P(X))=G(X)^b R_0(X).
 \tag{9}
$$

Write $R_0=f/g$ with $f,g$ nonzero regular functions on $V$. For all but finitely many $z\in\overline{\mathbb Q}$, the fibre $X_1=z$ in $V$ is nonempty and no irreducible component of it is contained in $\{fg=0\}$. Indeed the image of the nonconstant coordinate contains a nonempty open set by constructibility. Each component of a nonempty fibre has codimension one by the principal ideal theorem. Containment would therefore use up a component of the fixed proper zero set.

The polynomial $P_1$ is strictly increasing on the nonnegative real axis, with $P_1(0)>0$. Hence the forward orbit of 0 is strictly increasing. There are also infinitely many distinct preimages over all depths, since a common point at two depths would make 0 periodic. Choose $z$ with $P_1^{\circ u}(z)=0$ and $z'=P_1^{\circ v}(0)$ for positive $u,v$ so that both fibres have the preceding good properties. The finite map $P^{\circ(u+v)}$ sends a component of the fibre at $z$ onto a component at $z'$, since its image is closed and has the same dimension.

Iterate (9) and clear denominators, writing $n=u+v$. This gives the identity of regular functions
$$
     f(P^{\circ n}(X))\,g(X)
       =g(P^{\circ n}(X))\,f(X)
                 \prod_{h=0}^{n-1}G(P^{\circ h}(X))^b .
$$
On the chosen component at $z$ the left side is generically nonzero. The right side vanishes identically because the first coordinate at step $u$ is 0. This contradiction proves Theorem 1.

## 7. Scope and background

The proof uses elementary norm bounds, Noetherianity, the Hilbert polynomial, constructibility of images and standard facts about finite morphisms and hypersurface sections. For background see the Stacks Project on [the Hilbert polynomial](https://stacks.math.columbia.edu/tag/08A9), [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K) and [finite morphisms](https://stacks.math.columbia.edu/tag/01WG). The use of Laurent approximations is related to [the common-base argument](Exit.md), but the present proof is independent of that theorem.

Finiteness of the collection is essential to the dimension count used here. The theorem does not rule out a rational product formed by an unbounded number of different chains or by primes whose divisor sums repeatedly split into several large factors. This draft has not been formally verified or peer reviewed. No claim of priority is intended.
