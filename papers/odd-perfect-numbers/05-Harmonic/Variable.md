# A denominator bound for chains with variable cofactors

**Jacob Sussman** · AI-assisted proof draft for review

Write $S_a(x)=1+x+\cdots+x^a$, $I_a(x)=S_a(x)/x^a$ and $D(N)=N/\gcd(N,\sigma(N))$. All logarithms are natural.

**Theorem 1.** Let $N>1$ be odd, with $a_p=v_p(N)$ at each prime divisor. Partition its prime divisors into at most $k$ nonempty ordered lists. For each nonfinal prime $p$ in a list, require $a_p\ge2$ and
$$
                   S_{a_p}(p)=r_p q
 \tag{1}
$$
where $q$ is the next prime in the list and $r_p$ is a positive integer. Then
$$
         \boxed{\displaystyle
           \log N\ll_k 1+\log D(N)+\sum_{p\ \mathrm{nonfinal}}\log r_p .}
 \tag{2}
$$
This also holds if at the **first** step of each list one allows $S_{a_p}(p)=r_p q^2$ instead of (1).

There is no bound on the cofactors, exponents, lengths of lists or number of additional prime factors of an output. A final prime can have any positive exponent and any output. Singleton lists are allowed. The constant is ineffective.

The bounded-cofactor argument in [Chains](Chains.md) used returns to a fixed algebraic component. Here the maps change with the integer $N$. We instead force returns to equations of bounded degree and compare that degree with the number of distinct zeros imposed by all earlier steps.

## 1. Selecting a range of scales

If (2) fails there is a sequence with a fixed number of lists, $L=\log N\to\infty$ and
$$
      C=\sum_{p\ \mathrm{nonfinal}}\log r_p,\qquad
      E=1+C+h(\rho)=o(L),\qquad \rho=\sigma(N)/N.
$$
Here $h$ of a rational is the logarithm of the larger of its absolute reduced numerator and denominator. Indeed $\rho\le\tau(N)$, where $\tau$ counts divisors, and $\log\tau(N)=o(L)$. For the latter estimate use $a+1\le p^{\epsilon a}$ on large primes and allow a constant at each remaining prime.

On a list $x_0,\ldots,x_f$ write $a_i=a_{x_i}$, $r_i=r_{x_i}$. For an ordinary step
$$
                 a_i\log x_i\le\log x_{i+1}+\log r_i .
$$
Summing and using $a_i\le2(a_i-1)$ yields, if all steps before $j$ are ordinary,
$$
         \sum_{i<j} a_i\log x_i\le2(\log x_j+C).
$$
With the optional square step at the start the bound $4(\log x_j+C)$ suffices. Indeed for $j\ge1$ the suffix starting at $x_1$ satisfies the first bound with $-\log x_1$ retained inside the parentheses, and $a_0\log x_0\le2\log x_1+\log r_0$. At ordinary steps as soon as $\log x_i\ge2E$ we have $\log x_{i+1}\ge(3/2)\log x_i$ and this continues.

The scale of a label $x$ means $\log\log x$. Mark on the scale axis the first and last labels of each list, its second label if present, and the scale of $x_f^{a_f+1}$. Also mark $\log E$ and $\log L$. Choose centers $t\in[\log E,\log L]$ whose distances to all marks tend to infinity. This is possible because there are boundedly many marks and the interval lengths tend to infinity.

By subsequences the distance from $t$ to the closest label scale on each list is bounded or tends to infinity. Call the former lists active. Minimize the number $m$ of active lists among all such choices and subsequences, and keep their indices fixed. Let $10w$ be the smallest distance from $t$ to the marks and to all inactive label scales. Thus $w\to\infty$. Put $H=e^t$.

For some constant $c>1$ every point of $[t-3w,t+3w]$ is within $c$ of a label scale on **each** active list, eventually. Otherwise take new centers there whose distances to one active list tend to infinity. All old inactive distances and all distances to marks still tend to infinity. Passing to a subsequence contradicts minimality.

## 2. The inactive product

Let $J$ be the product of $I_{a_p}(p)$ over the inactive lists. Their labels are low or high according as $\log p\le He^{-10w}$ or $\log p\ge He^{10w}$. High labels are followed only by high labels. Even the optional first step gives $\log x_1\ge\log x_0-C/2$, which cannot cross the gap. After that step high labels grow at least by the power $3/2$.

Form a rational $B$ by omitting high labels. On each inactive list keep the low factors exactly except at its last low label $p$, if present. Replace this factor by $p/(p-1)$ when it precedes a high label or when it is final and $\log(p^{a_p+1})\ge He^{10w}$. Then
$$
         h(B)=o(He^{-w}),\qquad
         J/B=1+O_M(\exp(-MHe^w))\quad\text{for each fixed }M>0.
 \tag{3}
$$
The prefix estimate in Section 1 bounds the height of the exact factors before a last low label. A retained exact final factor has $\log(p^{a_p+1})\le He^{-10w}$ by the marks. Each replacement loses the factor $1-p^{-a_p-1}$ with $(a_p+1)\log p\ge He^{10w}$, using $S_{a_p}(p)\ge q$ for a high successor. The omitted high tails give the same accuracy by growth and $I_a(p)\le p/(p-1)$.

If $m=0$ then $J=\rho$, so (3) forces $B=\rho$ by the elementary denominator bound for two unequal rationals of height $o(He^{-w})$. Every original factor has nonnegative 2-adic valuation, whereas each replacement has strictly negative valuation. Thus there were no replacements. Each omitted factor exceeds one, so there were no omissions either. The same prefix and final bounds would now give $L=O_k(He^{-10w}+C)=o(L)$, impossible. Hence $m\ge1$.

## 3. States and polynomial maps

Take a grid of spacing $\ell=2c+2$ on $[t-w,t+w]$, starting at its left end. At a grid point $s$ put $T=e^s$. On each active list take the first label $X_i$ of scale at least $s$, indexing these lists by $1\le i\le m$. Its scale lies in $[s,s+2c]$ by the density assertion at $s+c$ and the growth above $2E$. Indeed the marked first and second labels must be below this interval for an active list, since otherwise no labels could be near its center. The last label is above it. In particular
$$
                    T\le\log X_i\le c_1T,\qquad c_1=e^{2c}.
$$
Write $D_i$ for $X_i$ divided by the product of the abundancy factors strictly before it in its list, and $Z_i$ for $X_i$ times the product from it through the end. Use the state $(X_1,\ldots,X_m,Y)$ where
$$
             Y=\frac{\rho}{B}\prod_i D_i
               =\frac{J}{B}\prod_i Z_i,\qquad h(Y)\le c_0T .
 \tag{4}
$$
Here $c_0$ is fixed by the prefix estimate, (3) and $E=o(T)$.

Between successive grid points each list takes at least one ordinary step and at most a fixed number by geometric growth. Each step exponent is bounded since $a\log x\le\log x_{\rm next}+\log r$ and the endpoint logarithms have bounded ratio. All $\log r\le C=o(T)$. The map of states is polynomial,
$$
      (X,Y)\longmapsto (P_1(X_1),\ldots,P_m(X_m),G(X)Y).
 \tag{5}
$$
Each $P_i$ composes the steps $x\mapsto S_a(x)/r$. In a step $D_i$ changes by the factor $x^{a-1}/r$. Consequently $G$ is the product of these factors evaluated at the partial compositions before the respective steps. In particular $G(X)=0$ whenever $X_1=0$. Every $P_i$ is strictly increasing on nonnegative inputs and takes zero to a positive value.

## 4. A compact space of sequences of data

At each grid point record the ordered step exponents in its outgoing transition (from a finite alphabet), and the following real numbers. For every nonempty subset of the state coordinates and every integer $b\ge1$, record
$$
      \frac{1}{T}\min_F\log\max_\nu |F_\nu|.
 \tag{6}
$$
Here $F$ runs over nonzero integer polynomials of total degree at most $b$ vanishing on that subset, and $F_\nu$ are its coefficients. A linear equation on one rational coordinate suffices to bound (6) by a fixed constant, by (4). We omit the last grid point when recording data.

Let $\mathcal S$ be the space of all two-sided sequences of such limiting data obtained by centering on grid points with the number of points on **both** sides tending to infinity and taking coordinatewise limits along subsequences. This is a nonempty compact metrizable space, invariant under both shifts. Indeed the ambient product is countable with compact factors. Existence follows by taking middle points and extracting a subsequence. Closedness follows by approximating a convergent sequence of limits on increasing finite windows, with increasing margins and increasing original sequence indices. Moving the center by one preserves the margin condition.

To interpret a point of $\mathcal S$, fix one realizing sequence. Take a nonprincipal ultrafilter on its indices. Use the ordered field of rational sequences modulo equality on a set in the ultrafilter. Within it let $K$ consist of elements with $h/T_0$ tending to zero along the ultrafilter, where $T_0$ is the scale parameter $T$ at the center. This is a subfield by the rational height inequalities. At any fixed offset $j$, the scale parameter is $T_j=e^{\ell j}T_0$, giving the very same field of small elements. Each fixed transition has stabilized step exponents and has all its cofactors in $K$. Thus (5) holds over $K$ simultaneously for all fixed offsets. The ordering gives the stated properties of $P_i$ over $K$.

A subset of the state at any fixed offset has a nontrivial polynomial relation over $K$ of degree at most $b$ **if and only if** its datum (6) is zero. For one direction clear the denominators of the finitely many coefficients. Their total height is $o(T_j)$ along the ultrafilter and the recorded limit exists. For the converse take minimizing polynomials. Their coefficients lie in $K$ and at least one of the finitely many coefficient positions is nonzero on a set in the ultrafilter.

Thus all transcendence degrees over $K$ of coordinate subsets are determined by the data, independently of the realization. Each individual $X_i$ is transcendental over $K$ by the rational root bound and $\log X_i\ge T_j$. Independence of a given subset of the labels is preserved under any fixed forward shift, since the coordinate polynomials in (5) are nonconstant and the earlier labels are algebraic over the later ones and $K$.

## 5. The extra coordinate is algebraic over the labels

Fix any point and offset as in Section 4, suppress the offset, and let $d$ be the transcendence degree of $X$ over $K$. Select an independent set $X_I$ of $d$ labels. For a positive integer $n$ take the $(n+1)^{d+1}$ expressions
$$
                      X_I^\gamma Y^j,\qquad 0\le\gamma_i,j\le n.
 \tag{7}
$$
For each fixed $A>0$ these admit Laurent polynomial approximations in $X$ with coefficients in $K$, all exponents in $[-C_A n,C_A n]$, and absolute errors at the realizing rational values bounded by
$$
                         \exp(-AnT+o(T)).
 \tag{8}
$$
Here $C_A$ is independent of $n$, and we first fix $n$ and then take the limit along the ultrafilter.

Indeed choose an integer $M>(A+c_1(d+m)+3)n$ of order $O_A(n)$ and a fixed $u$ with $(3/2)^u>M$. In $Z_i^j$, starting at $x=X_i$, take just the first $u$ abundancy factors. They exist by the margin condition. The omitted tail gives relative error $O_n(x^{-(3/2)^u})$ by growth. The retained expression is a rational function of $x$ over $K$ with leading term $x^j$ at infinity. Expand it through exponents $j,j-1,\ldots,j-M+1$. The error at the actual values is at most
$$
                       \exp(o(T))\,x^{j-M}.
$$
To see this, clear the polynomial denominator and the negative powers in the truncated expansion. The numerator of the difference has the degree bound given by formal division at infinity. Its finitely many coefficients have absolute value at most $\exp(o(T))$. The nonzero leading coefficient of the denominator has absolute value at least $\exp(-o(T))$, so its leading term dominates at $x\ge e^T$. This allows the coefficients to vary with the realization index. Multiplication over $i$, inclusion of $X_I^\gamma$ and (3)–(4) now give (8), since the leading sizes cost at most $\exp(c_1(d+m)nT)$.

In the field $K(X)$ these approximants span a space of dimension $O_A(n^d)$ over $K$, with the implicit constant allowed to depend on the chosen label locus. Multiply by one common monomial to obtain polynomials of degree $O_A(n)$ and use the Hilbert polynomial of the projective closure of the locus of $X$ over $K$. This locus is fixed before varying $n$ and has dimension $d$.

Choose $A>c_0+1$, then $n$ sufficiently large. There is a nonzero vector of coefficients in $K$ canceling all the approximants in a linear combination. The same combination of (7) has size at most (8) at the rational realizations on a set in the ultrafilter. A common denominator has size at most $\exp(c_0 nT+o(T))$, using the denominator of $Y$ to the power $n$, integrality of the labels and the finitely many small coefficients. The combination therefore vanishes exactly in the sequence field. Since $X_I$ is independent, this proves that $Y$ is algebraic over $K(X_I)$. In particular the full state and the labels have equal transcendence degree.

## 6. A degree contradiction

Take a minimal nonempty closed shift-invariant subset $\mathcal M$ of $\mathcal S$, which exists by compactness and the nested intersection property. Here invariance means equality under the shift. Every forward orbit in $\mathcal M$ visits each nonempty relatively open set infinitely often, since the set of limits along subsequences of every forward orbit with times tending to infinity is itself nonempty, closed and invariant.

Let $d$ be the maximum label transcendence degree on $\mathcal M$ at offset zero. At every point each subset of $d+1$ state coordinates is dependent, by Section 5. For each $b\ge1$ the requirement that **all** such subsets admit relations of degree at most $b$ is closed by (6). These closed sets cover $\mathcal M$ since there are finitely many subsets at each point. By the Baire category theorem, one such bound $b$ holds throughout a nonempty relatively open set.

Choose a point attaining $d$ and one realization as in Section 4. Extend $X_1$ to an independent set $X_I$ of $d$ labels at offset zero. These remain independent at every fixed positive offset. At arbitrarily large positive offsets $v$ we have
$$
                  Q_v(X_{I,v},Y_v)=0
$$
for a nonzero polynomial over $K$ of total degree at most $b$, by the returns just proved. Divide out all powers of the last variable, which is nonzero at the actual state. Its constant coefficient in that variable is now a nonzero polynomial $B_v$ in $d$ variables of degree at most $b$.

Let $W$ be the affine algebraic locus of the full initial state over $K$, defined by the kernel of evaluation at that state. Work over an algebraic closure of $K$ for the geometric argument. The projection of $W$ onto $X_I$ contains a nonempty open set of affine $d$-space, by independence and constructibility of the image. Dominance persists after extending scalars by flatness. For all but finitely many constants $z$ this image therefore contains a dense open subset of the slice $X_1=z$. Indeed a fixed nonzero polynomial cutting out a principal open in the image can vanish identically on only finitely many such slices.

Write $P_{i,u:v}$ for the composition in coordinate $i$ from offset $u$ to offset $v$, taking the empty composition to be the identity. For each $0\le u<v$ take a root $z_u$ of $P_{1,0:u}(z_u)=0$. These roots are distinct, because every nonempty subsequent composition sends zero to a positive element of $K$. All but a bounded number, independently of $v$, give the dense slices above.

Pulling $Q_v$ back by the polynomial transitions gives an identity on $W$. Over a good slice $X_1=z_u$ the multiplier in (5) at offset $u$ vanishes, so $Y_v=0$ there. The remaining independent labels still vary densely after applying their nonconstant polynomials. Consequently $B_v$ vanishes identically on the hyperplane
$$
                     X_{1,v}=P_{1,u:v}(0).
$$
The constants on the right are pairwise distinct. For $u<u'<v$, the input to $P_{1,u':v}$ from the earlier zero is strictly positive, whereas the later input is zero. The common remaining composition is strictly increasing on nonnegative elements of $K$.

We have forced at least $v-O(1)$ distinct linear factors of the nonzero polynomial $B_v$. This contradicts its degree bound at arbitrarily late returns and proves Theorem 1.

## 7. Scope

The proof uses no conjectural height estimate. The dependence on $k$ is essential to the argument, both in choosing the active lists and in the Hilbert polynomial count. The estimate does not bound the number of lists needed for a general odd perfect or odd harmonic number.

For background see the Stacks Project on [Hilbert polynomials](https://stacks.math.columbia.edu/tag/08A9) and [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K). Compare the fixed-cofactor results in [Chains](Chains.md) and [Ends](Ends.md). This research draft has not been formally verified or peer reviewed. No claim of priority is intended.
