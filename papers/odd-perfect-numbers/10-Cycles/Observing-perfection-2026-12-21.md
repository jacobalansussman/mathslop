# Observing the perfection equation under local corrections

Research · 21 December 2026 · Proof draft for independent review

## 1. What the new recursion changes

The conceptual inputs are the span of products and the distinction between exact prediction and one-sided proofs in the project draft *Observable-transformations.pdf* (21 December, pp. 2–4, 8–9, 11 and 14–15). We use rational linear algebra on finite Taylor polynomials, not a transfer of the binary ATG crossing inequality to a different field. The calculation of the path rank below is direct. None of the proofs here assumes a tensor preprint.

1. For the two blocks in [Order of return maps](Order-of-return-maps-2026-12-21.md), the linear span of all their length-$k$ substitutions at the first Taylor order distinguishing the blocks has dimension **exactly two** for each $k\ge1$.
2. For a different experiment using the actual **coupled** factor equations, predict the log perfection defect after every word of local corrections. At Taylor order $n$ this requires at least $\binom{d+n}{n}-1$ linear features, where $d$ is the rank of the residual Jacobian. At a hypothetical odd perfect assignment with $s$ prime bases, $d\ge\lceil s/2\rceil$. This is exponential in $s$ when $n=s$. No such exponential claim is made for fixed $n$.
3. For testing the fixed-point equations, the entire family of changes in the defect generates exactly the original residual ideal locally. There is also a one-step sign test. No high prediction rank is needed for these statements. These observations constrain this research strategy. They do not prove nonexistence.

### A precise correction to the interpretation of the 4,096 paths

Let $F_0,F_1$ fix zero, have common nonzero derivative $d_0$, and first differ at degree $r\ge2$. For fixed length $k$, every composed map has the same truncation below degree $r$. Its substitution matrix on $z,\ldots,z^r$ therefore varies only in the coefficient of $z^r$ in the image of $z$. Two words differing only in their last bit give different entries since the derivative of their common prefix is nonzero. Every matrix has the same nonzero first diagonal entry. Thus their span has dimension two. Stacking the matrices as columns implements the path-product test of the newer draft. In the earlier arithmetic example $r=2$ and all 4,096 matrices are distinct. The earlier binary equality test of two entire words still has rank 4,096. These are different matrices with different jobs.

## 2. An observable on the coupled equations

Write $x_j=p_j^{a_j}$, $S_j=\sigma(x_j)$ and freeze a factorization
$$
 S_j=c_j\prod_i p_i^{e_{ji}},\qquad P_{ij}=e_{ji}/a_i,\qquad P_{jj}=0.
$$
At odd perfection $\prod_j c_j=2$ and $P$ is row stochastic. Its graph $i\to j$ for $P_{ij}>0$ is strongly connected. A proper sink component would have all its demands supplied internally, hence integer abundancy strictly between 1 and 2, impossible.

The log displacement $z_i$ replaces $x_i$ by $x_i e^{z_i}$ and its base by $p_i e^{z_i/a_i}$. This is a real interpolation of *polynomial* equations, without any assumption that a nearby point gives new primes. Define
$$
 s_j(y)=\log\frac{\sum_{b=0}^{a_j}p_j^b e^{b y/a_j}}{S_j},\qquad
 g_j(y)=y-s_j(y),\qquad
 w_j(z)=\sum_i P_{ij} z_i,\qquad R_j(z)=w_j(z)-s_j(z_j).
$$
The frozen equations at the perturbed point are exactly $R_j=0$. Our scalar observation is
$$
 H(z)=\sum_j g_j(z_j).
$$
It is the change from the initial value in the logarithm of twice the product of the components divided by the product of the divisor polynomials. At an odd perfect base point the initial value is zero, so this is precisely the interpolated $\log(2m/\sigma(m))$. It also equals $\sum_j R_j$ whenever $P$ is row stochastic.

For each vertex take **one** action $T_j z=z+\mathbf e_j R_j(z)$, with $\mathbf e_j$ the coordinate column. Equivalently the updated coordinate is $w_j(z)+g_j(z_j)$ and the others do not change. This is a multiplicative correction of that component by its prescribed output divided by its current divisor polynomial. It is a chosen test of the equations. Perfectness requires a common fixed point and does not require prediction away from that point.

Each $s_j'$ is a weighted average of $b/a_j$ with strictly positive weights, so $0<s_j'<1$ and $s_j''>0$ by the variance formula. Thus $0<g_j'<1$ and $g_j''<0$. Write $\mu_j=s_j'(0)$, $\lambda_j=1-\mu_j$, $A_j=w_j-\mu_j z_j$ as linear forms, and $A=P^T-\operatorname{diag}(\mu)$ for their matrix. All Taylor coefficients here are rational.

## 3. Exact observable rank

For $n\ge1$ work modulo monomials of total degree exceeding $n$, omitting the constant term. Let $V_n$ be the rational span of $H\circ T_{i_k}\circ\cdots\circ T_{i_1}$, truncated through order $n$, including the empty word. This is the least subspace containing $H$ closed under the pullbacks. It gives the minimum number of linear coordinates for exact prediction in this Taylor model. Every predicted output must belong to the feature span, and conversely a basis of $V_n$ supplies linear updates. We charge dimension only. No encoder or bit-complexity conclusion follows.

**Theorem.** Suppose the supply graph is strongly connected, with at least two vertices, and write $d=\operatorname{rank}_{\mathbb Q}A$. Then
$$
 \boxed{\binom{d+n}{n}-1\le \dim V_n\le \binom{s+n}{n}-1.}
 \tag{1}
$$
The bounds agree if $A$ is invertible. In the perfect case
$$
 d\ge\lceil s/2\rceil.
 \tag{2}
$$

**Proof of (2).** The top term in the weighted average gives $\mu_i\ge x_i/S_i$. Thus $\prod\mu_i\ge1/2$ and $b=\sum(1-\mu_i)\le\log2$. Put $c=\sum(1-\mu_i)^2\le b/2$ since each $\mu_i\ge1/2$. Row stochasticity and zero diagonal give
$$
 |\operatorname{tr}A|=s-b,\qquad
 \|A\|_F^2=\|P\|_F^2+\sum\mu_i^2\le2s-2b+c.
$$
Cauchy–Schwarz with the orthogonal projection onto the column space gives $\lvert\operatorname{tr} A\rvert^2\le d\|A\|_F^2$. Therefore $d>(s-1)/2$, since
$$
 (s-b)^2-(s-1)(2s-2b+c)/2
 =(s-b)(1-b)-(s-1)c/2>0
$$
by $b\le\log2<4/5$ and $c/2\le b/4$. This proves (2). At $n=s$, (1) in particular exceeds or equals $2^{\lceil s/2\rceil}-1$.

## 4. Proof of (1) by recursion on the observable

The upper bound counts monomials. Truncation maps $V_n$ onto $V_{n-1}$ since all actions fix zero. It is enough to show that at degree $n$ the kernel contains every homogeneous polynomial of degree $n$ in the linear span of the $A_i$. There are $\binom{d+n-1}{n}$ independent such polynomials. We use $V_0=0$.

### Extract one pure term using a single action

Fix $i$, abbreviate $w=w_i$, $g=g_i$, $\lambda=\lambda_i$, and write $U f=f\circ T_i$. The other coordinates, including the nonzero linear form $w$, are unchanged. Set $y=s_i^{-1}(w)$ and $v=z_i-y$. This is an invertible local coordinate change fixing the origin. Locally the update reads
$$
 v\mapsto g(y+v)-g(y)=\alpha(w)v+O(v^2),
 \qquad \alpha(w)=g'(s_i^{-1}(w)).
$$
Here $\alpha(0)=\lambda\in(0,1)$ and $\alpha'(0)=g''(0)/\mu_i\ne0$. The coefficient of $v$ in $H$ is $\alpha(w)$. In
$$
 (U-\lambda I)^{n-1}(U-I)H
$$
the constant in $v$ vanishes and the coefficient of $v$ becomes
$\alpha(w)(\alpha(w)-1)(\alpha(w)-\lambda)^{n-1}$.
Its first term is a nonzero multiple of $w^{n-1}$. Thus through total degree $n$ we have a nonzero multiple of $vw^{n-1}$ plus terms divisible by $v^2$.

Apply the additional filter $\prod_{b=2}^n(U-\lambda^b I)^n$. It kills every term divisible by $v^2$. Indeed at successive $v$-degrees $b$, modulo $v^{b+1}$ the factor $U-\lambda^b I$ multiplies the coefficient by $\alpha(w)^b-\lambda^b$, of positive order. Its $n$th power therefore removes that degree in the truncation. Meanwhile $vw^{n-1}$ is an eigenvector of eigenvalue $\lambda$ through degree $n$, so it survives. Returning to the original coordinates, $v=z_i-w/\mu_i+O(w^2)$. We have obtained the pure homogeneous polynomial
$$
 A_i w_i^{n-1}\in V_n. \tag{3}
$$
The filtering is by linear combinations of actual iterates at one fixed update size. Varying the action continuously is unnecessary.

### Propagate that term using the coupled graph

Write $W_n$ for the pure degree-$n$ subspace of $V_n$. On this space a pullback by $T_i$ uses just its derivative $I+B_i$, where $B_i=\mathbf e_i A_i$ and $B_i^2=-\mu_i B_i$. The eigenvalues on linear coordinates are 1 and $\lambda_i$. On degree $n$ the possible eigenvalues are $1,\lambda_i,\ldots,\lambda_i^n$, all distinct as a list. Consequently $W_n$ is invariant under
$$
 D_{B_i} f(z)=\nabla f(z)\cdot B_i z .
$$
Indeed in a basis diagonalizing $B_i$ the monomials on which the pullback scales by $\lambda_i^b$ have $D_{B_i}$ eigenvalue $-b\mu_i$. Interpolate a polynomial taking the former values to the latter.

The matrices $C$ for which $D_C$ preserves $W_n$ form a linear space closed under commutators (the order of the bracket can reverse). This space contains **every** $\mathbf e_j A_i$. To see the propagation, if it contains $C$ and $B=B_j$, use
$$
 [B,[B,C]]=-\mu_j(BC+CB)-2BCB .
$$
The final product is a scalar multiple of $B$ by rank one. Thus we recover $BC+CB$ and hence $BC$ using the first commutator. Starting at $C=\mathbf e_i A_i$, left multiplication by $B_j$ yields $P_{ij}\mathbf e_j A_i$ for $i\ne j$. Repeating along directed paths proves the assertion.

We may now use every operator $a(z)\partial_u$, where $a$ lies in the span of the $A_i$ and $u$ is an arbitrary constant vector. Choose $A_i(u)=0$, $w_i(u)=1$, possible because $w_i$ is nonzero and omits $z_i$. Applying $A_i\partial_u$ to (3) a total of $n-1$ times yields $(n-1)!A_i^n$. Extend $A_i$ to a basis of the row space and choose dual directions. Multiplication by a basis form after differentiating in a dual direction converts this power to every degree-$n$ monomial in those forms. This proves the lower bound by summing the kernel dimensions.

**Check on the product-span interpretation.** Already at first order, products of error matrices along a directed path are scalar multiples of $\mathbf e_j A_i$ for fixed start $i$ and end $j$. The span for those endpoints is at most one-dimensional. At higher orders it is the dependence of $\alpha(w)$ on the frozen inputs and the possibility of changing those inputs at other vertices that supplies new independent terms.

## 5. The one-sided test and the limitation

For all real displacements,
$$
 H(T_i z)-H(z)=g_i(z_i+R_i(z))-g_i(z_i).
$$
This has exactly the sign of $R_i(z)$, by strict monotonicity. In the row-stochastic case $\sum_i R_i=H$, so
$$
 \boxed{R_i(z)=0\ \text{for all }i
 \iff H(z)=0\ \text{and }H(T_i z)\ge0\ \text{for all }i.}
 \tag{4}
$$
Indeed the right side makes every residual nonnegative with zero sum. The signs can all be reversed. At a zero of $H$ with any wrong assignment of the individual factors there must be both an increasing and a decreasing move. This tests a proposed allocation. For an actual integer, testing $H=0$ in uncentered coordinates already asks the perfect-number question.

There is an all-depth version. In the local ring of real analytic germs at zero, each one-step change is $R_i$ times a unit with value $g_i'(0)>0$. For any analytic $f$, $f\circ T_i-f$ is divisible by $R_i$ by the integral of its partial derivative along that coordinate. Successively stripping off the first action shows that $H\circ T_w-H$ lies in the ideal generated by the $R_i$ for every word. Thus
$$
 (H\circ T_w-H:\ w\text{ finite})=(R_1,\ldots,R_s). \tag{5}
$$
In (5) the colon inside parentheses means “generated by the listed differences”. No radical or passage to an algebraic closure is needed. The prediction space can grow rapidly even though the ideal never needs more than the first-step changes. This rules out deriving an extra independent local equality merely by repeating these updates.

**Remaining question.** Can the integer restrictions on the bases force a sign discrepancy *before* imposing $H=0$? One precise formulation uses an uncentered row-stochastic pattern. For bases $q_i>1$ put
$$
 \rho_j(q)=\log\left(\frac{c_j\prod_i q_i^{e_{ji}}}{1+q_j+\cdots+q_j^{a_j}}\right),
 \qquad \sum_j\rho_j=\log\left(\frac{2\prod q_i^{a_i}}{\prod_j(1+q_j+\cdots+q_j^{a_j})}\right)
$$
when $\prod c_j=2$. A proof based on (4) needs an independent restriction on these residuals for odd primes. Equation (5) shows why repeated exact prediction does not itself provide that restriction. True even perfect numbers also show the large ranks, so growth alone cannot distinguish parity. No unrestricted cancellation estimate is inferred.

## 6. Exact controls and scope

Run [verify_defect_observer_20261221.py](verify_defect_observer_20261221.py) with Python 3.10+ and assertions enabled. Compare to the [saved log](defect_observer_checks_20261221.log). The [UTF-8 bundle](ChatGPT-Defect-observer-2026-12-21.json) includes this document, the checker and the log with SHA-256 hashes.

The checker forms truncated substitutions and grows the span of the observable by one-letter pullbacks, with no derivative generators supplied. It checks the single-action filter separately. Computations use fractions and reduction modulo the prime 1,000,003 with invertible denominators. Full rank after reduction certifies full rational rank. The intermediate growth lists are modular ranks. A modular deficiency alone would not certify a rational deficiency.

| Base integer | Components | Degree 2 | Degree 3 | Degree 4 | Degree 5 | Degree 6 |
|---|---:|---:|---:|---:|---:|---:|
| 6, 28, 496 individually | 2 | 5 | 9 | 14 | 20 | 27 |
| 5,659,641 | 3 | 9 | 19 | 34 | 55 | 83 |

Each even control reserves the extra factor 2 from the odd donor. The last integer is the deficient block $(3\cdot13\cdot61)^2$ with residual factor 97. It has a strongly connected graph but an unfilled slot at 61. Its observation is the **change** in the log defect. The rank argument (1) applies, but the sum identity used in (4) requires full rows. The separate path test reconstructs the 4,096 quadratic maps from the preceding note and verifies their dimension two. The previous checker also reproduced its log.

These are finite reproducibility checks. The rank and ideal proofs are mathematical arguments for review, not formal verification. No priority claim is made.

