# Powers of a common integer in simultaneous divisor sums

**Jacob Sussman** · AI-assisted proof draft for review

The exponent of the Euler prime in an odd perfect number can in principle be much larger than the other exponents. We bound the share that can come from a fixed number of ordinary primes of bounded exponent, each receiving at least one factor from within the group. The argument allows the common base and all the exponents on that base to vary together.

## 1. Statement

Write $S_a(z)=1+z+\cdots+z^a$ and $h(u/v)=\log\max(|u|,v)$ for a nonzero rational in lowest terms with $v>0$.

**Theorem 1.** Fix $n\ge2$, positive integers $a_i$ and a nonnegative integer $n\times n$ matrix $M$. Suppose that

$$
       1\le\sum_i M_{ij}\le a_j\quad\text{for every }j,
       \qquad
       \forall\,\varnothing\ne J\subseteq\{1,\ldots,n\}
       \quad\exists j\in J:\ \sum_{i\in J}M_{ij}<a_j.
 \tag{1}
$$

There is a constant depending only on these data such that every system

$$
 S_{a_i}(z_i)=R_i E^{c_i}\prod_j z_j^{M_{ij}},
 \quad z_i\in\mathbb Z_{\ge1},\quad E\in\mathbb Z_{\ge2},
 \quad c_i\in\mathbb Z_{\ge0},\quad R_i\in\mathbb Q_{>0}
 \tag{2}
$$

satisfies

$$
 \boxed{\displaystyle
        \left(\sum_i c_i\right)\log E+\sum_i\log z_i
                        \ll_{a,M}1+\sum_i h(R_i).}
 \tag{3}
$$

The proof uses no conjectural height inequality. It does not give an effective constant.

**Corollary 2.** In an odd perfect number take any set $S$ of between 2 and $k$ ordinary primes, each with exponent at most $A$. Assume that each prime of $S$ divides the divisor sum of at least one prime power from $S$. Let $E$ be the Euler prime. For each $p\in S$ let $R_p$ be the part of its divisor sum supported on primes outside $S\cup\{E\}$. Then

$$
 \sum_{p\in S}\Big(v_E(\sigma(p^{a_p}))\log E+\log p\Big)
                       \ll_{A,k}1+\sum_{p\in S}\log R_p .
 \tag{4}
$$

In particular if such a set sends no factors to any other ordinary prime, then for fixed $A,k$ there are only finitely many possibilities for its prime labels, the Euler prime and all multiplicities in its rows. The Euler exponent in the full number need not be bounded in advance.

**Proof of the corollary.** Take $M_{pq}=v_q(\sigma(p^{a_p}))$ on $S$. The column bounds follow from $\sigma(N)=2N$. If a nonempty subset $J$ had all its columns full internally, $m=\prod_{p\in J}p^{a_p}$ would divide $\sigma(m)$. But $1<\sigma(m)/m<2$ since $m$ is a proper unitary divisor of the perfect number. Thus (1) holds. There are finitely many internal matrices and exponent lists at the given bounds, proving (4). If no other ordinary prime receives a factor, at least one row must send a factor to $E$, since otherwise $\sigma(m)\mid m$. This gives the finiteness assertion.

**Corollary 3.** For odd perfect numbers with ordinary exponents 2 or 6, the maximum size of a strongly connected component in the ordinary graph tends to infinity as the Euler prime $E$ tends to infinity. There is no bound assumed on the Euler exponent. More generally the conclusion holds for bounded ordinary exponents with lengths supported on 3 and 7 and least prime above 1000.

**Proof.** Delete the Euler vertex and retain arrows from each ordinary prime to the ordinary prime factors of its divisor sum. By [Reach, Theorems 1 and 3](Reach.md), for sufficiently large $E$ at most one ordinary prime cannot reach a directed cycle. The least-prime input in the 2 and 6 family follows from [Lengths37](Lengths37.md). There must be more than one ordinary prime since the product of at most two factors $p/(p-1)$ for $p>1000$ is less than 2.

Choose a component containing a cycle from which no other cyclic component can be reached, possible by finiteness of the graph of components. Take $S$ to be the whole ordinary set reachable from it, including itself. Each member has a predecessor in $S$. Any member outside the chosen component cannot reach a cycle, so there is at most one such additional member. If every component had size at most a fixed $k$, Corollary 2 with size bound $k+1$ and all $R_p=1$ would bound $E$. This proves the assertion. The argument also applies separately to every such terminal cyclic component.

## 2. The idea

In [the calculation with one sixth-power base](Basin.md) the orders of the poles were fixed in advance. Here ratios of the varying exponents need not approach rational numbers. We keep all independent limiting rates as variables.

The proof compares two systems. The first replaces each divisor sum by its leading monomial. The second retains all lower terms. If the second system has more independent monomials over the parameter field, a count gives an expression that becomes a nonzero integer of absolute value below one after clearing small denominators. The translations used in that count are integral because **all large powers have the same base**.

If there are no extra independent monomials, the leading monomials account for all algebraic branches of the second system. On a real one-parameter family this gives exactly one positive solution at one end and none at the other, with no way for a single positive solution to disappear at a finite parameter. We make the parity argument on a polynomial whose linear factors encode whole tuples.

## 3. Reduction to a sequence

Put $L=\operatorname{diag}(a_i)-M$. Then $L^{-1}$ exists and has nonnegative entries. Indeed $M\operatorname{diag}(a_i)^{-1}$ is column substochastic. In the column evolution, from every index there is a path to a column of sum less than one. Otherwise the set of indices reachable from that index would contradict (1). Thus some common power has all column sums strictly below one. The geometric matrix series gives the assertion, also for every principal submatrix of $L$.

Taking logarithms in (2) gives

$$
 L(\log z_i)_i=(c_i\log E+\log R_i-g_i)_i,\qquad
   g_i=\log(1+z_i^{-1}+\cdots+z_i^{-a_i})\in[0,\log(a_i+1)].
 \tag{5}
$$

In particular $\sum_i\log z_i\ll_{a,M}1+(\sum_i c_i)\log E+\sum_i h(R_i)$. If (3) fails we can choose a sequence along which

$$
 C=\sum_i c_i>0,\qquad H=C\log E\longrightarrow\infty,\qquad
          \sum_i h(R_i)=o(H).
$$

We suppress the sequence index. Take limits $\theta_i=\lim c_i/C$ after passing to a subsequence. Put $\lambda=L^{-1}\theta$. We have $\lambda_i\ge0$, $\sum\theta_i=1$ and $\log z_i/H\to\lambda_i$.

**Discarding the zero rates.** Let $J=\{i:\lambda_i>0\}$, a nonempty set. If $i\notin J$, the equality $a_i\lambda_i=\theta_i+\sum M_{ij}\lambda_j$ implies $M_{ij}=0$ for all $j\in J$ and $\theta_i=0$. Thus every column in $J$ still has a predecessor in $J$, and the internal deficiency condition is inherited. In rows in $J$ absorb all factors $z_i$ from outside $J$ with their given multiplicities into the exterior rational factors. This costs $o(H)$ in height. The new exponent sum is $(1+o(1))C$. Relabel the resulting equations and use their new $C,H$ from now on. The proof below also works for a singleton with a positive diagonal entry. We now have $\lambda_i>0$ for every remaining row.

The additive group generated by the $\theta_i$ has a basis $\beta_1,\ldots,\beta_r$ over $\mathbb Z$, with $\beta_1>0$. The $\beta_j$ are independent over $\mathbb Q$. Fix $\nu_i\in\mathbb Z^r$ with $\theta_i=\nu_i\cdot\beta$. Express each $\beta_j$ as an integral combination of the $\theta_i$ and let $b_j$ be that same combination of the moving integers $c_i$. Then $b_j/C\to\beta_j$. For an independent tuple of indeterminates $T=(T_1,\ldots,T_r)$ the specialization used for the integer argument will be

$$
       T_j=E^{b_j},\qquad e_i=R_i E^{c_i-\nu_i\cdot b}.
$$

The $e_i$ are positive rational sequences with $h(e_i)=o(H)$. We have $R_i E^{c_i}=e_i T^{\nu_i}$ at the specialization. Although individual $b_j$ may be negative, any fixed $\gamma\in\mathbb Z^r$ with $\gamma\cdot\beta>0$ gives an **integer** $T^\gamma$ eventually.

## 4. Coefficients and the inverse series

Let $v_i$ be the rows of $L^{-1}\nu$, so $v_i\cdot\beta=\lambda_i$. Put

$$
        u_i=\prod_j e_j^{(L^{-1})_{ij}},\qquad
        U_i=u_i T^{v_i},
$$

using positive real radicals on the sequence. The $U_i$ solve the monomial equations with $z_i^{a_i}$ in place of $S_{a_i}(z_i)$ and $e_iT^{\nu_i}$ as the exterior factors.

We specify the coefficient field. After a further diagonal subsequence each polynomial over $\mathbb Q$ in the finitely many sequences $e_i,u_i$ and the roots of unity of order dividing $D_0=|\det L|$ either vanishes eventually or is eventually nonzero. Work modulo eventual equality. The resulting ring is a domain, and we use its fraction field. Let $K=\mathbb Q(e_1,\ldots,e_n)$ inside it. Every fixed element of $K$ specializes to rationals of height $o(H)$ if nonzero. The extension by the $u_i$ and roots of unity has bounded degree at specialization. Every fixed nonzero element of this extension has specialized absolute value $\exp(o(H))$.

For the last assertion, the radicals have bounded powers in the rationals of height $o(H)$, and all conjugates have size at most $\exp(o(H))$. An integer of size $\exp(o(H))$ clears the algebraic denominators of any fixed polynomial in the generators. Taking the norm of the resulting nonzero algebraic integer gives the matching lower bound. Fractions follow.

We will need simultaneous specialization of identities. The ideal of all polynomial relations on the generators over $\mathbb Q$ is finitely generated by the Hilbert basis theorem. Beyond some fixed index all its generators vanish, so all relations hold simultaneously. One may adjoin finitely many inverses of nonzero elements in the same way, deleting finitely many indices. This observation also applies to an infinite list of coefficient identities in a single such ring.

Use the formal series

$$
           Z_i=U_i f_i(U_1^{-1},\ldots,U_n^{-1}),\qquad f_i(0)=1.
 \tag{6}
$$

The $f_i$ are convergent power series at zero with rational coefficients. Indeed substitution gives, with $s_i=1/U_i$,

$$
           \sum_{j=0}^{a_i}s_i^j f_i^{a_i-j}=\prod_k f_k^{M_{ik}} .
$$

At $s=0,f=\mathbf1$ the Jacobian in $f$ is $L$. This proves the assertion by the analytic implicit function theorem and coefficient recursion. At the actual specialization $\log U_i/H\to\lambda_i$ and (5) gives $\log(z_i/U_i)=-(L^{-1}g)_i\to0$. Thus the actual solutions are given by (6) eventually.

We use formal sums with exponents in $(1/D_0)\mathbb Z^r$, giving $T^\eta$ weight $\eta\cdot\beta$. Distinct exponents have distinct weights. In each series used here only finitely many terms have weight above any fixed real threshold. This follows for (6) since all $\lambda_i>0$. The sums with this finiteness property form a field over the indicated coefficient extension, using the highest term and the geometric series for inversion. Products and regroupings at a fixed weight use only finite sums.

## 5. Dimensions for the leading monomials

Set $F=K(T)$ and let $D=[F(U_1,\ldots,U_n):F]$, which is finite since $U_i^{D_0}\in F$. For $m\in\mathbb Z^n$ put $v(m)=\sum m_i v_i$. For each class $s$ in $(1/D_0)\mathbb Z^r/\mathbb Z^r$ define

$$
 W_s=\operatorname{span}_K\{u^m:\ v(m)\bmod\mathbb Z^r=s\},
             \qquad d_s=\dim_K W_s .
$$

Then

$$
                         \sum_s d_s=D.
 \tag{7}
$$

In fact the $F$-span of all $U^m$ is the field $F(U)$ since the generators are algebraic and invertible. Within a class one can align the exponents by integral powers of $T$. Linear dependence then amounts to dependence over $K$ of the coefficients $u^m$, by clearing rational function denominators and comparing Laurent coefficients. Distinct classes cannot cancel. This proves (7). Choose a basis of monomials $U^h$ with $h\ge0$ componentwise, possible since negative powers can be shifted by multiples of $D_0$.

The same monomials $Z^h$ are independent over $F$. Otherwise clear denominators in a relation, and consider the maximum weight of a leading monomial $T^\gamma U^h$ from the resulting finite list. Only leading terms can appear at this weight. Their cancellation contradicts independence of the corresponding $U^h$ over $F$, since different translates at this weight for a fixed $h$ would require equal $\gamma$.

## 6. Why there cannot be an extra independent monomial

We show that the $F$-span of all $Z^h$, $h\ge0$, has dimension at most $D$. Suppose $D+1$ such monomials are independent, with indices in a fixed set $\mathcal H$.

For a large integer $N_0$ use translations in the set

$$
 \Gamma=\{\gamma\in\mathbb Z^r:
      0<\gamma\cdot\beta\le N_0,\quad
      |\gamma_j|\le N_0^2\ (2\le j\le r)\}.
$$

The cardinality is $(N_0/\beta_1+O(1))(2N_0^2+1)^{r-1}$ by counting the first coordinate last. Consider all $(D+1)|\Gamma|$ expressions

$$
                       T^\gamma Z^h,\qquad \gamma\in\Gamma,\ h\in\mathcal H.
$$

A term of nonnegative weight in these series has exponent
$\eta=\gamma+v(h)-v(m)$ for $m_i\ge0$. Since $\sum m_i\lambda_i\le N_0+O(1)$, all $m_i=O(N_0)$. In each given fractional class, the possible $\eta$ therefore have

$$
       0\le\eta\cdot\beta\le N_0+O(1),\qquad
       |\eta_j|\le N_0^2+O(N_0)\quad(2\le j\le r).
$$

There are at most $(1+o(1))|\Gamma|$ such exponents per class, including when $r=1$. At one exponent in class $s$ the coefficient lies in $W_s$ by (6). Thus making this coefficient zero costs at most $d_s$ linear conditions over $K$.

By (7), for sufficiently large fixed $N_0$ a nontrivial $K$-linear combination cancels every term of nonnegative weight. The combination is not identically zero, since the $Z^h$ are independent over $F$ and distinct translations are independent over $K$. Its largest remaining weight is some $-\epsilon<0$.

At the actual specializations this combination has absolute value

$$
                         \exp(-\epsilon H+o(H)).
 \tag{8}
$$

To justify this, first truncate the power series in (6) for the finitely many chosen monomials at a sufficiently large **fixed** total degree. The analytic tails are bounded by a constant times the next power of $\max_i|1/U_i|=\exp(-(\min\lambda_i)H+o(H))$ before multiplication by the leading monomial and translation. Choose the degree so that after those multiplications the tails are $O(\exp(-(\epsilon+1)H))$ and all formal terms of weight at least $-\epsilon$ have been included. In the finite sum each nonzero combined coefficient has absolute value $\exp(o(H))$ by Section 4. The leading weight is unique, proving (8).

On the other hand all $T^\gamma$ in this combination specialize to positive integers by Section 3. The $Z_i$ specialize to integers. Clearing the finitely many coefficients in $K$ takes a denominator of size $\exp(o(H))$. This contradicts (8).

Consequently the $F$-span has dimension exactly $D$. Being a finite-dimensional domain over a field, it is itself the field $F(Z)$. In particular the basis from Section 5 is a basis for this field.

## 7. Accounting for every branch

The separable extension $F(U)/F$ has $D$ embeddings over $F$ into a splitting field. Each sends $U_i$ to $\xi_i U_i$ with $\xi_i^{D_0}=1$. All the images lie in the formal field already used. For such a tuple $\xi$ put

$$
 Z_i^\xi=\xi_i U_i f_i((\xi_1 U_1)^{-1},\ldots,(\xi_n U_n)^{-1}).
$$

Every polynomial relation over $F$ satisfied by $Z$ also holds for $Z^\xi$. Indeed clear the denominators in $T$. At any given exponent $\eta$ the vanishing of its coefficient is equivalent, after multiplying by $T^\eta$, to a finite identity

$$
           \sum_{\gamma+v(m)=\eta} a_{\gamma,m} T^\gamma U^m=0,
                            \qquad a_{\gamma,m}\in K.
$$

Apply the embedding of $F(U)$ to this identity. The result is precisely the desired cancellation at exponent $\eta$ for the substituted series. No embedding of an infinite analytic sum is being assumed.

These $D$ tuples are distinct by their leading terms, so they give all embeddings of $F(Z)$ since its degree is $D$. Take the commuting $D\times D$ matrices $A_i$ of multiplication by $Z_i$ in the basis above, with entries in $K(T)$. With new independent indeterminates $X_0,\ldots,X_n$,

$$
   \det\left(X_0 I+\sum_i X_i A_i\right)
       =\prod_\xi\left(X_0+\sum_i X_i Z_i^\xi\right).
 \tag{9}
$$

This follows by diagonalization over a splitting field. The matrices also satisfy the equations

$$
         S_{a_i}(A_i)=e_i T^{\nu_i}\prod_j A_j^{M_{ij}}.
 \tag{10}
$$

The constant term of a polynomial in a matrix uses the identity matrix.

## 8. A real parameter

Clear the finitely many rational function denominators in (9)–(10) and in commutativity. All coefficient identities, including the infinitely many coefficients on the right of (9), belong to a single finitely generated ring of Section 4. Only finitely many extra inverses are needed, since the $f_i$ have rational coefficients and the denominators on the matrix side have been cleared.

Choose an integer vector $k\in\mathbb Z^r$ with $v_i\cdot k>0$ for all $i$, such that different exponent vectors in each denominator polynomial have different dot products with $k$. This is possible by a rational perturbation of $\beta$ and positive rescaling, avoiding finitely many hyperplanes. Specialize the coefficient ring at one sufficiently late index so all these identities hold, all $e_i,u_i$ are positive, and at least one chosen nonzero coefficient of each denominator remains nonzero. The specialization used for the rest of the proof is

$$
                         T_j=t^{k_j},\qquad 0<t<\infty.
$$

In particular the matrices now have entries in $\mathbb R(t)$. The denominator polynomials do not vanish identically. The series factorization (9) is valid for sufficiently large positive $t$. Indeed each $v_i\cdot k$ is positive so (6) and its conjugate substitutions converge absolutely there. The cleared formal identities can be summed after substitution, using real positive powers for rational exponents of $t$.

For all sufficiently large $t$ exactly one of the $D$ tuples in (9) is real with all coordinates positive. The identity embedding gives one such tuple. For every other embedding, some $\xi_i\ne1$ and the leading asymptotic $\xi_i u_i t^{v_i\cdot k}(1+o(1))$ prevents that coordinate from being positive real.

## 9. Parity

For every positive $t$ outside the finite set of matrix poles, simultaneously triangularize the commuting matrices over $\mathbb C$. Their diagonal tuples, counted with multiplicity, factor the determinant as in (9). They are invariant as a multiset under complex conjugation and satisfy (10) coordinatewise. These statements away from the poles follow directly from the matrices, without needing the series there.

The tuples remain bounded on each compact positive $t$-interval, even near poles. To see this put $\ell_i=\log^+|z_i|$, interpreted as zero at $z_i=0$, for any of these tuples. For sufficiently large $|z_i|$ the monic polynomial $S_{a_i}(z_i)$ has modulus at least $|z_i|^{a_i}/2$. Thus $L\ell\le O(1)$ coordinatewise by (10), with bounded $|z_i|$ handled by increasing the constant. Nonnegativity of $L^{-1}$ gives the bound. Hence the coefficients of the determinant have only removable singularities on this interval.

It follows that the multiset of tuples extends continuously across the poles. In fact every sequence approaching a parameter has convergent subsequences of the bounded tuples after ordering. Every limit gives the factorization of the same limiting polynomial into linear forms with coefficient one at $X_0$. Unique factorization makes the limiting multiset unique. The equations and conjugation symmetry persist by continuity.

A real nonnegative tuple cannot have a zero coordinate. If $z_j=0$, choose $i$ with $M_{ij}>0$ by (1). Then the right side of (10) at $i$ vanishes and $S_{a_i}(z_i)\ge1$, a contradiction. Therefore the number of real positive tuples is locally constant **modulo two**. To see this at a collision, take small disjoint neighborhoods of the distinct limiting tuples. A neighborhood of a positive tuple can be conjugation invariant and chosen so that all its real points are positive. Nonreal tuples in that neighborhood occur in pairs. The neighborhoods of all other tuples can be taken disjoint from the closed nonnegative real orthant. This proves parity invariance throughout the connected positive parameter interval.

Finally, multiplying the equations at a positive tuple gives

$$
 \prod_i e_i t^{\nu_i\cdot k}
   =\prod_i \frac{S_{a_i}(z_i)}{z_i^{\sum_j M_{ji}}}.
$$

Every factor on the right exceeds one since its denominator is one term of the numerator by (1). The left side tends to zero because

$$
  \sum_i\nu_i\cdot k
        =\sum_j\left(a_j-\sum_i M_{ij}\right)(v_j\cdot k)>0.
$$

Thus there is no positive tuple for sufficiently small $t$. This contradicts the odd count at large $t$ and proves Theorem 1.

## 10. Scope

The need for a fixed matrix is substantive. The translation count and the finite-dimensional field arguments give no constant uniform as the number of vertices or their exponents grow. Also, a large product of exit primes different from $E$ can pay the entire right side of (4). These restrictions prevent a general finiteness conclusion for odd perfect numbers.

The inverse-series and real-branch arguments develop the ideas of [Directed cycles among the ordinary primes](Cycles.pdf), Sections 12–17. The common-base condition permits the integral translations in Section 6. The earlier problem of simultaneous exits to a long chain of different primes is separate. No result about a conjectural Langlands correspondence or a conjectural height bound is used in this proof. This is a research draft without formal verification, peer review or a priority claim.
