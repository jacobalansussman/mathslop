# A single monomial direction for a balanced component

**Jacob Sussman** · AI-assisted proof draft for review

When an infinite balanced group of large prime factors can be expressed using several independent sparse parameters, can the different branches use different parameters? Under the logarithmic frame hypothesis (F), all the labels use the same one-dimensional direction. The reduction uses [Contacts](Contacts.md) and [Local](Local.md). The main polynomial argument, a comparison of leading faces around a recurrent graph, needs no height conjecture.

## 1. Arithmetic setting and results

Use a nonprincipal ultrafilter, scale $H\to\infty$, the field $\Omega$ of rational sequences of logarithmic height $O(H)$ and its subfield $F$ of height $o(H)$. A nonzero sequence in $\Omega$ is **sparse** if the log radical of its numerator and denominator together is $o(H)$. Write $S_a(X)=1+X+\cdots+X^a$. The arithmetic results assume [Jets, (F)](Jets.md#2-the-exact-height-input). The [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is a hypothesis. We have not audited a proof.

Let $C$ be countably infinite with distinct odd prime labels $p_i$, $\lambda_i=\lim(\log p_i)/H>0$ finite. Give each a fixed positive exponent $a_i$ at its position, with at most one odd exponent. Let $m_{ij}$ be the valuation of $S_{a_i}(p_i)$ at $p_j$ on the filter, bounded at each pair by the size estimates. Assume strong connectivity along positive entries and
$$
         a_i\lambda_i=\sum_j m_{ij}\lambda_j,\qquad
         \sum_i m_{ij}=a_j,\qquad \sum_i a_i\lambda_i<\infty.       \tag{1}
$$
For instance these hypotheses hold under (F) in each limiting component of a concentrated sequence as in [Rays, Section 7](Rays.md#7-what-this-implies-for-a-concentrated-sequence). We allow infinitely many targets of one row, arbitrary finite multiplicities, and exponents unbounded across the component.

Take a fixed finite tuple $t=(t_1,\ldots,t_s)$ of positive sparse rationals multiplicatively independent modulo $F^\times$. Call a prime $p_i$ detected by the tuple if a nonzero polynomial in the entries over $F$ has positive valuation at $p_i$. The entries are units there. By [Jets, Lemma 3](Jets.md) they are algebraically independent over $F$.

**Theorem 1.** Under (F), if one prime of $C$ is detected by $t$, there is a single primitive $b\in\mathbb Z^s$ such that every $p_i$ is algebraic over $F(t^b)$. More precisely, in the formal Laurent expansions in rational powers of $t$ with algebraic constant coefficients, the supports of all the labels are contained in $\mathbb Q_{\ge0} b$, include zero, and contain a nonzero exponent. The $\lambda_i$ have rational pairwise ratios.

**Theorem 2.** In the detected case, for each $i$ the ideal of relations of the residues of $t$ modulo $p_i$ in the Laurent polynomial ring over $F$ is
$$
                              (R_i(T^b)),                        \tag{2}
$$
where $R_i\in F[X]$ is irreducible with nonzero constant. The direction $b$ is the same for every prime in $C$. In particular no prime of $C$ divides a value of
$$
                              A+B t_1+D t_2,\qquad A,B,D\in F^\times       \tag{3}
$$
for independent sparse $t_1,t_2$. More generally any polynomial giving a relation must have a factor over the algebraic closure of $F$ of the form $T^b-\alpha$ up to a Laurent unit.

Equation (3) concerns positive valuation of a rational value. For example take distinct fixed primes $l,r$ and positive integers $n,m$ with $n\log l$ and $m\log r$ comparable to $H$. No label of such a component divides $1+l^n+r^m$ along the filter. Sections 5 and 6 give consequences for individual prime powers without the balance assumption (1).

## 2. The polynomial argument

Let $k$ be an algebraically closed field of characteristic zero. Work in the group algebra $k[\mathbb Q^s]$ of finite sums of monomials with rational exponent vectors. Each individual finite calculation takes place in a Laurent polynomial ring on clearing a common denominator.

**Lemma 3.** Assume (1) and strong connectivity. Suppose $P_i\in k[\mathbb Q^s]$ are nonconstant with nonzero constant terms. For each $i$ and each finite set $J$ of targets suppose
$$
                 S_{a_i}(P_i)=B_{i,J}\prod_{j\in J}P_j^{m_{ij}},            \tag{4}
$$
where the cofactor also has nonzero constant term. Then the Newton polytopes of the $P_i$ are proportional to $\lambda_i$ and have dimension one.

**Proof.** The matrix
$$
                  K_{ij}=\frac{m_{ij}\lambda_j}{a_i\lambda_i}
$$
is stochastic, with stationary probability proportional to $a_i\lambda_i$ by (1). Whenever $u_i\ge0$ are finite and $a_i u_i\ge\sum_j m_{ij}u_j$, the quotients $g_i=u_i/\lambda_i$ are constant. Indeed $g\ge Kg$. For the strictly increasing strictly concave bounded function $\psi(x)=1-e^{-x}$ on $[0,\infty)$,
$$
                         \psi(g)\ge\psi(Kg)\ge K\psi(g).
$$
Summing against the stationary probability forces equality everywhere. Equality in strict concavity makes every successor value equal to $g_i$. Strong connectivity proves the claim. No integrability of $g$ against the stationary probability is needed.

For a real linear functional $w$ take $u_i$ to be its maximum on the support of $P_i$. These maxima are nonnegative since zero belongs to every support. Maxima add on products by the domain property of the leading forms. Thus (4) gives the required inequality, first on every finite $J$ and then on the whole row. Consequently the support functions of the Newton polytopes divided by $\lambda_i$ all agree. This proves proportionality.

Suppose their common dimension is at least two. Choose a functional exposing a positive-dimensional face with strictly positive maximum on one of them. Such a face exists since a polytope of dimension at least two has a facet not containing the origin when the origin belongs to the polytope. One can work in the linear span and extend the functional. By proportionality the maximum is positive at every vertex of the graph. Let $L_i$ be the sum of the monomials of $P_i$ on this face. The leading form of $S_{a_i}(P_i)$ is exactly $L_i^{a_i}$ because of strict positivity. Thus
$$
                         \prod_{j\in J} L_j^{m_{ij}}\mid L_i^{a_i}.          \tag{5}
$$

Fix a zero on the algebraic torus of one $L_i$ in coordinates clearing its denominators. A sum of at least two distinct Laurent monomials is a nonunit and has such a zero. Choose compatible lifts of the point through all power substitutions, for example by passing successively through denominators $d,2!d,3!d,\ldots$. For each $L_j$ take $u_j$ to be its order of vanishing at this compatible point, using any sufficiently divisible level. These are well-defined nonnegative integers. In fact the power maps are étale on the torus in characteristic zero, so further lifting does not change the order. This also follows by substituting into the lowest nonzero Taylor part, since the linear substitution is invertible. Orders add under multiplication by the same Taylor calculation.

Equation (5) now gives $a_i u_i\ge\sum_jm_{ij}u_j$. The quotients $u_i/\lambda_i$ must again be constant, and this time their common value is positive. But $\lambda_i\to0$ off finite sets by summability. A strictly positive integer cannot tend to zero. Thus the common dimension is at most one, and nonconstancy and the constant terms give equality. $\square$

The obstruction comes from a zero on a leading face. Polynomial degrees can be divided by arbitrarily large integers on passing to roots of the variables. The order at a fixed compatible point of the torus stays integral across all these changes.

## 3. Applying the lemma

Let $M$ be the relative algebraic closure of $F(t)$ in $\Omega$. The tuple detects at least one label and its cost in [Contacts, Theorem 1](Contacts.md#1-the-result) is zero. Applying that theorem around closed walks through the detected vertex puts every label in $M$. For any finite choice of targets in a row the remaining integer cofactor lies there too.

Embed in an algebraic closure of $\Omega$ and choose compatible rational powers of the positive $t_i$ in the real closure. Let $k$ be the algebraic closure of $F$ in that algebraic closure. Evaluation $T^v\mapsto t^v$ on $k[\mathbb Q^s]$ is injective by algebraic independence. By [Local, Theorem 1](Local.md#1-statement), every label and every integer cofactor above is represented by an element of this group algebra. Indeed each is a sum of terms $e$ of negligible log denominator in $\Omega$ with
$$
                             e^d=c t^v,\qquad c\in F^\times,\quad
                       d\ge1,\quad v\in\mathbb Z^s.
$$
Combine terms with equal exponent. Each resulting nonzero term is still in $\Omega$, has negligible log denominator, and its suitable positive power is a monomial times an element of $F^\times$, by relative algebraic closure of $F$ in $\Omega$. Thus the arithmetic identities are simultaneous polynomial identities (4). Write $P_i$ for the representative of $p_i$.

Put $\rho_j=\lim H^{-1}\log t_j$. For a term with exponent $v/d$ the normalized log absolute value is $\rho\cdot v/d$, which is nonnegative by the denominator condition. Equality would put the term in $F^\times$ by its height, so is possible only at exponent zero. The constant coefficients themselves lie in $F$ by the same relative algebraic closure. Taking the constant term is therefore multiplicative on all the expressions in use, since all nonzero exponents have strictly positive weight.

At an even-exponent row the constant of $S_{a_i}(P_i)$ is nonzero because $S_{a_i}$ is positive on the ordered field $F$. If there is an odd-exponent row, its input has an even-exponent predecessor. The constant of its input is positive. To check the sign, use the factorization at that predecessor, and multiply the terms of each polynomial by $z^{w\cdot v'}$ at exponent $v'$, with integer $w$ strictly positive on all finitely many nonzero exponents, obtained by rational approximation to $\rho$ and rescaling. The coefficients of these ordinary polynomials in $z$ are the evaluated terms in $\Omega$. The input divides an everywhere positive polynomial and is positive at $z=1$, so is positive also at zero, by the intermediate value property over the real closure. The odd output thus has nonzero constant as well.

All inputs have predecessors. Consequently (4) gives nonzero constant terms for every input and every cofactor. Each $P_i$ is nonconstant by its positive normalized log size. Lemma 3 gives proportional segments. Since $\rho$ is positive at every nonzero point of each support, all segments start at zero and point in the same direction. A rational segment has a primitive integral direction $b$. Its endpoint is a positive rational multiple of $b$, so proportionality proves the rational ratio assertion. Finally every term is algebraic over $F(t^b)$, proving Theorem 1. $\square$

## 4. Reduction at a label prime

Fix $q=p_i$. Its valuation is nontrivial on $F(t^b)$ since $q$ is algebraic over this field and has valuation one. The residue of $t^b$ is therefore algebraic over $F$. Indeed $t^b$ is a unit, and in a rational function of nonzero valuation some polynomial of the unit must have positive valuation. Take the monic minimal polynomial $R_i$ of the residue.

Complete $b$ to an integral basis of $\mathbb Z^s$. The corresponding monomial coordinates $U_1=t^b,U_2,\ldots,U_s$ are sparse, independent, and units at $q$. We claim the residue field they generate over $F$ has transcendence degree $s-1$. Otherwise at their residue tuple there would be two polynomial relations over $F$ with independent gradients. This follows by the exact sequence of differentials for the quotient by the relation ideal and localization at its generic point, since in characteristic zero the dimension of the field differentials is the transcendence degree.

In that case replace two coordinates in the logarithmic frame of $U$ by these two polynomial values at $q$, choosing a nonzero two-column minor of the gradients modulo $q$. The ordinary minor is a unit and changing to logarithmic derivatives gains at least $2\log q$ from the denominators. There is only one charge $\log q$. Elsewhere the original frame costs $o(H)$ because its entries are sparse. As usual append a finite small coefficient basis as in Jets. This contradicts (F).

Thus the residue of $U_1$ is algebraic and the other residues are algebraically independent over that first residue field. The relation ideal in the new coordinates is $(R_i(U_1))$, proving (2). Moreover $v_q(R_i(U_1))=1$. Replacing the first slot by this value gives a determinant with unit numerator by separability of the minimal polynomial. A valuation greater than one would gain at least two charges for the cost of one. A Laurent polynomial in this ideal has a binomial factor after extending constants, since the univariate polynomial splits. The affine linear expression in (3) is irreducible even over algebraically closed constants in the Laurent ring, by solving for $T_2$ or by localization of the ordinary polynomial ring. Its support is not collinear so it is no monomial multiple of a binomial. This proves Theorem 2. $\square$

The two-slot calculation also gives a useful general fact without (1). On a finite tuple of independent sparse coordinates, a large prime can impose at most one algebraically independent constraint on reduction. If a primitive monomial has algebraic residue, every relation is a multiple of its minimal polynomial in that monomial.

## 5. No concentration assumption for a single large prime

Let $N$ run through unbounded odd integers with at most one prime of odd exponent, and put
$$
         L=\log N,\qquad D=N/\gcd(N,\sigma(N)).
$$
Suppose $\log D=o(L)$. This includes odd perfect numbers and odd harmonic numbers with $\tau(N)\equiv2\bmod4$ by [Forks, Section 1](Forks.md). Use scale $H=L$.

**Theorem 4.** Under (F), take any $q\mid N$ with $\lambda_q>0$. For each fixed tuple of positive sparse rationals multiplicatively independent modulo $F^\times$, either the residues modulo $q$ are algebraically independent over $F$, or the entire ideal of Laurent relations has the form (2) for some primitive $b$, with the generator taking valuation exactly one.

In particular, write $P^+(n)$ for the largest prime factor with $P^+(1)=1$. For distinct fixed rational primes $l,r$ and any fixed $0<c<C<\infty$,
$$
        \boxed{\displaystyle
          \max_{cL\le m,n\le CL}
            \log P^+\big(\gcd(N,1+l^m+r^n)\big)=o(L) .}          \tag{6}
$$
The maximum is over integer exponents. Any fixed choices of signs in the trinomial work as well, using an absolute value and excluding zero. More generally (3) applies, including moving nonzero coefficients of height $o(L)$.

**Proof.** Keep all prime positions with positive limiting share $a_p\log p/L$ after ordering by decreasing share, taking limits along the filter. They have summable shares. Each position has either fixed exponent and $\lambda_p>0$, or growing exponent and $\log p=o(L)$. A chosen $q$ as above is among the first type since its rank is bounded. Write $\sigma(N)/N=U/D$ in lowest terms. Then $\log U\le\log D+\log(1+L)=o(L)$.

Each column of the first type is filled exactly, since its prime divides neither $U$ nor $D$ along the filter. Every supplier to that column is kept, since its row has log output at least the column's prime log and at most its own log weight plus $\log 2$. Thus there are only finitely many possible positions for these suppliers. This uses no assumption that all the weight is in kept positions.

Take the set of all first-type positions reaching $q$ through first-type positions, including $q$ itself. Two cases suffice.

**No incoming growing exponent.** All the columns in this ancestor set are full from within, by the definition of the set. Every row sends at most its own weight to the set in the limit, by testing finite subsets of its targets. Summing the column equalities and using summability forces equality in every row. Each edge lies on a finite cycle, since the set reachable from its target has no outgoing edge and by summability can have no incoming edge. Thus the ancestor set is strongly connected. It cannot be finite, since its product of prime powers would divide its own divisor sum with abundancy strictly between one and two. This gives (1), so Theorem 2 applies.

**An incoming growing exponent.** There is a fixed path
$$
              p_0\to\cdots\to p_h=q,\qquad p_0\mid Y-1,\qquad
              Y=r_0^{n_0},\quad n_0\to\infty ,
$$
where $r_0$ is a prime with $\log r_0=o(L)$ and $\log Y\asymp L$. The path may have length zero. Indeed take $n_0$ to be the exponent of the supplier plus one. If $q$ has no relation on $t$, we are done. Otherwise the tuple $(Y,t)$ detects both endpoints. By [Contacts, Theorem 1](Contacts.md#1-the-result), all the inputs before $q$ are algebraic over $F(Y,t)$.

We show that these inputs are algebraic over $F(Y)$ alone. Suppose $P$ is any one of them and divides a nonzero integer $Z$ algebraic over $F(Y)$. By [Local, Theorem 1](Local.md) write $Z$ as a polynomial in
$$
                      V=r_0^{\lfloor n_0/d\rfloor}
$$
over $F$ for some fixed $d$. Indeed take a common denominator of the rational exponents of $Y$. Since $Y/V^d\in F^\times$, the coefficients belong to $F$ by relative algebraic closure. Negative exponents are excluded by the log denominator condition on the terms, or their strictly positive normalized weights.

Remove the lowest power of $V$ from this polynomial, obtaining $Z_0$ with nonzero constant. The log denominator of $Z_0$ is negligible. Also $v_P(Z_0)>0$, since $P\ne r_0$. Thus $Z_0/P$ has negligible log denominator too. Choose a multiplicative basis for the joint tuple $(Y,t)$ modulo $F^\times$. Such a basis exists since the group is finitely generated and torsion-free by relative algebraic closure. Over these coordinates $P$ and $Z_0/P$ have Laurent expansions by Local. Both have nonzero constant terms by multiplication as in Section 3. The Newton polytope of their product is contained in the line spanned by the exponent vector of $Y$. Both factors have their supports on that line, since the Newton polytope of a product is the Minkowski sum and both contain the origin. This proves the assertion about $P$. Starting at $Z=Y-1$ and then taking successive outputs proves the induction.

Now $v_q$ is nontrivial on $F(Y)$ because the final output is algebraic over $F(Y)$ and divisible by $q$. In the zero-length case use $Y-1$ directly. Hence $Y$ has algebraic residue at $q$. If $Y$ were multiplicatively independent of $t$ modulo $F^\times$, this and the residue relation on $t$ would violate the two-slot bound of Section 4 for $(Y,t)$. Thus $Y^d=c_0 t^v$ for some positive integer $d$, $c_0\in F^\times$ and $0\ne v\in\mathbb Z^s$. The primitive direction of $v$ gives a monomial in $t$ with algebraic residue. Section 4 proves (2) also in this case.

For (6), a countersequence would give a prime $q$ with positive normalized log on a suitable filter and maximizing integer exponents $m,n$. The sparse pair $(l^m,r^n)$ is independent modulo $F^\times$ by its disjoint supports and the lower bounds on $m,n$. The indicated congruence contradicts (3), which follows from the relation ideal just proved. $\square$


## 6. A radical bound for additive congruences

Write $Q^+(n)=\max_{\ell^e\parallel n}\ell^e$ for the largest exact prime power dividing $n>1$, and $Q^+(1)=1$.

**Corollary 5.** Assume (F). Fix $0<c<C<\infty$ and $\epsilon>0$. There exist $\delta>0$ and $N_0$ such that the following holds for every odd $N>N_0$ with at most one prime of odd exponent. Let $U,V,W$ be pairwise coprime nonzero signed integers with absolute values at most $N^C$ and at least two of them of absolute value at least $N^c$. Then
$$
 \boxed{\displaystyle
 \log D+\log\operatorname{rad}|UVW|<\delta\log N
 \quad\Longrightarrow\quad
 Q^+\big(\gcd(N,|U+V+W|)\big)<N^\epsilon.}                    \tag{7}
$$
The sum is also nonzero under the hypothesis. For example (6) remains true with $P^+$ replaced by $Q^+$. The power counted is the shared power. If $q^a\parallel N$ but the sum has only one copy, only $q$ is counted.

**Proof.** If the uniform assertion fails, take counterexamples with $N\to\infty$ and the left side of the hypothesis divided by $L$ tending to zero. Relabel so $|U|,|V|\ge N^c$. Put $x=|U/W|$, $y=|V/W|$. These are sparse, and multiplicatively independent modulo $F^\times$. Indeed any fixed integer power product with first exponent nonzero has log height at least $\log|U|$ by the primes of $U$, and similarly for $V$. Their algebraic independence under (F) implies $S=U+V+W\ne0$ along the filter.

At a prime of positive normalized log, $W$ is a unit by sparsity. Theorem 4 applied to $S/W=1\pm x\pm y$ rules out any such common prime. To control the multiplicities at all other primes, we claim
$$
                    \log\frac{|S|}{\operatorname{rad}|S|}=o(L).            \tag{8}
$$
Use the baseline logarithmic frame of $x,y$ except at the prime divisors of $S$. At these replace one slot by $S/W$. The two possible absolute determinant factors are the local absolute values of $U/S$ and $V/S$. Since $U,V$ are coprime, we can choose a unit numerator at every such place. This gains exactly $\log|S|$ in total. The baseline and the denominators outside $S$ cost at most $\log\operatorname{rad}|UVW|=o(L)$, and the primes of $S$ cost at most $\log\operatorname{rad}|S|$. This proves (8) by (F).

Writing $G=\gcd(N,|S|)$ we have
$$
   \log Q^+(G)\le \log P^+(G)+\log(G/\operatorname{rad}G)
        \le\log P^+(G)+\log(|S|/\operatorname{rad}|S|)=o(L).
$$
This contradicts the choice of sequence. $\square$

There is a further conclusion about the **whole** common divisor when $\log D+\log\operatorname{rad}|UVW|=o(L)$. Order the prime powers of $N$ by decreasing $a_i\log p_i$. Pad by ones as necessary. On any filter we have
$$
      \lim\frac{\log G}{L}\ \le\
      \lim_{k\to\infty}\lim\frac{1}{L}\sum_{i>k}\log p_i
      \ \le\ \frac12.                                             \tag{9}
$$
Indeed the first $k$ common prime powers contribute $o(L)$ for fixed $k$, and all repetitions cost $o(L)$ by (8). In the tail each exponent is at least two except possibly one whose prime log is at most $L/(k+1)$. In particular the full common divisor has negligible log size if a bounded number of prime powers captures all but an arbitrarily small fraction of the log size, as in [Rays, Section 7](Rays.md#7-what-this-implies-for-a-concentrated-sequence). Without such control (9) leaves room for many small distinct common prime divisors.

## 7. Removing balance from the dimension argument

There is a second proof of the arithmetic dimension assertion. It applies even to a strongly connected set of large labels with $\inf_i\lambda_i=0$, **without any of the equations in (1)**. Keep the fixed exponents at individual positions and the restriction on odd exponents. Under (F), detection at one label still implies the conclusions of Theorems 1 and 2.

Indeed Section 3 through the construction of the $P_i$ and (4) uses only strong connectivity. On rational exponent vectors put
$$
   \mathcal N(v)=\lim\frac1H\sum_\ell
       \left|\sum_j v_j\,v_\ell(t_j)\right|\log\ell .
$$
This is subadditive, homogeneous for nonnegative rational scalars, symmetric and finite. It is positive for every nonzero rational vector by independence modulo $F^\times$ after clearing denominators. Every exponent $v$ of $P_i$ satisfies
$$
                          \mathcal N(v)\le\lambda_i.                 \tag{10}
$$
Indeed the evaluated term has negligible log denominator, so its normalized log absolute value is $\mathcal N(v)$ by its power equation. Projection onto the term is a polynomial in the Euler derivatives with rational coefficients by interpolation on the finitely many rational exponents. Thus [Local, Section 2, (2)](Local.md) at infinity gives (10).

If some $P_i$ has dimension at least two, expose an **edge** of its polytope with positive maximum using a functional $w$. Take an edge on a facet missing the origin and perturb the exposing functional on that facet if needed. A zero maximum anywhere would imply a zero maximum at every successor by (4) and the nonnegative maxima of all the factors. Hence all maxima are positive. Along any finite path from $i$ to $j$ the leading form $L_j$ divides a positive power of $L_i$ on clearing denominators, by (5). A return gives the reverse divisibility up to powers.

Let $d$ be the difference of the endpoints of the initial edge, and write $L_i$ up to a monomial as an ordinary polynomial in the primitive character along $d$ at one fixed denominator level. It has nonzero constant and some maximum root multiplicity $M$. On any further common level this remains the maximum multiplicity, by the power substitution on nonzero roots. The reverse divisibilities imply that $L_j$ has exactly the same distinct irreducible factors as $L_i$ up to units at a common level for the two paths. These factors are linear in the primitive character there, since that character can be made a coordinate. Their multiplicities in $L_j$ are at least one. Thus the difference of its edge endpoints, oriented along $d$, is $r d$ for a positive rational $r\ge1/M$. By (10),
$$
                         2\lambda_j\ge\mathcal N(d)/M>0.
$$
This contradicts the infimum condition. Every label therefore has dimension one. Divisibility along an edge forces the same direction at its endpoints by the Minkowski sum rule, and positivity of $\rho$ fixes the orientation. The maximal $\rho$-weight in each support equals $\lambda_i$ by (10) and the triangle inequality at infinity applied to the sum. This gives rational pairwise ratios and completes the alternative proof.

## 8. Checks and scope

The [finite checks](source/Faces-source/verify.mjs) test the choice of determinant at 75,861 prime incidences from 42,309 signed triples, including 20,224 triples with a repeated prime in the sum. They also test 720 power substitutions at a nonzero root and enumerate 4,096 integer vectors on a synthetic balanced graph. These tests check local calculations. They cannot verify (F), the limiting arguments, or the hypotheses about prime divisibilities. This proof draft has not been formally verified or peer reviewed.

The obstruction would contradict an unbounded odd perfect sequence if each member had a sufficiently large prime power dividing a sum as in (7) with negligible input radical. No such representation is proved. A sequence with all individual prime powers of negligible log size automatically evades this test. Even for a large prime, no relation on a fixed sparse tuple need exist. A finite exceptional integer would also require a separate argument.
