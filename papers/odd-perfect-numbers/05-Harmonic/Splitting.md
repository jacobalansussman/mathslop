# Integral rings for iterated factorizations and a three-generation bound

**Jacob Sussman** · AI-assisted proof draft for review

We assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) throughout. The [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is an input whose proof we have not audited.

The question is how many times a prime can be counted in successive divisor sums. We give a ring description that survives any fixed finite number of proper factorizations. It gives a conditional bound of $1/17$ on the fraction of $\log N$ in a fixed finite collection of prime powers under the coverage assumptions of Sections 2 and 7. We also give a weighted estimate without a coverage requirement.

## 1. A ring under successive factorizations

Use the field $\Omega$ of rational sequences of logarithmic height $O(H)$ modulo a nonprincipal ultrafilter, where $H\to\infty$. Write $F$ for the subfield of height $o(H)$ and $\mathcal I$ for the ring of elements of log denominator $o(H)$. All estimates are along the filter. The field $F$ is relatively algebraically closed in $\Omega$ by the rational root bound. Call a positive integer large if its logarithm is comparable to $H$. The word prime by itself refers to a rational prime, possibly varying. A prime element of a ring will be identified as such.

Start with
$$
  Y=r^n,\quad Z=Y-1,\quad r\text{ prime},\quad
  \log Y\asymp H,\quad \operatorname{lpf}(n)\to\infty ,
$$
where $\operatorname{lpf}$ denotes least prime factor. Put $u_b=r^{\lfloor n/b\rfloor}$ for each fixed positive integer $b$. Start the ring and the list of distinguished elements at
$$
                 A=\bigcup_b F[u_b],\qquad \{Z\}.
$$
The union is directed by divisibility. We call distinguished elements marks. The operations allowed are as follows.

* A mark may be multiplied by an element of $F^\times$ provided the resulting value is a positive integer.
* Split a mark $f=xy$ into two large positive integers. Adjoin $x,y$ to the ring and replace the mark by $x,y$. Retain all other marks. At this step one may also mark any fixed finite list of $\Phi_d(x)$ and $\Phi_e(y)$ for distinct orders on each side greater than one. Here $\Phi_d$ is the cyclotomic polynomial.

**Theorem 1.** Assume (F). At every stage of any fixed finite construction the following assertions hold.

1. Each split introduces one independent variable. With $A$ denoting the ring just before the split, the new ring is
$$
                   A[X,T]/(XT-f),\qquad X\mapsto x,\quad T\mapsto y .
 \tag{1}
$$
2. The units are $F^\times$, and
$$
  A=\{z\in\mathcal I:z\text{ is algebraic over }\operatorname{Frac} A\}.
 \tag{2}
$$
3. The marks are pairwise nonassociate prime elements. Each mark $g$ is large and satisfies
$$
 \log(g/\operatorname{rad} g)=o(H),\qquad
 \sum_{\ell\mid g,\ v_\ell(h)\ne0}\log\ell=o(H)
       \quad(h\in A\setminus gA).
 \tag{3}
$$
In particular a large prime dividing $g$ can divide a regular function $h$ only if $g$ divides $h$ **in the ring**. This is the distinction between a numerical congruence and a divisibility identity that we will use.

## 2. Consequence for odd perfect and harmonic numbers

Take a sequence of odd perfect numbers $N\to\infty$, or odd harmonic numbers with $\tau(N)\equiv2\bmod4$. Write $a_p=v_p(N)$, $S_a(t)=1+t+\cdots+t^a$, $H=\log N$. Assume the unique prime $E$ with odd exponent satisfies $\log E=o(H)$. The uniqueness follows from $\tau(N)\equiv2\bmod4$ in the harmonic case and from $v_2(\sigma(N))=1$ in the perfect case. Its exponent need not be bounded. Choose $r\mid N$ such that
$$
        W=a_r\log r\asymp H,\qquad n=a_r+1,\qquad
        \operatorname{lpf}(n)\to\infty .
$$

Select a fixed finite nonempty list of distinct large primes $p_i$ dividing $S_{a_r}(r)$. Write
$$
 P=\sum_i\log p_i,\qquad b_i=a_{p_i},\qquad B=\sum_i b_i\log p_i .
$$
At each $i$ with $b_i=2$ select any fixed finite list of distinct large primes $q$ dividing $G_i=p_i^2+p_i+1$. These lists can be empty. Put
$$
                   Q=\sum_q\log q,\qquad C=\sum_q a_q\log q .
$$
The exponents on these lists are bounded and can be fixed on the filter. All the selected primes divide $N$, and the lists have no repetitions between them, as proved below.

**Theorem 2.** Assume (F). Then
$$
               \boxed{H\ \ge\ 3W+5B-4P+3C-2Q-o(H).}
 \tag{4}
$$
For the numerical bounds it suffices that
$$
   P=W+o(H),\qquad Q=2\sum_{i:\,b_i=2}\log p_i+o(H).
 \tag{5}
$$
Indeed $C\ge2Q$. Each square row contributes at least $6+8=14$ times $\log p_i$ to $5B-4P+3C-2Q$ in aggregate under (5). Each other row contributes at least $16$ times $\log p_i$. Thus
$$
          17W+2\sum_{i:\,b_i\ge4}\log p_i\ \le\ H+o(H).
 \tag{6}
$$
In particular $r^{a_r}\le N^{1/17+o(1)}$, improving to $N^{1/19+o(1)}$ when all the selected $b_i$ are at least four. No coverage of the outputs of rows of exponent at least four, or of the $q$ rows, is required. A bounded number of distinct prime divisors in the first output and in each selected square output suffices for (5) after retaining just the large primes.

## 3. Tools for passing to a larger ring

We recall the precise consequences of [Branches, Lemmas 2–4](Branches.md#3-adding-a-divisor) that we need. Use any sufficiently divisible finite level $b$ for the finitely many elements involved. In the auxiliary affine locus start with $u_b,u_b^{-1}$ and then take the indicated pairs of factors. We invert $u_b$ on this locus only. In particular the rings in (1) and (2) do **not** invert $u_b$. The mark being split is regular on the earlier locus. Small coefficients are allowed, using the finite descent and appended small basis in [Jets, Section 2](Jets.md#2-the-exact-height-input).

Suppose $x$ is a transcendental split variable over the earlier field $K_0$ at this finite level. Put $D=x\partial/\partial x$ relative to $K_0$.

* For a set of primes of log radical $o(H)$, or all primes of positive valuation of a fixed nonzero earlier regular function, we have
$$
   \sum_{\ell\text{ in the set}}\!
         \max(0,v_\ell(z)-v_\ell(R(D)z))\log\ell=o(H)
 \tag{7}
$$
for a fixed rational polynomial $R$ whenever both entries are nonzero in the new field. This is [Branches, (4)](Branches.md) iterated, followed by the ultrametric inequality. It allows projection onto any one term of a finite Laurent polynomial in $x$.
* If $z\in\mathcal I$ is algebraic over $K_0(x)$, it is a sum of finitely many nonzero terms $e\in\mathcal I$ satisfying
$$
                    e^m=c x^j,\qquad m\ge1,\ j\in\mathbb Z,
                     \quad c\in\Omega\text{ algebraic over }K_0 .
 \tag{8}
$$
The sum may be empty. Append $z$ as one more coordinate. Its denominator support has log radical $o(H)$, so Lemma 2 there applies. The log volume form pulls back nontrivially by separability and the last variable $x$ is a unit on the generic fiber since $xy=f$. Thus the Laurent expansion and projection of Lemma 4 apply as in [Suppliers, Section 3](Suppliers.md#3-which-roots-can-contribute). Raising each term to the covering degree gives (8).

We also use the following polynomial consequence. Suppose $R(T)\in F[T]$ has positive degree, is squarefree and has $R(0)\ne0$. If $R(x)$ is a positive integer, then
$$
                   \log(R(x)/\operatorname{rad} R(x))=o(H).
 \tag{9}
$$
Indeed use the chart frames on the new locus, and at primes dividing $R(x)$ use the earlier chart frames followed by $R(x)$ when $|xR'(x)/R(x)|_\ell>1$. Relative to the earlier frames the log determinant gains are at least $\log R(x)-o(H)$ in sum. To see this, evaluate a Bézout identity between $R$ and $TR'$ at $x$. The common positive valuations cost at most the log of a common denominator of the coefficients in the identity, which is $o(H)$. The earlier and new chart determinants each have total negative part $o(H)$ and their truncation charges are negligible by [Branches, proof of Lemma 3](Branches.md). Thus (F) gives (9) since the extra charge is at most $\log\operatorname{rad} R(x)$. The same argument applies to $Y$ over $F$ using the sparse frame $Y$.

By (7), projecting $R(x)$ to $R(0)$, the entire valuation weight of $R(x)$ on the primes of an earlier nonzero regular function is $o(H)$. The same holds on sets of negligible log radical. These claims apply also with $y$ in place of $x$.

## 4. Proof of Theorem 1

**Start.** By [Local, Theorem 1](Local.md), every $z\in\mathcal I$ algebraic over $F(Y)$ is a finite sum of terms $e\in\mathcal I$ with $e^m=cY^j$, $c\in F^\times$. We must have $j\ge0$ by the denominator condition at $r$. Since $Y=r^{n\bmod m}u_m^m$, the quotient $e/u_m^j$ is in $F$ by relative algebraic closure. This proves (2) at the start. The units are just $F^\times$ by passing to a common polynomial level.

At level $b$, $Z$ is the polynomial $r^{n\bmod b}U^b-1$ in $U=u_b$. It is irreducible over $F$. Indeed a proper factorization specializes to proper rational factorizations along the filter. In a factor of degree $k$ the product of the roots has $r$-adic valuation $-k(n\bmod b)/b$. Integrality of this valuation forces $b\mid k$ because eventually $\gcd(n,b)=1$. Thus $Z$ is a prime element in the union as well. The first part of (3) for $Z$ follows from (9) for $Y-1$. For the second, at a common level a polynomial not divisible by $Z$ is coprime to it. A Bézout identity and the negligible log denominators exclude all but negligible log radical. Multiplying a mark by a small scalar as allowed in Section 1 preserves all assertions.

**The new variable.** If $x$ were algebraic over $\operatorname{Frac}A$, so would $y$ be. By (2) both would be in $A$, contradicting primeness of $f$ there since neither is a unit. Thus $x$ is transcendental. Reducing by $xy=f$ gives the unique normal form
$$
             h=h_0+\sum_{j>0}h_jx^j+\sum_{j>0}h_{-j}y^j ,
                      \qquad h_i\in A ,
 \tag{10}
$$
with finite sums, by the Laurent embedding $y=f/x$. This proves (1). A unit must be a Laurent monomial over $\operatorname{Frac}A$, and (10) for it and its inverse forces exponent zero since $f$ is a nonunit. So the units remain $F^\times$.

**All algebraic elements with negligible log denominator.** Take $z$ as on the right in (2) for the new ring. Its algebraic equation uses a single finite level. In (8) interchange $x$ and $y$ if necessary to take $j\ge0$, changing the coefficient by a power of $f$. Then
$$
                  h=e^m y^j=c f^j\in A
$$
by the earlier (2). Write $h=f^k h_0$ with $h_0\in A\setminus fA$. Such a largest $k$ exists since each fixed admissible $k$ satisfies $k\log f\le\log|\operatorname{num}h|+o(H)$ by the denominator bound on $h/f^k$.

By (3) for $f$, outside primes of negligible log radical each prime dividing $x$ or $y$ occurs once in $f$ and is a unit place for $h_0$. Both sides have positive log mass of such primes. On the $x$ side $m v_\ell(e)=k$, and on the $y$ side $m v_\ell(e)=k-j$. Thus $m\mid j$ and $k\ge j$, the inequality following from $e\in\mathcal I$ on the $y$ side. Now
$$
                  (e/x^{j/m})^m=f^{k-j}h_0\in A.
$$
The quotient has negligible log denominator and is algebraic over the earlier field, so belongs to $A$. Each $e$ belongs to the new ring and hence so does $z$.

**Primeness.** The quotient by $x$ is $(A/fA)[y]$, and likewise for $y$. For a retained old mark $g$ the quotient has relation $xy=\bar f\ne0$ over $A/gA$ and embeds in a Laurent polynomial ring over its fraction field. For $\Phi_d(x)$ the quotient is $A\otimes_F F(\zeta_d)$ with $x=\zeta_d$, $y=f/\zeta_d$. It is a domain since $F$ is relatively algebraically closed in $\Omega$ in characteristic zero and $\Phi_d$ stays irreducible over $\Omega$ (a proper factor would specialize to rational factors). These tests also show nonassociation. In the cyclotomic quotient the opposite variable $f/\zeta_d$ is nonconstant, and the other orders on the same side are nonzero there. The $x,y$ quotients and the Laurent embedding for retained marks separate the remaining pairs.

**The valuation assertion.** The first part of (3) is inherited for $x,y$, and follows from (9) for new cyclotomic marks. For the second part we may ignore denominator primes of any fixed list of elements of $\mathcal I$.

* If $g$ is a retained mark and $h$ in (10) does not vanish modulo $g$, some coefficient is nonzero modulo $g$. At the primes of $g$ both $x,y$ and this coefficient are units outside negligible log radical, by the old (3) for $g$ applied to $f$ and the coefficient. Use (7) on the primes of $g$ to project $h$ onto this term. Its unit valuations prove the assertion.
* Modulo $x$, some coefficient of the constant or a $y$ term must be nonzero modulo $f$. On the primes of $x$ the coefficient and $y$ are units outside negligible log radical by the old (3) for $f$. Use (7) on the primes of $f$. The argument for $y$ is symmetric.
* For $g=\Phi_d(x)$ clear negative powers of $x$ in (10) to get $x^M h=U(x)$ with $U\in A[T]$. If $h$ is nonzero modulo $g$, the resultant of $U$ and $\Phi_d$ is a nonzero earlier regular function. Outside negligible coefficient primes, a prime dividing $g$ and $h$ must divide that resultant. Section 3 bounds their log radical by $o(H)$. The other side is identical.

This completes the induction. $\square$

## 5. Three generations of outputs

Write $\sigma(N)/N=U/D$ in lowest terms. In the perfect case $U=2,D=1$. In the harmonic case $U\mid\tau(N)$ by integrality of $N\tau(N)/\sigma(N)$, and $D\le U$. Thus $\log U+\log D=o(H)$ by the elementary divisor bound as in [Jets](Jets.md). For every large prime $t$ we have
$$
                        v_t(\sigma(N))=v_t(N).
 \tag{11}
$$
In particular the selected primes belong to $N$ and have bounded even exponents.

Let
$$
             M= Z\prod_i S_{b_i}(p_i)\prod_q S_{a_q}(q).
$$
We claim
$$
             \log\operatorname{rad} M=W+B+C+o(H).
 \tag{12}
$$

First suppose there are at least two selected $p_i$, or one with $Z/p_1$ large. Split $Z$ to isolate all $p_i$. If the leftover is large retain it as one factor. If it has log size $o(H)$ divide it out by the allowed rescaling before splitting. Each split can be made binary. Mark every $\Phi_d(p_i)$ for $d\mid b_i+1$, $d>1$, when $p_i$ is produced. By (3), $Z\prod_i S_{b_i}(p_i)$ loses only $o(H)$ in passing to the radical, since the factors, apart from small scalars, are distinct marks. In particular the selected $q$ are distinct across the lists and from the $p_i$.

For each $G_i$ with selected $q$, repeat this procedure if it gives at least two large factors including any large leftover. Mark every $\Phi_d(q)$ for $d\mid a_q+1$, $d>1$. There is one extra case. If the sole selected $q$ satisfies $q=G_i/m_i$ with $\log m_i=o(H)$, no split occurs. Its output is the polynomial
$$
                   R_i(T)=S_{a_q}((T^2+T+1)/m_i)
$$
evaluated at $p_i$. This polynomial is squarefree. The outer polynomial has simple roots and the only finite critical value of the inner polynomial is $3/(4m_i)$, at which the outer polynomial is positive. The constant term is also nonzero.

Here are details to check that these extra outputs introduce no repeated weight. Among the large factors of $Z$ we can put any chosen $p_i$ last, paired with a different large factor. The presentation is independent of the order, since the intermediate products are already polynomials in the terminal factors. Thus (9) applies to $R_i(p_i)$. Its log gcd with $Z$ is negligible by (7) projecting onto the constant term. The same argument applies to $\Phi_d(p_j)$ or $R_j(p_j)$ from any other factor made earlier. If $p_j$ is the opposite variable of this last split, use the resultant after substituting $p_j=f/p_i$ and clearing powers of $p_i$. The resultant with $R_i$ is a nonzero earlier regular function since $f$ is nonconstant over $F$ and a product of roots of the two polynomials would be algebraic over $F$. Now use Section 3. On the same factor $G_i$ is the only second-generation output and $R_i$ is 1 modulo $T^2+T+1$. Finally any third-generation cyclotomic factors coming from actual splits are introduced later, so (7) for their split variable gives negligible overlap with each extra output. This proves (12) by the size of the outputs. The ring $A$ at the end contains $M$ and every $p_i$ remains a mark.

### A first generation with a single dominant prime

It remains to cover the case when $p=Z/c$ is the only selected prime, with $c$ a positive integer of log size $o(H)$. Rescale the initial mark $Z$ to $p$. The polynomial $S_{a_p}((Y-1)/c)$ is squarefree, has nonzero constant term by positivity and is 1 at $Y=1$. Equation (9) and Bézout therefore give (12) if no $q$ is selected.

Suppose $q$ is selected, so $a_p=2$. First, $r\ne3$. In fact if $3\mid N$, we have the elementary bound
$$
                   a_3\log 3\le\log\tau(N)+\log(E+1)+\log D=o(H).
 \tag{13}
$$
The row at 3 supplies no 3. For $v\equiv1\bmod3$, lifting the exponent gives $v_3(S_{a_v}(v))=v_3(a_v+1)$. For $v\equiv-1\bmod3$ the valuation is zero when $a_v$ is even. In the odd case it is $v_3(v+1)+v_3(a_v+1)$, by applying the same formula to $v^2$. Summation proves (13) using $\sigma(N)/N=U/D$. This excludes 3 as the root by the hypothesis on $W$.

We can now add $G=\Phi_3(p)$ as a prime mark beside $p$ in the initial ring. At level $j$ write $a=n\bmod j$, so $Y=r^a u_j^j$. To prove irreducibility of $\Phi_3((r^a T^j-1)/c)$ over $F$, work at the rational specializations along the filter. For a primitive cube root $\zeta$ and $K=\mathbb Q(\zeta)$ it suffices that
$$
                       T^j-(1+c\zeta)/r^a
$$
be irreducible over $K$, since adjoining a root also gives $\zeta$. At some prime of $K$ above $r$ the numerator is a unit. Otherwise $1+c\zeta$ and $1+c\zeta^2$ would both vanish at the same prime, impossible by subtraction since $r\ne3$. The prime is unramified, so the valuation of the quotient is $-a$, coprime to $j$. Taking the product of the roots in any factor forces its degree to be divisible by $j$. This proves the required irreducibility at every fixed level.

The valuation assertion (3) for $G$ follows from (9) and univariate Bézout. This justifies adding the mark, since Section 4 uses exactly these invariants in its induction. If $G$ splits properly we may therefore continue as before. If $q=G/m$ is the sole selection with small complement, $S_{a_q}(\Phi_3((Y-1)/c)/m)$ is squarefree with nonzero constant term by the same critical value calculation as above. It is coprime to $G$ and $Z$ over $F$ by evaluation at $G=0$ and $Y=1$. Thus (12) also holds in this case. The ordered specialization used below takes $Y=1$ and hence $p=0$.

## 6. Counting the additional inputs

Say that a prime $v\mid N$ supplies $p_i$ if $p_i\mid S_{a_v}(v)$. The root $r$ supplies each $p_i$ exactly once by (12) and $\log(r-1)=o(H)$. All other suppliers of those primes are different from the selected $p_j,q$ by (12). Each such additional supplier $v$ is large. Otherwise its exponent would tend to infinity to supply even one $p_i$. Then $\log(v^{a_v+1})\asymp H$, and [Branches, Theorem 1(2)](Branches.md) for the distinct roots $r,v$ forbids their outputs sharing $p_i$. There are only boundedly many additional suppliers by (11), since the target list and its exponents are bounded. Fix their number and exponents on the filter.

**Algebraic case.** An additional supplier $v$ algebraic over $\operatorname{Frac} A$ would belong to $A$ by (2). Then (3) implies $p_i\mid S_{a_v}(v)$ in $A$ for any target it supplies. Yet the quotient by $p_i$ admits a specialization to an ordered field. Indeed work at any common finite level. In a real closure of $F$ take the positive root of $r^{n\bmod b}u_b^b=1$, put $p_i=0$ and all other terminal factors of $Z$ equal to 1. This satisfies their single product relation, with any rescaling. At each later split assign one variable 1 and the other the value of the product. All these specializations are valid by (1). Since $S_a$ is strictly positive on an ordered field for even $a$, we have a contradiction.

**Transcendental case.** We prove simultaneously that $v\nmid M$ and
$$
               \sum_i v_{p_i}(S_{a_v}(v))\log p_i\le \log v+o(H).
 \tag{14}
$$
The auxiliary affine locus at a common finite level has the nonzero log volume form of [Branches, Section 3](Branches.md). Use its chart frames with the extra independent coordinate $v$, normalizing by the form wedged with $d\log v$. This costs at most $\log v$ in extra charges. At each supplied $p_i$, and also at $v$ if it divides $M$, use the base frames adapted to the zero set of $M$ from [Branches, proof of (4)](Branches.md). At these large primes the base log determinant gains at least the log of the prime, covering the single truncation charge. Indeed on a resolution with normal crossings support of $M=0$ a parameter vanishes in the reduction. Keeping that parameter and shifting the other parameters to units gives this gain since the base form is regular. The exceptional primes have total log radical $o(H)$, so include none of these large primes.

At supplied targets replace the last coordinate by $S_{a_v}(v)$. The determinant gets the further factor $vS'_{a_v}(v)/S_{a_v}(v)$ whose log absolute value there equals $v_{p_i}(S_{a_v}(v))\log p_i$, by the fixed nonzero resultant of $S_{a_v}$ and $TS'_{a_v}$. The integer $v$ itself differs from every supplied target. At all other places the base chart costs and negative parts of log determinants sum to $o(H)$, with at most the extra charge at $v$ if $v\nmid M$. Applying (F) therefore gives the right side of (14) with $\log v$ replaced by $\mathbf 1_{v\nmid M}\log v$. The left side is at least one large log prime. This proves both assertions.

**Total weight.** Except for $r,E$, every prime of $N$ occurs at least twice. The radical in (12) is supported on $N$ up to log weight $o(H)$ by $\log U=o(H)$ and the factor $r-1$. Dropping $r,E$ also costs only $o(H)$. Counting two copies on this radical, restoring the exact exponents of $p_i,q$ and counting $r$ separately gives
$$
 W+2(W+B+C)+(B-2P)+(C-2Q)-o(H).
$$
The additional suppliers are outside this count. Summing (14) and using (11), their log prime powers cost at least $2(B-P)-o(H)$, since they supply exactly $b_i-1$ copies of each $p_i$. Adding gives (4). $\square$

## 7. Several starting powers and incomplete coverage

**Corollary 3.** Under the same assumptions, (4) holds for a fixed finite collection of distinct starting primes $r$, taking **sums** of $W,P,B,Q,C$ over the collection. Empty lists of $p_i$ are allowed. Thus, under (5), the bound in (6) controls the product of the specified prime powers. Coverage to arbitrary accuracy by finite selections suffices. More precisely if, for every $\epsilon>0$, finite selections achieve
$$
          W-P\le\epsilon H,\qquad
          2\sum_{i:\,b_i=2}\log p_i-Q\le\epsilon H
$$
along the filter, then $17W\le H+o(H)$. If only the first condition holds we still have $9W\le H+o(H)$.

**Proof.** For the joint construction start with the union of polynomial rings in the $u_{r,b}=r^{\lfloor n_r/b\rfloor}$ at a common level $b$, where $n_r=a_r+1$. The initial sparse $Y_r$ are multiplicatively independent modulo $F^\times$ by their disjoint supports, hence algebraically independent by [Jets, Lemma 3](Jets.md). The initial (2) follows from [Local, Theorem 1](Local.md) with all these powers. Indeed each exponent in its monomials must be nonnegative by the separate valuations, and division by the corresponding product of powers of $u_{r,b}$ leaves a small scalar as in Section 4.

The initial marks $Z_r$ and the extra univariate marks $G$ in the single dominant case remain prime elements after adjoining the other polynomial variables. To check (3) for such a mark, write $h$ as a polynomial in the other variables with coefficients in the variable of the mark. Some coefficient is nonzero modulo the mark. Project to its monomial by (7) successively in the other sparse variables, putting the variable being used last among the inverted sparse coordinates. The mark is earlier at each such application. Formula (7) for an inverted sparse coordinate follows from the same [Branches, Lemma 3, (4)](Branches.md), which treats both types of steps. The other sparse variables are units away from negligible log radical and the chosen coefficient satisfies the univariate estimate. This proves (3), so the whole induction works jointly.

Equation (12) for the product of all the $M$ follows also by [Branches, Theorem 1(2)](Branches.md), since outputs from distinct roots have negligible pairwise log gcd. With no first selection at a root we use just $Z_r$. The ordered specialization in Section 6 extends to every other root by putting $Y_r=1$ and satisfying its split relations successively. The additional suppliers are large and distinct from every starting prime. Apply (14) to each additional supplier with **all** its targets together and the joint product of the $M$. This counts the cost of a supplier only once, even if it supplies targets belonging to several roots. The count proving (4) now applies to the sums.

Finally (4) with $C\ge2Q$ gives $H\ge3W+14P-4\epsilon H-o(H)$ under the second coverage condition, and $H\ge3W+6P-o(H)$ even with no $q$ selected. Take the filter limit first and then let $\epsilon$ tend to zero. $\square$

## 8. Scope

Theorem 1 allows composite factors with arbitrarily many prime divisors. It does not permit a split in which one factor has negligible log size. Section 5 handles the necessary instances of such steps by separate polynomial arguments. We do not know (5) in general. The weighted inequality permits both a diffuse distribution of output primes and a sequence with no starting power of the required type. Neither odd perfect nonexistence nor the restricted Ore conjecture follows. This conditional draft has not been formally verified or peer reviewed.
