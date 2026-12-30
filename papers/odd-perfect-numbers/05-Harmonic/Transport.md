# Two Galois actions on a divisor sum and the cost of matching them

**Jacob Sussman** · AI-assisted proof draft for review

A divisor sum has two natural descriptions, as a product of integers and as a sum of divisors. The resulting sets of roots of unity have the same cardinality and very different Galois actions. We quantify the difference using equivariant linear maps, invariant probability distributions and tensor products. A coincidence of certain fixed-point counts would force a cut in the prime graph with just one possible odd prime receiving factors across it in one direction.

For odd $N>1$ put
$$
 a_p=v_p(N),\quad n_p=a_p+1,\quad S_a(x)=1+x+\cdots+x^a,\quad
 S_p=S_{a_p}(p),\quad T=\sigma(N)=\prod_{p\mid N}S_p.
$$
Let $M=\operatorname{lcm}_{p\mid N} S_p$, $k=\omega(N)$, $L=\log N$ and $T/N=U/V$ in lowest terms. Define
$$
 X=\prod_{p\mid N}\mu_{S_p},\qquad
 Z=\coprod_{d\mid N}\mu_d,\qquad
 Y=\mu_T .
$$
The sets all have size $T$. Use the natural power action on roots of unity by $\Gamma=(\mathbb Z/\operatorname{lcm}(N,T))^\times$, equivalent to using the full absolute Galois action by cyclotomic surjectivity. For finite $\Gamma$-sets $A,B$ let $R(A,B)$ denote the largest rank of an intertwiner of their permutation modules in characteristic zero. Write
$$
 D=\log(T/M),\qquad g=\gcd(N,M),\qquad
 C=\log(T/g),\qquad \Delta=\log(N/g).
$$

**Main results.**

* For odd perfect $N$, $R(Z,Y)\ge 3T/4$, whereas $\log(T/R(X,Z))=(1+o(1))D$ and $\log(T/R(X,Y))=(1+o(1))D$. Here $D\ge(1/5-o(1))k\log k$ by [Overlap](Overlap.md). In particular the large comparison to $Y$ exists on the divisor side.
* For odd perfect $N$, the least conditional entropy of a uniform point of $Z$ given a uniform point of $X$, among invariant joint distributions, is $D+O(\log(2k))$ in nats. For $X,Y$ we give the exact minimum. For $Z,Y$ the cost is only $O(\log(2k))$.
* For **all odd harmonic numbers** and, more generally, whenever $\log U=o(L)$, a nonzero finite-dimensional representation $W$ of $\Gamma$ satisfying
$$
                  W\otimes\mathbb C[X]\simeq W\otimes\mathbb C[Z]   \tag{1}
$$
must have dimension at least $N^{1-o(1)}$. The regular representation gives an upper bound $N^{1+o(1)}$. Section 4 gives an explicit divisibility condition.
* For odd perfect $N$, any nonidentity element of prime power order with equal fixed-point counts on $X$ and $Z$ forces the cut described in Section 5.

All asymptotics concern sequences with $N\to\infty$. For odd perfect numbers $k\to\infty$ by [Nielsen's bound](https://mathdept.byu.edu/~pace/upper_bound_web.pdf). The results above are unconditional. Section 6 adds a separate conditional consequence. They do not assume a Langlands correspondence, a Vojta inequality or $abc$. These results restrict proposed comparisons of the actions. They do not show that perfection forces such a comparison.

## 1. The high rank on the divisor side

Suppose $T=2N$. Since $N$ is odd, $Y$ is two copies of $\mu_N$. At exact order $d\mid N$ the set $Z$ has $\tau(N/d)$ copies of the primitive orbit, whereas $Y$ has two. Distinct orders dividing $N$ give distinct stabilizers, since all primes of $N$ are odd. Thus the maximum size of equivariantly bijective invariant subsets is
$$
                 2N-\varphi(N)\ge 3T/4 .
$$
Indeed only the primitive level $N$ lacks a second copy, and $\varphi(N)/N\le N/\sigma(N)=1/2$ by the geometric series. This gives the stated linear rank lower bound.

In fact, if $\varphi^*(c)$ denotes the number of primitive Dirichlet characters of conductor $c$, then
$$
            R(Z,Y)=2N-\varphi^*(N)-\sum_{p\mid N}\varphi^*(N/p).  \tag{2}
$$
Over $\mathbb C$, a character of conductor $c\mid N$ occurs once at every primitive orbit of order divisible by $c$. In $Y$ its multiplicity is $2\tau(N/c)$ and in $Z$ it is
$$
       \sum_{c\mid d\mid N}\tau(N/d)
       =\prod_{p\mid N}\binom{a_p-v_p(c)+2}{2}.
$$
The difference in favor of $Y$ is positive exactly when $N/c$ equals one or a prime, and is then one. Summing gives (2). The maximum rank is unchanged by scalar extension from any characteristic zero field. The space of intertwiners is defined by linear equations, and any minor nonzero at some point over an extension is a nonzero polynomial on this space, hence nonzero somewhere over the infinite base field.

## 2. The cost of passing from the product to the divisor action

Here $N$ can be any odd integer greater than one. Let $K$ be the kernel of the reduction of $\Gamma$ to units modulo $M$. This group fixes all of $X$. In the decomposition
$$
                      Z\simeq \prod_{p\mid N}\coprod_{i=0}^{a_p}\mu_{p^i}
$$
the factors are independent by the Chinese remainder theorem. Put $e_p=v_p(g)$ and $t_p=a_p-e_p$. The image of $K$ in units modulo $p^{a_p}$ is the full kernel of reduction modulo $p^{e_p}$, using all units when $e_p=0$. These images can be chosen independently.

There is a common copy of $\mu_g$ in $X$ and $Z$. For $X$, choose one maximizing factor for each prime of $g$ and take its subgroup of the required order there. For $Z$ use the divisor $g$. At the other extreme, the image of any intertwiner lands in the $K$-invariants. In a local summand $\mu_{p^i}$ there are $p^i$ orbits if $i\le e_p$. For $i>e_p$ there are $p^{e_p}+(i-e_p)\varphi(p^{e_p})$ orbits by counting exact orders as in [Fibre, Section 2](Fibre.md), including $\varphi(1)=1$. Thus
$$
 g\le R(X,Z)\le\dim\mathbb C[Z]^K
 =\prod_{p\mid N}
 \left(S_{e_p}(p)+t_p p^{e_p}+\tfrac12 t_p(t_p+1)\varphi(p^{e_p})\right).
 \tag{3}
$$
Each factor is at most $p^{e_p}(1-1/p)^{-1}(1+t_p)^2$. Since $\sum t_p\le\Delta/\log 3$, concavity gives
$$
       0\le C-\log(T/R(X,Z))
           \le O(\log(2k))+2k\log(1+\Delta/(k\log3)).           \tag{4}
$$
The first error follows even by summing $1/(p-1)$ over the first $k$ odd primes. For odd perfect numbers $M\mid T$ and $g=M/2$, so $C=D+\log2$ and $\Delta=D$. Thus (4) and [Overlap, Theorem 1](Overlap.md) prove the stated asymptotic. The same reference gives the assertion for $R(X,Y)$.

There is a useful extension for arbitrary odd $N$ with all but $o(k)$ exponents even, as $k\to\infty$. By [Overlap, Theorem 2](Overlap.md) we have $\Delta\ge(1/7-o(1))k\log k$, so again the error in (4) is $o(\Delta)$.

## 3. Allowing random choices

For sets of equal size define $h(A,B)$ to be the minimum of $\mathcal H(b\mid a)$ over $\Gamma$-invariant couplings of the two uniform laws. This minimum exists by compactness, and is symmetric since the marginal entropies are equal. It satisfies the triangle inequality by coupling the endpoints independently conditional on the middle point and using the entropy chain rule. For every such coupling,
$$
             \mathcal H(b\mid a)\ge
             \mathbb E\log|\Gamma b|-\mathbb E\log|\Gamma a| .   \tag{5}
$$
Indeed, conditional on $a$, the law is constant along orbits of its stabilizer. The orbit containing $b$ has size at least $|\Gamma b|/|\Gamma a|$ by the subgroup index bound.

### Exact minimum for a product of cyclic groups

Write $m_{pq}=v_q(S_p)$, $A_q=v_q(T)=\sum_p m_{pq}$, $b_q=\max_p m_{pq}$, for each prime $q\mid T$. For any $N$ here,
$$
 h(X,Y)=\sum_{q\mid T}\log q\sum_{j=1}^{A_q-1}
              \left(q^{\sum_p\min(m_{pq},j)-A_q}-q^{j-A_q}\right).  \tag{6}
$$
In fact (5) is sharp for this pair. Work at one prime with $A=A_q$. A point of exact order $q^i$ has orbit size $\varphi(q^i)$ on either side, with stabilizer the units congruent to one modulo $q^i$. On the target there is a single orbit at each level $i=0,\ldots,A$. Fill these orbits in ascending order with entire source orbits, matching the total sizes. At stage $i$, the source has $q^{\sum_p\min(m_{pq},i)}\ge q^i$ points of order at most $q^i$. At most $q^{i-1}$ of those were used earlier for $i\ge1$. Thus there is enough capacity using only orders at most $q^i$. The orbit sizes form a divisibility chain, so repeatedly taking the largest available size up to this level fills the target exactly. Indeed the unfilled amount remains a multiple of each subsequent smaller size.

For every source orbit assigned to a given target orbit, the latter maps equivariantly onto the former by the stabilizer inclusion. Given a source point, choose uniformly from its fibre for this map. Each source orbit supplies its own size divided by the target orbit size in total relative weight to every target point. Summing gives the uniform law, and the conditional entropy is the difference of the log orbit sizes averaged over this assignment. Take products over primes to obtain equality in (5). Telescoping the increments of $\log\varphi(q^i)$ gives (6), since the two identity probabilities agree and the increments after the first one are $\log q$.

In particular the local difference between $(A_q-b_q)\log q$ and the corresponding term of (6) is between zero and $\log q/(q-1)$. Indeed the first $b_q$ terms indexed by $0\le j<b_q$ of $q^{\sum_p\min(m_{pq},j)-A_q}$ form a subset of the distinct powers $q^{-1},\ldots,q^{-A_q}$, with subsequent terms equal to one. When $N$ is odd perfect,
$$
                   D-O(\log(2k))\le h(X,Y)\le D.                 \tag{7}
$$
Here $\sum_{q\mid 2N}\log q/(q-1)\ll\log(2k)$. For $q\le 2k$ this follows by dyadic summation of $\sum_{q\le x}\log q=O(x)$, itself obtained from $\prod_{m<q\le2m}q\mid\binom{2m}m$. The at most $k+1$ larger primes satisfy the same bound in total by monotonicity.

### Transport to the divisor set

For $T=2N$, start from a uniform point of $Z$, with divisor tag $d$ and root $\xi\in\mu_d$. Lift it uniformly through the power map $\mu_N\to\mu_d$ with exponent $N/d$, then choose an independent uniform sign for $Y\simeq\mu_N\times\mu_2$. This is an invariant coupling with uniform second marginal, of conditional entropy
$$
          \log 2+\sum_{d\mid N}\frac{d}{T}\log(N/d)
          \le\log2+\sum_{p\mid N}\frac{\log p}{p-1}=O(\log(2k)).
$$
At a given prime the lost exponent has weights proportional to $p^{-j}$ for $0\le j\le a_p$, with mean at most $1/(p-1)$. Together with (7) and the triangle inequality this proves $h(X,Z)=D+O(\log(2k))$.

The same lower bounds hold when the coupling is produced by a sequence of intermediate invariant random transitions, in the sense that their total conditional entropy must be at least the endpoint bound. This follows from the chain rule regardless of how the intermediate sets are chosen, provided the endpoint law is invariant and uniform on each side.

## 4. Tensoring both representations with the same auxiliary representation

We prove the bound for (1). Restrict $\Gamma$ to the following subgroup $H$. At primes outside $N$ take the identity. At each $r\mid N$ use the full group of units modulo $r^{\max(a_r,A_r)}$ if $A_r=a_r$, calling this case balanced. At other $r\mid N$ use only units congruent to one modulo $r$. Here $A_r=v_r(T)$ and $b_r=\max_p m_{pr}$ are allowed to be zero. The product decomposition of $H$ is independent over primes. For odd $r$ the units are a direct product of a cyclic group of order $r-1$ and the principal units, those congruent to one modulo $r$.

Write $H_q$ for a Sylow $q$-subgroup of $H$. It is the product $U_q'\times P_q$, where $U_q'$ is the $q$-part of the groups of order $r-1$ at balanced primes $r\ne q$, and $P_q$ consists of the principal units at $q$ when $q\mid N$, trivial otherwise. Thus $P_q$ is cyclic of order $q^{\max(a_q,A_q)-1}$ for $q\mid N$. We use $U_q'$ only for this subgroup, distinct from the numerator $U$.

### 4.1. What an equality of fixed-point counts requires

Let $\gamma\in H_q$ be nonidentity. Write $\mathcal R$ for the balanced primes $r\ne q$ where it acts nontrivially, so $q\mid r-1$. At each such prime the fraction of points fixed in the $r$-primary part of $X$ is $r^{-a_r}$, since the unit is nonidentity modulo $r$. The fraction in the $r$-factor of $Z$ is $n_r/S_r$. Their ratio, divisor side over product side, is
$$
                        n_r/I_r>1,\qquad I_r=S_r/r^{a_r}.
$$
Consequently the fixed-point counts cannot agree unless $q\mid N$ and the component at $q$ is nonidentity.

In that case $q$ is odd. Put $a=a_q$, $t=v_q(\gamma_q-1)$, using any representative of this component, and
$$
        f=\sum_p \min(t,m_{pq}),\qquad
        B=\sum_{i=0}^a q^{\min(i,t)} .
$$
Here $1\le t<\max(a,A_q)$. The fractions fixed at $q$ are $q^{f-A_q}$ in $X$ and $B/S_q$ in $Z$. Therefore equality of the global fixed-point counts means
$$
    q^{A_q-f}B\prod_{r\in\mathcal R}n_r r^{a_r}
               = S_q\prod_{r\in\mathcal R}S_r .                   \tag{8}
$$

Take $q$-adic valuations. Both $B$ and $S_q$ are one modulo $q$. Since $q\mid r-1$ and $q$ is odd, lifting the exponent gives $v_q(S_r)=v_q(n_r)$. It follows that $f=A_q$, that is, $t\ge b_q$. Thus a coincidence of characters forces the entire $q$-part of $X$ to be fixed. The remaining equality is
$$
                \frac{S_q}{B}=\prod_{r\in\mathcal R}\frac{n_r}{I_r}. \tag{9}
$$

If $j=\max(0,a-t)>0$ then $B=S_t(q)+j q^t$, and
$$
          \frac{q^j}{j+1}\le\frac{S_q}{B}
                     \le\prod_{\substack{r\mid N\\q\mid r-1}}n_r.
$$
The left inequality follows from $q^j S_t(q)\le S_q$ and $B\le (j+1)S_t(q)$. Since $j+1\le2^j$ and $q\ge3$, any such coincidence has
$$
 j\log q\le c_0\sum_{\substack{r\mid N\\q\mid r-1}}\log n_r,\qquad
                         c_0=(1-\log2/\log3)^{-1}.                \tag{10}
$$
This also holds for $j=0$.

### 4.2. The dimension bound

For $q\mid N$ let $J_q$ be the maximum of $j$ in the coincidences just described, or zero if there are none. If (1) holds then $\chi_W$ vanishes wherever the two permutation characters differ. On $H_q$ its support is therefore contained in $U_q'\times P_q'$ where $P_q'$ is the subgroup of $P_q$ of order
$$
                         q^{(A_q-a_q)_++J_q}.
$$
Indeed a nonidentity principal unit of depth $t$ has order $q^{\max(a_q,A_q)-t}$ by lifting the exponent. In the case $q\nmid N$ the character vanishes off the identity on $H_q$.

For $q\mid N$, any two characters of $H_q$ with the same restriction to $U_q'\times P_q'$ have equal multiplicities in $W$, by the character inner product. These characters come in groups of size $[P_q:P_q']$. It follows that the restriction of $W$ to $U_q'$ is $V_0^{\oplus [P_q:P_q']}$ for a representation $V_0$. The character of $V_0$ is zero off the identity of $U_q'$ by Section 4.1, so $|U_q'|\mid\dim V_0$ by taking the inner product with the trivial character. The same divisibility by $|U_q'|$ holds for $q\nmid N$. Multiplying these prime power divisors proves
$$
  \boxed{\quad
  \left(\prod_{\substack{r\mid N\\A_r=a_r}}(r-1)\right)
  \left(\prod_{q\mid N}q^{a_q-1-J_q}\right)\ \bigg|\ \dim W .
  \quad}                                                       \tag{11}
$$

The omitted factors $r-1$ at unbalanced primes have product at most $UV$. Using (10) gives
$$
       \log\dim W\ge \log\varphi(N)-\log(UV)
                      -c_0\sum_{r\mid N}\omega(r-1)\log n_r.     \tag{12}
$$
The last sum is $o(L)$ uniformly as $N\to\infty$. Indeed $\omega(r-1)/\log r\to0$ since the product of $m$ distinct primes is at least $m!$. Also $\log(a+1)/a\to0$ for growing $a$. Both ratios are bounded, so their product is arbitrarily small outside a finite set of pairs $(r,a)$, whose total contribution is bounded. Weight by $a_r\log r$ and sum. The same reasoning gives $\log\tau(N)=o(L)$ and $\log\varphi(N)=L-o(L)$.

If $\log U=o(L)$ then $\log V\le\log U$, so (12) proves the claimed lower bound. This includes harmonic numbers since $U\mid\tau(N)$. Conversely $\mathbb C[\Gamma]$ satisfies (1) since its character vanishes away from the identity, and $|\Gamma|\le\operatorname{lcm}(N,T)=NU$. This proves the upper bound. The lower bound also applies to exact isomorphisms after taking the same positive tensor power of each permutation module in (1), because their character values are nonnegative and taking a positive power preserves exactly the same equalities.

## 5. An arithmetic cut forced by a character coincidence

Let $N$ be odd perfect. Then $H=\Gamma$ because the component at 2 is trivial and all odd primes of $N$ are balanced. Suppose a nonidentity element of prime power order gives equal fixed-point counts. By Section 4 it belongs to $H_q$ for an odd prime $q\mid N$ and
$$
 a=a_q,\quad 1\le b_q\le t<a,\quad j=a-t>0,\qquad B=S_t(q)+j q^t .
$$
Define
$$
       F=\prod_{r\in\mathcal R} r^{a_r},\qquad
       A=\tau(F)=\prod_{r\in\mathcal R} n_r,\qquad
       C_0=N/(q^a F),\qquad v=v_q(A),\qquad w=a-v .
$$
Here $\mathcal R$ is nonempty by (9) and every $r\in\mathcal R$ is one modulo $q$. Equation (8) and perfection give
$$
       \sigma(q^a F)=ABF,\qquad AB\,\sigma(C_0)=2q^a C_0.         \tag{13}
$$
In particular $AB\le2q^a$. Since $B>(j+1)q^t$, we have $A<q^j$, so
$$
     v<j,\qquad w>t\ge b_q,\qquad
     \sigma(C_0)/C_0=\frac{2q^w}{(A/q^v)B}.                     \tag{14}
$$
The denominator displayed here is prime to $q$. Every odd prime of $\sigma(C_0)$ outside $C_0$ is therefore $q$, and exactly $w$ copies of $q$ arrive from its rows. In particular $C_0>1$. At least two distinct rows of $C_0$ supply $q$, since no row anywhere supplies more than $b_q$. The odd exterior valuation matrix for $C_0$ has rank exactly one. Also
$$
            B\mid 2C_0,\qquad \log C_0\ge w\log q-\log 2
$$
where the lower bound follows from $\sigma(C_0)\ge q^w$ and $\sigma(C_0)<2C_0$. Indeed $(A/q^v)B\mid2C_0$ by (14).

This links the character problem to [Escape, Theorem 10](Escape.pdf) and [RankOne](RankOne.md). The cut alone does not verify their further hypotheses. In particular some sources in $C_0$ may have no predecessor in $C_0$, the number of vertices is unrestricted, and the Euler prime can be on either side.

## 6. A conditional exclusion for a bounded number of primes on the sending side

In this section only, assume the rational [frame inequality (F) of Jets, Section 2](Jets.md#2-the-exact-height-input). We have not independently checked the source proof of that hypothesis.

**Proposition.** Under (F), for odd perfect numbers with a character coincidence as in Section 5, $\omega(C_0)\to\infty$ as $N\to\infty$. No bounds on exponents or on the primitive exterior direction, and no internal predecessor assumptions, are required here.

### 6.1. Bounding the sending side

We first show, under (F), that if $\omega(C_0)\le b$ then
$$
                             \log C_0\ll_b\log q .               \tag{15}
$$
For $C_0$ with only even exponents this follows directly from [Jets, Lemma 4](Jets.md). We give the argument allowing the Euler prime $E$ in $C_0$ because its divisor sum may have a real root as a polynomial.

Suppose (15) fails, and take a sequence with $H_0=\log C_0\to\infty$ and $\log q=o(H_0)$. Fix the number of labels and pass to limits of $\log p/H_0$ and $a_p\log p/H_0$ for all of them. Use the sequence field, small field of elements of height $o(H_0)$, and notion of sparse elements of [Jets, Sections 2–4](Jets.md). A sparse element has logarithmic radical of the union of numerator and denominator supports $o(H_0)$. Call a base large if $\log p/H_0$ has positive limit, so its exponent can be fixed on a subsequence. All row factors except those at large bases are supported on the bounded list of other bases, 2 and $q$, and hence are sparse.

If there is no large base, take a row with $a_p\log p$ comparable to $H_0$. Both $p^{a_p+1}$ and $p^{a_p+1}-1=(p-1)S_p$ are sparse, contradicting [Jets, Lemma 3](Jets.md). If all large bases are ordinary, apply [Jets, Lemma 4](Jets.md) to them with the other factors absorbed in the exterior integers, again impossible. The column inequalities needed there follow from perfection. Thus $E$ is large.

We justify that $E$ receives no copy from a large base. Otherwise apply the construction of [Jets, Section 4 through equation (5)](Jets.md) to the large bases. That construction up to the Laurent polynomial identity uses only the following conditions, which we spell out to locate the role of parity.

* All retained exponents and internal multiplicities $M_{il}$ are fixed, external integers $T_i$ are positive and sparse, and $\sum_i M_{il}\le a_l$. Every nonempty subset has an unfilled column internally, since otherwise its product of prime powers would divide its own divisor sum, although its abundancy tends to one from above.
* Thus $Q=\operatorname{diag}(a_i)-M$ has a nonnegative inverse, by the substochastic matrix argument there. The limiting vector of log sizes $\lambda$ is strictly positive, and $Q\lambda$ is nonnegative and nonzero. The logarithmic Jacobian tends to $Q$. The expansion at infinity, differentiation and denominator bound in Jets apply equally to $S_a$ of odd degree because its leading term and normalized Jacobian at infinity are unchanged.

Consequently there are real Laurent polynomials in a rational power of $s$, denoted $Z_i(s)$, with $Z_i(1)>0$, positive constants $T_i$ and real exponents $u_i$ of strictly positive sum such that for $s>0$
$$
                 S_{a_i}(Z_i(s))=T_i s^{u_i}\prod_l Z_l(s)^{M_{il}} .
$$
The predecessor of $E$ must be ordinary since $E\nmid S_E$. Its left side has no real zero. Hence $Z_E(s)$ never vanishes and stays positive. The Euler row now has a positive left side too. For each ordinary row and $0\le m_i=\sum_l M_{li}\le a_i$, the ratio $S_{a_i}(x)/|x|^{m_i}$ has a positive lower bound where defined, counting a zeroth power as one. For the Euler row this holds on the positive half-line. No coordinate with $m_i>0$ vanishes. Multiplying the identities in absolute value and dividing by the coordinate powers contradicts $\sum u_i>0$ as $s\downarrow0$.

With no large predecessor of $E$, any remaining large ordinary bases have only sparse factors outside their own set. Applying Jets, Lemma 4 to those bases excludes them all. Thus $E$ alone is large. Its output $S_E$ is sparse. If its fixed odd exponent $a_E$ exceeds one then $E+1$ and $S_E/(E+1)$ are sparse and multiplicatively independent modulo the small field. Indeed they are evaluations of nonconstant coprime polynomials at the transcendental element $E$ over that field. They are algebraically dependent, contradicting Jets, Lemma 3. Hence $a_E=1$.

If an ordinary row $p$ has $a_p\log p$ comparable with $H_0$, it must supply $E$, or once again $p^{a_p+1}$ and its predecessor would both be sparse. It can supply just one copy. Write
$$
          Y_0=p^{a_p+1},\qquad Y_0-1=R_0 E,\qquad R_0=(p-1)S_p/E\ge2 .
$$
The three elements $Y_0,R_0,E+1$ are sparse. By Jets, Lemma 3 a multiplicative basis of the group they generate modulo the small field is algebraically independent. The quotient has no torsion because height scales under powers. Thus $Y_0-1=R_0(E+1)-R_0$ is an identity of Laurent polynomials in that basis, with each of $Y_0,R_0,E+1$ a single monomial including its coefficient. On each side the two monomials are distinct since $Y_0$ and $E+1$ have positive limiting relative log size. Their signs must match because all three quantities are positive and the basis can be chosen positive. The negative terms give $R_0=1$, impossible.

We are left with $a_E=1$ and $\log E=H_0+o(H_0)$. By (14) the prime $q$ receives $w$ copies from $C_0$. The rows other than $E$ have total log output $o(H_0)$. Furthermore $E+1$ has no factor $E$, so all its factors other than $q$ contribute only $o(H_0)$ by column capacity and the single factor 2. Put $b'=v_q(E+1)$. We obtain
$$
       b'\log q=H_0+o(H_0),\qquad w\log q=H_0+o(H_0),\qquad b'\le t .
$$
As $t<w$ and $A<q^j$, we have $\log(A/q^v)<(w-t)\log q=o(H_0)$. All copies of $E$ arrive from $q^a F$ since the other rows of $C_0$ have negligible size. Equation (13) forces $E\mid AB$, and hence $E\mid B$. Put $B=E R_1$. By $B\mid2C_0$, $\log R_1=o(H_0)$. But $B=S_t(q)+j q^t$ gives $(q-1)B\equiv-1\bmod q^{b'}$, while $E\equiv-1\bmod q^{b'}$. Therefore
$$
                         (q-1)R_1\equiv1\bmod q^{b'} .
$$
The left side is at least two and has log size $o(H_0)$, whereas $b'\log q\sim H_0$. This contradiction proves (15).

### 6.2. Returning to perfection

By (14) and (15), $w=O_b(1)$ and $t<w$. Also $j q^t\le B\le 2C_0$, so $j\le q^{O_b(1)}$. Since $2^{|\mathcal R|}\le A<q^j$, it follows that $|\mathcal R|\le q^{O_b(1)}$. If $q$ stays bounded on a subsequence then so does $k$ there, contrary to Nielsen's bound. Thus $q\to\infty$.

All $r\in\mathcal R$ have $r-1$ distinct positive multiples of $q$, whence
$$
       0\le\log\frac{\sigma(F)}{F}
           \le\sum_{r\in\mathcal R}\frac1{r-1}
           \le \frac{1+\log|\mathcal R|}{q}
           \longrightarrow0 .
$$
Also $I_q\to1$. This forces $\sigma(C_0)/C_0\to2$ from below, impossible for these bounded lists of primes. Indeed, along a subsequence each base is fixed or tends to infinity. The latter bases contribute limiting ratio one. Among fixed bases each exponent can be taken fixed or tending to infinity. If at least one tends to infinity it contributes $p/(p-1)$ with negative 2-adic valuation. The product of fixed components has abundancy of 2-adic valuation at most one by perfection. Thus the rational limit cannot be two. Otherwise the fixed components alone have abundancy two, contradicting strict deficiency of $C_0$. This proves the proposition. $\square$

## 7. Scope

Equation (2) gives an actual map of large rank. Equations (3)–(7) explain why composing it with the product action cannot recover that rank. Equations (11)–(12) concern exact isomorphisms after tensoring, a stronger requirement than the existence of a map. Section 6 uses an additional hypothesis and still permits an unbounded set of primes on the sending side. Even a proof that no nonidentity prime power element gives a character coincidence would not by itself contradict perfection.

This draft has not been formally verified or peer reviewed. No claim of priority is intended.

## Reproduction

Run [the Python checks](source/Transport-source/verify.py) with Python 3.10 or later, with assertions enabled. On 10,000 odd integers from 3 through 20001 the script compares (2) for the two-copy target with the character multiplicity count, and checks the orbit formula in (3). It verifies the greedy filling and (6) on 2,305 prime-power patterns. It also tests 6,724 nonidentity patterns of valuations of the acting unit minus one, including 627 fixed-count matches, using the restricted subgroup of Section 4. The inputs are general odd integers. A match need not come from perfection, and none of these checks proves an asymptotic result or tests the truth of (F).
