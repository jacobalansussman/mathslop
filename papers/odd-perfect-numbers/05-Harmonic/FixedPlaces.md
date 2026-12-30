# How much of an odd perfect number can lie at fixed primes?

**Jacob Sussman** · AI-assisted proof draft for review

For a finite set $F$ of odd primes put $[n]_F=\prod_{q\in F}q^{v_q(n)}$. Let $N$ run through any hypothetical sequence of odd perfect numbers tending to infinity. Write $H=\log N$ and $W=\log[N]_F$.

**Theorem.** For every **fixed** finite $F$,
$$
 \boxed{\limsup W/H\le 2/(4+\sqrt3).}
$$
For a singleton the bound improves to $8/23$. Both conclusions hold also for the stationary probability $\pi(F)$ in the [supplier walk](../17-Stationarity/README.md) provided $v_q(N)\to\infty$ for each $q\in F$. The height conclusions have no such provision.

In particular, in any pointwise limit of the probability weights $v_q(N)\log q/H$ the sum over **all** primes is at most $2/(4+\sqrt3)$. Indeed every finite partial sum has this bound. At least $1-2/(4+\sqrt3)$ of the weight must escape every fixed cutoff. This leaves open both the possibility of an isolated odd perfect number and that of a family with moving prime divisors. There is no effective uniformity in $F$. For single primes such as 3 and 5 the [quarter bound](QuarterGap.md) is stronger.

The argument uses two classical theorems. It requires no conjectural height bound or recent preprint. We make no claim of priority.

## 1. Fixed places and ordinary sources

Write $G_n(x)=1+x+\cdots+x^{n-1}$, $a_x=v_x(N)$, $h_x=a_x\log x$ and $s_x=G_{a_x+1}(x)$ for each prime $x\mid N$. The equalities
$$
 \sum_x v_q(s_x)=a_q,\qquad \sum_x \log[s_x]_F=W
$$
follow from $\prod_x s_x=2N$ for odd $q$. Exactly one prime $E$ has odd exponent, since $\sigma(N)$ contains exactly one factor of 2. All other sources are called ordinary.

We use [Schlickewei's $p$-adic Subspace Theorem, as stated in Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf), with as many independent algebraic linear forms at each place as coordinates. For primitive integer vectors with log norm $O(H)$, an excess of the aggregate finite-place saving over the archimedean cost by $\epsilon H$ places the vectors in finitely many proper rational subspaces. Saving means the sum of $-\log |L|_q$ with $|q|_q=1/q$, and cost means the sum of $\log |L|_\infty$. For a fixed nonzero form, its rational zeros already lie in a proper rational subspace. The dimension, forms, and places must be fixed before taking the sequence limit. All our vectors contain 1.

For any $\epsilon>0$,
$$
 \log[G_n(x)]_F\le (1+\epsilon)\log x+\log n+O_{F,\epsilon}(1) . \tag{1}
$$
For $q\mid G_n(x)$ in $F$, the order $r$ of $x$ modulo $q$ divides $n$ and $q-1$. Lifting the exponent gives
$v_q(G_n(x))\le v_q(x^r-1)+v_q(n)$.
The first term is $v_q(x-\zeta_q)$ for the unique $r$th root of unity lifting $x\bmod q$. There are only finitely many choices of places and roots. Apply the theorem to $(x,1)$ with the coordinate forms at infinity and $(x-\zeta_q,1)$ at the selected places. Each exceptional line accounts for at most one $x$. This proves (1).

Thus for $x\notin F$ of exponent at least two, the output $\log[s_x]_F$ is at most $h_x/2+o(h_x)$ uniformly as $h_x\to\infty$. For $x\in F$ it is $O_F(\log(2+a_x))$. The errors sum to $o(H)$ by cutting first at a fixed large height, since there are only finitely many pairs of bounded height.

If $E$ has exponent greater than one or $h_E=o(H)$, we obtain $2W\le H-W+o(H)$. Throughout we pass to subsequences on which the normalized heights, outputs and individual fixed-place contributions used have limits. This suffices by taking a subsequence realizing a limsup first.

## 2. Two consecutive sources

It remains to handle $a_E=1$ with $\log E$ comparable to $H$. Then $E$ eventually lies outside $F$ and has a unique supplier $p$ with even exponent $b$. Put
$$
 G_{b+1}(p)=mE,\qquad T=E+1.
$$
For the rest of the height proof lowercase variables denote **limits of logs divided by $H$**. In particular
$$
 (w,y,z,t,d,c,e)=\lim\frac1H
  (W,h_p,\log E,\log p,\log m,\log[m]_F,\log[T]_F).
$$
We have $d=y-z$ since $1\le G_{b+1}(p)/p^b<2$. Also $0\le c\le\min(t,d)$ by (1), $0\le e\le z$ and $c+e\le w$.

* If $p\notin F$, isolating both sources yields
$$
 3w\le 1+A,\qquad A=2c+2e-y-z=2c-d-2(z-e).                  \tag{2}
$$
* If $p\in F$, its own output into $F$ has negligible height. We have
$$
 3w\le 1+B,\qquad B=2e-z.                                  \tag{3}
$$

We will show $A\le w/8$ and $B\le (1-\sqrt3/2)w$, with $B\le w/8$ for a singleton. The second case allows $b$ to grow without bound.

## 3. A common set of monomials

Choose a positive rational $K$, and let $n$ tend to infinity through multiples of its denominator **after** taking the sequence limit. Use the exponents
$$
 {\cal D}_n=\{(i,j):0\le i\le n,\quad 0\le j\le i+Kn\}.
$$
This set is closed under lowering $j$ and under lowering $i,j$ together. Dividing the sums of $i,j,\min(i,j)$ respectively by $n^3$ gives limits
$$
 I=\frac13+\frac K2,\qquad J=\frac16+\frac K2+\frac{K^2}2,\qquad
 L=I-\frac16.                                               \tag{4}
$$
These are the integrals over $0\le u\le1,\,0\le v\le u+K$. In particular
$$
 \frac JI=\frac{1+3K+3K^2}{2+3K},\qquad
 \frac LI=1-\frac1{2+3K}.
$$

Here is why savings from two different bases can be combined at one place. Work over the algebraic numbers with the chosen local embedding. On the finite-dimensional space of functions used as coordinates, take two decreasing filtrations by divisibility by powers of $U$ and $V$ in a Laurent polynomial ring, with $U,V$ relatively prime. There is a basis respecting both filtrations. Indeed, for the first flag $A_i$ choose bases of $A_i/A_{i+1}$ respecting the nested images of $A_i\cap B_j$ for the second flag, and lift from the appropriate intersections. The lifts span every intersection by descending induction on $i$. The sum of the first orders in this basis is $\sum_{i\ge1}\dim A_i$, at least the sum exhibited by any other basis, and likewise for the second orders. Each member divisible by $U^a$ and $V^r$ is divisible by their product. In our rings only $E$ is inverted. It is a unit at every fixed place eventually. Fixed coefficients and denominators therefore cost at most $O_n(1)$ in the finite-place estimates. When only one saving is needed, just that filtration suffices.

## 4. Supplier outside the fixed set

Assume $A>0$. Then $c>d/2$, so $t>0$ and $d>0$. Since $h_p/\log p=b$ is bounded, pass to a constant even $b$. At each place with $c_q=\lim v_q(m)\log q/H>0$, pass to a $q$-adic limit $\alpha_q$ of $p$ by compactness. It is a root of $G_{b+1}$, hence a nonidentity odd-order root of unity, irrational over $\mathbb Q$. The root is simple, so
$$
              v_q(p-\alpha_q)=v_q(m)+O(1)
$$
by factoring $G_{b+1}$ and using that $E$ is a unit.

### 4.1. Excluding polynomial relations

We first prove that no fixed nonzero polynomial in $(m,p)$ vanishes on an infinite subsequence. Otherwise pass to one irreducible rational factor giving a relation $R(m,p)=0$. Its degree $D$ in $p$ is positive because $m\to\infty$. Since $R$ is not divisible by $m$, the polynomial $R(0,P)$ is nonzero. At each of the above places $R(0,\alpha_q)=0$. The order $\nu$ of $R$ in the two variables at $(0,\alpha_q)$ is at most the multiplicity in $R(0,P)$, at most $D/2$ by irrationality and conjugacy.

Use the $r=(M+1)D$ coordinates
$$
                 m^i p^j,\quad 0\le i\le M,\quad 0\le j<D .
$$
At $q$, require a linear combination to vanish to total order $h$ modulo $R$ at $(0,\alpha_q)$. This means that after subtracting a polynomial multiple of $R$, every term in $m,p-\alpha_q$ has degree at least $h$. It costs at most $\nu h$ linear conditions. Indeed the vector space of terms of degree below $h$ has dimension $h(h+1)/2$. Multiples of $R$ there have dimension $(h-\nu)_+((h-\nu)_++1)/2$, because multiplication by its first nonzero homogeneous part is injective on homogeneous polynomials. The difference is at most $\nu h$. Each imposed order saves at least $c_q$ per unit in normalized logs, since $R$ evaluates to zero.

Choose a basis adapted to these nested conditions for $1\le h\le 2M+1$. The average normalized saving at $q$ is at least
$$
       \frac{c_q}{r}\sum_{h=1}^{2M+1}(r-Dh/2)=(M+1/2)c_q.
$$
The average cost at infinity is $Md/2+(D-1)t/2$. Sum over these places. Since $c>d/2$, for sufficiently large fixed $M$ the Subspace Theorem forces a new rational polynomial relation of degree less than $D$ in $p$ on an infinite subsequence. It is coprime to $R$ over $\mathbb Q(m)$, so clearing denominators in a Bézout identity forces a nonzero polynomial in $m$ alone to vanish there. This is impossible.

### 4.2. Exploiting both sources

Use the coordinates
$$
         m^i E^j p^\ell,\qquad (i,j)\in{\cal D}_n,\quad 0\le\ell<b .
$$
They are independent as functions on $G_{b+1}(p)=mE$ by monic division in $p$. The coordinate ring embeds in the Laurent ring in $p,E,E^{-1}$ by substituting $m=G_{b+1}(p)/E$, since the equation is primitive and linear in $m$. Similarly one can eliminate $E$ after inverting $m$. Thus any nontrivial rational linear relation on an infinite subsequence would contradict Section 4.1.

At each $q$ with $c_q>0$, on each diagonal $i-j$ put $h=\min(i,j)$. In the factorization
$$
       m^{i-h}E^{j-h}G_{b+1}(p)^h p^\ell
$$
replace the last two factors by $(p-\alpha_q)^{bh+\ell}$. This is a basis change by monicity and consecutive degrees on that diagonal. Since $m$ itself is divisible by $p-\alpha_q$ in the Laurent ring, the order gained is at least $i+(b-1)h+\ell$. Independently, replacing $E^j$ by $T^j$ is a basis change gaining order $j$ at $T=0$. Section 3 combines both with $U=p-\alpha_q,V=T$. Summing the finite savings and comparing with the cost $id+jz+\ell t$, then using (4), gives
$$
       d-c+(J/I)(z-e)\ \ge\ (b-1)(L/I)c .                    \tag{5}
$$
A strict failure would already violate the Subspace Theorem at sufficiently large fixed $n$.

Take $K=7/4$, so $J/I=247/116$, $L/I=25/29$. Put $s=z-e\ge0$. Equations (2) and (5) give
$$
 A\le(1-(b-1)25/29)c+(15/116)s\le 4(c+s)/29.
$$
Also $A\le e-s$ since $2c\le2t\le y$. Consequently $33A\le4(c+e)\le4w$, which is stronger than required. For $b\ge4$ the first inequality actually contradicts $A>0$, since $2s<2c-d\le c$.

## 5. Supplier inside the fixed set

Take $p$ constant and suppose $B>0$. Write
$$
 X=p^{b+1},\qquad D=(X-1)/E=(p-1)m,\qquad
 k=\lim v_p(T)\log p/H,\qquad u=e-k .
$$
The limiting log heights of $X,D$ are $y,y-z$ respectively. We have $y>0$ and $w\ge y+u$ by the demands at $p$ and at $F\setminus\{p\}$. Also $k\le y/2$. Indeed $K_0=v_p(T)\le b+1$ eventually since $T\le X$. Then $D\equiv1\bmod p^{K_0}$ and $D$ is an even positive integer, so $D\ge p^{K_0}$, while $E\ge p^{K_0}-1$.

### 5.1. Why a curve cannot contain the sequence

Suppose a nonzero polynomial in $D,E$ vanishes along an infinite subsequence. Take a geometrically irreducible curve containing infinitely many of the rational points. It is defined over $\mathbb Q$, since distinct conjugate components intersect in only finitely many points. Adjoin the coordinate $1/X$ where $X=1+DE$. We still have infinitely many points integral over $\mathbb Z[1/p]$.

By [Siegel's theorem as recalled by Alvanos, Bilu and Poulakis, Section 1](https://arxiv.org/abs/0907.2097), the smooth projective model has genus zero and at most two geometric points at infinity, counted as places where some affine coordinate has a pole. The nonconstant function $X$ and its inverse force one zero and one pole of $X$, exhausting the two points. Each is rational by uniqueness. A rational parameter $v$ putting them at $0,\infty$ gives $X=Cv^l$ for $C\in\mathbb Q^\times$ and $l\ge1$. Both $E,D$ are Laurent polynomials in $v$ since they have no other poles. Discard the finitely many singular points so the rational points lift to rational parameters.

Pass to $b+1=lj+r$, $0\le r<l$ fixed. Then $(v/p^j)^l=p^r/C$, so we can take $v/p^j$ constant on an infinite subsequence. Consequently $E=P(p^j),D=Q(p^j)$ with rational Laurent polynomials satisfying
$$
                         P(V)Q(V)=p^rV^l-1.
$$
Neither has negative powers, as these would give negative $p$-adic valuations at large $j$.

If $u>0$, some $q\ne p$ in $F$ gives positive normalized order on $P(p^j)+1$. Apply the Subspace Theorem to $1,p^j,\ldots,p^{hj}$, where $h=\deg P\ge1$. Use coordinate forms at infinity and $p$, which cancel exactly in the product. At $q$ replace the highest coordinate by $P(p^j)+1$. The gain would force a fixed nonzero polynomial to vanish at infinitely many $p^j$, impossible.

The remaining case has $k>0$ since $B>0$. Then $P(0)=-1$, $Q(0)=1$. The reversed polynomials, with one sign changed, are monic rational factors of $V^l-p^r$. Hence $P,Q$ are integral by Gauss's lemma. The polynomial $P$ is negative at zero and positive at arbitrarily large $p^j$, so it has the positive root $p^{-r/l}$. For $g=\gcd(l,r)$ this has primitive minimal polynomial $p^{r/g}V^{l/g}-1$. Indeed a monic rational factor of $V^{l/g}-p^{r/g}$ of degree $a$ has integral constant term of absolute value $p^{ra/l}$, forcing $l/g\mid a$. This covers $r=0$ as well. The primitive polynomial divides $P$ over $\mathbb Z$ by Gauss's lemma. Its value at the odd integer $p^j$ is even, contradicting odd $E$.

### 5.2. A rectangle of powers

For a real $a\ge1$, use the coordinates
$$
                 D^i E^j,\qquad 0\le i\le n,\quad 0\le j\le m_0=\lfloor an\rfloor .
$$
Section 5.1 excludes any exceptional linear relation on an infinite subsequence. At $q\in F\setminus\{p\}$, use $D^i T^j$, saving $u\sum j$ in aggregate. At $p$ the two small quantities are $X,T$ when $k>0$. Expand
$$
           D^i E^j=(-1)^j(1-X)^i(1-T)^{j-i}.
$$
The coefficient column of $X^rT^s$ has entries $\binom ir\binom{j-i}s$ up to row and column signs. Order these columns by nondecreasing weight $ry+sk$, breaking ties arbitrarily. Select the first independent columns successively. They span the full space since the displayed substitution is birational and hence the expansions are independent. Gaussian elimination gives independent linear forms on the coordinates whose first terms have the pivot weights. Thus their aggregate saving is at least the sum of those weights. Only finitely many columns are needed at each fixed $n$. The series tails cause no loss in the normalized limit because the binomial coefficients are integral, $r\le n$, and $v_p(T)\log p/H$ is eventually at least $k/2$.

Let $m_r$ count pivot columns at $r$. On any diagonal $j-i=h$ of length $n_h$, the columns with $r\le R$ span dimension at most $\min(R+1,n_h)$ by polynomial degree in $i$. Consequently
$$
 \sum_{r=0}^R m_r\le\sum_{r=0}^R N_r,\qquad
 N_r=\#\{h:n_h>r\}=n+m_0+1-2r,\quad 0\le r\le n.
$$
Equality holds for $R=n$, since there are no nonzero columns beyond $n$. For each $r$ the chosen $s$ are distinct nonnegative integers. The sum of their weights over all pivots is at least
$$
 \sum_{r=0}^n \left(ry\,m_r+\frac{k}2m_r(m_r-1)\right)
 \ \ge\ \sum_{r=0}^n \left(ry\,N_r+\frac{k}2N_r(N_r-1)\right).       \tag{6}
$$
For the second inequality use convexity at $N_r$. The tangent slopes $ry+k(N_r-1/2)$ are nondecreasing since $2k\le y$, so the linearized difference is nonnegative by summation by parts.

If $k=0$, use the right side of (6) directly. Along each diagonal replace $(DE)^r$ by $X^r$, retaining the common power of $D$ or $E$. This triangular change gives the required $ry$ savings.

Divide by $n^3$ and let $n\to\infty$ after the sequence limit. The right side of (6) divided by $n^3$ tends to
$$
 \int_0^1\left(ry(1+a-2r)+\tfrac{k}2(1+a-2r)^2\right)\,dr
       =\frac{(3a-1)y+(3a^2+1)k}6 .
$$
The cost at infinity less the other finite savings tends on the same scale to $a(y-z)/2+a^2(z-u)/2$. The Subspace Theorem therefore gives
$$
                   (3a^2+1)e\le y+3a(a-1)z+u .
$$
Take $a=1+2/\sqrt3$. Then $6a(a-1)=3a^2+1$ and
$$
        B=2e-z\le (1-\sqrt3/2)(y+u)\le (1-\sqrt3/2)w.             \tag{7}
$$

### 5.3. A triangle for one prime

If $u=0$ then $k=e>0$. For $\epsilon>0$ put $A_1=y-z+\epsilon$, $A_2=z+\epsilon$. Use $D^iT^j$ with $A_1 i+A_2j\le M$, $i,j\ge0$. The number of terms is $R=M^2/(2A_1A_2)+O(M)$ and their mean cost is at most $2M/3+O(1)$. At $p$ use the expansion in Section 5.2, now for $D^iT^j=(1-X)^i(1-T)^{-i}T^j$. The sum of pivot weights is at least the sum of the first $R$ weights $ry+sk$ for all nonnegative $r,s$. By the same triangle count their mean is
$$
                \frac23\sqrt{2Ryk}+O(1).
$$
For these counts one can cover the triangle by unit squares at its lattice points. The boundary strip has area $O(M)$ and contributes $O(M^2)$ to the first moment. The Subspace Theorem and Section 5.1 give $yk\le A_1A_2$ on letting $M$ grow. Letting $\epsilon$ decrease to zero yields
$$
          B\le z-2z^2/y\le y/8\le w/8.                              \tag{8}
$$

Writing $\rho=1-\sqrt3/2>1/8$, (2), (3), (7), (8) and Section 4 give $(3-\rho)w\le1$, and $(3-1/8)w\le1$ for a singleton. This proves both height bounds. $\square$

## 6. The supplier walk

Here assume $a_q\to\infty$ for each $q\in F$. Write
$$
 P_{ij}=\frac{v_i(s_j)}{a_i},\qquad r_j=\pi_j/h_j .
$$
The walk moves from a prime to the source of a uniformly selected copy of that prime. We use [the cut estimate in Fermat, Section 4, equation (6)](../17-Stationarity/Fermat.md). The chain is irreducible, $r_E=\min r_j\le1/H$, and
$$
 \left|\sum_{i\in F}\pi_iP_{ij}-r_j\log[s_j]_F\right|\le r_j\log2 .
$$
Thus each large source outside $F$ of exponent at least two takes at most $(1/2+o(1))\pi_j$ of flow from $F$, uniformly by (1). Sources inside $F$ take $o(1)$ in total because their output into $F$ is $o(h_j)$ and their heights diverge. For any fixed height cutoff there are only boundedly many copies supplied by sources below it, so their flow from $F$ is $o(1)$ by the assumption on the exponents. This justifies summing the bounds, first taking the sequence limit and then growing the cutoff.

Pass to a subsequence on which $\pi(F)\to v$ and $Hr_E\to\lambda\in[0,1]$. We have $\lambda w\le v$. If $a_E>1$ or $h_E=o(H)$, the same accounting as in Section 1 gives $3v\le1$, using $\pi_E\le h_E/H$ in the latter case. Otherwise $P_{Ep}=1$. The cut estimate with recipient set $\{E\}$ and source $p$ gives
$$
       0\le (r_p-r_E)\log E\le r_p\log2 .
$$
It follows that $Hr_p\to\lambda$. When $p\notin F$, the two isolated flows tend to $\lambda(c+e)$ in total and their sources carry limiting probability $\lambda(y+z)$. Thus $3v\le1+\lambda A$. When $p\in F$, only $E$ is isolated outside the set, giving $3v\le1+\lambda B$. Now use $\lambda w\le v$ with the same inequalities as for height. This proves the stationary assertions. $\square$

## 7. Scope and checks

The two uses of fixed places are essential. Equation (1) keeps a fixed list of roots of unity, and Sections 4 and 5 keep a fixed collection of local linear forms at any one dimension. Allowing $F$ to grow with $N$ changes both. The pointwise limit may even be identically zero, so this argument gives no global contradiction and no upper bound on $N$.

The [exact checks](source/FixedPlaces-source/verify.py) exercise the monomial counts, changes of basis, interpolation ranks, and inequalities in finite dimensions. They do not verify the asymptotic theorem or establish nonexistence.
