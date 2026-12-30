# A rank bound after removing one prime factor per row

**Jacob Sussman** · AI-assisted proof draft for review

For an odd perfect number $N$ write $k=\omega(N)$, $P$ for the largest prime divisor, $H=\log(2P)$, $a_x=v_x(N)$, $n_x=a_x+1$ and $S_a(X)=1+X+\cdots+X^a$. Exactly one prime $E$ has odd exponent, since the product of the divisor sums has 2-adic valuation one. Call the other primes ordinary.

At each ordinary $x$ optionally designate one prime $y_x$ of $S_{a_x}(x)$, with its entire multiplicity $m_x$. It divides $N$ by perfection. Write
$$
              S_{a_x}(x)=R_x y_x^{m_x},\qquad S_{a_E}(E)=2R_E.
$$
Interpret the designated factor as 1 when absent, and draw $x\to y_x$ when present. Form the matrix $B_{xq}=v_q(R_x)$ with ordinary rows and all prime divisors of $N$ as columns. Let $r$ be its rational rank. Set
$$
          s_x=\omega(R_x),\qquad e_x=\sum_{p\mid N}v_x(R_p).
$$
The first number counts **distinct** residual outputs. The second counts incoming residual **copies**, including from the Euler row.

## 1. Main result

**Theorem.** With an absolute constant $C_0$, uniformly over all choices of designated factors and with no restriction on exponents,
$$
       \boxed{k\le H^{C_0(1+r)}.}                                \tag{1}
$$
Thus $\log k\ll (1+r)\log\log(2P)$. In particular if $r$ stays bounded, even after the free removals, $P\ge \tfrac12\exp(k^c)$ for some fixed $c>0$ depending on the rank bound.

The argument combines two restrictions on the same rows.

* All ordinary rows with $n_x>H^{C_1(1+r)}$ are linearly independent for an absolute $C_1$. This follows from an exact nonvanishing argument and a bound for linear forms in logarithms.
* After setting aside $H^{O(1+r)}$ starts, the other rows have designated arrows with distinct targets and $\gcd(a_x,m_x)=1$. This part uses an integer determinant. We will keep track of the exceptional starts to obtain (1).

These estimates are unconditional. The starting question in [Escape, Theorem 10](Escape.pdf) concerns a group with exterior rank one. Here the matrix covers all ordinary rows, and one arbitrary target per row may be omitted. Bound (1) strengthens the bounded-rank consequence $k=P^{o(1)}$ of [Definable](Definable.md). The lower bound there when $k\ge P^\gamma$ for fixed $\gamma>0$ remains stronger in that regime. The present proof needs neither a conjectural height inequality nor definable point counting.

## 2. Large exponents force independent rows

We use [WeightedRank, Section 1](WeightedRank.md#1-retaining-a-substantial-sum-of-entries). In particular $n_x\le P^{O(1)}$ for every row by lifting the exponent and summation. All multiplicities are then $P^{O(1)}$ too. We may assume $r\le H$ in proving (1), since otherwise $k\le P$ suffices.

Suppose a set of at most $r+1$ ordinary rows is dependent. Take a minimal nonempty dependent subset $I$ and a relation $\sum_{x\in I} c_x B_{x\bullet}=0$, where $B_{xq}=v_q(R_x)$ and all $c_x$ are nonzero integers. We may take
$$
                    \log\max_x |c_x|\ll (r+1)H .
$$
Indeed take signed maximal minors of a submatrix on $|I|-1$ independent columns, using 1 for an empty determinant. Bound each by the factorial times a power of the largest entry and use $r\le k\le P$. Consequently $\prod_{x\in I}R_x^{c_x}=1$.

Consider the linear form
$$
 \Lambda=\sum_{x\in I}c_x\log(1-x^{-n_x})
   =\sum_{x\in I}c_x\big(\log(x-1)+m_x\log y_x-n_x\log x\big),   \tag{2}
$$
omitting the middle term when no factor is designated. Crucially, $\Lambda\ne0$. Otherwise move negative coefficients to the other side and exponentiate. Each nonempty side is a positive rational below 1 with reduced denominator supported on its own set of bases. The sets are disjoint, so equality forces both denominators to be 1, impossible. An empty side would equal 1 and is likewise impossible.

Apply [Bugeaud, Theorem 1.1, (1.2)](https://arxiv.org/pdf/2209.00275#page=2) to the right of (2). There are at most $3(r+1)$ positive rational arguments of logarithmic height at most $H$, with coefficient log sizes $O((r+1)H)$. The field degree is 1 and the constant multiplying the height product and logarithm of the coefficient bound is at most an absolute constant to the power of the number of terms. Hence
$$
       -\log|\Lambda|\le H^{O(r+1)},\qquad
       |\Lambda|\le 2|I|\max_x|c_x|\,3^{-\min_{x\in I}n_x}.
$$
Thus $\min_{x\in I}n_x\le H^{C_1(1+r)}$ with an absolute $C_1$. This proves independence for the claimed large rows, since any dependence would have a minimal one on at most $r+1$ rows. This part works even for $r>H$.

### Reducing to a short list

Let $T$ consist of $E$ and the ordinary labels with $n_x>H^{C_1(1+r)}$. We have $|T|\le r+1$. Restrict the residual matrix to columns outside $T$. A basis of at most $r$ such columns meets every row nonzero on this restriction. Each column $q$ has total at most $a_q$ by perfection. Consequently, apart from at most $rH^{C_1(1+r)}$ ordinary rows, all residual factors are supported on $T$.

For any fixed $q$ only $O(H)$ rows can have $v_q(R_x)>H^3$. Indeed by lifting the exponent and $v_q(n_x)=O(H)$, all such bases satisfy $x^{q-1}=1\bmod q^\ell$ for $\ell=\lfloor H^3/2\rfloor$ and large enough $P$. Taking $\lceil\log_2 q\rceil$ of them would give more than $q-1$ distinct subset products below $q^\ell$, all roots of the equation, contrary to simple lifting. This is the product argument of [WeightedRank, Section 4](WeightedRank.md). Discard these starts over $T$, costing $O((r+1)H)$ rows.

Now each remaining $R_x$ has at most $r+1$ prime factors, all in $T$, each with multiplicity at most $H^3$. There are at most $(1+\lfloor H^3\rfloor)^{r+1}$ possible values. The one-entry estimate [WeightedRank, (4)](WeightedRank.md) gives
$$
               n_x\ll H^3(1+\sum_q B_{xq})\ll H^7
$$
using $r\le H$. Also $m_x\le n_x H/\log 2$ whenever designated. Rows without a designation cost at most one base per $a_x,R_x$ by monotonicity. Discard them too.

Outside $H^{O(1+r)}$ starts we therefore have a designation and, for an absolute $C$,
$$
        a_x,m_x\le H^C,\quad \log R_x\le H^{C+2},\quad
        s_x\le r+1,\quad \#\{R_x\}\le H^{O(1+r)}.                \tag{3}
$$
The cardinality concerns the list of remaining rows.

## 3. Counting solutions with common exponent factors or shared targets

**Lemma.** Let $a,b$ be even positive integers and $m,u,R,T$ positive integers, with $a,b,m,u,\log R,\log T\le H^{C+2}$. The following counts of integers in $[2,P]$ are $H^{O(1)}$ uniformly in the parameters, with constants depending only on the absolute $C$ of (3).

* Pairs $(x,y)$ with $S_a(x)=R y^m$ when $\gcd(a,m)>1$, in particular when $m$ is even.
* Triples $(x,z,y)$ with $x\ne z$ and
$$
             S_a(x)=R y^m,\qquad S_b(z)=T y^u,                   \tag{4}
$$
for arbitrary $m,u$.

We use an integral determinant at infinity as in [Overlap, Section 1.2](Overlap.md). The bound from this expansion alone can be too large. A second expansion on a short real interval will supply the additional bound.

### 3.1. Independence in the collision case

Each polynomial in (4) is irreducible over $\mathbb C$ by Eisenstein in $y$ at a simple root of the geometric sum, so the first cover of the $y$-line is connected of degree $a$. The critical points of $S_a$ are simple and have distinct nonzero values. Indeed the numerator of its derivative is
$$
        a X^{a+1}-(a+1)X^a+1
$$
over denominator $(X-1)^2$. The numerator has derivative $a(a+1)X^{a-1}(X-1)$, and $S'_a(1)\ne0$. At any critical point $v$,
$$
           S_a(v)=(a+1)v^a=\frac{a+1}{a+1-av}.
$$
The value has positive real part by Gauss–Lucas, since every root of $S_a$ lies on the unit circle. In particular the sum of the critical values is nonzero.

Let $C_a$ be the set of these $a-1$ critical values. The finite branch points in the $y$-line are the $m$th roots of $C_a/R$. The power map is unramified over the nonzero critical values, and above zero $S_a$ has simple roots. Thus a loop around each finite branch point acts by a transposition. These loops generate the monodromy, since a loop at infinity is the inverse of their product with suitable paths. A transitive group generated by transpositions is the full symmetric group, by connectivity of the graph of those transpositions.

The rotational stabilizer of this branch set is exactly the $m$th roots of unity. Indeed the sum of its $m$th powers is $m\sum_{w\in C_a}w/R\ne0$. Consequently equality of the two finite branch sets in (4) implies $m=u$, then $a=b$ by cardinality, and finally $R=T$ by the power sum. In this case monotonicity gives $x=z$, which is excluded.

Otherwise a loop around a point belonging to just one branch set gives a transposition in one factor and the identity in the other. The joint monodromy projects onto each full symmetric group. Conjugation therefore gives all transpositions in the affected factor alone, and the other projection is still surjective. The joint group is the full direct product and is transitive on pairs of sheets. Hence the joint extension of $\mathbb C(y)$ has degree $ab$ with basis $x^i z^\ell$, $0\le i<a,\ 0\le\ell<b$.

### 3.2. One determinant for both counts

Write the one or two equations as $S_{a_i}(x_i)=R_i y^{m_i}$ and set
$$
 A=\prod_i a_i,\quad M=\sum_i m_i,\quad
 d=\operatorname{lcm}_i\frac{a_i}{\gcd(a_i,m_i)},\qquad
                        2d\le A .                               \tag{5}
$$
For a single equation the last inequality uses the common factor of the exponents. For the pair it follows from evenness of both $a_i$. The powers $\prod x_i^{v_i}$ with $0\le v_i<a_i$ are a basis over $\mathbb C(y)$ by Section 3.1 or Eisenstein for one equation.

Use the $L=AB$ monomials
$$
          y^j\prod_i x_i^{v_i},\qquad 0\le j<B,\quad 0\le v_i<a_i,
 \qquad B=\left\lceil 2+H(M+1)+\sum_i\log R_i\right\rceil .
$$
All dimensions here are polynomial in $H$. Ignore solutions with any $x_i\le256$. There are only boundedly many since either base fixes $y$ and the other positive base. Put $\rho=1/(4M)$ and split $2\le y\le P$ into intervals $Y\le y\le (1+\delta\rho)Y$ for a sufficiently small absolute $0<\delta<1/2$. There are $O_\delta(HM)$ intervals. On one nonempty interval write
$$
            X_i=(R_iY^{m_i})^{1/a_i},\qquad w=y/Y.
$$
Then $X_i\ge64$ since $x_i^{a_i}\le R_i y^{m_i}$ and $w^{m_i}\le e^{1/4}$.

On the positive branch,
$$
 x_i=X_i w^{m_i/a_i} f_{a_i}(X_i^{-1}w^{-m_i/a_i}),
 \qquad f_a(t)=\left(\sum_{j=0}^a(t/f_a(t))^j\right)^{-1/a}.
$$
Here $f_a(0)=1$. On $|t|\le1/32$, for a candidate value $|f-1|\le1/4$, the sum differs from 1 by at most $1/23$. The root near 1 gives a map into $|f-1|<1/4$. Rouché's theorem on the boundary gives exactly one simple fixed point, hence a holomorphic branch. Also $|f_a(t)^v|\le2$ for $0\le v<a$ by the equation. The coefficients in degree $s$ of each such power are at most $2\cdot32^s$ in modulus. The resulting real branch agrees with the positive solution by monotonicity.

Form the $L$ by $L$ evaluation determinant at any $L$ solutions in the interval. Expand each monomial column using the series just obtained. For a column indexed by $j,(v_i)$ and series indices $s_i\ge0$ define
$$
 t=j+\sum_i m_i v_i/a_i,\qquad
 \mu=\sum_i m_i s_i/a_i,\qquad \gamma=t-\mu .
$$
The column consists of values of $w^\gamma$ multiplied by a constant of modulus at most
$$
           4\left(\prod_i R_i\right)Y^t
                     \prod_i 32^{s_i} X_i^{-s_i}.
$$
With $L_0=\max(0,\log Y-\max_i(a_i/m_i)\log64)$ we have
$$
                  32^{s_i}X_i^{-s_i}
                   \le 2^{-s_i}\exp(-s_i(m_i/a_i)L_0).
$$
Indeed $X_i\ge64$ and $X_i\ge Y^{m_i/a_i}$. For a nonzero determinant term, the $L$ exponents $\gamma_j$ across columns must be distinct, where $j$ now enumerates columns. They lie in $d^{-1}\mathbb Z$ and are at most $B+M$. Hence
$$
           \sum_j\gamma_j\le L(B+M)-L(L-1)/(2d)\le L(M+1).       \tag{6}
$$
Using $t\log Y-\mu L_0=t(\log Y-L_0)+\gamma L_0$, the absolute product of the column constants is bounded by
$$
 2^{-\sum_{j,i}s_{ji}}
 \exp\!\left(L\left[\log 4+\sum_i\log R_i+
 (B+M)\max_i(a_i/m_i)\log64+(M+1)\log Y\right]\right)
 \ \le\ 2^{-\sum_{j,i}s_{ji}}\exp(O(L^2)).
$$
The constant is absolute since $\max_i(a_i/m_i)\le A$, $\log Y\le H$ and $B\ge H(M+1)$.

### 3.3. The second expansion and the zero count

For the remaining determinant of values of $w^{\gamma_j}$, expand at $1$ on the disk $|w-1|\le\rho$, where $|\log w|\le2\rho$. Cauchy's bound in Taylor degree $v$ is $\rho^{-v}\exp(2\rho|\gamma_j|)$. Only distinct Taylor degrees can contribute. Since $|w-1|\le\delta\rho$ at the evaluation points, the absolute determinant is at most
$$
       (L!)^2(1-\delta)^{-L}\delta^{L(L-1)/2}
                    \exp(2\rho\sum_j|\gamma_j|).
$$
One factorial bounds a determinant of normalized column values and one orders the distinct degrees. In increasing order subtract $0,1,\ldots,L-1$ and bound the remaining sum by independent geometric series.

The exponential here costs at most
$$
           \exp(2\rho L(B+M))\prod_{j,i}\exp(s_{ji}/4),
$$
since $2\rho m_i/a_i\le1/4$. The factors involving series indices sum absolutely against the previous $2^{-\sum s_{ji}}$. Combining both expansions, the original integral determinant is at most
$$
                   \delta^{L(L-1)/2}\exp(C_2 L^2)
$$
in absolute value for an absolute $C_2$ independent of $\delta\le1/2$. Fix $\delta<\exp(-4C_2-4)$. Since $L\ge2$ the determinant vanishes.

Thus some nonzero linear combination of the monomials vanishes at all solutions in the interval, also when there are fewer than $L$ solutions. This is a nonzero function by basis independence. Its norm to $\mathbb C(y)$ is a nonzero polynomial since the bases are integral over $\mathbb C[y]$. All conjugates have growth $O(|y|^{B+M})$ at infinity by the monic equations, so the norm has degree at most $A(B+M)$. It vanishes at every solution value of $y$ by the product over the roots, and that value determines the positive bases uniquely. Summing over intervals proves the lemma. $\square$

## 4. Expansion along the selected arrows

Apply the lemma of Section 3 to the lists in (3), first for single equations and then for all pairs of lists. Discard every start with $\gcd(a_x,m_x)>1$ and both starts in each collision. The number discarded including the exceptions to (3) is $H^{O(1+r)}$. This gives the asserted restriction on multiplicities and collisions. Fix the surviving arrows for the following argument.

Mark as stops the Euler prime, all exceptional starts, all targets of originally designated arrows from those exceptional starts and all vertices with no surviving incoming arrow. Their union has size $H^{O(1+r)}$ since the surviving arrows are injective. For every other vertex $x$, its unique incoming arrow has odd multiplicity $m_{\rm in}$ and
$$
                       a_x=m_{\rm in}+e_x,\qquad e_x\ge1.        \tag{7}
$$
Indeed all other copies come from the residual matrix, and $a_x$ is even. Further marks do not alter the incoming arrow used in (7).

For each pair $a,R$ in the surviving list mark all its starts with $x\le3R$. Indeed $x^{a+1}\equiv1\bmod R$, which has at most $(a+1)^{\omega(R)}$ classes by cyclicity at odd prime powers. This includes $R=1$ with one class. At most $4(a+1)^{r+1}$ starts per pair are marked, so the total cost is $H^{O(1+r)}$.

At every unmarked vertex we now have $R_x<x/3$. Combining with (7) gives
$$
 m_x\log y_x=\log S_{a_x}(x)-\log R_x
              >m_{\rm in}\log x+\log 3.                          \tag{8}
$$
Along each run of unmarked starts the outgoing weight is precisely the incoming weight at the next vertex, and all these weights are at most $H^{C+1}$. There is no unmarked cycle and any run has length $O(H^{C+1})$. Reverse counting from each stop costs only this factor by injectivity. Since there are at most $H^{O(1+r)}$ stops, this proves (1). $\square$

## 5. Checks and limits

The [checker](source/OddArrows-source/verify.py) runs with `python3 -B verify.py`. It checks the denominator argument on 9,372 nonzero coefficient lists, including 7,920 of mixed sign, and gives an exact example of the cancellation in (2). It constructs 1,100 distinct normalized branch polynomials, checks (5)–(6) on 305,324 parameter choices including 85,372 cases with $2d=A$, and tests the marking and reverse path argument on 3,840 permutation and deletion patterns. These are finite tests of ingredients. They do not establish the analytic estimates or certify a proof in a formal system.

The restrictions on collisions and multiplicities describe the argument before the final count. The exception allowance can cover every row when (1) holds. The theorem supplies no upper bound on $r$ small enough to contradict (1), and even at rank one it allows $P$ to be extremely large compared with $k$. Finiteness and nonexistence remain open in this work.
