# A growing exponent with a common exterior factor

**Jacob Sussman** · AI-assisted proof draft for review

This note continues the rank-one analysis of [Escape, page 16](Escape.pdf) and [Exit](Exit.md). It uses the rational logarithmic frame inequality **(F)** specified in [Jets, Section 2](Jets.md), drawn from the [frame formulation in constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). All number-theoretic conclusions here are conditional on that inequality. Section 4 is an unconditional polynomial calculation.

## 1. Result

Write $S_a(x)=\sum_{j=0}^a x^j$. Take at most $b$ distinct odd prime labels $p_i$ with even exponents $a_i\ge2$ and
$$
 S_{a_i}(p_i)=R_i P^{c_i}\prod_j p_j^{M_{ij}},\quad
 \sum_i M_{ij}\le a_j,\quad H=\sum_i a_i\log p_i,\quad
 B=\sum_i\log R_i .
 \tag{1}
$$
Here $P\ge2$ is a common integer, coprime to all the labels, the $R_i$ are positive integers and the remaining exponents are nonnegative integers. No primality assumption on $P$ is needed. A nonnegative integral exterior valuation matrix of rank one fits this form with $R_i=1$ by taking the primitive common column direction and collecting the outside prime powers into $P$.

**Theorem 1.** Fix $b$. Along a sequence with $H\to\infty$ and $B=o(H)$, pass to limits of all weight fractions and keep the labels with $a_i\log p_i/H$ tending to a positive number. Suppose a retained label $p$ has exponent $n-1\to\infty$. Then

1. It is the only retained label with unbounded exponent after passing to subsequences on which each exponent is fixed or tends to infinity.
2. The total log weight sent to $p$ by all rows of (1) is $o(H)$, counting also any copies inside the $R_i$.
3. After factors at discarded labels have been absorbed into the remainders, its equation is eventually
$$
                        S_{n-1}(p)=R\,Z,\qquad \log R=o(H),
$$
where $Z$ is **one copy** of either $P$ or a single other retained label. When $P$ is prime this is one prime to the first power.

**Corollary 2.** For any fixed $\eta>0$, if each column satisfies $\sum_i M_{ij}\ge\eta a_j$, then
$$
                      H\ll_{b,\eta}1+B .
 \tag{2}
$$
Indeed in a countersequence neither discarded rows nor discarded columns have total weight comparable to $H$. The second conclusion excludes a growing exponent among retained labels. Every retained column has a retained predecessor since discarded rows have total output of log size $o(H)$. The remaining exponents and internal matrix may be fixed. In each nonempty subset some column is unfilled internally, since these boundedly many growing primes have abundancy strictly between one and two. [Exit, Theorem 1](Exit.md) now gives a contradiction.

For an odd perfect number apply this to any bounded group of ordinary primes. The corollary allows unrestricted exponents when the group supplies a fixed fraction of every member’s copies. A single internal copy at a prime of growing exponent is weaker and the argument does not cover that case in general.

## 2. Polynomial paths from the logarithmic derivatives

We prove Theorem 1 by excluding any sequence of failures and can take further subsequences. Absorbing discarded columns costs $o(H)$ by column capacity. The discarded rows themselves have total log output $o(H)$. Apply [Jets, Lemmas 4–5](Jets.md) to the retained rows. Those proofs use only that $P$ is a positive integer greater than one. In particular $\log P\asymp H$, so the $c_i$ are bounded. There is just one retained growing exponent, indexed by $g$ with label $p$. Denote the remaining retained labels by $z_i$ for $i\in I$. Fix all now bounded exponents and matrix entries. Write $Y=p^n$, $T_i=p^{M_{ig}}$. There is no loop at $p$. The equations become
$$
 \begin{aligned}
 S_{a_i}(z_i)&=R_i T_i P^{c_i}\prod_{j\in I} z_j^{M_{ij}},\\
 Y-1&=(p-1)R_g P^{c_g}\prod_{j\in I} z_j^{M_{gj}} .
 \end{aligned}
 \tag{3}
$$
The $R_i$ here and below include the absorbed factors. All the $z_i$ and $P$ have positive limiting log size divided by $H$.

Use the height field and small subfield $F$ from [Jets, Section 2](Jets.md). The inputs $Y,T_i$ have log radical $o(H)$ since $\log p=o(H)$. Choose representatives $t_j$ of a multiplicative basis modulo $F^\times$ as monomials in these inputs. They are algebraically independent by [Jets, Lemma 3](Jets.md). In this case $\beta_j=\lim(\log t_j)/H$ are rationally independent as well. Every integral monomial in the $t_j$ is supported only at $p$ and its log height is the absolute value of its real logarithm. Thus zero rate implies membership in $F^\times$.

Put $Q=\operatorname{diag}(a_i)_{i\in I}-M_{II}$ and $c=(c_i)_{i\in I}$. The leading exponent matrix for the unknowns $(z_i,P)$ is
$$
                       A=\begin{pmatrix}Q&-c\\ M_{gI}&c_g\end{pmatrix}.
$$
As in [Jets, Lemma 4](Jets.md), $Q$ is invertible with nonnegative inverse. Its block determinant gives $\det A=\det Q\,(c_g+M_{gI}Q^{-1}c)>0$. Indeed by the path argument of Lemma 5 there is a simple path from $g$ to the exterior factor, and any intermediate vertices lie in $I$. With $I$ empty this says just $c_g>0$. The actual logarithmic Jacobian in the unknowns tends to $A$. Thus they are algebraic over $F(t)$.

For clarity we detail how the derivative argument changes for this matrix. Express the entries of the column
$$
                    (\, (R_iT_i)_{i\in I},\ Y/((p-1)R_g)\,)
$$
as $e_l t^{\nu_l}$ with $e_l\in F^\times$. Let $U$ be the unique positive solution of the leading monomial system, given by applying $A^{-1}$ to the real logs of that column and exponentiating. Thus $U_l=u_l t^{v_l}$ with $v=A^{-1}\nu$ and $u_l$ of real log size $o(H)$. The log rates $v_l\cdot\beta$ are positive, because replacing $S_{a_i}$ by its leading term and $Y-1$ by $Y$ makes a vanishing error in the logarithmic equations.

Write the actual unknowns as $U_l f_l$. The first rows give the normalized equations
$$
       \sum_{j=0}^{a_i} U_i^{-j} f_i^{a_i-j}
                     = f_P^{c_i}\prod_{j\in I}f_j^{M_{ij}},
$$
and the last equation is $\prod_{j\in I} f_j^{M_{gj}} f_P^{c_g}=1-Y^{-1}$. At zero inverse inputs and $f=\mathbf1$ the Jacobian is $A$ with consistent choices of signs. Hence the branch is analytic in $U_i^{-1}$ and $Y^{-1}$ there, and the actual normalized solutions tend to $\mathbf1$.

Write $Y=e_Y t^\mu$. A term for coordinate $l$ has exponent vector
$$
                w=v_l-\sum_{i\in I}m_i v_i-m_0\mu,\qquad m_i,m_0\ge0 .
$$
Only finitely many terms have $w\cdot\beta\ge0$. Zero rate requires $w=0$. Choose an integral direction $k$ close in direction to $\beta$, preserving positivity for the finitely many positive-rate terms and for positive-rate inputs. Rescale to clear all rational exponent denominators. In particular $d=\mu\cdot k>0$.

As in [Jets, Section 4](Jets.md), for $\partial=\sum k_j t_j\partial_{t_j}$ apply to each unknown the polynomial in $\partial$ with distinct roots the nonnegative integers $w\cdot k$ from the retained terms. The remaining series is exponentially small by fixed-degree truncation in the inverse inputs. Its denominator has log size $o(H)$ by [Jets, Lemma 2](Jets.md), as the unknowns specialize to integers. Thus the differential identities hold exactly. Matching the first derivatives starting with order zero by Vandermonde inversion gives polynomials $Z_i(s),V(s)$ representing the $z_i,P$, respectively, under $t_j\mapsto t_j s^{k_j}$. To see that the equations hold, all Euler derivatives at 1 of the substituted differences vanish by the differential recurrences. A second finite Vandermonde inversion kills every coefficient. Specialize this finite list of identities to obtain polynomials over $\mathbb Q$ with $Z_i(1)=z_i$, $V(1)=P$.

Their degrees are $v_l\cdot k$ and their leading coefficients are positive. Indeed in the first Vandermonde inversion one can evaluate those finitely many derivatives using the analytic series. Its leading term contributes $U_l$ to that coefficient, while every other term together contributes $o(U_l)$ by convergence at the vanishing inverse inputs. The leading exponent is strictly largest since $v_i\cdot k$ and $\mu\cdot k$ are positive.

Now $Y$ becomes $p^n s^d$, and $T_i$ becomes $T_i s^{l_i}$ with $l_i\ge0$ and $l_i>0$ whenever $\lim(\log T_i)/H>0$. Such a positive exponent forces $S_{a_i}(Z_i(0))=0$ by (3), impossible for even $a_i$ and real $Z_i(0)$. This proves the second assertion of Theorem 1.

## 3. The single parameter and the two real branches

We may now absorb the $T_i$ into the remainders and run the same construction with $Y$ alone. We obtain positive-degree polynomials of positive leading coefficient satisfying
$$
 \begin{aligned}
 S_{a_i}(Z_i(s))&=C_i V(s)^{c_i}\prod_{j\in I} Z_j(s)^{M_{ij}},\\
 p^n s^d-1&=C_g V(s)^{c_g}\prod_{j\in I} Z_j(s)^{M_{gj}},
 \end{aligned}
 \tag{4}
$$
with positive constants $C_i,C_g$ and the same specialization at 1. In particular each factor in the last product, including $V$ if present, has multiplicity one since the binomial has simple roots. Call these factors the direct recipients. If there is just one we are done.

Suppose there are at least two. Keep only the ordinary variables reachable from $g$ by following the arrows in (4), and keep $V$. Every remaining ordinary variable reaches $V$. Otherwise a closed set would have only negligible exterior factors in (3), contradicting [Jets, Lemma 4](Jets.md). No ordinary equation retained refers to an omitted variable. Every variable which occurs on a right side of the first line has no real zero because its left side is positive everywhere.

We recall two uniqueness facts for large **positive** values of the variables. With the right side parameter $p^n s^d-1$ prescribed, the system has at most one solution with all variables sufficiently large and positive. With $V$ prescribed, the ordinary equations have the same property, even after restricting to a subset which does not use the discarded variables. Indeed after logs the leading matrices are $A$ for the restricted system and the corresponding principal submatrix of $Q$, respectively. They are invertible by the same arguments as above. The derivatives of the lower-order corrections $\log(S_a(x)/x^a)$ with respect to $\log x$ tend uniformly to zero. After multiplication by the inverse leading matrix the correction is a strict contraction on a sufficiently far positive log orthant, proving injectivity.

If $d$ is even the two real roots $\pm p^{-n/d}$ belong to the same irreducible factor over $\mathbb Q$. To verify this, reduce $n/d$ to $u/v$. Since $n$ is odd, $v$ is even. The field generated by $p^{-u/v}$ contains $p^{1/v}$ by Bézout, and $X^v-p$ is Eisenstein. Therefore $p^{-u/v}$ and $-p^{-u/v}$ are conjugate. All polynomials in (4) have rational coefficients. Every variable thus has even degree, since any having a real zero must occur in the last line and contains both simple real roots. All coordinates are positive for large $|s|$. Uniqueness at $s$ and $-s$ implies that they are even polynomials. Replace $s^2$ by a new parameter, preserving rational coefficients and the point 1. Repeat until $d$ is odd.

Normalize the parameter by $t=p^{n/d}s$. The direct recipients now multiply to a constant times $t^d-1$. Exactly one has a real root, at 1. Denote this polynomial by $\alpha(t)$ of degree $m$, so $0<m<d$. It cannot be $V$, as there is at least one ordinary direct recipient and a path from it to $V$ through ordinary rows. Thus $\alpha$ corresponds to an ordinary label, of even exponent $a$. It occurs on no ordinary right side. Every variable other than $\alpha$ has even degree and positive leading coefficient.

For large $t>0$, choose $u>0$ with the value of $V$ at $-u$ equal to its value at $t$ in the normalized parameter. Such $u\to\infty$ exists by continuity and even degree. Uniqueness with $V$ fixed applies after dropping the row of $\alpha$. All other variables are large positive and agree at $t$ and $-u$. The remaining equation and the product of the other direct recipients give
$$
 S_a(\alpha(t))=S_a(\alpha(-u)),\qquad
 \beta(t)=\beta(-u),\qquad \beta(t)=(t^d-1)/\alpha(t).
 \tag{5}
$$

## 4. Polynomial rigidity

**Lemma 3.** Let $d$ be odd. Suppose $\alpha$ is a real divisor of $t^d-1$ of positive leading coefficient, with $\alpha(1)=0$ and degree $0<m<d$. If (5) holds along any sequence $t,u\to+\infty$ with $a\ge2$ even, then
$$
                 a=2,\qquad d=3m,\qquad
                 \alpha(t)=(t^m-1)/3.
$$

**Proof.** For even $j\ge2$, center the polynomial by $F_j(X)=S_j(X-1/j)$. Its coefficient of $X^{j-1}$ vanishes and for $j\ge4$ that of $X^{j-3}$ is
$$
 h_j=1-\frac{j-2}{j}+\frac{(j-1)(j-2)}{3j^2}
               =\frac{(j+1)(j+2)}{3j^2}.
$$
Set $h_2=0$. If $F_j(X)=F_j(Y)$ with $X\to+\infty$ and $Y\to-\infty$, then $Y\sim-X$ by leading terms. Comparing $F_j(Y)$ to $F_j(-X)$ by the mean value theorem gives
$$
                 Y+X=-\frac{2h_j}{j}X^{-2}+o(X^{-2}).
 \tag{6}
$$
For $j=2$ the left side is exactly zero.

The root at 1 is simple and all other roots of $\alpha$ occur in conjugate pairs on the unit circle. Therefore $m$ is odd and $t^m\alpha(1/t)=-\alpha(t)$. By (6), $\alpha(t)+\alpha(-u)$ is bounded. Hence
$$
          t^d-u^d-2=(\alpha(t)+\alpha(-u))\beta(t)=O(t^{d-m}).
$$
It follows that $u=t+O(t^{1-m})$. Thus $\alpha(t)+\alpha(-t)$ is bounded along the sequence and is a constant polynomial. All coefficients of positive even degree vanish. Anti-reciprocity eliminates the remaining interior coefficients, giving $\alpha=C(t^m-1)$, $C>0$, and $m\mid d$.

Put $b'=d/m-1$, an even integer at least two, and $x=t^m$, $y=-u^m$. The equations become
$$
          S_{b'}(x)=S_{b'}(y),\qquad
          S_a(C(x-1))=S_a(C(y-1)).
$$
The constant terms of the two asymptotic relations (6) give $C=b'/(a(b'+1))$. The centered arguments of the second relation are now exactly $C$ times those of the first. Comparing the inverse-square terms forces
$$
                  h_{b'}/b'=h_a/(aC^3).
$$
If both indices are at least four, substitution gives $b'+2=(a+1)(a+2)(b'+1)^2$, impossible. If just one is two, only one side vanishes. Thus $a=b'=2$ and $C=1/3$. Indeed $S_2((x-1)/3)=(S_2(x)+6)/9$. $\square$

## 5. Returning to the prime labels

At the original point $s=1$ the exceptional polynomial would give the odd prime
$$
                         \frac{p^{n/3}-1}{3}.
$$
Rationality implies $3\mid n$ by the valuation at $p$. Then the numerator is even, so any integral value is even. This contradiction proves Theorem 1. $\square$

The restriction to one exterior parameter is important. It makes the leading matrix in (3) square and supplies the common value $V$ used to compare the positive and negative branches. The proof allows a growing-exponent prime receiving a vanishing fraction of its copies from within the group and sending essentially its entire output to just one label. It does not rule out unbounded groups or a large collection of independent exterior parameters.
