# Ordinary cycles force more than one sixth-power base

**Jacob Sussman** · AI-assisted proof draft for review · [Standalone exact checks](source/Basin-source/verify.mjs)

Let $N$ be odd and $\sigma(N)=2N$, with Euler prime $E$ of exponent $\alpha$. Assume the ordinary exponents are 2 or 6. Put $S_a(x)=1+x+\dots+x^a$. In the ordinary graph the vertices are the ordinary primes, with arrows $p\to q$ for $q\mid S_{a_p}(p)$, where $a_p=v_p(N)$. A vertex can reach itself by a path of length zero.

**Theorem 1.** Suppose $\alpha=1$ or 5. Every vertex on an ordinary directed cycle can reach **at least two distinct sixth-power bases** in the ordinary graph. The conclusion concerns the entire set reached by following ordinary arrows. It does not exclude an individual two-cycle that has additional outgoing paths.

Consequently, by [the reachability theorem](Reach.md), all but at most two ordinary primes can reach at least two distinct sixth-power bases. In particular this applies to at least 7,530 ordinary primes supplied entirely by the Euler component, using the count from [the Euler size estimate](Grid.md).

The proof works with a system of exact equations on the prime labels. Each pattern determines a convergent expansion at large $E$. Integer combinations of monomials cancel every nonnegative power of the large parameter. A certified nonzero term then leaves the value strictly between $-1$ and $1$, excluding integral labels.

## 1. A closed set with just one sixth-power base

By [the small-prime exclusion](Lengths37.md), every prime of $N$ exceeds 1000. In particular $E\equiv1\bmod3$ since $3\nmid E+1$, and $E\equiv1\bmod4$ by Euler's condition. Every prime of $S_2(x)$ is 1 modulo 3 by multiplicative order and cannot itself be a square base, as that would put 3 in $N$. Similarly every prime of $S_6(y)$ is 1 modulo 7 and cannot be a sixth-power base. Thus ordinary arrows alternate between the two types.

If the theorem fails, some sixth-power base $y$ on a cycle reaches no other sixth-power base. List the ordinary primes of $S_6(y)$ as $x_1,\ldots,x_n$. These are square bases and at least one sends a factor back to $y$. All ordinary outputs of these $x_i$ must be $y$. Consequently

$$
 \begin{aligned}
  x_i^2+x_i+1 &=y^{b_i}E^{c_i}\quad(1\le i\le n),\\
  S_6(y)&= E^d\prod_{i=1}^n x_i^{m_i}.
 \end{aligned}
 \tag{1}
$$

The column totals give

$$
  m_i\in\{1,2\},\qquad 1\le\sum b_i\le6,\qquad
  d+\sum c_i\le5 .
$$

All exponents in (1) are nonnegative. Each $c_i$ is positive. Otherwise $y^{b_i}\equiv1\bmod x_i$, impossible since $y$ has order 7 there and $1\le b_i\le6$. This gives $n\le5$. For $b_i=0$ one must have $c_i=1$ by the classical length-three case of [Theorem NL](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf). The same theorem excludes a square value of $S_6(y)$, so at least one of $d,m_1,\ldots,m_n$ is odd. Also $x_i\equiv2\bmod3$, $y\equiv1\bmod3$ because of the returning arrow, and $S_6(y)\equiv1\bmod3$. Thus $\sum m_i$ is even. The pairs $(b_i,c_i)$ are distinct by strict increase of $S_2$.

Put

$$
 A=12-\sum_i m_i b_i,\qquad C=2d+\sum_i m_i c_i .
$$

Then $A>0$. In fact $A\ge0$ by the column totals, and

$$
    E^C=y^A \left(S_6(y)/y^6\right)^2
                    \prod_i\left(S_2(x_i)/x_i^2\right)^{m_i}.
$$

The factor multiplying $y^A$ is at most $(1+1/1000)^{12}<2$, whereas $C>0$ and $E>1000$.

## 2. Local enumeration

Generate every list of triples $(b_i,c_i,m_i)$ in increasing order of the distinct pairs, together with $d$, subject to Section 1. The verifier then tests (1) modulo 7, 8 and 49 using unit residues. At the two moduli divisible by 7 it requires $x_i\equiv1\bmod7$, $y\not\equiv1\bmod7$ and, if $d>0$, $E\equiv1\bmod7$. At 8 it requires $E\equiv1\bmod4$. No simultaneous choice across moduli is required.

| Stage | Lists remaining |
|---|---:|
| Section 1 | 663 |
| Modulo 7 | 81 |
| Modulo 8 | 53 |
| Modulo 49 | 51 |

For fixed $y,E$ and each pair $(b_i,c_i)$ one can list all possible residues of $x_i$ from the first equation. Multiply their $m_i$-th powers into the list of possible products and test the second equation. The small numerical computations use integers less than $2^{53}$.

## 3. The analytic branches

Index variables in the order $x_1,\ldots,x_n,y,E$. Form the positive integer weights

$$
 w=(b_1 C+c_1 A,\ldots,b_n C+c_n A,2C,2A)
$$

and divide them all by their greatest common divisor. Write $w_y,w_E$ for the last two entries. These weights satisfy $2w_i=b_i w_y+c_i w_E$ and $6w_y=\sum m_i w_i+d w_E$. Here the weights come from (1) only.

Put $t=E^{-1/w_E}$ and write

$$
        x_i=t^{-w_i}V_i(t),\qquad y=t^{-w_y}V_y(t),\qquad V_E(t)=1.
$$

We justify the use of the unique analytic functions with $V_i(0)=V_y(0)=1$. Define the linear operator on the first $n+1$ coordinates by

$$
       (L u)_i=2u_i-b_i u_y,\qquad
       (L u)_y=6u_y-\sum_i m_i u_i.
$$

To solve $L u=r$ one uses

$$
       u_y=(2r_y+\sum_i m_i r_i)/A,\qquad
       u_i=(r_i+b_i u_y)/2 .
 \tag{2}
$$

Thus the maximum row sum of $L^{-1}$ is at most 37. Put $v=\min_i w_i$ including the last two weights, $R=10000^{1/v}$, and let $g_a(z)=\log(1+z+\cdots+z^a)$ be the branch equal to zero at zero. For $|t|\le1/R$ the map

$$
  u\longmapsto -L^{-1}
       \big(g_{a_i}(t^{w_i}\exp(-u_i))\big)_{i=1,\ldots,n,y},
            \qquad a_i=2,\quad a_y=6
$$

maps the closed unit polydisk strictly into itself and is a contraction in the maximum norm. Indeed the arguments have modulus at most $3/10000$. There $|g_a(z)|, |z g_a'(z)|<1/1000$, by the geometric series and its derivative. Iteration from zero converges uniformly to a fixed point analytic in the open disk, continuous on its closure. Write $V_i=\exp(u_i)$, so $|V_i|<3$ on that disk.

For an actual solution in this range, take real logarithms of the normalized variables. They satisfy the fixed point equation and have maximum norm at most $37/1000$ by (2), since $\log(S_a(p)/p^a)<1/1000$ for $p>1000$. Thus the actual solution lies on the branch used for the calculation.

## 4. Integer calculations with the series

For the calculation set $B=(2A)^2$ and $t=B s$. Put $U_i(s)=V_i(Bs)$ and $U_E=1$. The normalized equations are

$$
 \begin{aligned}
  U_i^2+(Bs)^{w_i} U_i+(Bs)^{2w_i}&=U_y^{b_i},\\
  \sum_{r=0}^6(Bs)^{r w_y}U_y^{6-r}&=\prod_i U_i^{m_i}.
 \end{aligned}
 \tag{3}
$$

All constant coefficients are one. At each positive degree $k$, insert zero for the unknown coefficients of degree $k$ and take the coefficient of the right side minus the left side in (3). The required corrections solve (2) with this right side, by linearization at the constant coefficients. The verifier checks exact divisibility at each division and expands both sides through that degree again after the correction.

In fact every positive-degree coefficient of $U_i$ is divisible by $2A$. Inductively the residual before the correction contains a factor $B$ in every term, from an explicit positive power of $Bs$ or from at least two positive coefficients of earlier degrees. The inverse (2) has denominator dividing $2A$. This explains the scaling. Truncated series and row elimination in the verifier use integers of arbitrary precision.

## 5. Integer polynomials with a nonzero first term

Let $M$ be a monomial in $x_1,\dots,x_n,y,E$. Write $W_M$ for its weighted degree and $d_M$ for its ordinary total degree. Then $B^{W_M}M$ on this branch is

$$
                    s^{-W_M}\prod_i U_i(s)^{\deg_i M}.
$$

For an integer list $c_M$ of finite support, put

$$
 \begin{aligned}
  P&=\sum_M c_M B^{W_M}M,\qquad W=\max_{c_M\ne0}W_M,\\
  F&=\sum_M |c_M| B^{W_M}3^{d_M}.
 \end{aligned}
$$

We seek coefficients such that the series of $P$ starts at a strictly positive power $s^j$ with nonzero integer coefficient. If so, as a series in $t$ that coefficient has absolute value at least $B^{-j}$. Also $t^W P$ is analytic at zero and has absolute value at most $F$ on $|t|=1/R$. By Cauchy's estimate, provided $0<t<1/(2R)$,

$$
 |P|\le 2F R^{W+j}t^j,\qquad
 |P-[t^j]P\cdot t^j|\le2F R^{W+j+1}t^{j+1}.
$$

In particular

$$
 t^{-1}>
       8F\cdot 10000^{\lceil(W+j+1)/v\rceil} B^j
 \tag{4}
$$

implies $0<|P|<1$. It also implies the required bound on $t$ and the disk condition of Section 3. Since $P$ is an integer polynomial evaluated on integer labels, this is impossible.

## 6. Verification and conclusion

Run [verify.mjs](source/Basin-source/verify.mjs) using Node.js. No external packages are required.

* For each list, try weighted degree bounds $D_0=24,64,100,160,290$ until a certificate is found. Use monomials with individual degree at most one at each $x_i$ and weighted degree at most $D_0$. This restriction only limits the search for a polynomial.
* Expand the corresponding scaled monomials from power $-D_0$ through 16 in $s$. Use integer elimination in increasing weighted degree to cancel all coefficients through power zero. Track the monomial coefficients under the same operations. A zero row through power 16 gives no certificate and is skipped.
* For a candidate with first surviving power $j$ between 1 and 16, reconstruct its coefficients from the original rows through $j$ and check all the required zeros and the nonzero coefficient. Let $H_0$ be the number of decimal digits in the positive integer on the right of (4). The last test checks $w_E H_0\le25760$.

The run gives 51 certificates, maximum $W=287$, maximum $j=13$ and maximum $w_E H_0=17020$. The last maximum occurs at $d=2$ with triples $(1,1,1),(1,2,1)$ and weights $(17,27,14,20)$. There the polynomial uses 265 terms and $j=1$.

By [the Euler component estimate](Grid.md), $E^\alpha>10^{128800}$, hence $E>10^{25760}$ when $\alpha=1$ or 5. Thus $t^{-1}=E^{1/w_E}$ satisfies (4) in every case. This proves Theorem 1.

More generally, the local exclusion in (1) holds whenever the least prime exceeds 1000, $E>10^{17020}$ and the rows shown use at most five copies of $E$, regardless of copies supplied by other rows. The argument does not control an unrestricted exponent budget in (1) or more than one reachable sixth-power base.

The series method is related to [Directed cycles among the ordinary primes](Cycles.pdf), Sections 12–17. The computation here produces a specific nonzero term in each case and uses no conjectural height bound. The checks are reproducible integer computations. This draft has not been formally verified or independently refereed.
