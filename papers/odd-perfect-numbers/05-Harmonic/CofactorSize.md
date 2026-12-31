# A size bound for the cyclotomic cofactor

**Jacob Sussman** · AI-assisted proof draft for review

One alternative in [UnitCofactor](UnitCofactor.md) has cofactor $Q=\Phi_e(r^a)$. We prove that it requires **at least 21 distinct odd primes in the auxiliary order**. There is no spacing assumption. We also give a test for any number of prime factors.

The polynomial estimate below is unconditional. Its use for a large prime receiving a growing exponent is conditional on the frame and path inputs of [UnitCofactor, Section 1](UnitCofactor.md#1-statement-and-the-setting-for-a-contradiction), including [(F)](Jets.md#2-the-exact-height-input). The other nonunit cofactor, the split construction, and other sizes of primes and exponents remain possible.

## 1. Statement

Let $m$ be odd and squarefree with $j\ge3$ distinct prime divisors. Put $t=\varphi(m)$, $A=\Phi_m$, and
$$
       R(z)=z^k\bmod A(z),\quad t<k<m,\quad L=\deg R,\quad
       J=t-L,\quad \rho=L/t .
$$
Let $\epsilon,\sigma\in\{1,-1\}$, $Q>0$. Assume
$$
   A(\epsilon y)/Q+\sigma R(\epsilon y)>0\quad(y>1),\qquad
        \sigma R(\epsilon y)<0\quad\text{for all sufficiently large }y.    \tag{1}
$$
Write
$$
 \Delta^2=\prod_{p\mid m}(1-1/p)p^{1/(p-1)},\qquad
                     C=\max(2,2^{1/4}\Delta).
$$

**Theorem.** If $Q=A(\epsilon S)$ with real $S\ge3$, then
$$
 \begin{aligned}
 S &< [24(t+1)]^{1/t}\,\frac{C^2}{\sqrt{C^2-1}},\\
 S &< C\exp\left(\frac{\log 8}t+\delta+
                       \frac{24\sqrt m}{\delta t}\right)
                   \qquad (\delta>0).
 \end{aligned}                                                          \tag{2}
$$
In particular $j\ge21$.

**Application.** In the second bulleted alternative of [UnitCofactor, Theorem 1](UnitCofactor.md#1-statement-and-the-setting-for-a-contradiction), take $w=n_r/g=aP$, $\epsilon=(-1)^{e+1}$ and $D=(\text{odd part of }e)/m$. Then
$$
          Q=\Phi_e(r^a)=\Phi_m(\epsilon S),\qquad S=r^{aD}\ge3 .
$$
The two signs in (1) are exactly those of the path label in [UnitValues, Section 5](UnitValues.md#5-conditional-application-to-the-largest-prime). Positivity holds on the whole ray, and the sign of the remainder at the actual evaluation follows from $x<q$. For fixed data along that countersequence the evaluation tends to infinity, so the eventual sign is negative. Thus the same countersequence argument allows the restrictions in (2) and $j\ge21$ in that alternative. This count is for $m$, not for the number of prime factors of $N$.

## 2. A volume estimate

At every primitive $m$-th root $\xi$ we have $R(\xi)=\xi^k$. Thus $R(z) z^L R(1/z)-z^L$ vanishes there. If $2L<t$ it vanishes identically, forcing $R$ to be a monomial. Evaluating at $\xi$ and its inverse would give $m\mid k-L$, impossible since $m$ is odd and $0<k-L<m$. Therefore $1/2\le\rho<1$.

For a nonzero polynomial $G$ let $M(G)$ be its multiplicative Mahler measure, the absolute leading coefficient times the product of $\max(1,|\beta|)$ over its complex roots with multiplicities. We prove
$$
                 M(R)^J\le \Delta^t(t/L)^{L/2}\le C^t .                 \tag{3}
$$

Let $V$ be the square matrix $(\xi^i/\sqrt t)_{\xi,0\le i<t}$ over the primitive roots. Each column has Euclidean norm one and
$$
                |\det V|=|\operatorname{disc} A|^{1/2} t^{-t/2}
                            =\Delta^{-t}.
$$
For the last identity, differentiating the cyclotomic product at $\xi$ gives
$$
       |A'(\xi)|=m\prod_{d\mid m,\ d<m}|1-\xi^d|^{\mu(m/d)} .
$$
The product of $|1-\xi^d|$ over primitive $\xi$ is $\Phi_{m/d}(1)^{t/\varphi(m/d)}$, hence 1 except for $m/d=p$ prime, when it is $p^{t/(p-1)}$. Multiplying proves the determinant formula.

Let $U$ be the $t$ by $J$ coefficient matrix of $R,zR,\ldots,z^{J-1}R$ in ascending order. Its columns are independent. Complete them by an orthonormal basis $W$ of the orthogonal complement of their span. All columns of $VU$ have norm one, and the sum of squared column norms of $VW$ is at most the squared Frobenius norm $t$ of $V$. Hadamard's inequality and the arithmetic-geometric mean inequality give
$$
             \Delta^{-t}\operatorname{vol}(U)
                  =|\det[VU,VW]|\le(t/L)^{L/2}.
$$
Each residual in Gram–Schmidt on $U$ is the coefficient vector of $R$ times a monic polynomial. Its norm is at least the Mahler measure of that product by Jensen's formula, the mean inequality and Parseval, hence at least $M(R)$. Multiplying gives (3), since $\rho^{-\rho/2}\le2^{1/4}$ on $[1/2,1)$.

## 3. The elementary real bound

Set $B=C^{1/(1-\rho)}$. All roots of $R$ have modulus at most $M(R)\le B$ by (3) and integrality. Thus (1) implies
$$
                 Q<A(\epsilon y)/|R(\epsilon y)|\qquad(y>B).           \tag{4}
$$
We use $A(\epsilon y)\le4y^t$ for $y\ge2$ and $A(\epsilon S)\ge S^t/2$ for $S\ge3$. Indeed after factoring out the leading power, the cyclotomic product lies between $\prod_{i\ge1}(1-y^{-i})$ and its reciprocal, for either sign. At 2 the product is at least $(1-1/2)(1-1/4)(1-1/8)(1-1/8)>1/4$ by bounding the tail by one minus its sum of powers. At 3 the same sum bound over all factors gives $1/2$.

Take $y=B(1+1/t)$. For the roots $\beta_i$ put $u_i=\max(1,|\beta_i|)$, so $\prod_i u_i\le B$. As $(y-u)(y-v)\ge(y-1)(y-uv)$ for $u,v\ge1$, successively combining the factors gives
$$
             |R(\epsilon y)|\ge(y-1)^{L-1}(y-B)
                              \ge (y-1)^L/(t+1).
$$
Using (4) and $B^J=C^t$ gives
$$
          S^t<8\mathrm e(t+1) C^t
                   \left(1-C^{-1/(1-\rho)}\right)^{-\rho t}.
$$
For fixed $C\ge2$ the last factor decreases on $1/2\le\rho<1$. For $u=C^{-1/(1-\rho)}$, the derivative of $-\rho\log(1-u)$ is at most
$$
               \frac{u}{1-u}\left(1-\frac{\rho\log C}{(1-\rho)^2}\right)<0
$$
using $-\log(1-u)\le u/(1-u)$. Taking $\rho=1/2$ and $\mathrm e<3$ proves the first estimate in (2).

## 4. A harmonic estimate

For large $t$ a harmonic function gives a sharper bound on the denominator in (4). Let $H$ be the sum of the absolute values of the coefficients of $R$. Then
$$
                          \log H\le12\sqrt m.                           \tag{5}
$$
Indeed, on $|z|=\exp(-1/\sqrt m)$ the cyclotomic product bounds both $|A|$ and $1/|A|$ by $\prod_{i\ge1}(1-|z|^i)^{-1}$. Its logarithm is
$$
          \sum_{n\ge1}\frac{1}{n(\exp(n/\sqrt m)-1)}
                          \le\sqrt m\sum_{n\ge1}n^{-2}<2\sqrt m .
$$
By Cauchy's estimate the coefficients through degree $m$ of $A$ and $1/A$ have absolute values at most $\exp(3\sqrt m)$. By monic division and reciprocity the quotient of $z^k$ by $A$, reversed in degree $k-t$, is the truncation of $1/A$ through that degree. Hence $H\le 1+(m+1)^2\exp(6\sqrt m)$, giving (5).

The polynomial $R^*(z)=z^L R(1/z)$ has no zeros on $|z|<1/B$. On this disk the harmonic function $\log H-\log|R^*|$ is nonnegative, and at zero its value is at most $\log H$ since the leading coefficient of $R$ is a nonzero integer. Take $y=B(1+\delta)$. Harnack's inequality at $\epsilon/y$ with factor $(1+B/y)/(1-B/y)=1+2/\delta$ gives
$$
                    |R(\epsilon y)|\ge y^L H^{-2/\delta}.
$$
Thus $S^t<8y^J H^{2/\delta}$ by (4). Taking logarithms and using (5) proves the second estimate in (2).

## 5. Integer bounds for the cutoff

The function $g(p)=(1-1/p)p^{1/(p-1)}$ exceeds one at every odd prime and decreases for $p\ge5$. Its logarithmic derivative is $2/(p(p-1))-\log(p)/(p-1)^2$. Also $g(3)>g(17)$. Thus the product over the first $j_0$ odd primes bounds $\Delta^2$ from above for $j\le j_0$ when $j_0$ is 6, 13 or 20. The least $t$ for a given $j$ is the product of $p-1$ over the first $j$ odd primes.

| $j$ | Lower bound on $t$ | Upper bound on $C$ | Estimate in (2) |
|---|---:|---:|---|
| 3–6 | 48 | 2 | first |
| 7–13 | 10,000 | $5/2$ | first |
| 14–20 | $85,200,000,000,000,000$ | $149/50$ | second |

In the first two rows $[24(t+1)]^{1/t}$ decreases with $t$, and $C^2/\sqrt{C^2-1}$ increases for $C\ge2$. The upper bound is less than 3 at the indicated endpoints. In the third row $m/t\le j+1$ by multiplying $p_i/(p_i-1)\le(i+1)/i$ for the primes in order. Thus
$$
            12\sqrt m/t\le12\sqrt{(j+1)/t}<1/5000000
$$
by checking $j=14$ at the tabulated lower bound and using that the minimum $t$ at least doubles with each further factor. With $\delta=1/200$ the exponent in (2) is less than $3/500$. Using $\exp(u)\le1/(1-u)$ for $0\le u<1$ now gives $S<(149/50)(500/497)<3$. This proves the theorem. $\square$

The [integer checker](source/CofactorSize-source/verify.mjs) verifies the table and the comparisons. Each $g(p)$ is bounded by an upper rational $b/10^6$ using $(bp)^{p-1}>p(10^6(p-1))^{p-1}$. The checker compares fourth powers for $C$ and raises the first estimate to power $2t$ at each required endpoint. The V8 run passed through prime 73 with minimum totient $5133855159158901099724800000$ at 20 factors. Run `node verify.mjs`. This verifies the numerical bounds only.

For larger $j$ the product defining $\Delta$ still gives a test for each $m$. The proof does not bound $j$, and the determinant estimate is insufficient here to exclude the whole alternative.
