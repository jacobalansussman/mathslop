# Two cyclic products force a continued fraction in the eleventh cyclotomic equation

PS16 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted research draft for independent review

## Scope and result

Suppose $t>1$ is odd and $\Phi_{11}(t)=11y^2$ with $y$ integral. Write $a=(t-1)/2$, $b=a+1$. The argument below gives **$1320\mid a$** and a partition $a=AUVW$ into pairwise coprime positive integers. Both $V$ and $W$ exceed one. Every prime in them splits in the real eleventh cyclotomic field and is $1\bmod 4$. The ratio $W/V$ is a convergent to a fixed algebraic irrational $\alpha$. In particular

$$
0<|\alpha-W/V|<8\cdot2048^{1/5} V^{-12/5}.
$$

The accompanying exact finite check gives **$t>10^{20000}$**. This is a mathematical argument with a computational last step. Independent review is needed. There is no formal verification or priority claim.

In the [CK7](Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md) configuration with $P=11$, the first two normalized layers cannot both be exceptional. Thus at least one of $t=r$ and $t=r^{11}$ meets the equation, forcing $r>10^{1818}$. Here $r$ is the regular root under the hypotheses of that draft. This implication does not apply to arbitrary odd perfect numbers. Neither the unbounded equation nor the global cancellation conjecture is resolved.

## 1. Descent inputs

Use [GD12](Square-numerator-P11-Gauss-descent-2026-12-22-GD12.md) for $660\mid a$ and [CQ13](P11-cyclic-quintic-square-descent-2026-12-22-CQ13.md) for the witness below. We recall why the field arguments apply. Let $\zeta$ be a primitive eleventh root, $r_0=\zeta+\zeta^{-1}$, $K=\mathbb Q(r_0)$, $\theta=(2-r_0)/(2+r_0)$ and $u=1/\theta$. Use the cyclic ordering of conjugates induced by $\zeta\mapsto\zeta^2$, indexed by $i\bmod 5$. Then

$$
\delta^2=b^2+a^2u,\qquad \delta\in\mathcal O_K.
$$

Indeed $m(X)=X^5+X^4-4X^3-3X^2+3X+1$ is the polynomial of $r_0$, of discriminant $11^4$. We have $N(2-r_0)=11$, $N(2+r_0)=1$. The prime 11 is totally ramified and $(\theta)$ is its unique prime ideal. The Minkowski bound is at most $120\cdot121/3125<5$ and both 2 and 3 are inert, giving class number one. The five units $r_i$ have cyclic shifts of the signature $00111$ (negative encoded by 1), of binary rank five. Since the unit group modulo squares has dimension five by Dirichlet's unit theorem, every totally positive unit is a square.

The norm of $a^2+\theta b^2$ is $\Phi_{11}(t)$ by the reciprocal substitution in CQ13. At 11 the ideal exponent is one, and at 2 it is zero. Elsewhere distinct conjugates of $\theta$ differ by units locally, so at most one prime above any split prime divides the element (if the rational prime divides $b$, none does). Inert primes have odd residue degree. Hence after division by $\theta$ all ideal exponents are even. Principality and total positivity supply $\delta$.

## 2. Lifting the signs of all five conjugates together

**Unit test.** An integral element congruent to 1 modulo 4 with all ideal valuations even is a square in $K$. To see this write it as $\epsilon\gamma^2$ using class number one. For units at 2 the map

$$
\lambda(z)=(z^{31}-1)/2\bmod 2
$$

is additive under multiplication, since the residue field has 32 elements. It kills squares and elements congruent to 1 modulo 4. The rows of $\lambda(r_i)$ in the power basis of $r_0$ are

$$
\begin{pmatrix}
1&1&0&1&1\\0&1&1&0&1\\0&1&1&1&1\\1&1&1&0&0\\1&0&1&0&1
\end{pmatrix}.
$$

Their integer determinant is $-3$. Thus the map is injective on global units modulo squares, proving the test. The binary calculation is only a unit test. All ideal exponents below are retained as integers.

Write $e=v_2(a)\ge2$. At the unique prime over 2 the factors $\delta\pm b$ both vanish modulo 2, their difference has valuation one, and their product has valuation $2e$. Orient $\delta$ so that every $\delta_i\equiv b\bmod 2^{2e-1}$. This uses the invariance of the prime under conjugation.

For distinct indices form $Z_{ij}=(\delta_i+\delta_j)/2$. We have

$$
(\delta_i-\delta_j)(\delta_i+\delta_j)=a^2(u_i-u_j),\qquad
u_i-u_j=\frac{4(r_i-r_j)}{(2-r_i)(2-r_j)}.
$$

At 2 the sum has valuation one, so the difference has valuation $2e+1$. Hence $Z_{ij}\equiv b\bmod 2^{2e-1}$, in particular $1\bmod 4$. At 11 all conjugates reduce to the same sign of $b$ by total ramification and $v_{(\theta)}(a^2u)>0$, so the sums are units. Away from 2 and 11 the second displayed difference is a local unit, by the discriminant and norm computations. A prime there can divide a sum only above $\ell\mid a$. At such a prime the two conjugates reduce to signs of $b$. Opposite signs give valuation exactly $2v_\ell(a)$ for the sum, equal signs give zero. This covers every prime.

The unit test now makes **all ten $Z_{ij}$ squares**. They are nonzero, so at most one real $\delta_i$ is negative. Also $N(Z_{ij})$ is an odd square and congruent to $b^5\bmod8$. Consequently $8\mid a$ and $1320\mid a$.

For the final sign use $B=(\delta+b)/2\equiv1\bmod4$. Its ideal valuations away from 11 are even, using $(\delta+b)(\delta-b)=a^2u$ and the orientation at 2. If its valuation at 11 is odd then $B/(-\theta)$ is integral with even ideal valuations and still $1\bmod4$ because $\theta=-1+4/(2+r_0)$. The unit test would make this quotient a square. Since $-\theta$ is totally negative, every $\delta_i$ would be below $-b$, impossible. Thus $B$ itself is a square. As $|\delta_i|>b$, we obtain

$$
\boxed{\delta_i>b\quad\text{for all five real embeddings}.}
$$

## 3. Two separate cyclic products

For $d=1,2$ put $P_d=\prod_{i\bmod5} Z_{i,i+d}$, a positive rational integer. For each odd $\ell\ne11$ dividing $a$, fix a prime over it and record the five signs of $\delta_i\bmod\ell$ at that prime. A change of prime rotates the list. For each distance $d$ count the edges joining unlike signs. Each such edge contributes exactly $2v_\ell(a)$ to $v_\ell(P_d)$ since $\ell$ is unramified. Inert primes have constant signs. Include 2 and 11 with the zero contributions in group $A$.

| Product receiving the entire $\ell^{v_\ell(a)}$ | Minority size | Distance 1 cuts | Distance 2 cuts |
|---|---:|---:|---:|
| $A$ | 0 | 0 | 0 |
| $U$ | 1 | 2 | 2 |
| $V$ | 2 | 2 | 4 |
| $W$ | 2 | 4 | 2 |

Each row follows by drawing the two five-cycles, or checking the 32 sign lists. The joint table forbids allocating four cuts to both cycles, even though each separately allows four. The last two rows are indistinguishable to the total count in [DR15](P11-discriminant-resultant-pressure-conservation-2026-12-22-DR15.md). They have the same trace sign count if their minority signs agree. This is the information lost by combining the projections too early.

The products are pairwise coprime, $1320\mid A$ since 3 and 5 are inert, and

$$
a=AUVW,\qquad P_1=(UVW^2)^4,\qquad P_2=(UV^2W)^4.
$$

For primes in $V,W$ the signs are mixed, hence the primes split ($\ell\equiv\pm1\bmod11$). At least two negative signs occur. Their $Z_{ij}$ reduces to $-1$, a square in $\mathbb F_\ell$, proving $\ell\equiv1\bmod4$.

Since $P_d>b^5>a^5$, putting $L=A^5U$ gives $W^3>LV$ and $V^3>LW$. Thus $\min(V,W)>\sqrt L$ and $VW>L$. In particular $a>A^6U^2$. This bound on the constant-sign part has no factor depending on the number of primes.

## 4. A uniform approximation after eliminating the common factors

For $k_i=1,2,4,3,5$ in that order, write $s_i=1/\sin(k_i\pi/11)=\sqrt{1+u_i}$ and

$$
C_d=\prod_i (s_i+s_{i+d})/2,\qquad \alpha=(C_1/C_2)^{1/4}.
$$

The checker verifies $0.98<\alpha<0.99$ and

$$
F(\alpha)=0,\qquad F(x)=x^{20}-7x^{16}-482x^{12}+358x^8+97x^4+1.
$$

Indeed $s_i=2/(\xi^{11-2k_i}+\xi^{-(11-2k_i)})$ for $\xi=e^{2\pi i/44}$. The polynomial identity follows by reduction modulo $\Phi_{44}$ and the isolating bounds from the five real roots of $m$. The rational-root test gives irrationality.

Put $h=1+1/a$. Positivity gives $s_i\le\delta_i/a\le h s_i$, so $C_d\le P_d/a^5\le h^5 C_d$. Taking the quotient cancels $U$ and gives

$$
\alpha h^{-5/4}\le W/V\le\alpha h^{5/4}.
$$

In particular $1/2<W/V<2$ and $|\alpha-W/V|<4/a$ since $h^{5/4}-1\le h^2-1<4/a$. Also $s_i<3.55$ and $h s_i<4$. Thus

$$
\frac{VW}{A^5U}=\frac{\sqrt{P_1P_2}}{a^5}<1024,
\qquad (AU)^5\ge A^5U>V^2/2048.
$$

Combining with $a=AUVW$ yields

$$
|\alpha-W/V|<\frac{8}{AU V^2}\le\frac{8}{1320 V^2},
\qquad
|\alpha-W/V|<\frac{8\cdot2048^{1/5}}{V^{12/5}}.
$$

This eliminates the uncontrolled products even for unequal, unbounded prime multiplicities. The elimination uses both norms and the shared sign list. A separate upper bound on each cut count would miss the ratio.

## 5. Exact finite certificate and open gap

By Legendre's continued-fraction criterion, the reduced $W/V$ is a regular convergent. If $c$ is the next partial quotient, its absolute error exceeds $1/((c+2)V^2)$ by the complete quotient formula. Therefore both

$$
8(c+2)>1320,\qquad 2048\cdot8^5(c+2)^5>V^2
$$

are necessary. Run **python3 -B verify_P11_PS16_20261222.py** with Python 3.10+ and SymPy, assertions enabled. This single script also checks the unit matrix, the exact crossing table, the cyclotomic identity and root isolation. Newton iterations merely propose rational endpoints. Exact polynomial signs and uniqueness certify the bracket. The two rational endpoints must have identical continued-fraction digits through the first denominator exceeding $10^{10000}$. For every preceding convergent the script checks that at least one necessary inequality fails. Both initial denominator-one convergents are covered.

The recorded run excludes 19,375 convergents. Thus $V>10^{10000}$ and $t=2AUVW+1>V^2>10^{20000}$. The finite pass depends on the preceding proof and correct execution. It does not check that proof automatically.

The two distance classes cost 32 local cases once, with four product accumulators of bit length at most that of $a$ when the prime allocations are given. Factoring and recovering those allocations are not assumed efficient. Continued-fraction precision and work grow with the requested bound. There is no recursion bound for the full mixed-exponent graph. Further digits alone cannot close the infinite tail. A remaining route is to rule out convergents with these large next digits **and** the restricted prime support of both numerator and denominator, or to exploit compatibility of two consecutive square layers when available. The argument here needs no conjecture about proof complexity.
