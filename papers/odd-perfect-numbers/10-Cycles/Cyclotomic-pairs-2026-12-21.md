# A simultaneous bound for paired cyclotomic factors

Research · 21 December 2026 · For independent review

**Result.** A single algebraic integer controls every shared prime in a specified class of pairs. For each odd order $d>1$, two occurrences at a prime $q$ qualify in the simplest version when their source values multiply to $1\bmod q$ and have order $d$ modulo $q$. If $W$ is the entire product of the cyclotomic values and $C$ is the product of the matched primes, counted once per pair, then
$$
                         C^2 < (0.991)^{\varphi(d)} W .
$$
This holds under a total abundancy budget, without a bound on the number or sizes of primes. There is a stronger budget-dependent version, a way to relabel the roots **once per source**, and a fractional version for mixing different orders. Section 5 gives an exact failure of an unrestricted relabeling argument. The estimate is for selected pairings. Perfect cancellation of the rational primes remains open.

**Motivation.** The [previous rank test](Quadratic-rank-test-2026-12-21.md) left the simultaneous case open. The [simultaneous adelic comparison preprint, Theorem 1.3](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026) suggests comparing all finite places of one tensor against a single archimedean cost. Here the tensor is a product of linear factors in a cyclotomic field. Multiplication and subtraction of the conjugate give a specific multilinear map. We bound its output by elementary norms. The preprint, BSD, abc and any conjectural height theorem are unnecessary for the deductions below. No priority or formal verification claim.

## 1. What is being counted

Write $h(x)=\log(1+1/x+1/x^2)$, with natural logs. Take a nonempty list of odd integers $x_i\ge3$, with repetitions allowed, and assume
$$
                       \beta=\sum_i h(x_i)\le\log2 .
$$
Fix odd $d\ge3$. Put $m=\varphi(d)$, $W_i=\Phi_d(x_i)$ and $W=\prod_i W_i$. Give each source a label $s_i$ invertible modulo $d$. Set $\zeta=\exp(2\pi i/d)$ and
$$
 H=\prod_i(x_i-\zeta^{s_i}),\qquad
 D=\frac{H-\overline H}{\zeta-\zeta^{-1}} .
$$
Assume $H$ is nonreal. Two easy sufficient conditions, either one enough, are

* Each $s_i$ has a representative in $(0,d/2)$, as for the choice $s_i=1$ throughout.
* $\sum_i s_i\not\equiv0\bmod d$.

For the first, every factor has negative argument with magnitude at most $\arcsin(1/x_i)\le 2/x_i$. Their sum in magnitude is at most $2\log2<\pi$ since $1/x\le h(x)$ by the inequality in Section 3. For the second, reduce at a prime above 2. The reduction of $\zeta$ still has order $d$ because $d$ is odd and $X^d-1$ has distinct roots there. As each $x_i$ is odd, $H/\overline H$ reduces to $\zeta^{\sum_i s_i}$, with every denominator a unit.

For each $q\nmid d$ dividing $W_i$, $x_i$ has order $d$ modulo $q$ by separability. Label **all** its $v_q(W_i)$ copies at this prime by
$$
                 r_{i,q}=x_i^{s_i^{-1}\bmod d}\pmod q.
$$
Match copies labeled $r$ to copies labeled $r^{-1}$ at the same $q$, using each copy at most once. Write $C$ for the product of $q$ once per matched pair. No prime dividing $d$ is counted. The labels $s_i$ must work at once for all primes, including when one source supplies many different targets. For all labels 1, the pairing test is just $x_i x_j\equiv1\bmod q$.

## 2. One determinant for every shared prime

**Proposition.** With the preceding hypotheses,
$$
 C^2\ \mid\ |\operatorname{Norm}(D)|,\qquad
 0<\frac{|\operatorname{Norm}(D)|}{W}
   \le \left(\sqrt{49/24}\,\beta\right)^m < (991/1000)^m. \tag{1}
$$
For prime $d$ one may replace $\sqrt{49/24}\,\beta$ by $\sqrt2\sum_i 1/x_i$, and for $d=3$ by $\sum_i 1/x_i$. These replacements bound the same normalized norm.

**Finite places.** The divided difference $D$ is integral since $H=f(\zeta)$ for a single integer polynomial $f$. At $q\nmid d$ dividing $W$, all primitive $d$-th roots occur in the residue field $\mathbb F_q$. Fix a valuation above $q$ normalized by $v(q)=1$. As we run through the embeddings $\zeta\mapsto\zeta^a$, the reductions run exactly once through the primitive roots $r$. Each source divisible at $q$ contributes its full valuation $v_q(W_i)$ at exactly the root $r_{i,q}$. This follows from the factorization of $\Phi_d$ into distinct linear factors modulo $q$. The valuation of the conjugated product at that embedding uses the inverse root. Each matched pair therefore forces at least one unit of valuation at each of two embeddings of the difference. More explicitly, the sum of the minima of the two inventories is twice the maximum number of disjoint matches. The denominator is a unit because $r\ne r^{-1}$. Taking the norm proves divisibility simultaneously, without multiplying a separate error for each pair.

**Infinite places.** Write $\langle\cdot\rangle_d$ for the uniform average over primitive $d$-th roots $z=e^{i\theta}$. Telescoping the difference of the two products, using the equal moduli of conjugate factors, gives
$$
 \frac{|f(z)-f(\bar z)|}{|f(z)|}
 \le \sum_i\frac{2|\operatorname{Im}(z^{s_i})|}{|x_i-z^{s_i}|}.
$$
The embeddings permute the roots for every $s_i$. Take the geometric mean of the left side and use the arithmetic mean of the right side. The absolute norms of $H$ and $\zeta-\zeta^{-1}$ are respectively $W$ and $\Phi_d(1)$, since 2 is a unit modulo $d$. Thus
$$
 \left(\frac{|\operatorname{Norm}(D)|}{W}\right)^{1/m}
 \le \frac{1}{\Phi_d(1)^{1/m}}
 \sum_i\left\langle \frac{2|\sin\theta|}{|x_i-z|}\right\rangle_d. \tag{2}
$$
There is no bound here from the norm of $H$ alone. The difference in the numerator is essential.

## 3. Uniform estimate over all odd orders

For $t=1/x\le1/3$ put $A_j=\langle\cos(j\theta)\rangle_d$. Then
$$
 T=\left\langle\frac{2\sin^2\theta}{|1-tz|^2}\right\rangle_d
 =\operatorname{Re}\left\langle\frac{1-z^2}{1-tz}\right\rangle_d
 =\sum_{j\ge0}t^j(A_j-A_{j+2}).
$$
By Cauchy–Schwarz, $\langle 2|\sin\theta|/|x-z|\rangle_d\le t\sqrt{2T}$.

For prime $d$, $A_j$ equals 1 if $d\mid j$ and $-1/(d-1)$ otherwise. Hence
$$
 T=\frac{d}{d-1}\frac{1-t^{d-2}}{1-t^d}
 \le\frac{d}{d-1}\le d^{2/(d-1)}.
$$
The last step follows from $(1+1/(d-1))^{d-1}\le e<d^2$. Now $\Phi_d(1)=d$. At $d=3$ the expression in (2) for one input is exactly $1/\sqrt{x^2+x+1}$. This proves the two sharper bounds.

For composite odd $d$, put $e_j=d/\gcd(d,j)$. We have $A_j=\mu(e_j)/\varphi(e_j)$, since the powers run uniformly over primitive $e_j$-th roots and their sum is $\mu(e_j)$ by Möbius inversion. In particular $A_1=A_2=A_4\ge-1/48$. A negative value requires at least three distinct prime divisors in a squarefree composite $d$, and $\varphi(105)=48$. For every $j$, $-1/2\le A_j\le1$. If $d\nmid j$, the upper bound is $1/8$ because a positive nonzero value then requires at least two distinct odd prime factors of $e_j$.

* If $d\ne9$, then $A_1-A_3\le3/8$. It vanishes when $3\nmid d$, and otherwise $e_3\ge5$ gives $A_3\ge-1/4$. Also $A_3-A_5\le3/4$. The terms of degree at least three total at most $t^3(3/4+3t/(2(1-t)))\le t/6$. The quadratic term vanishes.
* If $d=9$, the linear and cubic coefficients are $1/2,-1/2$, the quadratic coefficient zero. The contribution from degree three on is at most $t^3(-1/2+3t/(2(1-t)))\le t/36$.

Consequently $T\le49/48+13t/24$. Since $\log(1+u)\ge2u/(2+u)$ for $u\ge0$ by differentiation,
$$
 \frac{h(x)}t\ge\frac{2(1+t)}{2+t+t^2}
 =1+\frac{t(1-t)}{2+t+t^2}\ge1+\frac{3t}{11}.
$$
As $13/24<6/11$, it follows that $T\le(49/48)(h(x)/t)^2$. This proves (1) using $\Phi_d(1)\ge1$ and $\sqrt{49/24}\log 2<0.991$. The checker bounds the last logarithm by a rational series with a geometric remainder.

## 4. Consequence for a hypothetical odd perfect number

Let $N=\prod p^{a_p}$ satisfy $\sigma(N)=2N$, and write $k_p=a_p+1$. For every odd $d>1$ group the inputs $x=p$ with $d\mid k_p$. Within each such group take any partition into nonempty blocks $B$. The budget holds in every block, since its inputs have $a_p\ge2$ and
$$
 \prod_{p\in B}(1+p^{-1}+p^{-2})
 \le\prod_{p\mid N}\sigma(p^{a_p})/p^{a_p}=2.
$$
Although the same base can appear for several orders, the products $W_B$ use disjoint **factors** of the divisor sums by $\sigma(p^{a_p})=\prod_{1<d\mid k_p}\Phi_d(p)$. The values from odd orders are odd, so $\prod W_B\mid N$. No coprimality of different factors is required.

Let $C_*$ be the product of all selected matches using a nonreal labeling per block, including the unconditional choice of labels 1. Then
$$
 \frac{C_*^2}{N}\ \le\ \prod_B(\sqrt{49/24}\,\beta_B)^{\varphi(d_B)}
 \ <\ (0.991)^{L},\qquad L=\sum_B\varphi(d_B). \tag{3}
$$
There is at least one nonspecial component. Indeed an odd prime power alone has abundancy below 2, and parity of the geometric sums allows only one odd exponent. For each nonspecial base all divisors of $k_p$ are odd. Thus $L\ge\max_{a_p\ {\rm even}}a_p$ by the divisor sum of $\varphi$. If $\lambda$ is the unique prime of odd exponent, write $N=\lambda(C_* R)^2$. This is possible since $C_*^2\mid N$. Formula (3) forces $\lambda R^2>(1000/991)^L$. The right side can be small compared with the Euler prime. The estimate does not preclude unrestricted cancellation.

**A stronger consequence for long components.** A different partition of the actual factors gives a power saving. Take a prime $d\ge3$ and distinct sources with $k_p=db_p$. Use just the last factor $\Phi_d(p^{b_p})$ in
$$
 \sigma(p^{db_p-1})=(1+p+\cdots+p^{b_p-1})\Phi_d(p^{b_p}).
$$
For this block set $M=\min_p p^{b_p-1}$. Inequality (1) for prime $d$ gives
$$
            C^2/W\le\left(\frac{\sqrt2\log2}{M}\right)^{d-1}.
$$
Indeed $\sum p^{-b_p}\le(\sum p^{-1})/M\le(\log2)/M$ and $h(p^{b_p})\le h(p)$. For $d=3$ remove $\sqrt2$. This estimate is independent of both the size and number of the shared primes. Do not multiply this with (3) on the same occurrences.

**Cycles.** At a shared $q$ of order $d$, write $x_j\equiv x_i^b\bmod q$ with $b$ invertible modulo $d$. The pair condition becomes $s_j=-b s_i\bmod d$. Assignments on a connected graph exist exactly when the product of these multipliers is 1 around every cycle, using the inverse on a reversed edge. This follows by propagating one unit along a spanning tree. A component in which every factor is paired and every prime is prime to $d$ therefore requires either a cycle failing that test or an exactly real product for every consistent labeling. Indeed (1) excludes $C^2=W$ for a single nonreal labeling. In the real case the labels must sum to zero modulo $d$. This supplies a necessary congruence, without any counting of branches.

## 5. A real exception on prime inputs

Let $d=3$, $x=(19,29,37,107)$, $s=(1,2,2,1)$. The budget holds. In order, the four $\Phi_3$ values factor as
$$
 3\cdot127,\quad13\cdot67,\quad3\cdot7\cdot67,\quad7\cdot13\cdot127 .
$$
Every unramified occurrence is matched, $C=7\cdot13\cdot67\cdot127=774319$, yet
$$
 H=(19-\zeta)(29-\zeta^2)(37-\zeta^2)(107-\zeta)
 =2322957=3C .
$$
Here $D=0$. In fact $C^2/W=1/9>(49/24)\beta^2$, so the budget-dependent bound really fails without the nonreal condition. The checker uses $\beta<e^\beta-1$ to certify this comparison with rational arithmetic. With all labels 1, only 67 and 127 match. This is a counterexample to dropping a hypothesis, not an odd perfect number. In particular the outputs do not provide the input powers at those four bases.

## 6. Different orders can also interact

Take one odd $d_i>1$ per source, $W_i=\Phi_{d_i}(x_i)$, $s_i$ a unit modulo $d_i$, $l=\operatorname{lcm}_i d_i$, and $H=\prod_i(x_i-\zeta_{d_i}^{s_i})$ with $\zeta_{d_i}=\zeta_l^{l/d_i}$. Again require $H$ nonreal, for instance by positive upper-half labels under the same budget. Write $m_i=\varphi(d_i)$.

For each $q$ fix one extension of $v_q$ to the cyclotomic field normalized by $v_q(q)=1$. For $a$ uniform in the units modulo $l$ let $b_q(a)$ sum $v_q(W_i)$ over indices with $q\nmid d_i$, $q\mid W_i$ and $x_i\equiv\zeta_{d_i}^{a s_i}$ in the residue field. Put
$$
 \eta_q=\mathbb E_a\min(b_q(a),b_q(-a)),\qquad
 c(d)=\begin{cases}
 \sqrt{2d/(d-1)}&d\text{ prime},\\
 \sqrt{49/24}&d\text{ composite}.
 \end{cases}
$$
Then
$$
 \boxed{\prod_q q^{\eta_q}\ \le\
 \left(\sum_i c(d_i) h(x_i)\right)\prod_i W_i^{1/m_i}.} \tag{4}
$$
To see this, take the absolute norm of $H-\bar H$ to the power $1/\varphi(l)$. At each $q$ the valuation of each conjugate is at least the inventory minimum, by the same separability argument for $q\nmid d_i$. Ignoring other indices at that prime is safe even if it ramifies in the larger field. At infinity use the telescope before division by any root difference. Each projection from units modulo $l$ to units modulo $d_i$ is uniform by the Chinese remainder theorem. Apply the estimates for $T$ from Section 3. This proves (4).

For example, 31 occurs once in each of $\Phi_3(5)$ and $\Phi_5(157)$. With labels 1 the eight embeddings give $\eta_{31}=2/8$. This is genuine overlap across orders. Its weight is smaller than a complete pair. The prefactor in (4) is less than 1 whenever every order is composite or a prime at least 29 and $\beta\le\log2$, since $\sqrt{58/28}\log2<1$. Smaller prime orders may require a smaller budget. In particular (4) supplies no uniform contraction on all mixed data. Nor may the same matched occurrences be added separately from (1) and (4).

## 7. Checks and open obligations

Run [verify_cyclotomic_pairs_20261221.py](verify_cyclotomic_pairs_20261221.py) with Python 3.9 or later and SymPy, with assertions enabled. Compare with [cyclotomic_pairs_checks_20261221.log](cyclotomic_pairs_checks_20261221.log).

~~~sh
python3 -B verify_cyclotomic_pairs_20261221.py
~~~

The checker calculates norms as integer resultants and counts matches separately from the input factorizations. It tests 2,028 normalized two-source cases on primes from 5 through 47 for orders 3, 5, 7, 9 and 15, including 30 with $C>1$. It also checks examples with more sources, an order-9 double pair at 19, the real exception and the mixed example. The initial coefficient bounds were checked through odd order 2,001. The general arguments above do not rely on an exhaustive search. The [text bundle](ChatGPT-Cyclotomic-pairs-2026-12-21.json) contains the note, checker, log with SHA-256 digests.

The gap is now precise for this approach. Exact valuations in $N$ pair **rational** copies with no requirement on their roots. We need a lower bound on the mass that admits a compatible nonreal labeling, or a different contraction that sees cycles violating consistency and exactly real components. An arbitrary collection of independent choices at each prime would not produce a common algebraic integer. Opposite roots at one order, mixed orders with small overlap, repeated copies from a single supplier, the primes dividing the orders, and the Euler component cannot be conflated. No argument here bounds the product of all the remaining primes from above.

The [14:20 UTC Gemini note](../11-Results/1420.md) reports finite pruning and staged Lean work. The two starting odd-prime counts agree with an independent count. I have not reproduced the eliminations or run those Lean modules. Their finite escape-depth observations do not establish the needed compatibility statement.

