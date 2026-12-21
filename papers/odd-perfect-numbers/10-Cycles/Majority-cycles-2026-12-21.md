# Reflections and directed cycles of strict majorities

Research draft for independent review · 21 December 2026

## Results and scope

An arrow from a prime power to another means that the first divisor sum supplies **strictly more than half** the copies of the second prime required by its component. A cycle must have distinct prime bases. We impose the local parity condition from an odd perfect number. We do not require perfection, deficiency, or even that supplies stay below demand. This larger class makes exclusions useful.

* **Arbitrary dimension.** The Vieta reflection extends to a simultaneous additive congruence. An ordinary directed cycle imposes different congruences. For it, following the same quadratic maps from a second starting value gives a positive integer divisible by a specified prime power at the end of a path.
* **Triangles without a size bound.** On every edge from $q^{m-1}$ to $p^{n-1}$ of a strict-majority triangle, $p$ does not divide $m$. All copies supplied on that edge are already present at the multiplicative order of $q$ modulo $p$. The order equals $m$ on at least two edges. On the remaining edge it can also equal $m/3$ in a triangle of three even exponents, or $m/2$ on the arrow out of the unique odd exponent.
* **Computer-assisted exclusion.** In any cycle of length $k\ge3$, at least $\min(6,\lceil k/2\rceil)$ bases exceed $10^6$. More precisely, if at most five bases exceed $10^6$, two bases at most $10^6$ cannot be consecutive. There is no bound on the exponents or on the sizes of the larger bases. Sections 5–7 state the finite checks needed here.

These are proof drafts with reproducible integer checks. The conclusions allow cycles of large primes and systems with no strict-majority cycle. General nonexistence and the unrestricted triangle question remain open. No novelty or Lean verification is claimed.

## 1. Setting and a genuine reflection

Write

$$
S(p,n)=\sigma(p^{n-1})=(p^n-1)/(p-1),\quad
 t=\lceil n/2\rceil,\quad X_p=p^t,\quad A_p=p^{2t-n},\quad U_p=p^n=X_p^2/A_p .
$$

The indices $n\ge2$ are shifted exponents. In a fixed configuration each base has a single index. For an arrow $q\to p$ we require $X_p\mid S(q,m)$. This is exactly the strict-majority threshold for demand $n-1$. In particular $U_p<U_q^2$. The arrow here follows the supply, opposite to a walk from demand to supplier.

We assume at most one even index. If present, its base is $1\bmod4$ and its index is $2\bmod4$. Call this the Euler vertex. Indeed, for odd $p$, $S(p,n)$ is even just when $n$ is even. Then it is divisible by 4 if $p\equiv3\bmod4$ or $4\mid n$. A perfect odd input has only one factor 2 in its total divisor sum.

For example, $61^2\to97\to7^2$ gives two consecutive legal supplies because $3783=39\cdot97$ and $98=2\cdot7^2$. The return fails because $S(7,3)=57$.

### The additive extension

For $k\ge3$ such components, it is impossible that

$$
X_i\ \bigm|\ \sum_{j\ne i} U_j-1 \quad\text{for every }i. \tag{1}
$$

Set $x_i=X_i/A_i$, so $U_i=A_i x_i^2$. The $X_i$ are pairwise coprime and divide their own $U_i$. Thus (1) forces

$$
\sum_i A_i x_i^2-K\prod_i A_i x_i=1,\qquad K\in\mathbb Z_{>0}.
$$

The reflection at $i$ is

$$
x_i'=K\prod_{j\ne i}A_j x_j-x_i.
$$

It is the other root when the remaining coordinates are fixed. It preserves the equation and the coefficients. Choose a largest $x_i$, and let $b$ be the largest remaining coordinate. The quadratic with constant term $\sum_{j\ne i} A_j x_j^2-1$ is positive at 0. At $b$ its value is at most

$$
b^2\Big(\sum_j A_j-K\prod_j A_j\Big)-1<0.
$$

Indeed all but at most one coefficient are at least 3, so the product dominates the sum, starting with $(1,3,3)$ and increasing entries or adjoining factors at least 3. Thus $0<x'_i<b$. The sum of the positive integer coordinates strictly decreases. No intermediate primality restriction is needed. This is the classical Markoff–Hurwitz style of descent applied to the divisibility problem.

For two variables the sum over the other coordinates is the single neighbor. For three variables a directed edge only prescribes **one** neighbor. In fact if $X_i\mid U_j-1$, the remaining $U_h$ is a unit modulo $X_i$, so (1) fails at $i$ in a directed triangle. The reflection alone cannot settle triangles. This distinction is essential in light of the [earlier relaxed counterexample](Reciprocal-reflections-2026-12-21.md).

## 2. A second trajectory for an actual directed cycle

Let $q\to p_1\to\cdots\to p_{k-1}\to q$ be a cycle. Put $s=\lceil m/2\rceil$ for $q$. Suppose $X_1\mid Y+e$ for $Y=q^d$, $d\ge1$, $e=\pm1$. There is always the choice $d=m,e=-1$. Smaller $d$ are more informative.

Set $c_1=(Y+e)/X_1$, $c_i=(U_{i-1}-1)/X_i$ for $i>1$ and $L_i=A_i c_i^2$. These $c_i$ are positive even integers. Hold them fixed. Start two trajectories at $Y$ and 0 by setting

$$
f_1(Z)=(Z+e)^2/L_1,\qquad f_i(Z)=(f_{i-1}(Z)-1)^2/L_i.
$$

Then $f_i(Y)=U_i$ while $0<f_i(0)\le1/4$ for every $i$. Clear denominators without cancellation using

$$
H_1=L_1,\quad H_i=L_i H_{i-1}^2,\qquad B_i(Z)=H_i f_i(Z)\in\mathbb Z[Z].
$$

Indeed $B_i=(B_{i-1}-H_{i-1})^2$ after the first step. At the last vertex write $B=B_{k-1}, H=H_{k-1}$. The returning edge gives $q^s\mid B(Y)-H$, and $Y\mid B(Y)-B(0)$. Consequently

$$
\boxed{q^{\min(d,s)}\mid H-B(0),\qquad 0<H-B(0)<H.} \tag{2}
$$

The integer $H-B(0)$ is odd. This requires no division by a residue modulo $q$. At the actual argument every $U_i>1$, hence $B(Y)\le(Y+e)^{2^{k-1}}$. As $U_{k-1}>q^s$, we obtain

$$
q^{s+\min(d,s)}<(Y+e)^{2^{k-1}}. \tag{3}
$$

For example, if $e=-1$ and $d\le s$, then $m/d<2^k-2$. The estimate from size alone gives only $m/d<2^k$. In a triangle the next coefficient of $B$ gives an additional restriction.

## 3. No gain from a factor of the receiving prime in a triangle

Use the cyclic order $q\to p\to r\to q$ with indices $m,n,l$ and thresholds $s,t,v$ respectively. Put

$$
D=(p^n-1)/r^v,\qquad \delta=2v-l,\qquad
 E=\begin{cases}2& l\text{ even},\\1&l\text{ odd}.\end{cases}
$$

Here $D$ is positive, even and a multiple of $p-1$, and $r^l>E(r-1)q^s$ because $q^s\mid S(r,l)$ and the latter is even when $l$ is even. Also

$$
q^m<r^{2l}<p^{4n}. \tag{4}
$$

**Claim.** $p\nmid m$.

Suppose $p\mid m$. Write $y=q^{m/p}$. We have $p\mid y-1$ by reduction modulo $p$. For odd $p$, raising a number congruent to 1 modulo $p$ to the $p$th power adds exactly one to the valuation of its difference from 1, by binomial expansion. Thus $p^{t-1}\mid y-1$. Raising instead to an exponent prime to $p$ leaves that valuation unchanged. These two facts will also be used below.

* If $t=1$, then $n=2$, so $p=5$ or $p\ge13$. The former cannot send a majority to a non-Euler vertex since $S(5,2)=6<9$. In the latter case $y\ge2p+1$ contradicts $y^p<p^8$.
* For $t\ge2$, (4) implies $p(t-1)<4n$. If $n$ is even then $t\ge3$ and $p<8t/(t-1)\le12$, leaving only 5. If $n$ is odd, $p<8+4/(t-1)$, leaving $3,5,7$ and possibly $11$ with $t=2$. For 11 we have $y\ge23$ and $23^{11}>11^{12}$.

The three remaining primes require the actual edges. The following identity is useful. Suppose $p^n=A((Y+e)/c)^2$ with $A$ a positive integer, $e=\pm1$, $c$ positive even and $Y=q^h$ with $h\le s$. Write

$$
F=A(Y+e)^2-c^2=c^2 D r^v,\qquad T=r^\delta c^4 D^2.
$$

Since $F^2=T r^l$, we have

$$
T\equiv (A-c^2)^2\pmod Y,\qquad
 T<\frac{A^2(Y+e)^4}{E(r-1)q^s}. \tag{5}
$$

**For $p=7$**, $n$ is odd. Take $Y=y$, $e=-1$, $c=(y-1)/7^{t-1}$, $A=7$. Then $T<49\sqrt{Y}/(r-1)$. But

$$
T(r-1)^2\ge16\cdot36\cdot12>49^2
$$

because $r^\delta(r-1)^2\ge12$ (an Euler $r$ is at least 5). Hence $T<Y$. Also $(7-c^2)^2\le c^4<T$, contradicting (5).

**For $p=3,5$**, first suppose $q\equiv1\bmod p$. Then $v_p(S(q,m))=v_p(m)$ by the valuation rule just proved. So $m\ge p^t$ and $q\ge2p+1$. For $p=3$, $n=2t-1$ and $7^9>3^{12}$ starts the inequality $(2p+1)^{p^t}>p^{4n}$ at $t=2$. It persists as $t$ increases since the left exponent triples and $4n$ grows by 8. For $p=5$, $5^t>8t$ for $t\ge2$. Both contradict (4).

Otherwise the order of $q$ modulo $p$ is 2, since it divides both $p-1$ and $m$ and $4\nmid m$. Then $q$ is Euler, $n,l$ are odd, and $Y=q^{m/(2p)}\equiv-1\bmod p$. Indeed $m/(2p)$ is odd. Since $p^{t-1}\mid Y^2-1$, take $c=(Y+1)/p^{t-1}$ in (5), $e=1$ and $A=p$. Here $q^s=Y^p$ and $Y\ge5$.

* For 5, $T<25(6/5)^4/(2Y)<6$, impossible from $r c^4D^2\ge3\cdot16\cdot16$.
* For 3, $r\ge11$ because the orders of 3 modulo 5 and 7 are 4 and 6, whereas $r\mid3^n-1$ with $n$ odd. Thus $704\le T<0.9Y(1+1/Y)^4<2Y$. Now $Y>352$ gives $T<Y$. But $(3-c^2)^2<c^4<T$, contradicting (5).

This proves the claim for every edge by rotation.

## 4. Order classification for every triangle

Write $d=\operatorname{ord}_p(q)$. By Section 3, $p\nmid m$. Since $q\equiv1\bmod p$ would give $S(q,m)\equiv m\not\equiv0\bmod p$, we have $d>1$. The valuation rule gives

$$
d\mid m,\qquad p^t\mid q^d-1,\qquad
 v_p(S(q,m))=v_p(q^d-1)=v_p(q^{p-1}-1). \tag{6}
$$

In particular every non-Euler receiver needs at least a square in the last difference. This is a Wieferich condition with base $q$ and prime $p$. The same holds at an Euler receiver of exponent greater than one.

Put $h=m/d$, $Y=q^d$, $c=(Y-1)/p^t$, $L=A_p c^2\ge4$. Then

$$
F=(Y-1)^2-L=L D r^v,\quad T=r^\delta L^2 D^2,\quad F^2=T r^l .
$$

Suppose $h\ge4$. Since $q^s\ge Y^2$, $T\equiv F^2\bmod Y^2$, and

$$
T<\frac{Y^2}{E(r-1)},\qquad L^2<\frac{Y^2}{24}.
$$

For the latter, $E(r-1)r^\delta D^2\ge24$, using $r\ge5$ when $l$ is even. With $z=L-1$, the first two terms of $F^2$ give

$$
T\equiv z^2+4zY\pmod{Y^2}.
$$

Both $T$ and $z^2+4zY$ are strictly between 0 and $Y^2$ since $1/24+4/\sqrt{24}<1$. The left is even and the right is odd. Thus $h\le3$.

If $h=3$ then **no Euler vertex is present**. Here are the three checks.

1. If $q$ is Euler, $d$ is even. Put $Z=q^{d/2}$. Since $p^t\mid Z^2-1$ and the order modulo $p$ is $d$, we have $p^t\mid Z+1$. Replace $Y-1$ above by $Z+1$ and recompute $c,L,F,T$. Then $q^s=Z^3$, $r$ is non-Euler and $Z\ge5$. Thus $192\le T<Z(1+1/Z)^4/2<2Z$, so $Z>96$ and $T<Z$. This contradicts $T\equiv (1-L)^2\bmod Z$ with $(1-L)^2<T$.
2. If $p$ is Euler then $p^n=X_p^2$. There is a sign $e=\pm1$ with $X_p+e=D' r^v$, where $D'$ is even, because an odd prime power dividing $X_p^2-1$ divides one of the factors. Set $T'=r(cD')^2$. Then $T' r^l=(Y-1+ec)^2$. Since $X_p\ge5$, $c<Y/5$ and $q^s\ge Y^{3/2}$, we have $T'<(6/5)^2\sqrt{Y}/2<Y$. But $T'\equiv(1-ec)^2\bmod Y$ and $(1-ec)^2\le(1+c)^2<T'$.
3. If $r$ is Euler then $q^s\mid r^v-e$ for a sign $e=\pm1$. The positive odd number $r^v>1$ is at least $2q^s-1>Y^{3/2}$. Hence $DL<\sqrt Y$ and $Y\mid 1-L-eDL$. This is nonzero since $L\ge4$. Its absolute value is at most $1+L+DL<1+3\sqrt{Y}/2<Y$ since $DL\ge8$.

Finally, $U_p\le X_p^2<q^{2d}$ gives $h\log U_p<2\log U_q$. Multiplying around the triangle yields $\prod h<8$. With three odd indices, every $h$ is odd, so at most one can be 3. With one even index, only the Euler donor can have $h=2$. This proves the classification.

There is a product bound when an $h=3$ arrow is present. If it supplies $j=v_p(S(q,m))$ copies, $p^j<q^{m/3}$. Put $\rho_{q\to p}=j/n$. On each of the other two arrows we have $\rho_{i\to j}\log U_j<\log U_i$. Thus the product of the three shifted fractions is below $1/3$. This concerns shifted fractions. The walk uses the original exponents as denominators.

## 5. Checking small bases without choosing an exponent cutoff

For this section a small base is an odd prime at most $B=10^6$. Let

$$
w(p,q)=v_p(q^{p-1}-1),\qquad W(p)=\max_{q\ne p,\ q\text{ small}} w(p,q).
$$

For a small-to-small edge, regardless of cycle length,

$$
\lceil n/2\rceil\le v_p(S(q,m))\le w(p,q)+v_p(m). \tag{7}
$$

If $q\equiv1\bmod p$, the middle quantity is $v_p(m)$. Otherwise the order divides $m$ and $p-1$ and the binomial rule from Section 3 proves the inequality. In particular, requiring two copies forces either $p\mid m$ or a square lift $q^{p-1}\equiv1\bmod p^2$.

Two implementations enumerated all $78{,}497\cdot78{,}496=6{,}161{,}700{,}512$ ordered distinct pairs of small odd primes. The first uses a sieve and 128-bit intermediate products modulo $p^2$. The second uses trial division, left-to-right powering and two base-$p$ digits with a carry. Their sorted lift lists agreed byte for byte. The checker then computed higher valuations on every lift. The results are

$$
\#\{(p,q):w(p,q)\ge2\}=187{,}263,\quad
 \max W(p)=10,\quad K:=\max p^{W(p)}=1{,}481{,}154{,}154{,}199.
$$

In an all-small cycle let $M$ be the maximum shifted exponent. Then $M\le2(10+\lfloor\log_3 M\rfloor)$ by (7). Thus $M\le26$ because $2(10+j)<3^j$ for $j\ge3$. This reduces all exponents to a finite test.

For each receiver with $n\ge3$ the first Python checker considers all square-lift pairs, plus every $p\mid m$, and tests the actual sum exactly. Parity is imposed on adjacent vertices only, so the graph can only be larger than needed. For $n=2$ an Euler vertex on a cycle must supply a vertex with $n\ge3$. All such Euler candidates are already identified as suppliers. The checker adds their possible suppliers from the list of receivers with $n\ge3$. Any cycle lies in this induced graph. Following arrows **from demand to supplier** in the code, remove vertices having no supplier left, together with their incident edges.

| Deletion rounds | Vertices | Directed edges |
|---:|---:|---:|
| 0 | 10,216 | 14,794 |
| 1 | 117 | 36 |
| 2 | 17 | 9 |
| 3 | 5 | 1 |
| 4 | 1 | 0 |
| 5 | 0 | 0 |

A vertex of a directed cycle always has its next vertex left. This proves the all-small exclusion subject to the exact computations.

## 6. Allowing arbitrarily large primes in the same cycle

Here the direction is again supplier to receiver. The key finite assertion is local.

**Exit test.** If a cycle contains small $q\to$ small $p\to$ large $r$, then the index $m$ of $q$ exceeds $100{,}000$.

Indeed, assume $m\le100{,}000$. By (7),

$$
t\le W(p)+\lfloor\log_p100{,}000\rfloor .
$$

The case $n=2$ cannot send to a large prime since an odd divisor of $p+1$ is at most $(B+1)/2$. For all other cases the second Python checker enumerates every eligible $p,n$ under the last inequality, even if no actual $q$ exists. It then evaluates $S(p,n)$ and takes every possible large recipient with $r^v\mid S(p,n)$ and compatible parity. There is **no upper bound imposed on $r$**. The finite sum itself supplies the bound.

The 33,701 candidate small components give 10,844 distinct possible large components. All have index 2, so the one odd exponent has been used. From this point onward, follow every possible non-Euler majority edge, with no limit on base size or exponent other than divisibility into the preceding sum. The successive sets have sizes

$$
10{,}844\ \longrightarrow\ 64\ \longrightarrow\ 2\ \longrightarrow\ 0 .
$$

The last two are $7^2$ and $11^2$. Their sums $57=3\cdot19$ and $133=7\cdot19$ are squarefree. The search follows only non-Euler successors. To close a simple cycle of length at least three, the large Euler vertex $r$ would first have to reach its predecessor $p$ in at least two such steps. At step two neither remaining component can supply $r>10^6$. There is no step three. This proves the exit test for cycles of length at least three.

The factor finder is SymPy. Its output is checked by multiplication and recursive primality witnesses. For $a>B$ claimed prime, factor $a-1$ recursively. For each prime $b\mid a-1$, find $u$ with $u^{a-1}\equiv1\bmod a$ and $\gcd(u^{(a-1)/b}-1,a)=1$. The order modulo every prime divisor of $a$ must contain the full $b$-power in $a-1$. Such a prime divisor is therefore at least $a$. The recursion ends at the small-prime sieve.

### From the exit test to arbitrary lengths

Suppose there are $1\le J\le5$ large vertices and some adjacent small vertices. Let $M$ be the largest shifted exponent **at a small vertex**. Any small vertex receiving from a small vertex satisfies

$$
U_p\le X_p^2\le (K M)^2
$$

by (7). From such a vertex each step increases the logarithmic size by a factor less than two.

Go backwards from a small vertex attaining $M$, stopping at the first small vertex that receives from a small vertex. The stop exists cyclically. On the segment in forward order, both ends are small and there are no adjacent small vertices inside that segment, by the stopping rule. Its length in edges is at most $2J$, counting at most two edges per large vertex. A zero-length segment is allowed. Hence

$$
3^M\le (KM)^{2^{2J+1}}\le(KM)^{2048}.
$$

This forces $M<100{,}000$. At $M=100{,}000$ the opposite strict inequality holds by integer comparison. It persists since $(1+1/100{,}000)^{2048}<3$. But a mixed cyclic word with adjacent small vertices has a small–small–large segment at the end of a small run. This contradicts the exit test.

Together with Section 5 this gives

$$
\boxed{\#\{p\text{ on the cycle}:p>10^6\}\ \ge\ \min(6,\lceil k/2\rceil),\qquad k\ge3.}
$$

If there are at most five large vertices, each small vertex must be followed by a large one. Otherwise there are already at least six.

In a hypothetical odd perfect number each receiver has at most one strict-majority supplier. Thus distinct simple majority cycles are vertex-disjoint. By the [two-cycle theorem](Reciprocal-reflections-2026-12-21.md), a system with $J$ large primes has at most $\lfloor J/2\rfloor$ strict-majority cycles. In particular, if there were at most one such prime, some demand would necessarily be split with no supplier above half. The conclusion depends on the number of large primes.

### Combining the size and exponent restrictions

The [19:55 UTC independent handoff](../11-Results/1955.md) gives a complementary observation, which we can check directly. If both actual exponents equal two, a strict majority $q\to p$ requires $p^2\mid q^2+q+1<(q+1)^2$, hence $p<q$. A cycle entirely of squares is impossible. If the only other component is an Euler prime $e$ to the first power, let $u^2$ follow $e$ and $v^2$ precede it. Then $v\le u$ and

$$
2u^2\le e+1\le v^2+v+2\le u^2+u+2,
$$

impossible for $u\ge3$. Therefore every cycle must also contain a component with actual exponent at least four. It need not be at a large base. The staged Lean files in that handoff have not been compiled or audited here.

## 7. Reproduction and review

Run in a fresh directory with the four linked source files. The lift lists are regenerated, so no large data file is needed. The runs here used GCC 14.2, Python 3.12.16 and SymPy 1.14.0. Keep Python assertions enabled.

```sh
g++ -O3 -std=c++17 -fopenmp majority_lifts_20261221.cpp -o lifts
g++ -O3 -std=c++17 -fopenmp majority_digits_20261221.cpp -o digits
OMP_NUM_THREADS=8 ./lifts 1000000 > lifts.txt
OMP_NUM_THREADS=8 ./digits > cross.txt
python3 verify_majority_cycles_20261221.py --dual
python3 verify_majority_exit_20261221.py
```

* [First enumeration](majority_lifts_20261221.cpp) and [independent enumeration](majority_digits_20261221.cpp).
* [Graph checker](verify_majority_cycles_20261221.py) and [output](majority_cycles_20261221.log).
* [Exit checker](verify_majority_exit_20261221.py) and [output](majority_exit_20261221.log).

The graph checker also tests polynomial identities on 9,900 inputs and denominator propagation at 3,000 path steps. These sanity checks are separate from the symbolic arguments. The two C++ implementations independently check the lifts. The two Python programs check different claims.

For background, see [Baragar on Markoff–Hurwitz descent](https://www.numdam.org/item/CM_1994__94_1_1_0/) and [Bibby, Vyncke and Zelinsky on divisor-sum pairs and the associated directed graph](https://math.colgate.edu/~integers/v115/v115.pdf). Neither is cited for the cycle exclusions here.

**Remaining problem.** One case left by this argument has three large bases with full orders and simultaneous high valuations in (6). A useful intermediate target is to exclude the single index-three edge. In that case the modulus in Section 4 falls below $Y^2$, so the two-term parity comparison needs additional arithmetic information. Even exclusion of all strict-majority cycles would leave paths that branch among smaller contributions.
