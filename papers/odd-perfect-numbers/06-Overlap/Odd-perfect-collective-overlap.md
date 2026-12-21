# Counting repeated factors across the whole number

Proof draft · 20 December 2026

## Results and status

Let $n>1$ be odd with $\sigma(n)\le2n$ and $4\nmid\sigma(n)$. Write $\sigma(n)/n=U/D$ in lowest terms. For each $p\mid n$ put $a_p=v_p(n)$ and $f_p=\sigma(p^{a_p})$. At each target $q\mid n$, count the distinct suppliers hitting it to odd multiplicity,
$$
h_q=\#\{p\mid n:v_q(f_p)\text{ odd}\},\qquad
P=\prod_{q\mid n} q^{\min(\lfloor h_q/2\rfloor,\lfloor a_q/2\rfloor)}.
$$
This is the paired product from Odd-perfect-weighted-overlap.md. It allows a source to be used at several different targets, but never twice at the same target. In particular $P^2\mid\gcd(n,\sigma(n))$. Put
$$
Z=\operatorname{rad}(2UDP),\qquad z=\log Z,\quad B=\log(2DP),\quad L=\log n .
$$

**Unconditional.** Section 2 gives a simultaneous inequality for all the exact square components, for arbitrary other exponents. In particular any odd perfect number satisfies $\log\operatorname{rad}P+\sum_{a_p\ge4}a_p\log p+1\gg\sqrt{\log N}$ by (5a). If all exponents are at most two, then
$$
\boxed{ n\le (2Z)^{6+8\log_2(2Z)}. } \tag{1}
$$
Here $\log_2$ is base two. All other logarithms are natural.

**Under rational abc alone**, the argument gives $L\ll Bz$, in particular $B\gg\sqrt{L}$, for arbitrary exponents. It also bounds every individual full prime power by $O(Z^C)$ with an absolute constant $C$.

**Under the truncated height inputs in §4 and rational abc**, as $n$ tends to infinity in this domain,
$$
\boxed{L=o\big(B\log(2+z)\big),\qquad L=o(z^2).} \tag{2}
$$
Section 6 strengthens the second assertion when the numerator is not highly divisible by 3. These are asymptotic implications, with no numerical threshold claimed. In particular, for every fixed $A>0$, all sufficiently large odd perfect $N$ must satisfy
$$
\boxed{\operatorname{rad}P(N)>\exp\!\left(A\sqrt{\frac{\log N\,\log\log N}{\log\log\log N}}\right),\qquad
P(N)>N^{A/\log\log N}.} \tag{3}
$$
The first inequality counts each paired target once, even one with enormous exponent. The second counts disjoint pairs locally. Both bounds use only dimension two in (V), the curve input and abc. Neither requires $3\nmid N$. In the case $3\nmid N$, the earlier abc draft gives a stronger fixed-power bound on $P$ with multiplicity. The point here is to handle all the square-to-square transfers previously left in the factor $J$ and to count distinct primes as well.

These results do not prove the denominator conjecture or exclude all odd perfect numbers. Their remaining possibility is extensive sharing across different sources. No formal verification, independent review or novelty claim. The finite checks are in §8.

## 1. An accounting identity

For a positive integer $v$ let $K(v)=\prod_{q:v_q(v)\,\text{odd}}q$ and put $K_p=K(f_p)$. Let $\lambda$ be the prime of odd exponent in $n$, or 1 if there is none. There is at most one by the condition on the power of 2 in $\sigma(n)$. No exponent can equal 3, since then the divisor sum would be divisible by 4. We have
$$
\prod_{p\mid n}K_p\mid UD P^2\lambda,\qquad K_p\mid Z\lambda. \tag{4}
$$
Indeed at each prime $q$, extend $a_q=0$ outside $n$ and put $v=v_q(\sigma(n))$. Then $h_q\le v$ and $h_q\equiv v\pmod2$. If $a_q=v$, the pairs cover $h_q$ except possibly one copy at an odd exponent. In general $h_q-2\min(\lfloor h_q/2\rfloor,\lfloor a_q/2\rfloor)$ equals $h_q\bmod 2$ when $h_q\le a_q$, and equals $h_q-a_q+(a_q\bmod 2)$ otherwise. Either is at most $|v-a_q|+(a_q\bmod 2)$. This includes 2. The second divisibility follows since each $K_p$ is squarefree.

If $q\mid n$ and $q\nmid Z$, the total incoming valuation is $a_q$. When $a_q$ is even, every incoming valuation is even. When it is odd, exactly one is odd. This follows from the pair cap, also when $a_q=1$.

## 2. Trees of square components

Write $F(x)=x^2+x+1$ and $W=\prod_{p:a_p\ne2}f_p$. Use as vertices the bases of exact squares in $n$. For each such $q\nmid Z$, the two incoming copies must come from one source. Draw an arrow $p\to q$ if that source is a square $p^2$. In this case
$$
F(p)=d q^2,\qquad d\ge3\text{ odd},\qquad 2q^2<p^2 .
$$
Indeed $F(p)$ lies strictly between consecutive squares and is less than $3p^2/2$. Thus there is no cycle, and each vertex has at most one parent. Every root either divides $Z$ or receives its square from a nonsquare component.

Write $I(v)=\sigma(v)/v$. Let $R_0$ be the product of the root primes, and $l$ the maximum number of edges in a path, with zero allowed. Then
$$
R_0^2\mid Z^2 W,\qquad
l\le 2\log_2 R_0,\qquad
\boxed{\prod_{p:a_p=2}p^2\le(2R_0^2)^{l+1}.} \tag{5}
$$
For each vertex, the product of the **squares** of all its children divides $F(p)$. This is where a supplier with many targets is charged only once. For any set of vertices with no two on the same directed path, their squared product is at most $2R_0^2$. Expand from the roots, stopping at the chosen vertices and discarding any branches not needed. The total multiplicative cost is at most $\prod_{p:a_p=2} I(p^2)\le2$. Apply this to each depth to obtain (5).

We will use a cut argument twice. A nonempty set of bases with no incoming factor from the complement has full component product $s$ with $D(s)=\prod_{p\mid s}p^{v_p(D)}$. If all its primes exceed $Z$, this is 1. But every proper divisor $s>1$ is deficient, so this is impossible unless $s=n$ and $n$ is perfect.

**When exponents are at most two.** If $\lambda>Z$ it must have a unique square supplier $p^2$. Suppose $p>Z$ also. The primes above $Z$ have no incoming factor from below or at $Z$, by the strict decrease on square arrows and the location of the supplier of $\lambda$. The cut argument leaves only the full perfect case. In that case any other square divisor sum must have a nontrivial odd kernel because it lies between squares. Its odd kernel primes divide $n$, are all above $Z$, and cannot include $\lambda$. This contradicts (4). With only $p$ and $\lambda$ the abundancy is below $15/8<2$. Therefore $p\le Z$, and always $\lambda\le(3/2)Z^2$. The product $W$ is at most $2 Z^2$. Hence $R_0\le 2Z^2$ from (5). More precisely each root is at most $2Z$, since it divides $Z$ or its square divides $W$. Thus $l\le2\log_2(2Z)$. Also $2R_0^2\le4Z^4\le(2Z)^4$ and $\lambda\le(2Z)^2$. Substitution proves (1).

**A version with arbitrary exponents and no height input.** Put $Y_4=\prod_{a_p\ge4}p^{a_p}$ and $T_*=2ZY_4$. Then
$$
\boxed{n\le T_*^{8+5\min\{v_3(\sigma(n)),\,4\log_2 T_*\}}.} \tag{5a}
$$
Indeed $\lambda\le 2T_*^2$. The only case to check is $\lambda>T_*$ of exponent one. Every higher power has divisor sum at most $3Y_4/2<T_*$. Thus $\lambda$ has a square supplier. If its base also exceeded $T_*$, the cut above $T_*$ would have no incoming factor. The full perfect case would then have no higher powers and was excluded in §2. Thus $\lambda\le 3T_*^2/2$. The product of the nonsquare components is at most $2T_*^2Y_4\le T_*^3$, so $W\le4T_*^2 Y_4$. Then $R_0^2\le4Z^2 T_*^2 Y_4=T_*^4/Y_4\le T_*^4$ and $2R_0^2\le T_*^5$. Apply (5) and use both $l\le4\log_2 T_*$ and $l\le v_3(\sigma(n))$ as proved in §6. This gives (5a). For a perfect number this forces either the distinct paired primes or the high powers to contribute at least a constant times $\sqrt{\log N}$ in log mass, with no abc assumption. If $27\nmid N$ it gives the explicit $N\le(4Y_4\operatorname{rad}P)^{18}$.

## 3. Bounding the nonsquare components with abc

Use the positive rational abc inequality in the [MIT statement of the abc input](https://math.mit.edu/~drew/abc/index.html), with $\epsilon=1/1000$. In particular $c\ll c^\epsilon\operatorname{rad}(abc)$ for coprime positive $a+b=c$. The proof needs only this implication. Write $X=p^a$ for a full component. Apply this to $1+(pX-1)=pX$, using $pX-1=(p-1)f_p$ and $\operatorname{rad}(v)^2\le vK(v)$. It gives
$$
X\ll p^2(pX)^{2\epsilon}K_p.
$$
For $a\ge4$ this implies $X^{2/5}\le K_p$ except for a fixed finite set of prime powers. Indeed $1-2/a-2\epsilon(1+1/a)>2/5$. Thus $X\ll K_p^{5/2}$ uniformly. The finitely many exceptions can also be absorbed **once** when multiplying, since components have distinct bases.

**Bounding the possible unpaired prime.** We claim $\lambda\ll Z^{C_0}$ for an absolute $C_0$. This is immediate when $\lambda\le Z$, or when its exponent is at least 5, since $\lambda\nmid f_\lambda$ gives $K_\lambda\mid Z$ by (4). Otherwise $\lambda\parallel n$ and $\lambda>Z$. Its unique supplier is $X=p^a$, with $a$ even. All other high powers have $K_r\mid Z$ and hence their divisor sums are at most $T=C_1Z^{5/2}$ with $C_1$ an absolute constant chosen so $T\ge Z$. If $\lambda\le T$ we are done.

If $p>T$ too, take the set of all primes above $T$. No smaller or equal base can send a factor to this set. For any target there other than $\lambda$ a square source would have to send two copies, and would be larger than the target. All remaining high sources below the cut have divisor sums bounded by $T$. For $\lambda$ the unique supplier lies above the cut. As in §2, the only possible full perfect case would have at most two primes. Indeed a third prime could only be a square base and its divisor sum would have to be a square by (4). This proves $p\le T$.

A small base might still have an enormous exponent. Write $f_p=d\lambda$. Since the total incoming valuation at $\lambda$ is one, $K(d)K(\lambda+1)\le Z^2$ by (4) and uniqueness. The preceding abc estimate for $X$ now gives
$$
d\ll p^2(pX)^{2\epsilon}Z.
$$
To bound $X$ itself put $t=v_p(\lambda+1)$ and
$$
u=p^{a+1-t},\qquad v=((p-1)d-1)/p^t,\qquad w=(p-1)d(\lambda+1)/p^t.
$$
Here $t\le a$ since $\lambda+1\le f_p+1<p^{a+1}$. Then $u+v=w$ with $v$ a positive integer and $p\nmid w$, so the triple is coprime. Also $w\ll pX$. Thus
$$
\frac{pX}{p^t}\le w\ll (pX)^\epsilon p^2 v\sqrt{d(\lambda+1)K(d)K(\lambda+1)}
\ll (pX)^\epsilon p^2\frac{pd}{p^t}\sqrt X\, Z.
$$
Substitute the bound for $d$ to obtain $X^{1/2}\ll p^4 Z^2(pX)^{3\epsilon}$. As $p\le X^{1/2}$ this gives $X\ll(p^4 Z^2)^{9/4}$ and hence $\lambda\ll Z^{27}$, with absolute implied constants. This closes the claim.

It follows that every individual nonsquare component, and every root of the forest, is polynomially bounded in $Z$. The same follows for all descendants. Moreover
$$
\sum_p\log K_p\le\log(UDP^2\lambda)\ll B,
\qquad \sum_{a_p\ne2}\log(p^{a_p})\ll B. \tag{6}
$$
Here $z\ll B$ since $U\le2D$. To see the second bound multiply the high-power inequalities above and include the possible exponent-one component separately. Now $\log R_0\ll B$ by (5), and $l\ll z$ by the individual root bound. Consequently $L\ll B z$ under abc alone.

## 4. Contraction along a single arrow

Use two consequences of the bounded-degree truncated Vojta statement as conditional inputs. The [original preprint, Theorem A](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026) and the [restatement in Theorem 1.6](https://hexagonmath.org/pdf/2612.01683v1) specify the degree, discriminant and exceptional set quantifiers. For the first consequence see also [the specialization in §2.1, (V)](https://hexagonmath.org/pdf/2612.01710v1).

* For fixed $d$ and rational $0<\eta<1$, outside a fixed proper algebraic subset of $(\mathbb P^1)^d$, integer coordinates $t_i>1$ satisfy
$$
\left(\prod_i t_i\right)^{1-\eta}\ll_{d,\eta}
\operatorname{rad}\left(\prod_i t_i(t_i-1)\right). \tag{V}
$$
* On a fixed smooth projective geometrically integral curve $C$ over a number field $k$, let $E$ be a reduced divisor with $2g-2+\#E(\bar k)>0$, where $g$ is the genus. For points $x$ of degree at most four over $k$ avoiding $E$ on reduction outside a fixed finite set of places, each fixed rational function $b$ on $C$ satisfies
$$
h(b(x))\ll 1+\frac{\log|\operatorname{Disc}(k(x))|}{[k(x):\mathbb Q]}. \tag{C}
$$
Here $h$ is the absolute logarithmic height. Indeed use the ample log canonical bundle $K_C+E$ itself as the big bundle and tolerance $1/2$. The truncated counting term is bounded, the exceptional subset is finite, and the height of $b$ is bounded above by a constant times an ample height plus a constant. All constants can depend on these fixed data.

**Claim.** For fixed $0<\rho<1$, if $p,q$ are odd primes with $q^2\mid F(p)$ and $p^\rho\le q<p$, then
$$
\log p\ll_\rho 1+\log K(F(p))+\log K(F(q)). \tag{7}
$$

Suppose otherwise. Take an unbounded sequence on which $K(F(p))K(F(q))=p^{o(1)}$. Apply (V) to $(p^3,q^3)$ with rational $0<\eta<\rho/6$. The radical on the right is at most
$$
p^2 q^2\operatorname{rad}(F(p))\operatorname{rad}(F(q))/q
\ll p^3 q^2 \sqrt{K(F(p))K(F(q))}.
$$
The division by $q$ is justified because the prime $q$ occurs both as a coordinate base and in $F(p)$. Off the exceptional set we would have $q\ll(pq)^{3\eta}p^{o(1)}$, impossible. The remaining pairs lie on finitely many fixed curves and points, since the map taking two cubes is finite. Both coordinates tend to infinity.

**Handling the curves.** At each pair use the algebraic integers
$$
s=2p+1+2\sqrt{F(p)},\qquad t=2q+1+2\sqrt{F(q)}.
$$
Their respective conjugates are $-3/s,-3/t$, so they are units away from 3. Put
$$
R(y)=(y-3/y-2)/4,\qquad R(s)=p,\quad R(t)=q.
$$
This is a finite map from the multiplicative group to the affine line, since $y^2-(4R(y)+2)y-3=0$ and $1/y$ is then integral as well. Pull back the exceptional curves by $(R(s),R(t))$. Choose a geometrically irreducible component containing infinitely many of the lifted pairs, defined over a fixed number field $k$. Let $C$ be the normalization of its projective closure. Both functions $s,t$ are nonconstant. Discard the finite singular and intersection loci. The points $x$ on $C$ then have
$$
k(x)=k(s,t)=k\big(\sqrt{K(F(p))},\sqrt{K(F(q))}\big).
$$
The degree over $k$ is at most four. The logarithm of the absolute root discriminant is $O_k(1+\log K(F(p))+\log K(F(q)))$. At each nontrivial quadratic step adjoining $\sqrt m$, the relative discriminant divides $(4m)$ by the order generated by that square root. Apply the discriminant tower formula.

Take $E$ to be the reduced union of poles of
$$
s,\quad 1/s,\quad t,\quad 1/t,\quad d=F(R(s))/R(t)^2.
$$
The first four values are integral away from 3. The last is an integer by hypothesis. Thus the points avoid $E$ outside a fixed finite set of places. More explicitly, spread the curve and these five maps to $\mathbb P^1$ over the ring of integers after excluding finitely many primes. The closure of each pole set maps to infinity there, which the integral values avoid.

If $2g-2+\#E(\bar k)>0$, apply (C) with $b=R(s)$ to bound $\log p$ by $O_k(1)+o(\log p)$, a contradiction. The divisor already has at least two points from zeros and poles of $s$. The sole remaining possibility is genus zero with two points. Over $\mathbb C$ put them at $0,\infty$ in a coordinate $v$. Necessarily
$$
s=\alpha v^i,\qquad t=\beta v^j,\qquad \alpha\beta\ne0,\quad i,j\in\mathbb Z\setminus\{0\}.
$$
On the punctured line $d$ has no pole. Every zero of $R(t)$ there must therefore be a zero of $F(R(s))$. But $R(t)=0$ at $t=3,-1$, whose inverse images have two distinct absolute values of $v$. In contrast,
$$
16 F(R(s))=(s+3/s)^2
$$
vanishes only at $s^2=-3$, whose inverse images have just one absolute value of $v$. This excludes the last case and proves (7). The use of $d$ as an integral function is essential. The argument handles exceptions for (7) specifically.

## 5. From contraction on one arrow to the total mass

Fix $0<\rho<1$. Call an arrow $p\to q$ slow if $q\ge p^\rho$ and fast otherwise. For every slow arrow with $p$ sufficiently large in terms of $\rho$, (7) gives
$$
\max(\log K_p,\log K_q)\ge c_\rho\log p
$$
for some $c_\rho>0$. Charge $\log q$ to an endpoint meeting this bound. Each child has at most one incoming arrow. At a common parent the sum of all its children's logarithms is at most $\frac12\log F(p)\le 2\log p$. The finitely many smaller parents contribute $O_\rho(1)$ altogether. Thus all slow children have total log mass $O_\rho(B)$ by (6), including arbitrarily large branching.

Along every path the base log starts at most $Cz$ by §3, decreases on each step, and is multiplied by less than $\rho$ at each fast step. It stays at least $\log 3$. Group **only** children of fast arrows by the number of fast arrows on the path to them, including the final arrow. In each group no vertex is an ancestor of another. By (5) each group has total log mass $\le\log R_0+\frac12\log 2\ll B$, independently of $\rho$. The number of groups is at most $1+\log(C'z)/\log(1/\rho)$ with $C'$ absolute and large enough.

Add the roots and all nonsquare components using (6), and double the square base logs. This gives
$$
L\le C_\rho' B+C''B\frac{\log(2+z)}{\log(1/\rho)}, \tag{8}
$$
with $C''$ independent of $\rho$. As $n\to\infty$ we have $z\to\infty$, since bounded $Z$ bounds every prime power by §3 and hence bounds $n$. Divide by $B\log(2+z)$, take a limit superior for fixed $\rho$, then let $\rho\downarrow0$. This proves the first part of (2). No uniform estimate on the exceptional sets as $\rho$ varies was used.

## 6. Counting distinct primes

There is a short route requiring only the dimension-two case of (V), the curve input and abc. Write
$$
n_Z=\prod_{p\mid n,\,p\mid Z} p^{a_p},\qquad b=\omega(n_Z).
$$
Since $D\mid n_Z$ and $P^2\mid n_Z$, we have $B\le\log 2+\tfrac32\log n_Z$. The individual bound of §3 gives $\log n_Z\ll bz$. Also $b!\le Z$ so $b\ll z/\log(2+z)$, for example by retaining the last half of the factorial. Thus
$$
B\ll z^2/\log(2+z).
$$
Together with §5 this proves $L=o(z^2)$. In particular this deduction does not require height estimates in growing dimension.

**Further saving with (V) for all fixed dimensions.** In fact
$$
B=o\left(\frac{z^2}{\log(2+z)}\right). \tag{9}
$$
This allows the use of just one fixed $\rho$ in (8) to obtain the second part of (2). Fix $d\ge2$ and $\eta=1/24$. For $d$ distinct components of $n_Z$ use the coordinates $t_i=p_i^{a_i+1}$, writing $Y=\prod p_i^{a_i}$ and $R_*=\prod p_i$. Each $p_i$ already divides $Z$, and $\prod(p_i-1)\le R_*$. Every prime outside $Z\lambda$ has even valuation in every $f_{p_i}$ by (4). Its contribution to the radical is therefore covered by the square root of the product of the $f_{p_i}$, which is at most $\sqrt{2Y}$. Hence off the exceptional set
$$
(YR_*)^{1-\eta}\ll_d Z\lambda R_*\sqrt{2Y},\qquad
Y^{1/2-2\eta}\ll_d Z\lambda .
$$
Here $R_*\le Y$. In particular $\log Y\le C z+O_d(1)$ with $C$ independent of $d$ by §3.

One can take disjoint ordered $d$-tuples outside the exceptional set until fewer than a constant depending only on $d$ remain. Indeed choose a nonzero polynomial vanishing on the affine exceptional locus and multiply it by the Vandermonde polynomial. The result cannot vanish on an entire Cartesian grid with more distinct values per coordinate than its maximum individual degree, by repeated univariate interpolation. The $t_i$ are distinct by unique factorization. Repeat on the unused values. The last $O_d(1)$ components contribute $O_d(z)$. Consequently
$$
\log n_Z\le (b/d)(Cz+O_d(1))+O_d(z).
$$
Divide by $z^2/\log(2+z)$, first let $z$ tend to infinity and then let $d$ grow. This proves (9).

For an odd perfect number $N$, $U=2$ and $D=1$, hence $Z=2\operatorname{rad}P$ and $B=\log(2P)$. Since $P^2\mid N$, $z\le B\le \log 2+L/2$. Substituting in (2) gives the second inequality in (3) and the weaker first inequality with just $\sqrt{\log N}$ in the exponential.

### A stronger bound from the prime 3
 In the forest, every child $q$ is $1\bmod 3$. Indeed $9\nmid F(p)$ for every integer $p$ and the order of $p$ modulo a prime $q\ne3$ dividing $F(p)$ is three. Thus every child contributes exactly one factor of 3 to $F(q)$. The total number of arrows is at most $v_3(\sigma(n))$. For a perfect $N$ this is $v_3(N)$. Even under abc alone, (5) and (6) give
$$
\log N\ll (1+v_3(N))\log(2P).
$$
This recovers a fixed-power lower bound on $P$ along any family with $v_3(N)$ bounded. Under abc we also have $v_3(N)\ll z$ by §3. The contraction estimate handles the unbounded case too.

Return to (7) and (8). Suppose $v_3(U)$ is bounded by a fixed constant, as for perfect numbers. Then the **total** number of children is $O(z)$ since $v_3(\sigma(n))\le v_3(n)+v_3(U)$ and §3 bounds $3^{v_3(n)}$ by a fixed power of $Z$. A child reached after $j$ fast arrows has log base at most $Cz\rho^j$. Thus the $j$th group of fast children has log mass at most
$$
C_2\min(B,z^2\rho^j)
$$
with $C_2$ independent of $\rho$. For $0<\rho\le1/2$, split at $j_0=\lceil\log^+(z^2/B)/\log(1/\rho)\rceil$, with $\log^+ t=\max(0,\log t)$. The first $j_0$ groups cost at most $C_2Bj_0$, and the remaining geometric tail costs at most $C_2 B$. Including the other components gives
$$
L\le C_{3,\rho} B + C_4\,\frac{B\log(1+z^2/B)}{\log(1/\rho)}. \tag{8a}
$$
The function $t\log(1+z^2/t)$ is increasing for $t>0$ by differentiation. Using just $B\le C_5 z^2/\log(2+z)$ from the start of §6, the numerator on the right is $O(z^2\log\log z/\log z)$ for large $z$. The implied constant here is independent of $\rho$. Divide (8a) by this scale, take a limit superior for fixed $\rho$, and then let $\rho$ tend to zero. It follows that
$$
\boxed{L=o\left(z^2\frac{\log\log z}{\log z}\right).} \tag{8b}
$$
For perfect $N$, $\sqrt L<z\le L$ eventually by (2) and $P^2\mid N$. Thus $\log z\ge\tfrac12\log L$ and $\log\log z\le\log\log L$. Equation (8b) implies $\log\operatorname{rad}P=z-\log 2$ grows faster than $\sqrt{L\log L/\log\log L}$. This is the first inequality in (3). In particular the strengthening needs no estimate uniform in the dimension of (V). The separate saving (9) is optional.

## 7. A deletion that preserves both kinds of overlap

Consider any unbounded sequence of odd perfect numbers tending to infinity. Then $k=\omega(N)\to\infty$. For completeness, if $k$ stayed bounded on a subsequence, take a further subsequence with fixed $k$, each ordered base fixed or tending to infinity, and exponents on fixed bases fixed or tending to infinity. The varying bases give limiting abundancy 1. Each fixed base with unbounded exponent contributes $p/(p-1)$, of negative 2-adic valuation. The product of fixed finite components contributes at most one factor of 2 in its numerator. Thus if any exponent on a fixed base tends to infinity the limiting rational product cannot be 2. In the remaining case the fixed product would be a proper perfect divisor, also impossible.

At each prime $q\mid P$, choose disjoint pairs of distinct suppliers realizing its exponent in $P$, and mark one pair at that prime. Deleting a single full component can destroy a given pair only at one of three positions, its two suppliers or its target. A surviving pair is still admissible in the divisor since the exponents at the target and both suppliers are unchanged. Over all deletions the sum of lost log weights for all chosen pairs is at most $3\log P$. For the marked pairs the sum is at most $3\log\operatorname{rad}P$.

Among the $d=\lfloor(k-1)/2\rfloor$ smallest nonspecial full components choose one minimizing the sum of the two fractional losses, with any zero denominator omitted. Each loss is at most $6/d$ of its total by averaging. Write $x=p^a$ for this component, $m=N/x$. There are at least $(k-1)/2$ components at least as large as $x$, so $x\le N^{2/(k-1)}$. Thus
$$
\begin{aligned}
\log P(m)&\ge (1-6/d)\log P(N),\\
\log\operatorname{rad}P(m)&\ge (1-6/d)\log\operatorname{rad}P(N),\\
\log m&=(1-o(1))\log N.
\end{aligned} \tag{10}
$$
In particular the two lower bounds in (3) pass simultaneously to these $m$ under the same hypotheses, with arbitrary fixed $A$. The deletion rule itself is elementary.

The integer $m$ is odd and deficient with $4\nmid\sigma(m)$. Since $a$ is even, the reduced numerator and denominator are $U(m)=2x$ and $D(m)=\sigma(x)<3x/2$, with $p\nmid m$. Also $H(m)=m/\operatorname{rad}m\ge\sqrt{m/\lambda}$. The special component $y=\lambda^{a_\lambda}$ satisfies $y\sigma(y)\mid 2N$ by coprimality, so $\lambda<\sqrt{2N}$. Hence
$$
\frac{H(m)}{D(m)^5}>
(2/3)^5 2^{-1/4}N^{1/4}x^{-11/2}\longrightarrow\infty. \tag{11}
$$
In particular these deletions eventually violate both $H\le10^{16}D^3$ and $H\le10^{22}D^5$. The earlier Odd-perfect-quintic-reduction.md addresses an individual $N$ with a possibly different choice of deletion. The gain here is retaining almost all the paired overlap simultaneously in both senses. Equations (10) and (11) by themselves assume no height inequality.

### What would suffice next

Here is a narrower asymptotic target. For odd deficient $m$ with $4\nmid\sigma(m)$, reduced numerator twice an even prime power of a prime outside $m$, and $H(m)>10^{22}D(m)^5$, try to prove
$$
\log\operatorname{rad}P(m)\le C\sqrt{\frac{\log m\,\log\log m}{\log\log\log m}}
$$
for some fixed $C$. This is an open proposed upper bound. Combined with the conditional lower bound and (10)–(11) it would give finiteness of odd perfect numbers. An effective threshold and a remaining finite exclusion, or an argument covering individual numbers, would still be needed for nonexistence. An upper bound of this form on the entire unrestricted family of deficient integers has no justification here. No reverse implication for Ore's harmonic divisor conjecture is deduced.

## 8. Reproduction and review

Run `python3 verify_collective_overlap.py` with Python 3.10 or newer. It uses integer arithmetic and exact fractions. The checks cover 4,080 local parity patterns and the explicit all-exponent inequality (5a) on both grids. For each eligible input the program recomputes paired products after every deletion, and checks the fast groups at five rational choices of $\rho$ by taking integer powers. The reduced numerator and denominator are separately factored to double-check $Z$ for $n<10^{12}$. The first exponent grid has 3,134 eligible integers, 262 with $P>1$ and no forest arrows. The second has 407 eligible integers, 170 with $P>1$ and 242 arrow occurrences, with maximum depth and maximum branching both two. The grids may overlap. Two additional prescribed examples are

* $n=(7\cdot67\cdot45589\cdot3720275077)^2$, with $3720275077\to45589\to67\to7$.
* $n=(7\cdot67\cdot13\cdot686117)^2$, with $686117\to13$, $686117\to67$ and $67\to7$.

These are deficient examples exercising the proof mechanism. The checks are finite tests of arithmetic, local identities and graph estimates. They do not test the height inputs, the removal of the exceptional curves, or the asymptotic statements. Highest priorities for independent review are the uniformity of (C) in the varying fields, the reduction argument for the poles of $d$, and the independence from $\rho$ of the last coefficients in (8) and (8a).
