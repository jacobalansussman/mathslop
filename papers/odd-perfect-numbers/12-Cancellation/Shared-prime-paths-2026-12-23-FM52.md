# How long can two large prime powers keep sharing smaller rows?

23 December 2026 · FM52 · ChatGPT research draft for Jacob A. Sussman's MathSlop project

[Series](README.md) · [FM51](Mixed-branching-2026-12-23-FM51.md) · [Checker](verify_FM52_20261223.py) · [Output](Shared-prime-paths-2026-12-23-FM52.log)

## Main result

Suppose $\sigma(N)=2N$ with $N$ odd. As in FM51, put $p^{a_p}\parallel N$, $n_p=a_p+1$, $G_n(X)=1+\cdots+X^{n-1}$ and $S_p=G_{n_p}(p)$. Put $M_{pq}=v_q(S_p)$ for odd primes. Draw $p\to q$ if $M_{pq}>0$. Count the arrows with no reverse by $r$, once per ordered pair. No restriction is placed on reciprocal degree or valuation.

The odd column sums are exactly $a_q$, with zero outside the support. The factor 2 occurs just once, at the unique base $Q$ with odd exponent $\alpha$. Pairing summands gives $Q\equiv\alpha\equiv1\bmod4$. Write

$$
 P=\{Q\}\cup\{p\ne Q:a_p\ge6\},\quad
 s=|P|,\quad T=\sum_{p\in P}\tau(n_p).
$$

Here $\tau$ counts positive divisors. Call the remaining bases low. Their exact exponents are 2 and 4. The distinction concerns exponents only, with no ordering assumed on the primes.

There is a special cost $E$ only when $5\in P$, $Q\ne5$ and $Q\to5$ is one-way. In that case put

$$
 E=\min\left(v_5(Q+1),\
 \gcd\left(n_5,\operatorname{lcm}\big(\{15\}\cup\{n_p:p\in P,\ p\notin\{5,Q\}\}\big)\right)\right).
$$

Otherwise put $E=0$.

**Theorem.** With the explicit absolute constant $A=2^{10000}$, put

$$
 F=A(s+1)^6,\qquad
 J=2^{2000}+4+2r+59T+2\cdot4^4 A(s+1)^4+4(626+r+T+E).
$$

Then

$$
 \boxed{\omega(N)\le s+500J(1+F).} \tag{1}
$$

In particular $\omega(N)\ll (1+r+T+E)^{10}$ with an absolute computable constant. Thus bounded $r,T,E$ imply effective finiteness. One may use $N<(12W)^{2^{2W}-1}$ with $W$ the right side of (1), by the elementary two-event argument in [FM51, §5](Mixed-branching-2026-12-23-FM51.md).

The point of (1) is that **there is no input counting how many low primes touch two or more members of $P$**. Even at fixed $s$, the members of $P$ and their exponents can vary in size. FM51 alone left the count of shared low neighbors as a free parameter. At $s=1$ FM51 already gives a far better bound.

One useful specialization allows all regular lengths to be arbitrary primes. Then [FM51, §1](Mixed-branching-2026-12-23-FM51.md) gives $\tau((\alpha+1)/2)\le2r+2$, so $T\le 2(s-1)+4r+4$. In this specialization fixed $r,s$ suffice whenever the exceptional arrow to 5 is absent or the indicated gcd is bounded. In particular, **at bounded $r$ there are only finitely many odd perfect numbers with all regular exponents in $\{2,4\}$ apart from at most one prime whose exponent is $\ell-1$ for an arbitrary prime $\ell$**. Indeed $s\le2$, and if 5 is that one prime the gcd in $E$ is at most 15. The Euler exponent is unrestricted.

More generally if all regular lengths are squarefree, set aside the $s-1$ higher regular bases in applying FM51 §1. Each remaining Euler target has length 3 or 5, and all its other returning neighbors have squarefree order. Thus $\tau((\alpha+1)/2)\le 2(r+s-1)+2$. In the one-exception corollary this permits any squarefree exceptional length with a bounded number of prime factors.

This is an informal proof draft. It uses a published quantitative Subspace Theorem and the two specified arguments in FM51, whose local hypotheses are checked below. No abc hypothesis or complexity conjecture is used. No general finiteness, nonexistence, priority or formal verification claim is made.

## 1. The uniform approximation estimate

We use Evertse and Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://annals.math.princeton.edu/2013/177-2/p04), Annals of Mathematics 177 (2013), 513–590, [§3, Theorem 3.1, pp. 523–524](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=11). We spell out the reduction to fixed systems to specify what is uniform as the primes change.

Let $S$ contain the real place and at most six finite rational primes. At each place choose a pair of linear forms from $X,Y,X-Y,X-\zeta Y$ with $\zeta$ a third or fifth root of unity, with determinant of absolute value one there. We use only the pairs below. For coprime positive integers $a,b$ and $H=\max(a,b)>1$, suppose

$$
 \prod_{v\in S}\prod_{i=1}^2
 \frac{|L_{iv}(a,b)|_v}{\max(|a|_v,|b|_v)}
 \le H^{-2-\delta},\qquad \delta=1/1000. \tag{2}
$$

Assume each factor is at most one. The finite norms have $|p|_p=1/p$, with one extension fixed at each place. For a fixed system, at most $A$ distinct ratios $a/b$ satisfy these conditions.

Indeed for nonzero factors write them $H^{-c_{iv}}$. Round the $c_{iv}$ down on the grid $1/28000$, capping each first at $2+\delta$. The sum before rounding is at least $2+\delta$, and rounding loses at most $14/28000$. Reduce some grid entries if necessary to make the sum exactly $2+1/2000$. A zero factor can instead be assigned the cap at once. There are at most $56029^{14}$ systems. The negatives of the resulting entries meet (3.4)–(3.5) of the cited paper with $\varepsilon=1/2000$. The remaining parameters can be taken as $K=\mathbb Q$, dimension two, $R=10$, $D=4$, $H^*=1$, $A_v=1$. The vectors are rational, so the Galois maximum over conjugates of the vector in (3.7) changes nothing. The determinant normalization is one. Roots of unity have height one.

The height threshold in (3.9) is $2^{4000}$. A proper linear subspace in dimension two contributes at most one ratio. Including small heights by direct counting and bounding each logarithm in (3.10) by 30 gives at most

$$
 2^{8002}+56029^{14}\cdot10^9\,2^4\,2^{14}\,2000^3\,30^2 < A .
$$

In particular this is a bound on the **number** of distinct rational ratios per fixed choice of the primes and forms. It gives no usable upper bound for their individual heights. The different choices will be counted explicitly.

### First application to product size

For low $x$ write

$$
 B_x=\prod_{p\in P}p^{M_{xp}}.
$$

A row with only reciprocal arrows has at most four targets by the exact incoming column at $x$. For these rows,

$$
 \#\{x:B_x>x^{1+\delta}\}\le 2\cdot4^4 A(s+1)^4. \tag{3}
$$

Fix the exponent 2 or 4 and the subset of at most four primes occurring in $B_x$. Apply (2) to $(x,1)$ with $(X,Y)$ at infinity. At each selected $p$ take $(X-\zeta Y,Y)$, choosing $\zeta$ of order $n_x$ so that $|x-\zeta|_p=p^{-M_{xp}}$. This works for $p\ne n_x$ by the factorization of $G_{n_x}$ into distinct roots modulo $p$ at the chosen extension. More explicitly the root $x\bmod p$ of exact order $n_x$ lifts uniquely, and all other factors are units. For $p=n_x$, divisibility requires $x\equiv1\bmod p$ and the valuation in $G_p(x)$ is one. Use $(X-Y,Y)$, which gives at least that much divisibility. Thus the product in (2) is at most $1/(x B_x)$. There are at most $4^4$ root choices, and at most $(s+1)^4$ choices of the set, by padding a sorted list. This proves (3).

## 2. Paying for the exceptional prime 5

We bound the number of low rows supplying 5 by $4(626+r+T+E)$. If 5 is absent or low the column itself suffices. Suppose $5\in P$. Every low contribution to 5 has multiplicity one and comes from a fourth power. At most $r$ come without a reverse. The number of distinct odd outputs of 5 is at most $625+(a_5+1)/4$ by splitting at $625=5^4$ and using $S_5<5^{a_5+1}$.

A regular member $p\in P$ other than 5 can supply 5 only when $p\equiv1\bmod5$, since $n_p$ is odd. The payment is then $v_5(n_p)$. If $Q\ne5$, its order modulo 5 cannot be four when it supplies 5. Its contribution is at most $v_5(n_Q)+v_5(Q+1)$. These statements follow by binomial lifting. The length terms sum to at most $T$.

If $t=v_5(Q+1)>0$ and 5 returns, put $Q=c5^t-1$ with $c$ even. Then $5^t<Q$ and $d=\operatorname{ord}_Q5>t$. If $d\le2t$, the congruence $5^{d-t}\equiv c\bmod Q$ is impossible since both sides are strictly below $Q$ and have opposite parity. Thus $2t<d\mid n_5$, so $t\le a_5/2$. When $Q=5$ the extra term is absent. Therefore

$$
 a_5\le r+625+(a_5+1)/4+T+a_5/2+t_*,
$$

where $t_*=v_5(Q+1)$ only for the exceptional one-way arrow, and is zero otherwise. This gives the desired allowance with $t_*$ in place of $E$.

For the other bound in the minimum, discard at most $r$ low sources with any one-way output. Each remaining $x$ supplying 5 receives from it. In this exceptional case $Q\equiv-1\bmod5$ and $x$ has exponent 4. Hence $Q\nmid G_5(x)$, as a prime factor different from 5 must be 1 modulo 5. The Euler length may therefore be left out of the lcm. In $S_x\equiv1\bmod x$ the factor 5 occurs once. Every other factor returns, with order dividing either 15 or its own length in $P$. Therefore $\operatorname{ord}_x5$ divides the gcd in the definition of $E$. If that gcd is $g$, the product of all these distinct $x$ divides $5^g-1$. Their count is less than $2g$ since $3^2>5$. This proves the second bound and justifies the minimum. The one-way exception is real as a proof obligation. We have no claim that either term of the minimum must stay bounded.

## 3. Removing a bounded set of low vertices

Initially mark the following low vertices, taking the union.

* Bases at most $2^{2000}$, endpoints of one-way arrows, and the low suppliers of 3 if 3 is low.
* All low suppliers of 5 and all rows from (3).
* All low vertices with only reciprocal links and exactly one neighbor in $P$.

For the last item, if the sole neighbor in $P$ is $p$, the order $m=\operatorname{ord}_x p$ divides $n_p$ and $15M_{xp}$. Indeed all other targets return from low rows. Each prime $x$ of this group divides $p^m-1$. For fixed $p,m$ their distinct product divides $(p^m-1)/2$, and the product of their exact abundancies is at most two. Hence

$$
 p^{\sum_x M_{xp}}\le\prod_x S_x< p^{4m},\qquad
 M_{xp}\ge m/\gcd(m,15).
$$

This is the grouped height argument of FM51. It costs at most $59T$ vertices, independent of the sizes of the orders. In particular at most $J$ vertices have been marked.

Every unmarked square has no neighbor in $P$. Two such neighbors would exhaust its column and force $B_x=S_x$, excluded by (3). Two unmarked squares cannot touch because both would be $1\bmod3$, hence would supply 3. If 3 is low this was marked, and if 3 is in $P$ it contradicts the absence of a neighbor there. Similarly two unmarked fourth powers cannot touch, since both would supply 5. Here and below the small primes themselves are marked if low.

Now mark every still unmarked fourth power with no neighbor in $P$. Each must touch an initial mark. Otherwise all its neighbors are unmarked squares. If a square $y$ received two copies from this fourth power $x$, it could only supply $x$. So $S_y=x^b$ and $y^2\mid S_x$ imply $S_y^5\equiv1\bmod y^2$, contradicting $S_y^5\equiv1+5y\bmod y^2$ for $y>5$. Thus all these squares occur once in $S_x$. We have $x\equiv1\bmod3$ and $x\not\equiv1\bmod5$. Each $y\equiv1\bmod5$ and $y\not\equiv1\bmod3$. In particular $x\bmod30$ is $7,13$ or $19$ and $y\bmod30$ is 11. Reducing $S_x$ modulo 3 forces odd degree, at most four by its column. A single neighbor would equal $G_5(x)\equiv1\bmod x$ and could not return. Three neighbors would split the column as $(2,1,1)$, precisely the impossible system in [FM51, §3, equation (8)](Mixed-branching-2026-12-23-FM51.md). This is the local arithmetic input from that draft.

By the column bound four, the second marking adds at most $4J$ vertices. Delete all marks and $P$. What remains is bipartite, alternating squares and fourth powers, of degree at most two. Every remaining fourth power has at least two neighbors in $P$. Thus the remaining components are paths, isolated vertices or cycles.

**Each component needs a marked low neighbor.** Otherwise multiply the rows inside it. Cancel every internal payment against the corresponding column. The outgoing product to $P$ is at most $\prod_x x^{1+\delta}$ over its fourth powers. Incoming payments from $P$ are at least $\prod_x x^2$ over those same vertices. Squares have no contact with $P$. This makes the component abundancy at most one, impossible. In particular a cycle cannot occur because every vertex on it already uses all its capacity. There are at most $20J$ remaining components.

## 4. The arithmetic along a path

Write the successive fourth-power bases as $x_i$, with square base $y_i$ between $x_i$ and $x_{i+1}$. A fourth power with a fourth power on both sides in this list has exactly two neighbors in $P$. Its column of four is full, one unit from each neighbor. Each intervening square has column two, one from either side. In particular, writing $B_i=B_{x_i}$, we have

$$
 G_5(x_i)=B_i y_{i-1}y_i,\quad
 1<B_i\le x_i^{1+\delta},\qquad
 G_3(y_i)=x_i x_{i+1}. \tag{4}
$$

The last equality is used only where **both** fourth powers have the full split just proved. To ensure this, trim the first and last fourth powers of the list before applying the path argument. The central equation in (4) for a retained fourth power still holds with the two original squares.

Suppose $u,x,v$ are consecutive retained fourth powers, and write $l,y$ for the intervening squares, so that $G_3(l)=ux$, $G_3(y)=xv$. If $u<x$ then $l<x$, so

$$
 y>x^{2-\delta},\qquad x^{2.9}<v<x^8. \tag{5}
$$

Indeed $v> x^{3-2\delta}$, while $y<G_5(x)<(3/2)x^4$. The same argument applies after reversing the path. A peak is impossible. The list consists of at most two increasing runs when read outward from its minimum.

### The signed residue matters

On an increasing run $u<x<v$, the two residues of $l,y$ are nontrivial cube roots modulo $x$. If they differ, $B_x\equiv1\bmod x$. With $B_x=1+tx$ this gives $1\le t\le x^\delta$ and

$$
 0\equiv t^4G_5(x)\equiv t^4-t^3+t^2-t+1\pmod {B_x}.
$$

The last expression is positive and at most $t^4<B_x$. Therefore the two roots agree and $B_x\equiv l\bmod x$. Since $l<x$ and $B_x$ is supported on $P$, equality $B_x=l$ is impossible. We get the exact representation

$$
 B_x=t_x x+l,\qquad 1\le t_x\le x^\delta,\qquad
 e_x=\frac{l}{t_x x}>0. \tag{6}
$$

The positive remainder is essential. In particular we have retained a specific neighbor, even though the individual high-prime factors in $B_x$ may exchange roles.

## 5. Applying simultaneous approximation a second time

Number an increasing run $1,\ldots,L$. Take a central position $i$ with $4\le i\le L-2$, and again use $u=x_{i-1},x=x_i,v=x_{i+1}$. The extra positions ensure that each of the three centers in (6) has an incoming growth estimate (5). For each $z\in\{u,x,v\}$ with predecessor $w$, the intervening square base is between $\sqrt{wz}-1$ and $\sqrt{wz}$. Since $w<z^{10/29}$ and $z>2^{2000}$,

$$
 z^{-0.51}<e_z<z^{-0.30}. \tag{7}
$$

Put $I_j(z)=G_j(z)/z^{j-1}$. The three exact row equations at $l,x,y$ give

$$
 u v B_x^2=x^6 I_5(x)^2 I_3(l)I_3(y).
$$

Thus the following **rational number** is forced by three consecutive products supported on $P$ and their three small integer quotients.

$$
 \boxed{
 R_i=\frac{B_u B_v t_x^6}{B_x^4 t_u t_v}
 =\frac{(1+e_u)(1+e_v)}{(1+e_x)^6}
 I_5(x)^2 I_3(l)I_3(y).
 } \tag{8}
$$

The exponent six cancels the scale of $x$. The largest remaining relative correction has a definite sign. More precisely,

$$
 u^{-0.60}<R_i-1<u^{-0.25}. \tag{9}
$$

For the lower bound, $(1+e_x)^6\le1+7u^{-0.87}$ and $7u^{-0.87}<u^{-0.51}/4$. All abundancies exceed one. This gives $R_i-1>u^{-0.51}/2$. For the upper bound, $l,y>u$ by the growth estimates and $I_j(a)<1+2/a$ at these bases. So $R_i\le(1+2u^{-0.30})^6<1+20u^{-0.30}$. The stated weaker bounds follow at the cutoff. Successive ratios on the run are strictly decreasing since $x>u^{2.9}$ and $2.9/4>0.60$.

Write $R_i=a/b$ in lowest terms, and let $S_f$ be the union of the supports of $B_u,B_x,B_v$. There are at most six primes in $S_f$. Write $a',b'$ for the parts of $a,b$ outside $S_f$. We have $x<u^8$, $v<u^{64}$ and

$$
 H=\max(a,b)\le u^{80},\qquad
 a'b'\le t_x^6t_u t_v\le u^{113\delta}. \tag{10}
$$

For the height, the numerator before reduction has exponent at most $65(1+\delta)+48\delta$ in base $u$, and the denominator at most $32(1+\delta)+65\delta$. These estimates allow all common factors and all repeated uses of the same primes.

Use $(X-Y,Y)$ at infinity and $(X,Y)$ at the primes of $S_f$ in (2). The product there is

$$
 \frac{(a-b)b}{a^2}\frac{a'b'}{ab}
 =\frac{(a-b)a'b'}{a^3}
 \le H^{-2}(R_i-1)a'b'
 \le H^{-2-\delta}.
$$

The last step uses $1/4-113\delta>80\delta$. All factors are at most one. For fixed $S_f$ the number of possible ratios is at most $A$. There are at most $(s+1)^6$ choices of $S_f$. Since the ratios are distinct **within this run**, there are at most $F$ tested positions and $L\le F+5$. A ratio is allowed to recur on a different path. We have not charged it globally only once.

There are at most $2F+10$ retained fourth powers per path and two trimmed fourth powers. Including the squares gives at most $4F+25$ low vertices per component. The bound applies to short and isolated components as well. Therefore

$$
 \omega(N)\le s+5J+20J(4F+25)=s+J(505+80F).
$$

Since $F\ge1$, this is at most $s+500J(1+F)$, proving (1).

## 6. What the bound removes and what remains

For a low prime with two high neighbors, $p^b q^c$ can have small order even when neither factor does. Replacing the combined congruence by two independent ones is invalid. The first application of (2) limits the cases in which the whole high product is especially large. Most of the remaining shared vertices must then lie on paths or use an already counted boundary. The second application works on a ratio of three products. The changing prime sets cost six labels per position, and repeated ratios across different paths cost the number of components. This is the operative transfer from the [recursive ATG](../../recursive-atg/README.md) and [proof geometry](../../analytic-geometry-of-proofs/README.md) programs.

All directed payments remain integers throughout. In (4) the exponents one follow from the joined columns. Testing each arrow separately would not imply them. Reversing a path preserves the arithmetic once the increasing direction is chosen. Forming linear combinations of separate rank counts or postulating nilpotence under exchange would not justify the order, size or sign in (6)–(9). We use a rational vector only after exhibiting the exact positive integers defining its coordinates. The non-Archimedean estimates bound valuations of those same coordinates. No field reduction is used to reconstruct an integer equality.

For a supplied factorization table, the bookkeeping uses at most $\omega(N)^2$ integer entries. Constructing (8) directly takes a constant number of products of integers of bit length $O(\log N)$. We count sets and exponent grids in the proof without generating a search tree of all assignments at successive positions. The theorem bounds the number of subspaces, without listing the exceptional lines. No fast algorithm for obtaining the factorization table or searching up to the finiteness bound is claimed.

**Open costs.** The result is polynomial in the displayed parameters with an extremely large coefficient. It is uniform in the sizes of the primes once those parameters are fixed. A large power of 5 from a single one-way arrow can still matter, but only in combination with a common length divisor. No unrestricted product of shared large primes appears. The number of one-way links, the number of rows in $P$ and their length divisor counts are still uncontrolled. The estimate on $T$ can sometimes be sharpened by counting only realized orders in §3 and keeping just the $v_5(n_p)$ costs from §2 separately.

A next problem is to bound the number of realized orders that can support even one low neighbor with $m\mid15 M_{xp}$ when many different $m$ occur at the same $p$. Another is to redo the path argument with returning fourth powers that also supply 5. For such neighbors the incoming residues can be fifth roots. The equal-cube-root step giving the small quotient and its positive error in (6) need not follow by the same argument. Establishing either extension would remove an explicit cost in (1).

## 7. Reproduction and boundaries

Run the following with Python 3.9 or later, standard library only, assertions enabled.

```sh
python3 -B verify_FM52_20261223.py
```

Compare with the [output](Shared-prime-paths-2026-12-23-FM52.log). The checks include 2,169 local payments, prime-power lifts, finite residue tests, 81 exact rational examples of (8) and 29,088 component inspections across small alternating graphs. In the rational examples primality, size and integrality are relaxed to test the identity and sign. They are not putative perfect numbers. The checker also verifies numerical margins for the exponent grid and growth argument. It does not prove the Subspace Theorem, verify the imported FM51 obstruction, or exhaust the general argument.
