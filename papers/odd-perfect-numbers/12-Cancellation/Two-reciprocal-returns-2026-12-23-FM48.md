# Two reciprocal returns per prime and an effective finiteness theorem

23 December 2026 · FM48 · ChatGPT research draft for Jacob A. Sussman's MathSlop project

[Cancellation series](README.md) · [Previous result](Two-step-returns-2026-12-23-FM47.md) · [Checker](verify_FM48_20261223.py) · [Output](Two-reciprocal-returns-2026-12-23-FM48.log)

## 1. Result

Suppose $\sigma(N)=2N$. For each prime $p\mid N$ write $a_p=v_p(N)$, $S_p=\sigma(p^{a_p})$, and
$h_{pq}=v_q(S_p/\gcd(2,S_p))$. Draw the directed edge $p\to q$ if $h_{pq}>0$. A reciprocal edge has its reverse present. For each source retain up to **two** reciprocal edges. Count each remaining directed edge once, regardless of its valuation. Let $r$ be that count. All edges, retained or otherwise, still count in the arithmetic equations.

**Theorem.** For each integer $r_0\ge0$, there is an explicit computable $F(r_0)$ such that every perfect number admitting a selection with $r\le r_0$ satisfies

$$
\boxed{\quad N\le F(r_0)\quad\text{or}\quad N=2^{p-1}(2^p-1),\quad 2^p-1\text{ prime}.\quad}
$$

For $r_0=0$ only the even family occurs, as shown in §3.1. For odd perfect numbers §5 bounds the count of exact squares $p^2\parallel N$ by $21(1+2r_0)$. The bound in §7 depends only on the **number** of omitted links. It uses no bound on their primes or exponents. Thus along any unbounded sequence of odd perfect numbers the minimum omitted count must tend to infinity. It is computable row by row as the sum of the outdegree minus the smaller of two and the reciprocal outdegree.

For the product version credit the full unnormalized valuation on each retained edge, and let $K_2=2N/\prod_{\rm retained}q^{v_q(S_p)}$, with the product indexed by $p\to q$. In the odd case $K_2\ge2\cdot3^r$. Thus bounded $K_2$ also implies effective finiteness on the odd side. Minimizing $K_2$ permits choosing the largest two reciprocal powers per row. The proof allows any ties and even fewer choices.

**Scope.** This is an unconditional implication from the specified network property. No uniform upper bound on $r$ is proved. The number of Mersenne primes is immaterial to the implication. The resulting function is too large to serve as a practical search limit. There is no claim of formal verification or priority.

The classical fixed-support-count finiteness result gives useful context ([Heath-Brown's introduction](https://doi.org/10.1017/S0305004100072030)). Here the permitted inputs can start with arbitrarily many vertices and arbitrarily long paths. The task is to control those paths and then the whole support. The proof below is self-contained.

## 2. Why paths suffice

If $2^a\parallel N$, $a\ge1$, write $M=2^{a+1}-1$. Multiplicativity gives $N/2^a=kM$ and $\sigma(kM)=k(M+1)$, since $M$ is odd. The divisors $k,kM$ exhaust the sum, so $k=1$ and $M$ is prime. Conversely these pairs are perfect, with both arrows reciprocal. Henceforth $N$ is odd.

There is exactly one row with an even sum, of valuation one at 2. It is the only odd exponent. Mark its prime and the endpoints of every omitted edge. At most $b=1+2r_0$ vertices are marked. At any unmarked vertex every incident arrow and its reverse are retained. Its degree in the undirected graph of mutually retained edges is therefore at most two. This graph has maximum degree two everywhere. Every unmarked vertex has positive even exponent, and at every odd prime the exact column sum is

$$
\sum_p h_{pq}=a_q.
$$

Every component meets the marks. Otherwise its product of exact powers would be greater than one with all of its divisor sums absorbed internally and no factor of 2, contradicting strict abundancy. Removing the marks therefore leaves at most $2b$ paths, including isolated vertices. Each path uses an edge to a mark and the marks together have at most $2b$ available incidences.

In the interior of a path all incoming and outgoing contributions are between the two neighbors. We next trim a bounded number of positions at the ends. Distance to an end is measured in edges, with an endpoint at distance zero. Put $n_x=a_x+1$ and $G_n(x)=1+x+\cdots+x^{n-1}$.

## 3. Exact local rigidity

### 3.1 Possible lengths

For every interior base $x$, $G_{n_x}(x)$ has just two distinct prime factors. Then $n_x$ is an odd prime or the square of one.

Here are details of the elementary order argument. For each odd prime power $l^j\mid n_x$, the factor $G_l(x^{l^{j-1}})$ has a prime of order $l^j$ for $x$. Indeed any prime dividing $G_l(t)$ either gives order $l$ for $t$, or equals $l$ with $t\equiv1\bmod l$ and occurs exactly once, by binomial expansion. Since $G_l(t)>l$, the order-$l$ option occurs. Taking $t=x^{l^{j-1}}$ proves the assertion. This already excludes $l^3\mid n_x$.

If $l<m$ are two prime divisors of the length, also consider $G_m(x^l)$. Its order-$m$ primes for $x^l$ have order $m$ or $lm$ for $x$. Each prime of order $m$ for $x$ is greater than $l$, and has the same valuation here as in $G_m(x)$, by factoring $x^{lm}-1$. A possible prime $m$ in $G_m(x^l)$ contributes at most once. Since $G_m(x^l)>mG_m(x)$, there must be an order-$lm$ prime too. For the inequality use $G_m(x)<(3/2)x^{m-1}$ and $x^{(l-1)(m-1)}>3m/2$. This makes at least three prime factors, a contradiction. Finally $n_x=l^2$ with $x\equiv1\bmod l$ is excluded by the two order primes and $l$ itself.


#### The zero-omission case is exact

If $r=0$, every perfect number is an even Euclid–Euler pair. Here is a short proof independent of the path estimates.

Suppose otherwise. The undirected graph is connected, since any proper connected component would have integral abundancy strictly between 1 and 2 by the column equations. Let $Q$ be the prime with odd exponent $\alpha$. We have $Q\equiv\alpha\equiv1\bmod4$, by pairing consecutive terms in $S_Q$ and using $v_2(S_Q)=1$.

If $\alpha>1$, choose an odd prime $l\mid(\alpha+1)/2$. In $G_{2l}(Q)$ there are odd prime divisors giving orders $2,l,2l$ for $Q$. Use $(Q+1)/2>1$, $G_l(Q)$ and $G_l(-Q)=(Q^l+1)/(Q+1)$ respectively. The last two factors exceed $l$ since $Q\ge5$, and the order argument in §3.1 applies also to $-Q$. All divide $S_Q$. Three distinct targets are impossible.

Thus $\alpha=1$ and $Q$ has exactly one supplier. By reciprocity it has degree one. In a connected graph of maximum degree two this forces a path. There are at least three vertices, since two odd primes give abundancy below $(3/2)(5/4)<2$. At the other end a regular leaf $x$ has a regular neighbor $y$. Consequently
$$
S_x=y^s,\qquad x^{a_x}\mid S_y,\qquad v_x(y^s-1)=1 .
$$
The last equality follows from $G_{a_x+1}(x)-1$. Let $d$ be the order of $y$ modulo $x$. It divides $s$ and $n_y$, and $v_x(y^d-1)=1$. Hence
$$
2\le a_x\le v_x(y^{n_y}-1)=1+v_x(n_y)
$$
by odd-prime lifting, since $d\mid x-1$. To see the lifting directly, powering an integer congruent to one modulo $x$ by $x$ raises the valuation of its difference from one by exactly one, by binomial expansion. Powering by an exponent coprime to $x$ leaves it unchanged. By §3.1 the only options are $n_y=x,x^2$, so $d=1$. The squared length is excluded when $y\equiv1\bmod x$, while length $x$ gives $v_x(S_y)=1$. Both are impossible.

### 3.2 Incoming units

At distance at least two the incoming exponents at $x$ split as

$$
\boxed{(1,a_x-1)\quad\text{up to order}.}
\tag{1}
$$

For if each neighbor $y,z$ paid at least two units, then $y^{n_y}\equiv z^{n_z}\equiv1\bmod x^2$. Neither length is divisible by $x$. In fact §3.1 would then require length $x$ or $x^2$ and a base congruent to 1 modulo $x$. The first case pays only one unit and the second is excluded. Hence the order modulo $x^2$ of the product $S_x=y^u z^v$ divides $\operatorname{lcm}(n_y,n_z)$, prime to $x$. Yet $S_x\equiv1+x\bmod x^2$ has order $x$. This contradiction uses both neighbors simultaneously. It works with unequal exponents.

### 3.3 Prime lengths alternate

At distance at least three the length is prime. Otherwise $n_x=l^2$ and the factors $G_l(x),G_l(x^l)$ are coprime since $x\not\equiv1\bmod l$. Indeed a common prime must divide $l$ by reducing the second factor modulo the first. Each factor must be a power of a different neighbor. Both are 1 modulo $x$. For either neighbor $y$, its exponent $u$ in $S_x$ is $1$ or $a_y-1=n_y-2$ by (1). Thus $\gcd(u,n_y)=1$. From $y^u\equiv y^{n_y}\equiv1\bmod x$ follows $y\equiv1\bmod x$. The two neighbors therefore each send only one unit to $x$ by §3.1, forcing $a_x=2$, impossible for a squared length.

At distance at least four the two neighboring lengths are equal. The congruence $y^u z^v\equiv1\bmod x$ implies that $y^u$ and $z^v$ have the same order. As just seen these orders equal those of $y,z$ and divide the respective prime lengths. If both are one then $a_x=2$ and both neighbors exceed $x$, impossible since $yz>x^2+x+1$. Thus both orders are the same prime $n_y=n_z$, and $x\equiv1\bmod 2n_y$.

Trim four vertices at both ends, or all vertices of shorter paths. Keep segments of at most two vertices as singletons. In any longer remaining segment the lengths alternate by the equality of the neighboring lengths. If both alternating lengths were $l$, take a middle vertex with both neighbors in the segment. It would be 1 modulo $l$, hence would have to send to the prime $l$, yet both its neighbors are 1 modulo $l$. This proves that the two lengths are distinct. All longer segments alternate two distinct even exponents $A>B\ge2$, with $A\ge4$. Each base of exponent $A$ is 1 modulo $2(B+1)$ and conversely.

### 3.4 Only one change of direction

Call a vertex of exponent $a\ge4$ left-fed or right-fed according to the side supplying $a-1$. A right-fed vertex followed by a left-fed one in the list of such vertices is impossible.

First suppose they are adjacent, with bases $x,y$ and exponents $a,e$. Then $x^{a-1}\mid S_y$ and $y^{e-1}\mid S_x$. The other factor at each source is at least 3, so $2x^{a-1}<y^e$ and $2y^{e-1}<x^a$. But

$$
\frac{x^{a+1}+y^{e+1}-1}{x^{a-1}y^{e-1}}
$$

is a positive integer by the two divisibilities. It is less than $x^2/y^{e-1}+y^2/x^{a-1}$. Each term is smaller than $1/2$, since for example $y^{e-1}>(2x^{a-1})^{3/4}\ge2^{3/4}x^{9/4}>2x^2$.

Otherwise they are separated by a single square $v^2$. With $x,y$ their bases, $G_3(v)=(xy)^{A-1}$. Also $(xy)^{A+1}\equiv1\bmod v$ by reciprocity of the two arrows. Since $A-1,A+1$ are coprime, $xy\equiv1\bmod v$. But $1<xy<v$ since $A-1\ge3$. Again impossible.

The word of directions therefore consists of left-fed vertices followed by right-fed ones. Split between those parts if needed and reverse the latter. Each remaining vertex of exponent at least four receives its larger contribution from the left in the oriented path, with the cut neighbor still counted at an endpoint. Squares have unit contributions from both sides. Remove low endpoints if $B=2$, keeping them separately. If $B>2$, separate any endpoints of exponent $B$ as well. Thus we can work with strings
$$
p_0,q_0,p_1,q_1,\ldots,q_{m-1},p_m
$$
of exponents $A,B,A,B,\ldots,A$. Empty or one-vertex pieces need no argument. Writing $a_i=a_{x_i}$, for consecutive bases $x_i,x_{i+1}$ in a string the payment to the right has exponent $a_{i+1}-1$, and that to the left has exponent one. For each internal index we have the exact identity

$$
G_{a_i+1}(x_i)=x_{i-1}x_{i+1}^{a_{i+1}-1}.
\tag{2}
$$

In particular the discussion uses only a constant number of strings and separated singletons per path. The estimates below allow ample room for the trimmed ends.

## 4. A pair of steps contracts logarithmic size

We prove the following path estimate, using base-2 logs except where $\ln$ is displayed.

**Lemma.** If at least three bases of a string are at most $X$, with $X\ge16$, then the entire string has at most $400\log_2 X$ vertices.

Put $L=\log_2 X$. We can suppose $m\ge3$, since shorter strings already satisfy the conclusion. Define
$$
F_i=\log_2(x_{i+1}^{a_{i+1}-1}/x_i),\quad
D=(A-1)(B-1),\quad c=\frac{B}{D-1},\quad H_j=\log_2 p_j .
$$
Equation (2) gives $F_i-F_{i-1}=\log_2(S_{x_i}/x_i^{a_i})>0$ and the total variation is at most one because the product of all abundancies is 2. Eliminating the intermediate base gives
$$
D H_{j+1}=H_j+F_{2j}+(B-1)F_{2j+1}.
\tag{3}
$$
Here $D\ge3$, $0<c\le1$ and $c(A-1)\le3$.

Some $p_j\le X$. Indeed, if $q_j\le X$ then $p_{j+1}^{A-1}\le S_{q_j}<2X^B\le X^{A-1}$. At a small $p_j$ the flow on the following edge lies between $-L$ and $(A-1)L+1$ using $q_j^{B-1}\le S_{p_j}$. If it is the last $p_m$, use the preceding edge instead and $q_{m-1}\le S_{p_m}$. Thus all flows lie in
$$
[-L-2,(A-1)L+2].
\tag{4}
$$
Write $h=cF_0$. In particular $-L-2\le h\le3L+2$.

**Bounding the labels from three small bases.** We have $A\le X^6$. If any $q_j\le X$, use $q_j\equiv1\bmod 2(A+1)$. Otherwise at least three $p_j$ are small. Start at the first such $p_j$, so $j+2\le m$ and $B\le X$ by the congruence at $p_j$. From (3) each next log is a weighted average of the current log and a number between $cF_0$ and $cF_{2m-1}$. Hence $H_{j+1},H_{j+2}\le4L$. Subtracting two steps of (3),
$$
D|H_{j+2}-H_{j+1}|\le4L+B\le2X.
$$
Distinct integer bases at most $X^4$ have base-2 logarithms separated by at least $X^{-4}$. Thus $D\le2X^5$ and $A\le D+2\le X^6$.

This contraction alone would still allow a huge first prime. The next step uses the same middle prime in two distinct divisibility equations.

## 5. Controlling the other end by lifting a congruence

Put $W=4X^A$. For $x=p_j$ with $1\le j\le m-1$, write $w=q_{j-1}, y=q_j, z=p_{j+1}$. We will prove
$$
x\le W^{20}.
\tag{5}
$$
By (4), $1/W\le R=y^{B-1}/x\le W$. Equation (2) and the two adjacent valuations give
$$
w y^{B-1}=G_{A+1}(x),\qquad
w^{B+1}\equiv1\pmod{x^{A-1}},\qquad y^{B+1}\equiv1\pmod x.
$$
Since $(1-x)G_{A+1}(x)=1-x^{A+1}$, for $T=y^{B+1}$ this forces
$$
T^{B-1}(1-x)^{B+1}\equiv1\pmod{x^{A-1}},\qquad T\equiv1\pmod x.
\tag{6}
$$

**Case $B\ge4$.** As $x\equiv1\bmod 2(B+1)$, $B-1$ is invertible modulo $x$. There is a unique lift of the indicated root modulo $x^3$. Indeed a change by $j'x^i$ at step $i\ge1$ changes the polynomial by $(B-1)j'x^i$ modulo $x^{i+1}$. Substitution to second order gives
$$
(B-1)^2T\equiv (B-1)^2+(B^2-1)x+B(B+1)x^2\pmod{x^3}.
\tag{7}
$$
If $x>W^{20}$ the right side is positive and below $x^3$, since $B<A<W$. But $T=(Rx)^{(B+1)/(B-1)}\le(Wx)^{5/3}<x^2$, placing the positive left side strictly below the right. This proves (5).

**Case $B=2$ gives an absolute obstruction.** In fact an exact square $y^2\parallel N$ cannot occur at distance at least five from both ends of an unmarked path. Write its five consecutive bases as $w,x,y,z,t$. The central three are in the trimmed segment, so $x,z$ have the same exponent $A\ge4$ by §3.3. Applying equality of neighboring lengths at $x,z$ gives $a_w=a_t=2$ as well.

The square $y^2$ receives one unit from each side. At either neighbor the square sends either one unit or $A-1$. It cannot send $A-1$ to both by §3.4. If it sends just one unit to $x$, then $w$ supplies $A-1$ to $x$. We have $wy=G_{A+1}(x)$ and $w^3\equiv1\pmod{x^{A-1}}$. Thus (6) gives
$$
y^3\equiv 1+3x+6x^2\pmod{x^3}.
$$
We have $x\equiv1\bmod 6$ and $x\ge7$. The right side is positive, even, and strictly less than $x^3$. As $y$ is odd, this forces $y>x$. The same implication holds on the other side. Sending one unit to both would force $y>x,z$ and $y^2+y+1=xz$, which is impossible.

By reflecting the path we may therefore assume that $y$ sends one unit to $x$ and $A-1$ to $z$. We have $y>x$ and
$$
y^2+y+1=xz^{A-1},\qquad z^{A+1}\equiv1\pmod y.
$$
Reducing the first equation modulo $y$ and multiplying by $z^2$ gives $z^2\equiv x\pmod y$. Hence
$$
d=\frac{z^2-x}{y}
$$
is an even integer. It is positive since $x<y$ and $z^2\ne x$. Thus $z^2>2y$. Now $xz^3\le y^2+y+1<2y^2<z^4/2$, so $x<z/2$. Also $y>z$, since $y\le z$ would give $y^2+y+1\le z^2+z+1<xz^3$. Thus $0<d<z$. But reducing $d^2(y^2+y+1)$ modulo $z^2$ gives
$$
z^2\mid x^2-xd+d^2,\qquad 0<x^2-xd+d^2\le\max(x^2,d^2)<z^2.
$$
This contradiction proves the obstruction. In particular a string of §4 with $B=2$ and $m\ge3$ is impossible since its first internal square lies at distance at least five. This settles the remaining case of (5).

**Corollary for squares.** In every odd perfect number, the number of primes occurring to exponent exactly two is at most $21(1+2r_0)$ if $r\le r_0$. If there is at most one distinct even exponent above two, the **entire** number of distinct primes is at most $23(1+2r_0)$.

Indeed, at most ten positions per path are within four edges of an end. If at most one even exponent above two occurs, a path of length at least twelve vertices has two adjacent positions at distances at least five. One would be a square by strict alternation, which is impossible. Thus each path then has at most eleven vertices. Add at most $b$ marked vertices to the contributions from at most $2b$ paths.

Returning to the path lemma, (5) gives $H_1\le20\log_2 W\le X^9$. No estimate on the size of $p_0$ is needed.

## 6. Closing the length estimate

Take $k=\lceil16L\rceil$, $\delta=X^{-8}$ and $M=2^h$. At each application of (3) the previous log has coefficient $1/D$. After $k$ steps starting at $H_1$, every remaining $H_j$ lies in
$$
[h-\delta,\ cF_{2m-1}+\delta]\subseteq[h-\delta,h+1+\delta]
$$
because $2X^9\,3^{-k}\le\delta$. We can assume $n=m+1>2k+2$. Since $M\le4X^3$ we have $M\delta<1/1000$. If $M<10$, the remaining distinct bases $p_j$ are all at most 21, which suffices.

Otherwise $M-0.01\le p_j\le2.01M$ on this suffix. Also $q_j\ge M-0.01$ there when defined, since
$$
\log_2 q_j=(F_{2j}+H_j)/(B-1)\ge (A/B)h-\delta\ge h-\delta .
$$
Apply the contraction again from index $j_0=1+k$, now using only the variation on this suffix. After another $k$ steps the remaining $H_j$ have range at most $c(F_{2m-1}-F_{2j_0})+2\delta$. In **natural** logs the range is therefore at most
$$
\frac{2n}{M-1.01}+2\delta,
$$
by $\ln I(v^a)\le1/(v-1)$ and $c\le1$. But all $p_j$ are 1 modulo $2(B+1)$, so consecutive values in sorted order are at least 6 apart. Their natural log range is at least
$$
\frac{6(n-2k-2)}{2.01M}.
$$
Multiplying by $M$ and using $M\ge10$ gives $2.98(n-2k-2)\le2.23 n+0.01$, whence $n\le10(k+1)$. The string has $2n-1\le400L$ bases. This proves the lemma.

## 7. From paths to an explicit bound on the whole number

Separate the two smallest bases of each string as singleton groups, leaving at most one further group. If its least base is $u$, the path lemma with $X=\max(16,u)$ bounds its size by $400\log_2\max(16,u)$. Singletons obey the same bound. Thus each group has at most $1600\sqrt u$ members. This conversion uses only $\log_2\max(16,u)\le4\sqrt u$.

We may take
$$
g=50(1+2r_0)
$$
as an upper bound on the number of groups. Indeed, per path at most eight trimmed vertices, four further endpoints and two strings of up to three groups each suffice. Very short segments can be left as singletons. Include also each marked vertex separately. This accounts for at most $b+2b(8+4+6)\le g$ groups with $b=1+2r_0$.

The following argument uses only this group-size condition and odd perfection. It avoids compactness and gives an explicit, very large bound.

**Two events per prime.** Sort the distinct integers $p$ and $p^{a_p+1}$ for all bases in increasing order. At the first event for $p$, multiply a running rational $V$, initially 1, by $p/(p-1)$. At its second event multiply by $1-p^{-(a_p+1)}$, restoring the exact abundancy. Each step multiplies the denominator by at most the event value before reduction.

Until the last event, $V\ne2$. If some factors are still in the limiting form $p/(p-1)$, each costs at least one factor of 2 in the denominator, while completed rows supply at most one factor of 2 in total. Hence $v_2(V)\le0$. With no unfinished factor the completed rows are a proper subset and their abundancy is strictly below 2. Moreover $V\le\prod p/(p-1)\le3$ since $\prod_{j=3}^\infty(1-j^{-2})=2/3$ and the full abundancy is two.

If $j$ events have occurred and their product is at most $P_j$, then $|\ln(V/2)|\ge1/(3P_j)$ by rational separation and the mean value theorem. Let $t$ denote the next event. Each of at most $j$ unfinished factors needs a logarithmic correction at most $2/t$. For bases not yet introduced, the sum of $1/p$ in a group of minimum $u$ is at most $1600\sqrt u/\max(u,t)\le1600/\sqrt t$. Thus
$$
\frac1{3P_j}\le|\ln(V/2)|\le\frac{2j}{t}+\frac{3200g}{\sqrt t}.
$$
In particular define
$$
P_0=1,\qquad T_{j+1}=[6P_j(j+1600g)]^2,\qquad P_{j+1}=P_jT_{j+1}.
\tag{8}
$$
By induction each next event is at most $T_{j+1}$ and the running product at most $P_{j+1}$.

**Bounding the number of events.** Order groups by their least prime. Set
$$
L_0=0,\qquad L_{i+1}=L_i+3200\lceil\sqrt{T_{L_i+1}}\rceil,\qquad
F(r_0)=P_{L_g}.
\tag{9}
$$
The first $i$ groups generate at most $L_i$ events. Indeed the least prime of the next group must appear by event $L_i+1$, since no later group has yet begun. Its minimum is at most $T_{L_i+1}$, and its members have exactly two events each. This proves the induction. The product of all event values exceeds $N$, proving the theorem.

The formula is intended as a termination proof. Even storing its intermediate integers quickly becomes impractical. There is no claim of an efficient enumeration.

## 8. How much information was needed?

The one-choice argument in [FM47 §5](Two-step-returns-2026-12-23-FM47.md) charged each reverse factor on long directed cycles. That charge can vanish completely along a chain of mutually retained edges. Here we use the exact two neighboring powers twice. The low-order congruence forces an exponent split in §3, and the same middle prime at its next required precision gives (6). When $B=2$, the lift forces $y>x$ on a side receiving only one unit from $y$. Substituting the next row then produces the impossible positive multiple of $z^2$.

For a local comparison, $\sigma(3^4)=11^2$ and $\sigma(5^4),\sigma(71^4)$ supply one 11 each. The total column exponent agrees, but there are different numbers of suppliers. At capacity four even the number of suppliers and total alone allow both $(2,2)$ and $(1,3)$. At the clean vertices of §3.2 only the second profile survives. These tests concern the stated local hypotheses.

This is a transfer of the common-observation and recursive compatibility questions in [Recursive ATG](../../recursive-atg/README.md) and [The Analytic Geometry of Proofs](../../analytic-geometry-of-proofs/README.md). Reversing a path and regrouping the two-step affine maps do not change the retained identities when the direction is tracked. Composition multiplies the slopes and adds the appropriately scaled offsets. The powers of $D$ in an exact composition have bit length linear in the number of steps times $\log_2 D$. The logarithms here express real inequalities on positive rational quantities. They are never rounded to certify divisibility. The congruences are necessary consequences in integer residue rings, with the only inverse in (7) justified explicitly.

Given a factored input, reciprocity needs both directions, and the two largest eligible powers can be kept in a single pass over each paired row with deterministic tie breaking. There is no branching over all path orientations or assignments. Once unmarked interiors are found, the splits determine an orientation with at most one change. The exceptional groups and the two-event estimate incur the much larger cost of (8)–(9). No statement about proof complexity classes enters the number theory.

**Next obstruction.** A third mutually retained neighbor permits degree-three branching and three residues with product one. The argument forcing equal neighboring prime lengths then needs a replacement. A useful intermediate target is to prove that most such vertices force distinct additional omitted incidences, or to bound their contribution without treating each as a new marked vertex. On the two-choice problem itself, sharpening the enormous recurrence could give a usable lower bound on $r$ as a function of $N$.

### A check on weakening the constraints

For $(A,B)=(4,2)$ the primes $x=37$, $y=28537$ give an odd integral $k=458796159$ in the cubic congruence of §5. Yet $y$ does not divide $G_5(x)$. The lifted constraint is necessary here and cannot replace the actual row. Here $k=(y^3-1-3x-6x^2)/x^3$. The two-site argument uses both the quotient and the adjacent geometric sums.

### Reproduction

Run the following in the directory of this note using Python 3.9 or later with assertions enabled.

~~~sh
python3 -B verify_FM48_20261223.py
~~~

Compare stdout with [the recorded output](Two-reciprocal-returns-2026-12-23-FM48.log). Checks include finite arithmetic, exact polynomial congruences, abstract orientations, examples testing the precision of the lifting conditions, rational estimates and event orderings. They do not enumerate odd perfect numbers or verify the general proof formally.
