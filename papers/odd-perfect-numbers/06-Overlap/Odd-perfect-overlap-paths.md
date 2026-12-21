# Which shared primes can cancel in a closed chain?

Research draft · 20 December 2026

## Main result and scope

Write $F(p)=p^2+p+1=\sigma(p^2)$ for prime $p$. For odd primes separate the inputs into two classes
$$
 A:\ p\not\equiv1\pmod3,\quad G(p)=F(p), \qquad
 B:\ p\equiv1\pmod3,\quad G(p)=F(p)/3.
$$
In both classes all prime factors of $G(p)$ are $1\bmod3$. Indeed $3$ occurs in $F(p)$ exactly once for class B and never for A, and at any other prime divisor the order of $p$ is three. In this note a source qualifies if $G(p)$ is a prime or a product of two **distinct** primes. Write it as $qr$, allowing $q=1$ when $G(p)$ is prime. Make an undirected edge between $q$ and $r$ labeled by $p$. The vertex 1 is an auxiliary endpoint.

**Unconditional claim for review.** The graph for each class separately is a forest. Thus no product of a nonempty finite collection of distinct qualifying $G(p)$ in a single class is a square. There is also a quantitative upper bound for internal cancellation. For any finite set of these sources in one class, write
$$
\prod G(p)=E J^2,\qquad E\ \text{squarefree},\qquad
S(E)=\sum_{q\mid E,\ q\ {\rm prime}}(\log q)^2.
$$
Then
$$
\boxed{\log J\le c\, S(E),\qquad c=4\ \text{in A},\quad c=50000\ \text{in B}.} \tag{1}
$$
All logs are natural unless explicitly base two. The constants are deliberately loose. Even an arbitrarily long path of matched factors is controlled by the primes left unmatched. No height conjecture is used. The length estimate in §4 deserves separate review.

**Limits.** The two classes can produce cycles together. Section 6 gives four explicit prime squares whose divisor sums multiply to a square, with all four shared primes realized inside an odd deficient integer. Section 7 uses Linnik's theorem to rule out a subpower upper bound for shared primes on the whole deficient family. These examples satisfy the cubic denominator bound. They do not refute the restricted conjecture from the preceding draft. No formal verification, independent review or priority claim is made.

## 1. Class A

Orient each edge toward its larger endpoint. If its larger endpoint is $q$, then its label $p$ is less than $q$, since $p^2<F(p)<q^2$. Two distinct such labels $p,r$ give $q\mid (p-r)(p+r+1)$, so $p+r+1=q$. This is impossible modulo 3. Both labels are $2\bmod3$ except for the single possible label 3. Thus indegrees are at most one. A cycle would have two incoming edges at its largest vertex. There are no parallel edges since $G$ increases within the class.

Every simple path consists of at most two increasing segments when read from its minimum towards its ends. Along such a segment, suppose two consecutive edges have labels $p,r$ and the middle vertex is $q$, so $p<q$. If $q\mid p-r$, oddness forces $r\ge p+2q$. Otherwise $p+r+1$ is an odd multiple of $q$ different from $q$, hence $r\ge2q$. The next endpoint is therefore $F(r)/q>4q$. The first step from 1 need not use this argument. If the endpoints of the whole path are $x,y$ and $M=\max(x,y)$, its length is at most $2+2\log M/\log 4$ and all its vertices are at most $M$. For a nontrivial path $M\ge7$. The sum of logs at interior vertices is at most $4(\log M)^2$.

## 2. Class B as a problem about integer vectors

Use the quadratic form, its polarization and an integer height
$$
Q(u,v)=u^2+3uv+3v^2,\quad
T(V,W)=Q(V+W)-Q(V)-Q(W),\quad h(u,v)=u+v.
$$
Work with primitive vectors in the closed first quadrant. They satisfy $h^2\le Q\le3h^2$. Call an endpoint eligible when its norm $Q$ is $1,3,q$ or $3q$ for a prime $q\equiv1\bmod3$. Connect eligible endpoints of different types, one with first coordinate divisible by 3 and one without, when
$$
|\det(V,W)|=1,\qquad T(V,W)\equiv3\pmod4. \tag{2}
$$
The coordinate test follows from $Q(u,v)\equiv u^2\bmod3$. The graph may include extra edges. We only need an embedding of the lifted prime edges.

### Why each prime edge lifts in both directions

Let $\zeta=(1+i\sqrt3)/2$. The norm of $a+b\zeta$ is $a^2+ab+b^2$. This ring is Euclidean for the norm since rounding the two real coefficients of a quotient gives squared error at most $3/4$. In particular unique factorization applies. Its units give rotations by multiples of 60 degrees. With conjugation the sector $0\le b\le a$ gives one representative of each orbit. The change $(a,b)=(u+v,v)$ is unimodular and gives $Q$ on our quadrant.

Each occurring prime $q$ has a factor $z$ of norm $q$ dividing $p+\zeta$. To see this, the integer $q$ divides $(p+\zeta)(p+\bar\zeta)$ and divides neither factor since the coefficient of $\zeta$ is a unit integer. Thus $q$ is reducible in the ring and splits into two factors of norm $q$. One divides $p+\zeta$. All elements of norm $q$ are associates of one of the two conjugates, so the sector representative is unique. For $q=1$ use $z=1$. There is also a unique representative of norm $3q$ since $3$ ramifies, with $1+\zeta$ of norm 3 and its square equal to $3\zeta$. In coordinates if $Q(u,v)=q$, then $Q(3v,u)=3q$.

For $G(p)=qr$ in class B, let $w=(p+\zeta)/z$. The vectors for $\bar z,w$ have norms $q,3r$. Since $\overline{\bar z}\,w=p+\zeta$, their determinant is 1 and their polarization is $2p+1\equiv3\bmod4$. They can be moved into the same closed sector by a **common** rotation and possible conjugation. Indeed their inner product is positive, and a sector wall strictly between them would contain a primitive vector of norm 1 or 3. In the unimodular basis of this pair that vector would have two positive integral coefficients, giving norm at least $q+3r+2p+1>3$. This is impossible. Thus (2) holds on the unique representatives. Interchanging $q,r$ gives the other lift.

Consequently a simple cycle on primes and possibly 1 lifts to a simple cycle of vectors by alternating the two types, going around twice if the original length is odd. A simple path lifts to a simple path. It suffices to analyze the vector graph.

## 3. A five-interval subdivision and an obstruction modulo 7

Order rays by slope. Consider any interval between a unimodular pair $B,R$ of the two types, with $B$ having first coordinate divisible by 3. The order below is from $B$ to $R$, in either angular direction. Partition the interval at
$$
 B,\quad B+R,\quad 2B+3R,\quad B+2R,\quad B+3R,\quad R. \tag{3}
$$
Consecutive pairs are unimodular and alternate types, so the construction repeats on each of five children. Begin at the axes, $B=(0,1)$ and $R=(1,0)$.

Every unimodular interval of the two types occurs in this subdivision. First, unimodular intervals cannot cross strictly. For a basis $B,R$, an interior primitive ray has positive integral coefficients. A ray strictly beyond one endpoint in the quadrant has opposite-sign coefficients, giving determinant of absolute value at least two with the interior ray. Thus an interval not lying within one child must have both endpoints in the displayed list if it spans more than one child. Among nonconsecutive opposite-type pairs the three pairs at distance three have determinant of absolute value two, leaving only the parent. Recursion terminates for any specified edge, since the sum of endpoint heights strictly increases on descent and an enclosing interval has endpoint heights bounded by the heights of its enclosed edge. Also, any path using proper subintervals from $B$ to $R$ must visit all four intermediate rays of (3).

For a unimodular pair both norms are odd, since $Q$ is odd on each nonzero vector modulo 2. The polarization $T(B,R)$ is odd as well. By bilinearity, the polarizations on the five child edges are all congruent to $-T(B,R)\bmod4$. This small calculation is checked for all 96 invertible ordered bases modulo 4 by the accompanying program.

Suppose a pair satisfying (2) could be bypassed from $B$ to $R$ using only proper subintervals. None of its five child edges meets the sign condition. Hence the bypass must reach all intermediate rays of the five children as well. This requires the following rays $iB+jR$ among those of the first two subdivisions.

| $s$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | $\infty$ |
|---|---|---|---|---|---|---|---|---|
| $(i,j)$ | $(7,9)$ | $(1,6)$ | $(3,2)$ | $(5,3)$ | $(2,3)$ | $(1,4)$ | $(2,9)$ | $(3,7)$ |

Take the linear form $l(u,v)=u-v$ modulo 7. When $l(B)\ne0$ put $s=l(R)/l(B)$, otherwise use $\infty$. The indicated vector has $l=0$, by $i+sj=0\bmod7$ or $j=0\bmod7$ in the infinite case. But
$$
 Q(u,v)\equiv (u-v)(u+4v)\pmod 7.
$$
This vector has norm divisible by 7 and at least $(i+j)^2\ge25$, so cannot be eligible. There is no bypass.

A finite simple cycle of noncrossing edges must have an edge joining its extreme rays. Otherwise the two neighbors of the least ray would both precede the greatest ray, and the edge to the farther neighbor prevents the path between the neighbors avoiding the least ray from visiting the greatest ray. The extreme edge would have a bypass. This proves the forest assertion.

A useful consequence is that a simple path from $B$ to $R$ entirely in their interval has length at most five. For sign 3 only the direct edge can be used. For sign 1 all five child edges have sign 3, and passage forces all their endpoints to be eligible. Each child must then be traversed directly.

## 4. Quantitative control of class B paths

Consider a simple path in the vector graph with endpoints $X,Y$ and put $H=\max(2,h(X),h(Y))$. We prove
$$
 \#\text{edges}\le6344\log_2 H,\qquad h(V)\le25H\quad\text{on the path}. \tag{4}
$$

Mark intervals whose **open** interior contains $X$ or $Y$. These are two possibly overlapping chains, ending as soon as the relevant endpoint is a subdivision ray. For each endpoint the chain is finite. In an interval strictly containing $X$, both bounding heights are at most $h(X)$ by the positive integral coefficient description, and their sum strictly increases along a chain.

In an unmarked interval, any path edges belonging to that interval and its descendants must form a crossing between its endpoints. Indeed no interior vertex can connect strictly outside the interval, and the simple path has neither end in the open interior. By §3 the crossing costs at most five edges and goes at most one subdivision deeper. If the root is unmarked this proves (4). Otherwise charge each marked interval for the edge of that interval if used, and for all edges from its unmarked children and their descendants. Every path edge is counted and each marked interval is charged at most $1+5\cdot5=26$. Every child height is at most five times the larger parent height. This proves the height part of (4).

For length, consider the marked chain for $X$ alone. Internal choices of a child (positions 2, 3, 4 of the five intervals) at least double the smaller height. Each extreme choice retains a pivot endpoint and adds either that endpoint or three times it to the other. Two consecutive extreme choices with different retained endpoints at least double the smaller height together. Collect consecutive extreme choices with the same pivot into runs. If $i$ is the number of internal choices and $j$ the number of runs, then
$$
 i\le\log_2 H,\qquad j\le 2\log_2 H+1 .
$$
Indeed in each block of consecutive extreme choices pair consecutive runs, each pair giving a doubling, with at most one unpaired run per block. There are at most $i+1$ blocks.

A run could have many subdivisions. We bound the number with a nonzero charge. Let $V$ be the retained pivot and let the other endpoints be $U_t=U_0+ctV$ with $c=1$ or $3$, starting at $t=0$. Each seven consecutive $U_t$ include one with $7\mid Q(U_t)$. Use the factorization modulo 7 in §3. At least one of the two independent linear factors is nonzero on $V$ modulo 7, since $V$ is primitive. For $t\ge4$ we have $h(U_t)\ge5$, so that occurrence is ineligible. Thus at most ten consecutive $U_t$ can be eligible.

Remove the pivot from the simple path if present, leaving at most two pieces. In each piece the indices $t$ visited form an interval of integers. Indeed for $i<t<j$, the interval from $V$ to $U_t$ separates $U_i$ from $U_j$, and the only available boundary vertex in this piece is $U_t$. Thus at most twenty of the $U_t$ occur on the path. At a run step, the next interval toward $X$ is marked. A charge at the current interval requires visiting $U_t$ or $U_{t+1}$. The current edge touches $U_t$ and all four off-chain child intervals lie in the strip between those two rays. From that strip the path must reach $X$ in the strict interior of the next interval, so it must touch a strip endpoint. Each visited index can account for at most two steps. Hence each run has at most forty charged steps.

Including a possible terminal node, the charged count for either chain is at most $1+\log_2 H+40(2\log_2 H+1)$. Counting both chains and multiplying by 26 gives at most $52(41+81\log_2 H)\le6344\log_2 H$. This proves (4).

For a lifted nontrivial prime path with endpoints $x,y$ and $M=\max(x,y)\ge7$, we have $H\le\sqrt{3M}$. Every prime on it is at most $3(25H)^2\le1875M$. Hence its interior log sum is at most
$$
6344\log_2 H\cdot\log(1875M)\le50000(\log M)^2.
$$
Here $H\le M$ and $1875<7^4$.

## 5. Returning to overlap and the denominator

At each real prime vertex pair incident edges arbitrarily, leaving a single edge incidence if the degree is odd. Leave all incidences at 1 unpaired. Following the pairs decomposes the edges into trails, which in a forest must be simple paths. No path can have both endpoints 1. Every real endpoint appears just once among the endpoints and their product is $E$. The product of the interior vertices with repetition is $J$. Summing the estimates of §§1 and 4 proves (1). In particular $E=1$ is impossible for a nonempty family.

Fix an odd $m>1$ with $4\nmid\sigma(m)$ and $\sigma(m)/m=U/D\le2$ reduced. The prime of odd exponent is $\lambda$, or write $\lambda=1$ if absent. For $v>0$, write $K(v)$ for the product of primes with odd valuation in $v$. Choose any subset of the qualifying full squares $p^2\parallel m$ in **one** class. Let $s$ be their product, and set $W=\sigma(m/s)$. Then
$$
 E\mid \operatorname{rad}(UD\lambda K(W)).
$$
Indeed $E$ is prime to 3 and the parity of the exponent of each other prime follows from $D\sigma(m)=Um$. Since $p^2\le G(p)^{4/3}$ for the selected primes, (1) gives
$$
\boxed{\tfrac34\log s\le\log E+2c S(E)\le b+2c b^2,\qquad
 b=\log(2D^2\lambda K(W)).} \tag{5}
$$
For the local inequality in B, check $p=7$ directly, then $p^2/3>p^{3/2}$ for $p\ge13$. In particular
$$
D\ge\frac{1}{\sqrt{2\lambda K(W)}}\exp\!\left(\frac{\sqrt{1+6c\log s}-1}{8c}\right).
$$
Only the parity kernel of the remaining divisor sums enters. This can be small even for a large remaining product. For an odd perfect $N$, $E$ divides the odd part of $\operatorname{rad}(\lambda K(W))$. Consequently a large block of qualifying squares in one class requires large unmatched prime factors elsewhere or a large special prime. There is no bound here on $K(W)$ in general.

### A smaller set on which an upper bound would suffice

Use the earlier definition of $R(m)=\operatorname{rad}P(m)$. This is the product of primes $q$ with $q^2\mid m$ receiving odd valuations in the divisor sums of at least two distinct full components. Form $E_A,E_B$ using **all** qualifying square components of the two classes separately. Let $R_o$ be the product of primes in $R$ receiving an odd valuation from at least one component outside both lists, and put
$$
 B_*=\operatorname{rad}(3E_A E_B R_o).
$$
Every $q\mid R$ outside $B_*$ must receive at least two hits in one class, since both class counts are even. Thus
$$
\boxed{\log R\le\log B_*+4 S(E_A)+50000 S(E_B)
 \le\log B_*+50004 S(B_*).} \tag{6}
$$
This is an upper bound on total distinct sharing in terms of unmatched factors and the remaining suppliers. It charges neither of the internally paired lists directly to $D$.

**Conditional implication.** Write $L=\log m$ and $T(L)=\sqrt{L\log L/\log\log L}$ for large $L$. Take the conditional lower bound and deletion argument of Odd-perfect-collective-overlap.md as given. Its inputs are rational abc and the specified truncated height inequalities. On any sequence of odd perfect numbers tending to infinity, those results give deficient deletions with $\log R(m)/T(L)\to\infty$. Consequently (6) forces
$$
\frac{S(B_*)}{T(L)}\longrightarrow\infty
$$
on those same deletions, using $\log B_*\le S(B_*)/\log2$. For example, under those same inputs it would suffice for **finiteness of odd perfect numbers** to prove $S(B_*)=O(T(L))$ on the odd deficient integers with $4\nmid\sigma(m)$, $U$ twice an even positive power of a prime outside $m$, and $m/\operatorname{rad}(m)>10^{22}D^5$. This is an open sufficient condition. It is a different target and may be difficult if even one endpoint is very large. The proof also works if the two endpoint sums in (6) are retained separately and only $\log R_o$ is charged for the remaining suppliers. Finiteness alone would leave the exclusion of individual numbers open.

## 6. An exact mixed cycle, including all the canceled primes

One cannot merge the two forests. Put
$$
 (a,b,c,d)=(13907,16381,55931,142453),\quad
 (u,v,w,x)=(1237,72313,43261,156361).
$$
All eight numbers are distinct primes. Direct multiplication gives
$$
 F(a)=ux,\quad F(b)=3uv,\quad F(c)=vw,\quad F(d)=3wx. \tag{7}
$$
Thus the four primes $u,v,w,x$ have paired contributions, each using one supplier of each class. In particular for
$$
 X=(abcd)^2,\qquad Y=(3uvwx)^2,\qquad m=XY,
$$
we have $\sigma(X)=Y$ exactly. Also
$$
\begin{aligned}
 X&=3294549960666975553592148940369992961,\\
 Y&=3295070066962535400492495469631712009,\\
 \sigma(Y)&=4763602865500570592571380747610817917.
\end{aligned}
$$
The last number is coprime to $X$ and less than $2X$. Hence $m$ is odd and deficient with odd divisor sum, $\gcd(m,\sigma(m))=Y$ and $D(m)=X$. Here $R(m)=3uvwx$ since the factor 3 is paired as well, and $R(m)>m^{1/4}$ since $Y>X$. All five paired primes are actually in the gcd. The cubic bound holds comfortably since $\sqrt{XY}<X^3$. A second example has
$$
 (a,b,c,d)=(3659,3697,236153,701179),\quad
 (u,v,w,x)=(19,239851,232513,704839).
$$

**Backward implication for a perfect number.** If all four source squares in (7) are full components of an odd perfect $N$, then $Y\mid N/X$ by coprimality and oddness. Each of the four target primes is $1\bmod3$ and already receives two copies. Every one with exact exponent 2 forces another copy of 3 into $\sigma(N)$. Therefore
$$
 v_3(N)\ge 2+\#\{q\in\{u,v,w,x\}:q^2\parallel N\}.
$$
The two initial copies also rule out $3\nmid N$. A target with higher exponent is either the special component or a high even power. This local cost should be included when searching for compatible cycles.

### A parametric identity

Take $a\equiv5\bmod6$ and $u\equiv1\bmod6$ a positive divisor of $F(a)$. Define
$$
 x=F(a)/u,\quad b=a+2u,\quad v=(x+4a+2+4u)/3,\quad
 w=v-2a-u-1,\quad c=v-b-1,\quad d=c+2w.
$$
The numerator defining $v$ is divisible by three. Then $3uw=F(a-u)$ and $d=x-a-1$. Expanding gives (7) as polynomial identities, with $F(t)=t^2+t+1$ also at composite arguments. Primality and positivity of the four bases must be checked before using the divisor-sum interpretation.

For $a=13907+7422t$ and $u=1237$ the two linear and five quadratic polynomials for $a,b,c,d,v,w,x$ are primitive, irreducible and have positive leading coefficients. The checker gives coefficients and tests the discriminants. They have no fixed prime divisor of their product. For primes at most 12 use $t=0$, where the seven values are primes greater than 12. For larger primes the sum of degrees is only 12 and each polynomial is nonzero modulo the prime. **Conditional only**, the simultaneous prime-values conjecture for these seven polynomials would give infinitely many such quartets. They are eventually distinct, and $X,Y$ are coprime. With $m=XY$, all primes except 3 and $u$ grow, so the limit of $I(m)$ is $(13/9)(1+1/u+1/u^2)<2$. Therefore these would give arbitrarily large deficient squares with $R(m)\ge\sqrt{Y}>m^{1/4}$. The next section needs no such conjecture.

## 7. An unconditional obstruction to an unrestricted upper bound

There are arbitrarily large odd deficient squares with squarefree base, odd divisor sum, arbitrarily many distinct paired targets, and
$$
 \boxed{R(m)>m^{1/44},\qquad m/\operatorname{rad}(m)<D(m)^3.} \tag{8}
$$
This shows why one must exploit the small denominator or another additional condition. Nothing here contradicts the proposed bound for the restricted family.

Take $k$ distinct primes $q\equiv1\bmod3$, all greater than $100k$, and put $V=\prod q$. Let $k$ tend to infinity. Such primes exist by taking any prime factor of $F(3\prod q_{\rm old})$ and iterating to avoid finite lists. Choose one root of $F$ modulo each $q$ and combine them to $0<t<V$ by the Chinese remainder theorem. They exist since the nonzero residues contain an element of order 3. Each root is simple since the discriminant is $-3$. Among $h=t+jV$ with $V^2/2<h<V^2$ and $0\le j<V$, each $q$ forbids just one residue of $j$ modulo $q$ to ensure $q^2\nmid F(h)$. More than $(V-1)/2-1$ choices are available and at most $\sum V/q<V/100$ are forbidden. Fix a remaining $h$.

Choose primes $p,r\equiv h\bmod V^2$ with $p\equiv1\bmod6$, $r\equiv5\bmod6$. These are two reduced progressions modulo $6V^2$. Use the published least-prime estimate $P(k)\ll k^{5.18}$ as stated in the [introduction of Li, Pratt and Shakan](https://jligit.github.io/paper/PrimesAps.pdf#page=1), citing Xylouris. Thus $V^2/2<p,r\ll V^{10.36}$ for suitable choices. Set $m=(Vpr)^2$. Both suppliers hit each $q\mid V$ exactly once and there is no possible self-hit. Hence $R\ge V$. Also $m\ll V^{43.44}$, proving the strict exponent in (8) for sufficiently large $V$. The log abundancy is bounded by $\sum_{s\mid m,\ s\ {\rm prime}}1/(s-1)<\log 2$ for large $V$, by the lower bounds on the primes.

For $k\ge2$ each $q\mid V$ has $F(q)<V^2/2$. Put $P=\max(p,r)$. All sources other than the smaller of $p,r$ are unable to supply $P$, and that remaining source has divisor sum below $P^2$. Thus $P\mid D$. Since $m/\operatorname{rad}(m)=Vpr\le VP^2<P^3$, even the stronger cubic bound with constant 1 holds. The source labels need not qualify for the two forests. This construction concerns unrestricted paired sharing, and (7) separately demonstrates the failure of combining classes even when every selected source qualifies.

## 8. Verification and next work

Run `python3 verify_overlap_paths.py` with Python 3.10 or later. Only the standard library is used. The default source bound is 2,000,000. For every odd prime up to that bound, the program sieves $G(p)$ by the two cube roots of order three at each relevant prime. Any remaining factor above the sieve bound must be prime since $G(p)<(2000001)^2$. An independent trial-division pass agrees through 15,000. The experiment includes the auxiliary vertex 1.

| Class | Qualifying sources | Prime outputs | Vertices | Components | Largest path length |
|---|---:|---:|---:|---:|---:|
| A | 31,372 | 8,461 | 36,154 | 4,782 | 6 |
| B | 32,400 | 8,894 | 36,516 | 4,116 | 8 |

Both separate graphs passed the cycle checks. A separate Euclidean algorithm in the triangular lattice checked both lifts of every class B edge, 64,800 oriented lifts in all, including consistency of sector representatives at repeated vertices. Combining classes and omitting source 3 gives cycle rank two, with the two explicit quartets in §6. The code also checks all signs modulo 4, the eight directions modulo 7, the two expanded deficient examples, 2,000 further parameter substitutions without a primality assumption, and two progression examples. The search is finite. The universal claims depend on the arguments, not the sample.

**Proof obligations and next questions**

1. Independently check the lift of the unoriented edges and the separation argument in §4. The constant 50,000 is only an upper estimate.
2. Control many mixed cycles at once. Test whether most of their target log mass can avoid both a high exponent and a contribution to $v_3(\sigma(m))$. The current count for 3 has no log weight.
3. Extend (6) to the remaining sources, especially $G(p)$ having three or more factors or containing a square. The current result leaves such sources unrestricted.
4. The sufficient upper bound in §5 is open. The earlier conditional inputs are unnecessary for §§1–4, (5)–(8) and the finite examples. This work gives neither a proof of nonexistence nor a reverse implication to Ore's conjecture.
