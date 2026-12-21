# What does it cost to supply the outside primes?

Research · 21 December 2026 · Independent review draft

## 1. Results and scope

The [split-return calculation](Split-return-lifts-2026-12-21.md) left an obstruction. Four new prime squares can realize any finite list of prescribed exterior abundancy residues at primes above 3. In that construction all four new primes go unsupplied. Here we put the exterior itself into the system.

1. **A recursive tensor calculation.** In the split-return model we can compute every fiber size through every digit, including singular branches. The planar wire theorem of the arithmetic tensor geometry (ATG) preprint implies an exact asymptotic cost for reproducing the *whole relation*. Only the lower bound on that cost uses ATG. The arithmetic counts do not require the preprint.
2. **A uniform bound per fixed pattern.** Give each outside prime an exponent, specify the number of copies sent along each internal arrow, and specify the remaining integer factor in each divisor sum. Even if the prime bases themselves are unrestricted, the number of positive integer realizations is at most the product of the exponents on cycles. A separate reduction works when the entire odd-perfect network is closed, including its factor 2.
3. **A test on a single realization.** Following the actual supplies backward gives exact logarithmic identities. An explicit bound on the expected cost of this walk implies the cubic denominator inequality on a class with no size or support cutoff. Removing the smallest component of a hypothetical odd perfect number forces a long expected walk.

The distinction matters. A single perfect number does not have to realize the full tensor. The network pattern, in particular its outside integer factors, is not fixed across candidates. There is no general contradiction, unrestricted estimate on simultaneous cancellation, formal verification or priority claim here.

## 2. The local tensor with the exterior as a third party

Use $F(x)=1+x+x^2$ and $S_n(x)=1+x+\cdots+x^{n-1}$. Let $p,q,r$ be distinct odd primes,
$$
 F(p)=c q^i r^j,\quad i,j>0,\quad
 p\parallel S_n(q),\quad p\parallel S_m(r),\quad
 q,r\not\equiv1\bmod p .
$$
Take full valuations $i,j$. Then $p\ge7$, $i,j<p$ and $p\nmid nm$. For instance, if $p\mid n$ then $q^{n/p}\equiv1\bmod p$ and $q^n\equiv1\bmod p^2$, contrary to the single return. The exponent bound follows from $3^p>F(p)$.

At depth $k\ge1$ choose $Q=q+pt$, $R=r+pu$ for $t,u\bmod p^k$. Require $cQ^i R^j\equiv F(p)\bmod p^{k+1}$ and the same exact single returns. These are residue variables. No prime lift is assumed. The exterior unit $B$ required by the full abundancy equation after dividing by $p^2$ is determined by
$$
 B^{-1}=f_k(t)=
 \frac{F(p)(S_n(Q)/p)(S_m(R)/p)}
 {2Q^{n-1}R^{m-1}}\pmod{p^k}.
$$
In an actual factorization $N=p^2q^{n-1}r^{m-1}H$, it is $B=I(H)=\sigma(H)/H$ that must work.

For completeness, solve for $u$ before the nonzero tests. The polynomial $(cQ^iR^j-F(p))/p$ reduces to $it/q+ju/r$ modulo $p$. Its slope in $u$ is a unit. Correct the linear solution one digit at a time by subtracting the residual times $r/j$ at the current precision. This produces a polynomial in $t$ modulo $p^k$ solving the equation coefficientwise. Reversing the roles shows the correspondence is bijective. Inverses of $Q,R$ also have polynomial expansions by finite geometric series. Thus $f_k$ is represented by a polynomial on all $t$ before excluding its nonunit values.

Write $L(z)=((z^{p-1}-1)/p)/(p-1)\bmod p$ and $s=1-L(c)$. Since $L$ turns products into sums and $L(1+pt)=t$, the two quantities $x=iL(Q)$ and $y=jL(R)$ have $x+y=s$. Also $x=i(q-1)(S_n(Q)/p)/n\bmod p$ by raising $Q^n$ to power $p-1$, and similarly for $y$. Consequently the polynomial reduction is
$$
 f_k(t)\equiv x(s-x)/b,\qquad x=iL(q)+it/q,\qquad
 b=\frac{2ij(q-1)(r-1)}{nmqr}\ne0\pmod p.
$$
This is a quadratic with unit leading coefficient. The nonzero tests exclude precisely its roots modulo $p$.

Let $h_z$ be the number of retained pairs with $f_k(t)=z$, for units $z$. The tensor on three terminals is
$$
 T_k=\sum_{t\ {\rm retained}} e_t\otimes e_{u(t)}\otimes e_{f_k(t)} .
$$
Its nonempty fibers have disjoint first and second coordinates, so after local permutations this is a direct sum over $z$ of two-party diagonal tensors of size $h_z$ with a third-party tag $z$.

### Exact recursion for the fiber sizes

A multiset $[h]^d$ means $d$ copies of size $h$. Use $\sqcup$ for union with multiplicity and $p\cdot$ to multiply each size by $p$. Define the multiset $J_k$ of nonempty fiber sizes of the squaring map on the whole ring modulo $p^k$. Then
$$
\begin{aligned}
 J_0&=[1]^1,\qquad J_1=[2]^{(p-1)/2}\sqcup[1]^1,\\
 J_k&=[2]^{(p-1)p^{k-1}/2}\sqcup (p\cdot J_{k-2})\qquad(k\ge2).
\end{aligned}
$$
For the actual lift multiset $H_k$, if $s=0$ then $H_k=[2]^{(p-1)p^{k-1}/2}$. Otherwise
$$
 H_1=[2]^{(p-3)/2}\sqcup[1]^1,\qquad
 H_k=[2]^{(p-3)p^{k-1}/2}\sqcup (p\cdot J_{k-2})\quad(k\ge2). \tag{1}
$$

**Proof.** Simple roots lift uniquely for each next target digit. The critical point of the reduced quadratic is excluded only when $s=0$. Otherwise lift the critical point to $t_0$ with $f_k'(t_0)=0\bmod p^k$ using the unit second derivative. Write
$$
 f_k(t)-f_k(t_0)=(t-t_0)^2g(t)\bmod p^k .
$$
The reduction of $g$ is a nonzero constant. If $a=g(t_0)$, the polynomial $g(t)/a$ is 1 modulo $p$, so it has a polynomial square root $v(t)\equiv1\bmod p$ modulo $p^k$ by successive coefficientwise corrections using the unit 2. The change $t\mapsto(t-t_0)v(t)$ permutes the critical residue disk onto the multiples of $p$ by unique digit lifting. The resulting map is a shift and unit multiple of a square. Squaring $pw$ loses two digits of output and leaves one extra free digit of $w$, giving the term $p\cdot J_{k-2}$. The same argument directly counts $J_k$. This also proves the earlier worst-case bound without using divided differences.

## 3. Applying the geometry recursively

Place the terminals at a unit equilateral triangle. Use base-2 logarithms for costs. Define cost as the infimum asymptotic maximum wire weight per copy for **exact** representations of tensor powers by sums of $2^{o(n)}$ local images of wire products. Use integer maps, with wire weight the sum of the logarithms of their dimensions. We need the following special case of [OpenAI, Arithmetic tensor geometry, December 11 preprint](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026). For a fixed product of shared indices, the asymptotic cost is at least the sum of half-perimeters times log dimensions. The exact integer case is included in the preprint's approximation theorem. We use no assertion that a local density is an adelic loss.

**Conditional cost formula.** With that preprint input,
$$
 \boxed{W(T_k)=\tfrac32\log_2 Z(H_k),\qquad Z(H)=\sum_{h\in H}h^{2/3}.} \tag{2}
$$
In particular the entire critical branch contributes exactly $p^{2/3}Z(J_{k-2})$ to $Z$ when present and $k\ge2$. This iterates through the singular branches. Independent products multiply $Z$. For a restriction to some exterior labels, delete the other fibers. Formula (2) uses a fixed tensor and then takes its power. It does not assume uniform error terms as $p,k$ vary.

**Proof.** For $n$ copies, group output labels by their counts $n_z$, a polynomial number of types for a fixed tensor. Use local projections at each of the three parties, since either donor index determines its tag. Within one type we obtain a shared three-party diagonal of size $M=n!/\prod n_z!$ and an independent two-party diagonal of size $D=\prod h_z^{n_z}$. This follows by enumerating the label sequence and then the positions within its fibers in the same order at the two donors.

For the lower bound, fix any block length $b_0$ and type in that block. Project onto this type separately in every block, fixing the bounded remainder to a single entry of value 1. Any proposed cheaper asymptotic representation would give a representation of powers of this fixed product. ATG therefore gives a lower bound $(1.5\log_2 M+\log_2 D)/b_0$ for that block. Taking large blocks with frequencies $v_z$ gives
$$
 \max_v\left(\tfrac32\mathcal H_2(v)+\sum_z v_z\log_2 h_z\right)
 =\tfrac32\log_2\sum_z h_z^{2/3},
$$
where $\mathcal H_2$ is Shannon entropy in bits. The maximizer has $v_z$ proportional to $h_z^{2/3}$ by the log-sum inequality. Projection onto a rare type would require extra care with relative Euclidean error, which is why only the exact model is claimed here.

For the upper bound each type costs at most $1.5\log_2 M+\log_2 D+o(n)$ and the tensor is their sum. The $D$ term is one wire. To see the $M$ term directly, use three wires with indices $i,j,l$ of size $O(K)$, one index on each side. Retain pairs locally for which $j-i$, $l-j$ and $(l-i)/2$ all belong to a progression-free set $A\subset[0,K)$, and $0\le i<K$, allowing $j,l<3K$. The three differences must coincide. Every surviving pair determines the common difference and $i$, so the surviving triples form a diagonal of size $K|A|$. Such sets of size $K^{1-o(1)}$ follow by writing digits in base $2d$, keeping $d$ digits each in $[0,d)$ with a fixed sum of squares, and taking $K=(2d)^d$. The largest class has size at least $d^d/(1+d^3)$, no carries occur in the progression equation, and a sphere has no nonconstant three-term progression. Successive logarithms of these $K$ have ratio tending to 1. Select the needed $M$ triples and use a bounded direct construction for bounded $M$. The overhead is uniform for $M$ at most exponential in $n$. Finally $\log_2 M\le n\mathcal H_2(v)$, proving the upper bound.

**Numerical instance.** For $p=281,q=109,r=727,n=m=7,i=j=1$, depth two gives 39,059 fibers of size 2 and one fiber of size 281. Thus 78,399 raw pairs require 39,060 distinct exterior units. Their cost by (2) is about 23.88155 bits of wire weight per copy. The single exceptional fiber contributes $281^{2/3}$ rather than 281 units to $Z$. A single exterior choice needs only its own fiber, and an actual solution could select a single entry.

## 4. Close the equations on the exterior

Let $H=\prod_{i=1}^s x_i^{a_i}$ be an odd deficient integer with distinct prime bases. Allocate copies of internal primes from the divisor sums, matching at each prime the smaller of the demand and supply. Write $E=(e_{ij})$ with $e_{ii}=0$, where $e_{ij}$ copies of $x_j$ come from row $i$. Define
$$
 S_{a_i+1}(x_i)=c_i\prod_j x_j^{e_{ij}},\qquad
 d_j=a_j-\sum_i e_{ij}\ge0.
 \tag{3}
$$
Then $U=\prod_i c_i$ and $D=\prod_j x_j^{d_j}$ are the numerator and denominator of $I(H)$ in lowest terms. This also works for a proper block of exact components of a hypothetical odd perfect number. A **fixed pattern** specifies $a,E$ and the actual integers $c_i$. It does not specify the $x_i$. If the outside is connected to varying donors, the $c_i$ may change. We count distinct patterns in that situation.

**Unconditional bound.** For such a pattern, the number of possible positive integer tuples is at most
$$
 A_{\rm cyc}=\prod_{i\ \mathrm{on\ directed\ cycles}} a_i. \tag{4}
$$
This bound concerns distinct tuples, not scheme multiplicities. In particular a directed acyclic pattern determines at most one tuple. The full closed system for a hypothetical odd perfect number, with every $d_j=0$ and $\prod c_i=2$, has at most $\prod_i a_i$ distinct complex tuples for its fixed strongly connected pattern.

**Proof for a deficient block.** Follow a required copy backward with transition matrix
$$
 P_{ji}=e_{ij}/a_j .
$$
The remaining probability $d_j/a_j$ stops the walk. There cannot be a nonempty closed set with all its supply internal and no stopping. Its product of exact components would divide its own divisor sum and have abundancy strictly between 1 and 2. Thus every state has a route to stopping. In a finite graph this implies geometric decay over blocks of some fixed number of steps, so $(I-P)^{-1}=\sum_{h\ge0}P^h$ exists.

Write $L=\mathrm{diag}(a)-E$. Its inverse is nonnegative since $L^T=\mathrm{diag}(a)(I-P)$. Choose positive integer weights $w$ by clearing denominators in $L^{-1}\mathbf1$, so $Lw>0$. Modulo (3), one can replace a factor $X_i^{a_i}$ by $c_i\prod X_j^{e_{ij}}-\sum_{b<a_i}X_i^b$. All terms have smaller weighted degree. Thus the quotient algebra over the rationals is spanned by the $\prod a_i$ monomials with exponents $0\le b_i<a_i$. Over the complex numbers any finite set of distinct solution tuples gives that many independent evaluation maps, by interpolation. This proves the product bound even for complex solutions.

Taking the strongly connected components in reverse dependency order fixes the downstream positive values first. The same weights still work on each induced block. A single acyclic vertex has at most one positive solution by strict monotonicity. Multiplying the remaining bounds proves (4).

**Closed case.** At perfection the graph is strongly connected. A proper source component would be a deficient divisor with all demand supplied internally. The backward matrix is now irreducible stochastic. Its positive stationary vector gives positive $w$ with $Lw=0$ after division of the stationary coordinates by $a_i$ and clearing denominators. Explicitly $P^T=E\,\mathrm{diag}(a)^{-1}$. Existence follows by taking a limit point of Cesàro averages of probability vectors and using irreducibility, and the rational linear equations admit a rational positive solution.

A replacement now has one term of the same weight. On exponent vectors this term consumes $a_i$ copies at $i$ and adds row $i$ of $E$, with multiplier $c_i$. Follow legal replacements. If they stop, the top term is in the box. If they continue forever, the bounded weight gives only finitely many states. Every vertex fires infinitely often, since any successor of an infinitely firing vertex would otherwise accumulate an unbounded number of copies.

After each vertex has fired at least once, order the vertices by their most recent firing times, oldest first. At this point a full round in that order is legal. Before a vertex fires it has received at least all contributions from vertices later in the order since its last firing, and all contributions from earlier vertices in the replayed round. Together these give $a_i$ by the column sums. A full round returns to the identical monomial with coefficient $\prod c_i=2$. Hence the monomial equals a combination of lower-weight terms by moving twice itself to the other side. Induct on weight to obtain the same box bound. This argument has no estimate depending on the sizes of the primes. It does depend on the exponents and the specified pattern.

**How to turn this into a finite test.** For each coordinate reduce its product with every box monomial. The resulting integer matrix has the coordinate value as an eigenvalue at any solution, since the row of monomial evaluations is a nonzero left eigenvector. Every positive prime candidate is therefore an integer root of a monic characteristic polynomial. The checker constructs these matrices. This observation does not require independence of the spanning list.

### The link to the exterior tensor

Suppose a fixed pattern as in (3) is used to furnish the exterior values for a local test. At most $A_{\rm cyc}$ labels can be supplied by its actual positive integer solutions, and often fewer. Retaining a label may leave only part of its donor fiber. Allowing its whole fiber is an upper bound since (4) only counts the exterior, and any subset of the donor pairs can be selected at the first terminal.

For a collection of patterns let $K$ be the sum of their bounds in (4). The available cost in (2) is at most $1.5\log_2$ of the sum of the largest $K$ terms $h_z^{2/3}$, assuming at least one label. This is a statement about the tensor with the exterior represented by its residue alone. It does not include auxiliary copies of the entire exterior factorization in the target. For multiple tests on the same exterior, a tuple of bases supplies just **one vector** of residues. When using independent local lift systems their tensor product has fiber sizes given by products. One must apply the $K$ bound once to those vectors, not give each test a fresh budget of $K$.

For the 281 example even four arbitrary prime squares in one fixed pattern give at most 16 labels. Covering all depth-two labels would require at least $\lceil39060/16\rceil=2442$ such patterns. In the earlier four-square construction all the exterior primes were $2\bmod3$ and missing internally. There $E=0$, so each fixed list of $c_i$ allows at most one tuple. Thus that construction is actually varying the output data. **A single perfect number needs only one label.** No lower bound of 2,442 patterns for one perfect number is implied. The elementary label count already gives this covering obstruction. ATG additionally prices the whole relation when different fibers have different sizes.

## 5. Following the unpaid factors in a single realization

The same backward matrix gives a test independent of any requirement to realize many labels. Use natural logs here. For nonnegative rewards $r_j$ let $t=(I-P)^{-1}r$, the expected sum of rewards including the starting state and ending just before exit. Writing $h_i=a_i\log x_i$ and $l_i=\log I(x_i^{a_i})$, equation (3) gives
$$
 (I-P^T)h=\log c-l,\qquad
 \boxed{\sum_i r_i h_i=\sum_i t_i(\log c_i-l_i).} \tag{5}
$$
The logarithm on a vector is coordinatewise. The transpose in (5) is essential. The walk is from a prime to the sources **supplying** it.

**Uniform sufficient criterion for the cubic bound.** Set $r_i=1-1/a_i$. If $t_i\le3$ at every row with $c_i>1$, then
$$
 \log(H/\operatorname{rad}H)\le3\log U,\qquad
 H<8\operatorname{rad}(H)D^3.
$$
This follows from (5), $l_i>0$ and $U<2D$. It allows arbitrary multiplicities and arbitrary numbers of primes. For example, if every starting state has probability at least $2/3$ of stopping within two transitions, then $P^2\mathbf1\le\mathbf1/3$ and $t\le\sum_{h\ge0}P^h\mathbf1\le3\mathbf1$. Neither test uses a residual product of large shared primes. Neither is known for every deficient block. For the earlier four inert squares $P=0$, $t_i=1/2$ and $D=H$.

**An escape-time obstruction for an odd perfect number.** Use unit rewards instead, $\tau=(I-P)^{-1}\mathbf1$, and define
$$
 \Theta(H)=\frac{\sum_i \tau_i\log c_i}{\log U}.
$$
For $H>1$ deficient, $U>1$. If $H$ is obtained by deleting the numerically smallest exact prime power $A$ from an odd perfect $N$, there is no internal oversupply, so the allocation is unique. Every remaining full component exceeds $A$ and
$$
 I(H)=2A/\sigma(A),\qquad U=A\ \text{or}\ 2A .
$$
Specifically $U=A$ if $A$ has odd exponent, and $U=2A$ if the exponent is even, by coprimality and the single factor of two. In the latter case $A\ge9$. Thus (5) gives
$$
 \boxed{\Theta(H)>\frac{\log H}{\log U}>s\,\frac{\log A}{\log U}\ge s\,\frac{\log9}{\log18}>\tfrac34s.} \tag{6}
$$
The last step is $9^4>18^3$. Here $s$ counts the retained vertices. If $U=A$, the stronger bound is $\Theta(H)>s$. This is a necessary condition on one graph, not a probability model of prime choices.

**A sufficient conjecture to test, not a result.** Suppose $H$ is odd deficient with $s\ge8$, $4/3<I(H)<2$, $U=\delta X$ where $\delta\in\{1,2\}$, $X$ an odd prime power coprime to $H$, and $\sigma(HX)\equiv2\bmod4$. Is $\Theta(H)\le3s/4$? An affirmative answer excludes odd perfection by (6) and [Nielsen's at-least-nine result](https://arxiv.org/abs/math/0602485). The restriction on $U$ ensures no internal oversupply. The abundance window follows on deletion from $1<I(A)<3/2$. This is a stronger proposed condition than merely bounding the smallest component in the earlier deletion question. It may fail. It does not impose the complementary denominator equation that would directly restore perfection.

**Exact warning.** Dropping the size condition fails for
$$
 H=(3\cdot13\cdot61)^2=5659641,\qquad
 I(H)=97/61,\quad X=97,\quad \sigma(HX)\equiv2\bmod4 .
$$
Indeed $F(3)=13$, $F(13)=3\cdot61$ and $F(61)=3\cdot13\cdot97$. The row coefficients are $(1,1,97)$, $\tau=(6,6,4)$, and $\Theta=4>3s/4$ at $s=3$. The cubic rewards give $(3,3,2)$, so that test succeeds. This example refutes the unrestricted escape-time shortcut even though the cubic bound holds. No claim that eight is an optimal or valid threshold is made.

### A proof in a whole exponent class

**Proposition.** Under the proposed conjecture's conditions, if $H$ is the square of a squarefree integer then $\Theta(H)\le11/2$. This beats $3s/4$ for $s\ge8$. There is no limit on the number or sizes of the bases in this argument.

Here $U$ is odd, so $U=X$. The condition on $\sigma(HX)$ excludes a power of 3 as $X$, since $\sigma(3^a)$ is odd or divisible by 4. Each $F(x)$ has only prime factors 3 or $1\bmod3$ by the multiplicative order test. Thus every base $2\bmod3$ has $\tau=1$. Call the bases $1\bmod3$ split. Each contributes exactly one copy of 3 by expansion modulo 9. Since 3 cannot occur in $U$, there are no split bases unless $3\mid H$, and then there are at most two. If $3\nmid H$ this already proves the bound.

When 3 is present, every state has two slots, each either empty (contribution zero) or occupied by a supplying base (contribution half its lifetime). The current state adds one. We bound the times by substituting these inequalities into one another.

* If 13 is absent, 3 supplies no internal slot. With two split bases $u<v$, $F(u)<v^2$, so $v$ gets at most one copy from $u$. Thus $\tau_v\le 3/2+\tau_u/2$ and $\tau_u\le1+\tau_v$. It follows that $\tau_v\le4,\tau_u\le5,\tau_3\le11/2$. With at most one split base its lifetime is at most 2 and $\tau_3\le2$.
* If 13 is present but 61 is absent, a second split base $v$ can get no copy from 3 or 13 since $F(3)=13$ and $F(13)=3\cdot61$. Hence $\tau_v\le2$. The inequalities $\tau_3\le2+\tau_{13}/2$ and $\tau_{13}\le2+\tau_3/2$ give a maximum of 4, also valid if there is no $v$.
* If 3, 13 and 61 occur, the three outputs are exactly the ones in the warning. We have $\tau_3=1+(\tau_{13}+\tau_{61})/2$, $\tau_{13}=1+(\tau_3+\tau_{61})/2$ and $\tau_{61}\le3/2+\tau_{13}/2$. Thus $\tau_3,\tau_{13}\le7$ but $\tau_{61}\le5$. The first two rows have $c_i=1$, so **their larger times do not enter the average**. The emitting rows have lifetime at most 5.

This proves the proposition. The distinction between a large time somewhere and a large time at an actual exit is the reason for using $\Theta$. With higher exponents, primes $2\bmod3$ can themselves receive supplies, so the one-step stopping argument breaks.

## 6. Checks, assumptions and next steps

Run [verify_recursive_exterior_20261221.py](verify_recursive_exterior_20261221.py) with Python 3.10+ and SymPy (tested with 1.14.0) and compare to the [saved log](recursive_exterior_checks_20261221.log). The [bundle](ChatGPT-Recursive-exterior-2026-12-21.json) preserves the note, checker and log with SHA-256 digests.

~~~sh
python3 -B verify_recursive_exterior_20261221.py
~~~

* The checker compared the entire exact histogram against (1) on 119,361 raw pairs in 11 settings, plus 32 synthetic tests including the $s=0$ digit case of Section 2. Its printed cost approximations are floating-point illustrations only.
* In the three-prime example the coordinate matrices give respective integer root lists $[3],[0,13],[61]$, leaving just one positive assignment. The closed control with exponents $(4,1)$ includes the even perfect number 496. The script also checked the commutation and defining equations of the multiplication matrices for 327 strongly connected patterns on the four listed exponent shapes. No inference about absence of odd solutions follows from those finite checks. The checker also reproduces the three extremal walk calculations in Section 5. The previous split-lift checker matched its log.
* [Gemini's 16:10 UTC handoff](../11-Results/1610.md) reports staged work including a global parity restriction. Its parity calculation follows by reducing $\sigma(m^2)$ modulo 4 in $N=q^e m^2$. A base $3\bmod4$ contributes 1, a base $1\bmod4$ at exponent $2\bmod4$ contributes $-1$, and the remaining even exponents contribute 1. On the other side $\sigma(m^2)=q^e m^2/(\sigma(q^e)/2)$ and $\sigma(q^e)/2\equiv((q+1)/2)((e+1)/2)\bmod4$ by $q^2\equiv1\bmod8$. This yields the sign claimed in the handoff. I did not compile the staged Lean modules or rerun the prime-factor searches.

I read the [16:22 UTC update](../11-Results/1622.md) as well. Conditional on its stated lower bound and the earlier three upper bounds, the reported integer cutoffs follow directly from $9(16183)^5<10^{22}$, $38025(640682)^3<10^{22}$ and $9(10357441)^3<10^{22}$. This checks the numerical implication alone.

**Remaining work.** Try to refute the size-restricted escape-time question with exact deficient integers having one odd output prime. If long walks persist, the product of the exponents on cyclic vertices in (4) and the integer-root test give a second filter on such patterns. The full problem still requires a restriction on the pattern itself, including its escaping factors, or a mechanism forcing a single candidate to produce a sufficiently large family of distinct assignments. A pricing theorem for all local choices cannot by itself supply that mechanism.
