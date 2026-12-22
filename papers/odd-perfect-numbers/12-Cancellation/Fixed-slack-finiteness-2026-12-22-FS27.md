# Finiteness at bounded cancellation slack and a gap around 2

**FS27 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · [Checker](verify_FS27_20261222.py) · [Expected output](Fixed-slack-finiteness-2026-12-22-FS27.log) · [Series](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/)

## Main claims

Write $I(m)=\sigma(m)/m$. An odd prime in the support of $m$ is **shared** if it divides the divisor sums of at least two distinct exact prime powers in $m$. Let $F$ consist of the shared Fermat primes (those with $p-1$ a power of two) and $M$ of the other shared primes. For an odd perfect number $N$ put

$$
\Delta(N)=1+\sum_{r\in M}(v_r(N)-1)-|F|.
$$

**Theorem 1.** For every nonnegative integer $d$ there are computable integers $K_d,R_d$ such that
$$
 I(N)=2,\quad N\ \text{odd},\quad \Delta(N)\le d
 \quad\Longrightarrow\quad \omega(N)\le K_d,\quad N\le R_d.
$$
Consequently every sequence of distinct odd perfect numbers would have $\Delta\to\infty$. General finiteness is equivalent to a uniform upper bound on $\Delta$.

Dickson's fixed-$\omega$ finiteness theorem [1] explains why the first bound would suffice. In this argument even the second bound is given directly. The input does not bound the support, the exponents, or the number of Fermat primes. For instance the formula for $\Delta$ alone allows $m$ shared non-Fermat primes of exponent two and $m-1$ shared Fermat primes at slack two, for unrestricted $m$. This is an example of the counts, with no assertion that they are realizable.

**Theorem 2.** Section 1 defines a nonnegative integer $\delta(m)$ on odd $m$ with $4\nmid\sigma(m)$, agreeing with $\Delta$ at perfection. With the same bounds as in Theorem 1,

$$
 \delta(m)\le d,\qquad |I(m)-2|<\frac{1}{4R_d}
 \quad\Longrightarrow\quad
 \exists\,u\mid m,\ \gcd(u,m/u)=1,\ I(u)=2,\ u\le R_d,\ \omega(u)\le K_d .
$$

Thus deficient members have an effective gap below 2. On the abundant side, 2 is a limit point at some bounded $\delta$ **if and only if** an odd perfect number exists. Equivalently, a two-sided isolation theorem for the strictly abundant members at each fixed budget would imply nonexistence. Section 7 proves the converse direction too.

The draft uses published Diophantine theorems. It assumes no unproved conjecture. No formal verification or priority is claimed. The bounds are far outside practical computation. **Neither unrestricted finiteness nor nonexistence is established.**

### Idea of the proof

A tail estimate, even one uniform in the number of primes, leaves room for very many primes contributing almost nothing. The extra step is to use any small prime that the remaining product needs to approach 2. A decreasing dyadic index limits the part of its path still ahead. A second inequality bounds the part *behind* it. A small Fermat prime can instead occur as the length of a row at an enormous base. An effective bound for a fixed polynomial controls this case. This lets us cover the support by a bounded number of primary pieces, each of which can be responsible for further paths. We infer a bound on the size of a piece only when it is reached. A two-counter induction then bounds the whole search.

## 1. Integer accounts including numbers away from perfection

Take any odd $m$ with $4\nmid\sigma(m)$, support $S$, $a_x=v_x(m)$, $n_x=a_x+1$, $G_n(X)=1+X+\cdots+X^{n-1}$. There is at most one odd exponent. If present, its prime $q$ and exponent are both $1\bmod4$, since exactly one row has one factor of 2 (pair terms in an even length row). Write $\epsilon=1$ then, and $\epsilon=0$ for a square. All other bases are regular with even exponents.

For odd primes $z$, let $e_{xz}=v_z(G_{n_x}(x))$, $b_z=\sum_x e_{xz}$. A positive entry is **active** if $\operatorname{ord}_z(x)>2$. Orders divide $n_x$ and $4\nmid n_x$, so no Fermat prime receives an active entry. For $z\in S$ write $i_z$ for the number of active suppliers and $U=S\setminus(F\cup M)$ for the primes having at most one supplier. Let $c_x$ be the number of active targets in $S$ of row $x$.

For a regular row define
$$
 d_x=\max\{\tau(n_x)-1,\ c_x+\mathbf1_{\{\text{some active target outside } S\}}\}.
$$
Here $\tau$ counts divisors. This records a single bit for escape, regardless of how many distinct outside primes occur. For a split ($d_x\ge2$) it also bounds how many different Fermat primes the row can supply, since an inactive odd prime of a regular row divides both $x-1$ and $n_x$. Put $Q=c_q$ if present, zero otherwise, and set
$$
\begin{aligned}
D&=\sum_{\rm regular}(d_x-1), &B&=\sum_{z\in U}(1-i_z),\\
C&=\sum_{r\in M}(b_r-i_r), &T&=\#\{z\in S:b_z\ne a_z\},\\
O&=\sum_{\rm regular}(d_x-c_x), &\delta(m)&=D+Q+B+C+T .
\end{aligned}
$$
Each term is nonnegative. In particular $C$ counts each inactive valuation in $M$ in full and the excess above one of every active entry there. It is important to keep $T$ even when a target has exactly one active supplier. An edge at such a target need not fill its exponent. Counting internal active entries by rows and columns gives
$$
 \delta=\epsilon+\sum_{r\in M}(b_r-1)-|F|+O+T. \tag{1}
$$
We will not require an a priori bound on $O$.

At perfection $T=0$, $\epsilon=1$, and $O=0$. For the last assertion every divisor $j>1$ of a regular length demands a distinct prime of order $j$. To see this, $j$ is odd and $\Phi_j(x)$ is odd (evaluate the cyclotomic product for $G_j$ modulo 2). For an odd prime $\ell$ with order $b$, lifting gives $v_\ell(x^{bt}-1)=v_\ell(x^b-1)+v_\ell(t)$. Subtracting the proper cyclotomic factors shows that after index $b$ the only indices with a contribution are $b\ell^i$, $i\ge1$, each with valuation one. Such an $\ell$ at index $j$ would be its largest prime factor since $b\mid\ell-1$. The complex root product for $\Phi_j(x)$ exceeds $2^{\varphi(j)}$, which exceeds the largest prime factor of $j$ since $\varphi(j)\ge P-1$ for that prime $P\ge3$. Hence an order-$j$ prime occurs. Perfection places it in $S$, proving the assertion and $\delta(N)=\Delta(N)$.

If $d_x=1$ then $n_x=L$ is an odd prime. When $c_x=1$ there is no active escape. In this case
$$
 G_L(x)=L^\eta z^b,\qquad \eta=\mathbf1_{\{L\mid x-1\}}. \tag{2}
$$
Indeed the only inactive prime possible is $L$, with valuation one by lifting. A row with $\eta=1$ will be called normalized. The total of $d_x$ over the regular splits is at most $2D$.

## 2. How many mergers lack a distinct Fermat supplier?

We use just the large-base part of [FR26, §1](Fermat-returns-2026-12-22-FR26.md). Here is the argument to isolate the dependency. For distinct Fermat primes $f=1+2^u<g=1+2^v$ with $u\ge64$, and even $a,b\ge2$, equality $G_{a+1}(f)=G_{b+1}(g)$ is impossible.

Indeed $u,v$ are powers of two by factoring $X^j+1$ for odd $j>1$. Write $k=v/u$. Then $a<kb$ since $f^k>g$ and one can use just the terms indexed by multiples of $k$. Subtract 1 in the common value. The order of $f$ modulo $g$ divides $a$ and $2^v$, hence divides $c=2^{v_2(a)}$. If $c<k$ then $c\le k/2$ and $f^c<2^{2uc}\le2^v<g$, impossible. Lifting at 2 in the same subtraction gives $v_2(a)=v_2(b)$ since both bases are $1\bmod4$. Thus $k\le c\le b$ and $kb-a\ge c$. From
$$
 2^{v-u} f^{a+1}=g^{b+1}+2^{v-u}-1
$$
we get, on division by $2^{v(b+1)}$ and taking logarithms,
$$
 uk\ln 2\le u(kb-a)\ln 2<(a+1)\ln(1+2^{-u})<kb\,2^{-u}.
$$
Hence $b>u2^{u-1}$. But $0<2^{v-u}f^{a+1}g^{-(b+1)}-1<g^{-b}$. Apply Matveev [2] over the rationals with heights $\ln 2,\ln f,\ln g$ and coefficient bound $ub^2$. The constant $1.4\cdot30^6\cdot3^{4.5}<2\cdot10^{11}$ and $(\ln2)\ln f<u$, giving
$$
 b<2\cdot10^{11}u(1+\ln(ub^2)).
$$
The ratio $b/(1+\ln(ub^2))$ increases from $u2^{u-1}$ onward. At that starting value the denominator is below $1+5u$ and $2^{u-1}>2\cdot10^{11}(1+5u)$ from $u=64$ on. This is a contradiction.

Select the regular $f\in F$ with $u\ge64$, $d_f=1$ and $G_{n_f}(f)$ itself a prime in $M$. Mark that prime. There is one mark per selected $f$, with no repetitions, and its value exceeds $f$. Write $E$ for the unselected count in $F$, $W$ for the unmarked count in $M$ and $A=\sum_{r\in M}(b_r-2)\ge0$. Then
$$
 E\le 8+D+C+T+O .
$$
Indeed there are at most six possible smaller indices $u$, one $q$, and at most $D$ splits. A remaining nonsplit with $c_f=0$ costs a unit of $O$. Otherwise (2) is a pure power since $f-1$ is a power of two. At $M$ a payment exceeding one consumes a unit of $C$. At $U$ at most one row can hit $q$, and the unbalanced regular targets cost at most $T$ since each has a unique supplier. At a balanced regular target the payment would be a square, impossible here by Ljunggren [3], whose only odd-length square for $L>2$ is $G_5(3)=11^2$.

Since $|M|-W=|F|-E$, (1) now gives, for $\delta\le d$,
$$
 \epsilon+A+W=\delta+E-O-T\le 2d+8 . \tag{3}
$$
This cancellation of $O$ is why one need not charge for each outside prime. Among balanced regular members of $M$ at most $A/2\le d+4$ have exponent above two.

## 3. Paths and the cost of tracing one backward

Consider the regular vertices outside $F$. Separate high ($a_x\ge4$) and low ($a_x=2$). Within each class retain the edge $x\to y$ exactly when $x$ is a nonsplit with one internal active target $y$, $y\in U$ is balanced ($b_y=a_y$), and the row is normalized. Thus
$$
 G_L(x)=L y^{a_y},\qquad L=a_x+1,\qquad L\mid x-1 .
$$
Both degrees are at most one. Put $t_x=v_2(x-1)+v_2(a_x)$ and $w_x=\log_2(x^{a_x})$. At the source,
$$
 2^{t_x}\le (x-1)(L-1)/L<x,\qquad
 t_y\le v_2(y^{a_y}-1)=t_x-1. \tag{4}
$$
For the first inequality $L$ is odd and divides $x-1$. For the second, expand $G_L(1+z)-L$ at $z=x-1$. The linear term has valuation $t_x-1$. At degree $j\ge2$ use
$\binom L{j+1}=L(L-1)\binom{L-2}{j-1}/(j(j+1))$
and $v_2(j(j+1))\le j-1$ to get a strictly larger valuation. Dividing by odd $L$ changes nothing, and lifting at $y$ gives the inequality. In particular only paths and singletons remain.

**Backward estimate.** Along each edge $w^5/t^4$ strictly increases. Indeed $\log_2(a+1)\le4a/5$ for $a\ge2$ by $3^5<2^8$ and the decrease of $\ln(1+a)/a$. Hence
$$
 w_y>w_x-\log_2(a_x+1)
 \ \ge\ w_x\left(1-\frac4{5t_x}\right)
 \ \ge\ w_x\left(\frac{t_y}{t_x}\right)^{4/5},
$$
using (4) and the tangent bound for the concave power at 1. On a nonsingleton path the first vertex satisfies $w_0>2t_0$. At **any** vertex $j$, including the last,
$$
 16w_0\le w_0^5/t_0^4\le w_j^5/t_j^4\le w_j^5 . \tag{5}
$$
The number of vertices is at most $t_0$ by (4). This controls both directions at once, even with mixed exponents. A bound just on $t_j$ would control only the suffix.

### Starts and labels

Let $h$ count high paths. A balanced unshared regular target with an active input from a nonsplit regular row receives a full square. By [3] the only pure exception is $3^4\to11^2$. A normalized low row cannot pay a high target by Nagell [4] on $x^2+x+1=3y^n$, $x,y>1$, $n>2$. A regular Fermat source cannot be normalized. Thus a high start must be an unbalanced vertex, a balanced high member of $M$, a vertex in $U$ without active input, or an active recipient from $q$ or a split. Counting with possible overestimates,
$$
 h\le T+A/2+B+Q+2D\le3d+4. \tag{6}
$$

For each $f\in F$ with $f\ge5$, choose one regular supplier, which exists by sharing. It has $f\mid x-1$ and $f\mid n_x$, so is a high vertex outside $F$. If it is nonfinal on its high path, attach $f$ as a label there. Then $n_x=f$ by (2), so at most one label attaches to a vertex. There are at most $1+2D+h$ unattached members of $F$, allowing 3, the Fermat outputs of splits and one per nonsplit high terminal.

A low path starting at a marked member of $M$ is called secondary. Each such path corresponds to one selected $f$. Let $\ell$ count all other low paths. A start in $M$ among these is unmarked. At a balanced vertex of $U$ with an active input, a nonsplit regular supplier must be a high terminal, the possible pure exception from 3, or a low predecessor already included by the edge rule. A high source in $F$ has no normalized output. We get
$$
 \ell\le W+T+B+Q+2D+h+1\le7d+13 . \tag{7}
$$

### A partition with two levels

Form the following **primary pieces**.

* On each high path take its nonfinal vertices and their attached labels as one piece if nonempty. Keep the final vertex in a separate singleton. Its exponent need not be bounded by its base.
* Take each unattached member of $F$ by itself and include $q$ separately if present outside $F$.
* Take each of the $\ell$ other low paths as one piece.

The secondary pieces are the secondary paths. Their parent is the primary piece containing the corresponding $f$. This partitions every vertex exactly once, including unshared Fermat vertices in the regular classes if applicable. There are at most
$$
 2h+(1+2D+h)+1+\ell\le 18d+27 \tag{8}
$$
primary pieces. A primary piece has at most as many children as vertices, since each child requires a different $f$.

## 4. What a small prime forces

Let $X\ge3$ be an integer. Use the deliberately loose increasing bounds
$$
 H(X)=(4X)^{4300X^4},\qquad J(X)=2(X^2+XH(X))^5,\qquad Z(X)=2^{(2X)^5}.
$$

**Claim.** Any primary piece meeting $[1,X]$ has at most $J(X)$ vertices. A secondary piece meeting it has at most $(2X)^5$ vertices and its parent has at most $J(Z(X))$.

For a low path through $p\le X$ we have $w_p\le 2X$. By (5) its size is at most $(2X)^5$ and its first prime is at most $Z(X)$, also true for a singleton. At a secondary start $r$ its corresponding $f$ satisfies $f<r$, so the parent meets $[1,Z(X)]$.

For a primary high piece a nonfinal base $x\le X$ has $a_x+1\mid x-1$, hence $w_x\le X^2$. There is one further case. The small prime could be the label $f\le X$, while its supplier $x$ could be much larger. We then have
$$
 G_f(x)=fY^2,\qquad Y=y^{a_y/2},\qquad f\ge5 .
$$
Here $G_f$ is separable of degree $n=f-1\ge4$, since its roots are distinct nontrivial $f$th roots of unity. Apply Bérczes, Evertse and Győry [5, Theorem 2.2] over $\mathbb Q$ with just the infinite place, unit absolute discriminant and $Q_S=1$ in their notation. The coefficient height including the multiplier is $\ln f$. Their bound gives
$$
 \ln x\le (4n)^{4096n^4} f^{50n^4},\qquad
 \log_2 x\le H(X),\qquad w_x\le X H(X).
$$
Only this bounded-label estimate is needed. There is no claim that all such curves have no admissible points. By (5) and at most one label per vertex we obtain $J(X)$. Singletons need no estimate on the exponent. This proves the claim.

## 5. A uniform tail

For real $Y\ge3$ put $L_d=10d+21$. Then
$$
 \#\{p\in S:p\le Y\}\le L_d(1+\log_2 Y).
$$
Indeed each high path contributes at most $1+\log_2 Y$ since nonfinal indices are distinct and below $\log_2 x$. Count separately $F$, the marked low starts (inject into smaller Fermat primes), the other $\ell$ low starts and possibly $q$. For all low nonstarts together,
$$
 x^2+x+1=3y^2,\qquad (2y)^2-3((2x+1)/3)^2=1 .
$$
The positive solutions to $u^2-3v^2=1$ come from powers of $2+\sqrt3$. This follows by multiplying by $2-\sqrt3$ to decrease $u$ while $v>0$, keeping both coordinates nonnegative. The first coordinates more than double going forward once $v>0$. Hence there are at most $1+\log_2 Y$ distinct such $y\le Y$. The total coefficient is at most $h+\ell+4\le L_d$.

Using integer $X\ge3$ and the windows $2^jX\le p-1<2^{j+1}X$, we get
$$
 \sum_{p\in S,\ p-1\ge X}\ln\frac p{p-1}
 \le \sum_{j\ge0}\frac{L_d(2+j+\log_2 X)}{2^jX}
 =\frac{L_d(2\log_2 X+6)}{X}. \tag{9}
$$
This applies to every subcollection without a product of uncontrolled shared primes.

## 6. Uniform separation with at most k exposed primes

A unitary divisor is a product of complete prime-power components. Define $R(0)=1$. For integer $k\ge1$ use
$$
 b_0'=2,\qquad b_{i+1}'=2^{k+3}(k+1)(b_i')^k,\qquad R(k)=(b_{2k}')^k .
$$
These bounds increase with $k$. Let $P$ be the product of $I(p^a)$ over any at most $k$ components of $m$, including the empty product. Then either these components contain a perfect unitary divisor $u\le R(k)$ or
$$
 |P-2|\ge 1/(2R(k)). \tag{10}
$$

For $k=0$ this is immediate. Place the at most $2k$ marks $p,p^a$ in the $2k+1$ intervals $(b_i',b_{i+1}']$, $0\le i\le2k$, ignoring marks beyond them. Some interval $(b,b']$ is empty. Replace a factor by 1 if $p>b'$. When $p\le b$ and $p^a>b'$, use $p/(p-1)$, its limit as the exponent grows. Keep the rest. Each replaced factor changes by at most $2/b'$, all factors are between 1 and 2, and telescoping bounds the total change by $k2^k/b'<1/(2b^k)$.

The resulting rational has denominator at most $b^k$. With any limit factor its 2-adic valuation is at most zero, since all the retained components together supply at most one factor of 2 and a limit denominator is even. Thus it cannot equal 2 in that case. If it equals 2 with no limit factors, the retained prime powers themselves give a perfect unitary divisor at most $b^k$. In all other cases its distance from 2 is at least $1/b^k$, proving (10). This argument uses the single factor of 2 hypothesis even for the deficient problem.

## 7. The recursion and both implications

For the current upper bound $k$ on the number of exposed primes, let $n$ be the least integer at least two such that
$$
 L_d(2n+6)/2^n<1/(16R(k)).
$$
Such an integer exists by exponential decay. Put $X_k=2^n$ and $C_k=2J(Z(X_k))$. For this fixed $d$ define a function $V(r,s,k)$ as the maximum of $k$ and the following terms whenever their indicated conditions hold.
$$
\begin{array}{ll}
 V(r-1,s+C_k,k+C_k) & r>0,\\
 V(r,s-1,k+C_k) & s>0 .
\end{array}
$$
The first two coordinates decrease lexicographically. This is a finite computation by induction on $r$ and then $s$, with arbitrary $k$ at each step. Define
$$
 K_d=V(18d+27,0,0),\qquad R_d=R(K_d).
$$

Suppose $|I(m)-2|<1/(4R_d)$ and $\delta(m)\le d$. Initially nothing is exposed. Expose whole pieces, keeping every exposed child's parent exposed as well. Let $r$ bound the number of unexposed primary pieces and $s$ bound the number of unexposed children of already exposed parents. Initially (8) applies. Along any recursion branch $k\le K_d$.

At each stage apply (10) to the product $P$ on all exposed vertices. If it yields a perfect unitary divisor, we are done. Otherwise $P\le I(m)$ forces $P\le 2-1/(2R(k))$. In particular $I(m)-P>1/(4R(k))$. As $I(m)<3$,
$$
 \ln(I(m)/P)\ge (I(m)-P)/I(m)>1/(12R(k)).
$$
If all unexposed primes exceeded $X_k$, (9) would give an upper bound $1/(16R(k))$ for this same logarithm. So some unexposed prime is at most $X_k$.

Expose its piece and, if needed, its parent. Section 4 bounds the combined number added by $C_k$. If a primary piece was added, the number of newly available secondary pieces is at most its size. This is covered by the first branch. Otherwise one previously available secondary piece is consumed, as in the second branch. Both cases preserve all upper bounds, even with padding. The recursion cannot continue indefinitely. At $r=s=0$ no vertex remains, so the required small prime would be impossible. The perfect unitary divisor must therefore have been found. This proves Theorem 2.

If $I(m)=2$, that divisor must be all of $m$ since any omitted factor increases the product strictly. This proves Theorem 1. If $I(m)<2$ no such divisor can occur. If $I(m)>2$ and is close enough, the divisor is proper.

Conversely, suppose $N$ is odd perfect. Take arbitrarily large primes $p\equiv-1\bmod N$ by Dirichlet's theorem. Then $p\nmid\sigma(N)=2N$ and $G_3(p)\equiv1\bmod N$. In $Np^2$ all old internal accounts and escape bits are unchanged. The new regular row has $d_p=1$, its prime has no supplier and it contributes one to each of $B,T$. Thus
$$
 \delta(Np^2)=\Delta(N)+2,\qquad
 I(Np^2)=2(1+1/p+1/p^2)\longrightarrow 2^+.
$$
No conjecture on the factorization of $G_3(p)$ is required. This proves the limit-point equivalence. Combining the two directions gives a more precise conclusion. At a fixed budget, all sufficiently close abundant examples are coprime extensions of one of finitely many perfect cores, and the least prime of the extension must tend to infinity along any such converging sequence, since each extra component contributes at least $1+1/p$.

## 8. Information retained, checks and open questions

[FR26](Fermat-returns-2026-12-22-FR26.md) gives a sharper perfect-number tail. We used its large-base separation and the dyadic observation of [SC24](Strict-capacity-2026-12-22-SC24.md), with the arguments reproduced here. Neither the FR26 small-base certificates, its exclusion of slack one nor the length-five descent of [CN25](Cancellation-network-2026-12-22-CN25.md) is required.

The method transfer from [Joint](../../recursive-atg/Joint.pdf), [Lifts](../../recursive-atg/Lifts.pdf) and [Third pillar](../../geometry-of-representations/Third-pillar.pdf) is to test a proposed summary against all continuations and apply the test again to the summary itself. The forward decrease in (4) loses the length of the prefix. Combining height and index in (5) restores it. The next loss is the cost of the new paths unlocked by a primary piece. A count of available pieces can increase when a single parent exposes many children. Keeping their two counts separately restores a decreasing rank. The attachment of a child to a specific smaller prime is essential when the child is reached first. For example, a single unbounded parent with one arbitrarily small child need not itself meet any fixed small-prime cutoff without that rule.

The partition can be stored linearly in the incidence data once those data are supplied. The two branches in the recurrence bound possible costs, not the number of arithmetic realizations. Neither the integer bit lengths nor the size of a brute force enumeration are made practical. We never infer integer feasibility from a rank test, proof compression, or a learned score. At a shared target the actual sum still matters. For example $G_3(313)$ and $G_5(59)$ pay two and one copies of 181. Testing either against capacity two alone misses the overrun. These are sample rows, not a proposed perfect number.

**What remains.** For unrestricted finiteness the missing step is an upper bound for $\Delta$ on perfect inputs, or another argument that rules out an unbounded sequence of budgets. Theorem 2 is a reduction for nonexistence. To obtain a contradiction from the abundant side, an independent obstruction must exclude approach from above without assuming the perfect core is absent. A search restricted to numbers with no perfect unitary divisor cannot address this. A useful check on any proposed extension is whether it survives the explicit $Np^2$ construction.

## Sources and reproduction

1. L. E. Dickson's finiteness theorem and later bounds are discussed in [P. P. Nielsen, *An upper bound for odd perfect numbers*](https://mathdept.byu.edu/~pace/d14.pdf), introduction. This is context only.
2. E. M. Matveev, rational specialization of the formulation in [M. Ddamulira and F. Luca, Theorem 2](https://pure.mpg.de/pubman/item/item_3181483_1/component/file_3181485/Ddamulira-Luca_On%2Bthe%2Bx-coordinates%2Bof%2BPell%2Bequations_2020.pdf#page=7).
3. W. Ljunggren's square case as stated by [Y. Bugeaud and P. Mihăilescu, Theorem NL(i)](https://journals.msp.org/mscand/article/download/659/658).
4. T. Nagell's result for the normalized length-three sum, as recalled in [V. Patel, Theorem 4.1.1, equation (4.2)](https://wrap.warwick.ac.uk/id/eprint/95153/1/WRAP_Theses_Patel_2017.pdf). We only use the exclusion for $x,y>1$ and exponent greater than two.
5. A. Bérczes, J.-H. Evertse and K. Győry, [*Effective results for hyper- and superelliptic equations over number fields*, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4).

Run `python3 -B verify_FS27_20261222.py` with Python 3.10+ and assertions enabled. Compare stdout with the [archived log](Fixed-slack-finiteness-2026-12-22-FS27.log). Only the standard library is used. Tests use exact integers and rational arithmetic on auxiliary cases, including nonperfect inputs, a finite model of the exposure process and truncation intervals. They do not evaluate the full recursion, verify the imported theorems or certify either proof.
