# Triangular minors after removing one target per divisor sum

**Jacob Sussman** · AI-assisted proof draft for review

A prime power $p^a$ supplies a prime $q$ if $q\mid S_a(p)$, where $S_a(X)=1+X+\cdots+X^a$. At each ordinary prime power of a hypothetical odd perfect number, remove **one freely chosen target** and all copies of it. Can the other contributions be described by a bounded number of independent columns?

Under the [logarithmic frame hypothesis (F)](Jets.md#2-the-exact-height-input), the answer is negative along any unbounded family. The proof gives triangular minors using only the positions of nonzero entries. We have not verified the [source development of (F)](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79).

This combines the rank question of [Escape, Theorem 10](Escape.pdf) with [Forks](Forks.md) and the column selection argument of [Triangular](Triangular.md). The graph can have arbitrarily many vertices and arbitrary exponents. The result still permits large, highly branching graphs.

## 1. Statements

Let $N>1$ be odd, with at most one prime to an odd exponent. Call the even-exponent primes ordinary and write
$$
 a_p=v_p(N),\quad W_p=a_p\log p,\quad L=\log N,\quad
 D=N/\gcd(N,\sigma(N)).
$$
For every ordinary prime $p\mid N$ consider the **distinct** prime factors $q\mid N$ of $S_{a_p}(p)$. Omit at most one of them per row. From the remaining positions erase any further set at cost
$$
                         J=\sum_{(p,q)\ {\rm erased}}\log q ,
$$
once per erased position. Let $r$ be the largest size of a triangular minor in what remains. That is, for distinct rows $p_i$ and distinct columns $q_i$ their diagonal positions remain and the positions $(p_i,q_j)$ with $j<i$ are absent. The maximum is zero for empty support.

**Theorem 1.** Assume (F). For every fixed $r_0$, uniformly over the choices and erasures, if $r\le r_0$ then
$$
                  \boxed{L\ll_{r_0}1+\log D+J.}                   \tag{1}
$$
In particular for odd perfect numbers ($D=1$), forcing triangular size at most $r_0$ after the free omissions costs $J\gg_{r_0} L$ for sufficiently large $N$. This remains true whenever $\log D=o(L)$, including odd harmonic numbers with exactly one odd exponent, since $\sigma(N)\mid N\tau(N)$ then implies $D\le\tau(N)$ and $\log\tau(N)=o(L)$.

Thus even after the free omissions, the minimum rank of a matrix with this support over any field tends to infinity in these families. Indeed a triangular minor remains nonsingular under arbitrary assignments of nonzero field entries on its support. This applies to the incidence matrix in every characteristic and to the valuation matrix over $\mathbb Q$. Reducing the valuations modulo a prime can change the support, so the assertion for the incidence matrix does not automatically transfer to those reductions.

Here is the local result underlying (1). Take any finite set of distinct odd primes $p$ with positive even exponents. Keep the notation $W_p$ and put $L_0=\sum W_p$. Write
$$
                   S_{a_p}(p)=A_p B_p y_p^{b_p},                 \tag{2}
$$
where $A_p,B_p$ are positive integers. The chosen target $y_p$ is an odd prime and $b_p\ge1$, or the last factor is absent. Targets may be internal or external. Require only
$$
               \sum_{p:y_p=q} b_p\le a_q\qquad(q\text{ internal}).
$$
Use $r$ for the triangular size of the incidence matrix of $A_p$ at **all** primes. Define
$$
 R=\log\operatorname{rad}\prod_p A_p,\qquad
 J_0=\sum_p\log\operatorname{rad} B_p,\qquad
 M=\max_p W_p .
$$
Here $\operatorname{rad}$ counts each prime once. Let $t$ be the number of distinct external chosen targets and put $M=0$ for an empty system.

**Theorem 2.** Assume (F). With an absolute, possibly ineffective constant $C$,
$$
 \boxed{L_0\le \exp(C(1+r))\,\big(1+R+J_0+tM\big).}            \tag{3}
$$
For example, consider a group of ordinary prime powers in an odd perfect number. If each row has at most one distinct internal recipient, put the exterior factors in $A_p$ and take $B_p=1$. Then $t=0$ and $L_0\le\exp(C(1+r))(1+R)$. One may use the rational rank of the exterior valuation matrix in this bound. Each extra internal recipient can instead be charged in $J_0$. No strong connectivity or internal predecessor assumption is needed.

## 2. Two elementary facts about triangular size

**Removing infrequent columns.** In any nonempty row family of triangular size at most $r$, discard the rows hit by a nonempty column meeting less than a quarter of the current rows, while such a column exists. Each step selects the column and a row that it hits. Later selected rows have zero in that column, so there are at most $r$ steps. At least $(3/4)^r$ of the initial row count survives. All columns still used hit at least a quarter of the survivors. In particular if the log radical in each row is at most $KX$, their joint log radical is at most $4KX$.

This also works for pairs of rows indexed by a start $p$, using the two blocks of columns for $A_p$ and $A_{y_p}$. In a triangular minor, the subsequence of selections in either block is triangular in the original matrix. Even if some second rows repeat, selected second rows in that subsequence must be distinct. Thus there are at most $2r$ steps.

**Counting scales.** Process rows by increasing $W_p$, recording one whenever it introduces a new prime in $A_p$. Such rows, with a fresh prime from each and with the order reversed, give a triangular minor. There are at most $r$ recorded rows, of weights $s_1,\ldots,s_d$. Also $\log A_p\le W_p+\log2\le2W_p$. For fixed $\delta>0$ call $p$ heavy if $\log\operatorname{rad}A_p\ge\delta W_p$. If a band $[2^n,2^{n+1})$ contains a heavy weight, then
$$
                    \delta 2^n\le2\sum_{s_j<2^{n+1}}s_j.
$$
After dividing by $2^n$ and summing over those bands, each $s_j$ contributes at most 8 by a geometric sum. Thus at most $8r/\delta$ bands contain heavy vertices, and every heavy weight is at most $R/\delta$.

## 3. The conditional inputs

We use three conclusions of [Forks, Sections 2–4](Forks.md#2-the-height-inputs), including its proof of the two-step estimate. We spell out their roles to separate them from the finite graph argument.

* At scale $X\to\infty$, take a fixed number of rows with $W_p\asymp X$ and $Y_p=p^{a_p+1}$ algebraically independent over $\mathbb Q$ as sequences on a nonprincipal ultrafilter. Then
$$
 \sum_p (a_p-1)\log p
       \le\log\operatorname{rad}\prod_p S_{a_p}(p)+o(X).         \tag{4}
$$
Indeed use [Forks, (2)](Forks.md) and $Y_p-1=(p-1)S_{a_p}(p)$, paying at most $2\log p$ per row besides its output. If the number of distinct bases in a fixed scale range tends to infinity, any fixed number of independent $Y_p$ can be selected. They are distinct integers. A nonzero polynomial of degree $d$ vanishes on at most $d m^{s-1}$ tuples of length $s$ drawn from $m$ values, by univariate interpolation and induction. Avoid the first finitely many rational polynomials, increasing the list slowly. For one growing row the same calculation gives the uniform lower bound $\log\operatorname{rad} S_{a_p}(p)\ge(a_p-1)\log p-o(W_p)$.
* [Forks, Lemma 2 and Corollary 4](Forks.md#3-when-two-rows-cannot-meet) give constants $\delta_*>0$, $M_*>0$, $\epsilon_*>0$. Among arrows $p\to y_p$ of weight $W_p>M_*$ with $\log\operatorname{rad}(A_p B_p)\le\delta_* W_p$, no two distinct starts share a chosen target. For two consecutive such arrows to internal targets $p\to y\to z$, we have $W_z\ge(1+\epsilon_*)W_p$.
* [Forks, Lemma 3(2)](Forks.md#4-two-successive-quadratic-rows-at-the-same-scale) precludes unboundedly many distinct starts of triples $p,y,z$ with $S_2(p)=D_p y^b$, $S_2(y)=D_y z^d$, all three prime logs uniformly $(1+o(1))X$, if every fixed number $s$ of these triples has joint log radical of the $D_p,D_y$ at most $KX+o_s(X)$ for the same $K$ independent of $s$. No requirement on the number of primes in the cofactors is imposed. The lemma requires distinct starts across the family. Its proof permits $z=p$ within a triple. The two projections used for interpolation are the lists of $p$ and of $y$, each separately independent.

## 4. Exceptional steps

Choose small absolute $\eta,\delta>0$ and a large absolute $M_0$ as justified below, with $\eta<\min(1/20,\epsilon_*)$, $2\delta\le\delta_*$ and $M_0>M_*$. Call a row eligible if $W_p>M_0$ and $\log\operatorname{rad}B_p\le\delta W_p$. An eligible row is good if it has a chosen target satisfying
$$
                 \log y_p\ge(1-1/a_p-\eta)W_p.                \tag{5}
$$
Otherwise call the eligible row short. A good row with internal target has $W_y\ge0.9W_p$ and $W_p\le3\log y_p$. Call a start slow when $p\to y\to z$ are good steps to internal targets and $W_z<(1+\eta)W_p$. Both starting rows must be eligible.

For suitable constants, each dyadic weight band has at most $C(4/3)^{2r}$ slow starts and at most $C(4/3)^r$ short starts. In the entire system at most $C(4/3)^r$ good starts have any specified target, internal or external.

**Slow starts.** First choose $\eta,\delta$ simultaneously. If no sufficiently small pair works, take both tending to zero with the count of slow starts in one band divided by $(4/3)^{2r}$ tending to infinity. Prune the paired column blocks as in Section 2. This leaves unboundedly many starts. Their weights tend uniformly to infinity because the band has unboundedly many distinct primes. On a good step the ratio $W_y/W_p$ is at least $a_y(1-1/a_p-\eta)$, hence at least $1-o(1)$, or $3/2-o(1)$ if either exponent is at least four. Thus all three exponents must be two, with both weight ratios tending uniformly to one.

For a band $[Z,2Z)$, $\log A_p+\log A_y=O(Z)$ on these pairs since $W_y\le W_z/0.9$. By pruning, the joint log radical of the $A_p,A_y$ is $O(Z)$ with an absolute constant. Thin to unboundedly many starts with $\log p=(1+o(1))X$ uniformly at some $X\asymp Z$, by partitioning the band into a slowly increasing number of equal intervals. The logs of $y,z$ have the same asymptotic size. For any fixed number $s$ of the triples the $B$ factors add $o_s(X)$ to the joint log radical by eligibility and $\delta\to0$. This contradicts the triple input in Section 3 with cofactors $A_p B_p,A_y B_y$. Fix such $\eta,\delta$. Shrinking $\delta$ or increasing $M_0$ can only reduce the count for this fixed $\eta$.

**Short starts.** Shrink $\delta$ below $\eta/4$. Suppose the bound fails in a band $[Z,2Z)$. Pruning leaves unboundedly many short rows with joint log radical of the $A_p$ at most $16Z$. Take $\log y_p=0$ for a missing choice. By (4) on $s$ independent rows,
$$
 \sum_p ((a_p-1)\log p-\log y_p)
   \le 16Z+\delta\sum_p W_p+o_s(Z).
$$
The left side exceeds $\eta\sum_p W_p$. Choosing $s>16/(\eta-\delta)$ gives a contradiction. The same argument with a common target $y$ uses $X=\log y$ and $X/2\le W_p\le3X$ on the good starts. Pruning now leaves joint $A$ log radical at most $24X$, and the common target costs only $X$ once. Since $(a_p-1)\log p\ge W_p/2$, (4) again gives a contradiction for large fixed $s$. The scale tends to infinity in both arguments by distinctness. This proves the counts.

**Where the exceptional starts occur.** Take $M_0$ sufficiently large that the single-row version of (4) loses at most $\eta W_p/4$ beyond this threshold. A short row must then be heavy, since the log radical besides the chosen prime exceeds $3\eta W_p/4$ and $B_p$ pays at most $\delta W_p$. At a slow start at least one of $p,y$ must be heavy by the two-step input of Section 3. Here $0.9W_p\le W_y\le(1+\eta)W_p/0.9$. By Section 2 only $O(r)$ dyadic bands can contain short or slow starts, and all these starts have weight $O(R)$. The implied constants are absolute once the thresholds have been chosen.

## 5. Summing the weights

Stop at every ineligible row, every short or slow start, and every good row with an external chosen target. The sum of the stopping weights is at most
$$
                \exp(O(1+r))(1+R+J_0+tM).
$$
Indeed rows of weight at most $M_0$ cost $O(1)$ by distinctness, and the other ineligible rows cost at most $J_0/\delta$. Section 4 counts the remaining stops, using the common-target bound for each of the $t$ external targets.

Draw just the chosen arrows out of nonstopping vertices. Every step has weight ratio at least $0.9$, and over every two steps the ratio is at least $1+\eta$ by the definition of slow. These weights rule out cycles, so each vertex reaches a stop. Each forward path visits a fixed dyadic band $O(1)$ times, by applying the two-step growth separately to each parity of position. It meets $O(r)$ heavy vertices by Section 2.

A nonstopping vertex which is not heavy has $\log\operatorname{rad}(A_p B_p)\le 2\delta W_p$. By the injectivity input, at most one such vertex points to any target. Mark all stops and all heavy vertices. Partition the system into chains, each containing one mark as endpoint and all the consecutive unmarked predecessors up to the next mark, excluding that next mark. Equivalently assign a vertex to the first mark reached, including itself. Each part is a single chain by injectivity. The sum of its weights is at most $C_1$ times its endpoint weight by summing the geometric series on the two parities.

Each nonstopping mark points into one chain, giving it that chain's endpoint as parent. For a fixed chain with endpoint $v$, the sum of weights of its immediate child marks is bounded by
$$
 \sum_{q\ {\rm in\ chain}}\ \sum_{p\ {\rm child\ mark}:\ y_p=q}3\log q
     \ \le\ 3\sum_{q\ {\rm in\ chain}} W_q\ \le\ 3 C_1 W_v .
$$
We used (5) and the chosen-target capacity. This is the only step requiring that capacity. No child is counted twice. The parent graph has depth $O(1+r)$ by the bound on heavy vertices along a forward path. Summing by depth from the stops bounds all marked weights by $\exp(O(1+r))$ times the stopping weight. Restoring the unmarked chains costs at most another $C_1$. This proves (3). $\square$

## 6. A tail estimate for an entire integer

Return to Theorem 1. Write $\sigma(N)/N=U/D$ in lowest terms. In particular
$$
                        \log U\le\log D+\log(1+L)
$$
by summing reciprocals of divisors. Let $W_1\ge W_2\ge\cdots$ list **all** weights including the odd-exponent one if present. Pad by zeros. We claim that for every integer $j\ge0$,
$$
 \sum_{i>j}W_i
     \le \exp(O(1+r))\big(1+\log U+J+(j+1)W_{j+1}\big).        \tag{6}
$$

Use the ordinary rows beyond the first $j$ as the local group. For each row put the remaining entries, with full multiplicities, in $A_p$. Put the paid erasures in $B_p$ with full multiplicities. Use its free omission, if any, as the chosen target. All output factors outside $N$ go into $B_p$. To ensure the chosen-target capacities, trim any excess chosen copies at each internal target, moving these copies into the relevant $B_p$ and dropping the chosen target there if no copy remains. Outside factors and excess copies together cost at most $\log U$ by factorization. In particular $J_0\le J+\log U$. No $A_p$ is changed.

The $A$ matrix has triangular size at most $r$. By the fresh-column selection in Section 2 its joint log radical is at most $2rW_{j+1}$. There are at most $j+1$ external chosen targets and each weight is at most $W_{j+1}$. Apply (3) and add back at most $W_{j+1}$ for the odd-exponent row beyond the first $j$. This gives (6).

## 7. Deleting finitely many rows

Suppose (1) fails with $r\le r_0$. Then $L\to\infty$ and $\log U+\log D+J=o(L)$ along a sequence. Pass to a subsequence on which the normalized weights tend to $w_i$ for every fixed index. These are nonincreasing with sum at most one, so $(j+1)w_{j+1}\to0$ by summability. Dividing (6) by $L$, taking the upper limit and then sending $j$ to infinity gives
$$
                 \lim_{j\to\infty}\limsup_N
                    \sum_{i>j} W_i/L=0 .                        \tag{7}
$$

Take further diagonal subsequences fixing the limits $\lambda_i$ of $\log p_i/L$ at all positions and stabilizing every individual zero or one in the remaining incidence matrix. Use zero rows for missing or odd-exponent positions and zeros for missing columns. Keep only columns with $\lambda_i>0$. Each such column has finite support in the limiting matrix. Indeed the exponent is bounded, and excess copies cost at most $\log U=o(L)$, too little for even one excess copy there. Every finite triangular minor has size at most $r_0$ since it occurs eventually.

The union of the supports of these columns is finite. Otherwise choose a column with a new row outside all previous supports repeatedly, possible since each previous support is finite. The fresh rows and columns give triangular minors of arbitrary size. Write $T$ for the primes at this finite set of row indices in each integer, adjoining its odd-exponent prime if present.

Apply [Forks, Theorem 1](Forks.md#1-statement) to the deletion of $T$. Its quantity $J_T$ counts the remaining distinct targets outside $T$ per remaining row, except for the largest. Thus the free omission per row need never be charged, since omitting the largest minimizes what remains. Besides $J$, the only possible cost is from surviving entries of our matrix outside $T$.

Fix $j$. In the first $j$ rows and columns that cost is $o(L)$ since positive-log columns have lost every fixed surviving supplier, and the other fixed columns have $\log p_i=o(L)$. Later columns cost at most $\sum_{i>j}W_i+\log U$ by factorization. Later rows cost at most $\sum_{i>j}W_i+\log(U/D)$ by multiplicativity and nonnegative log abundancy increments. Therefore (7) gives $J_T=o(L)$. The cardinality bound on $T$ is fixed along the subsequence and independent of $j$. Now $L\ll_{|T|}1+\log D+J_T$ is a contradiction. This proves (1). $\square$

## 8. Scope and replication

The [finite checker](source/Residual-source/verify.mjs) tests triangular selection, paired columns, scale counting and chain aggregation on small inputs. Run with Node using `node verify.mjs`. The run covered 32,768 binary matrices of size five by three, 98,304 paired blocks, and 79,524 admissible partitions of 5,040 directed forests with seven ordered vertices under each of two weight assignments. The second includes 2,736 forests with a decreasing step. The geometric sum was tested at both integer endpoints of 513 dyadic bands. The proof uses the cited conditional arithmetic inputs for unbounded configurations. The tests cannot establish those inputs or verify the limiting argument. The global constant in (1) is ineffective and no quantitative dependence on $r_0$ is claimed there.

Even accepting (F), these results allow a graph with arbitrarily large triangular minors after the removals. They give no upper bound on the possible number of independent columns that would conflict with Theorem 1. This is a proof draft for independent review.
