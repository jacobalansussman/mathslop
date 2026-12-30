# A gap at every return time, or an exact cyclic partition

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

This argument tracks a whole frontier and its possible future together. It applies to the **full** prime graph, including the prime of odd exponent. It neither proves nonexistence nor assumes an abc inequality. The gap in probability depends on the starting prime power. The gap in log mass is absolute.

## 1. Statement

Assume $N$ is odd and perfect. Write $S$ for its primes, $a_i=v_i(N)$, $h_i=a_i\log i$ and $s_i=\sigma(i^{a_i})$. The unique prime $E$ of odd exponent exists because $v_2(\sigma(N))=1$. Given a demanded prime $i$, choose a supplying prime $j$ with probability
$$
 P_{ij}=v_i(s_j)/a_i .
$$
These rows sum to one. Put $A=\log3$, $B=\log2$, $r=A-B$ and $\Delta=r/2$. Write $\alpha_n(p)$ for the probability, starting at $p$, that the first positive return occurs at step $n$.

**Proposed dichotomy.** For each $p$ one of the following holds.

* There is a partition into nonempty classes $S_0,\ldots,S_{d-1}$, $d\ge2$, with $S_0=\{p\}$. Every transition goes from a class to the next, cyclically. First return then occurs at $d$ with certainty.
* For **every** $n\ge1$,
$$
 h_p(1-\alpha_n(p))\ge\Delta,\qquad
 (P^n)_{pp}\le \frac{2h_p}{2h_p+\Delta}.                         \tag{1}
$$

At most **two** primes can have the first behavior, using the classical square-repunit theorem in Section 5. Consequently for $k=\omega(N)$ and all $n\ge1$,
$$
 \boxed{\displaystyle
 \sum_p h_p(1-(P^n)_{pp})
 \ge (k-2)\frac{A\Delta}{2A+\Delta}.}                            \tag{2}
$$
Indeed $h_p\ge A$. The same bound applies even when each prime chooses its own positive time. This controls return to the **same** vertex. Section 6 extends the first-return argument to every nonempty proper set of primes. A walk could still stay on the support forever. After division by $\log N$ the right side can be small.

## 2. First hits and the cost of crossing a frontier

Define $M_{ij}=h_iP_{ij}$ and $b_j=\log(s_j/j^{a_j})$. By exact factorization,
$$
 \sum_i M_{ij}=h_j+b_j-B{\bf1}_{j=E},\qquad
 b_j>0,\quad\sum_j b_j=B.                                         \tag{3}
$$
Every positive $M_{ij}$ is at least $A$. Fix $p$ and a proposed first-return time $n$. Set $f_u(j)$ equal to the probability of first hitting $p$ at time $u$ from $j$, counting time zero. Thus $f_0={\bf1}_p$ and $f_{u+1}=P f_u-\alpha_{u+1}(p){\bf1}_p$. Crucially, $\sum_{u\ge0}f_u(j)\le1$. Iterating (3) gives
$$
 h^\top f_v\le h_p+\sum_{u=0}^{v-1} b^\top f_u .                    \tag{4}
$$

Let $S_t$ be all vertices reachable from $p$ in exactly $t$ steps, allowing repetitions for now. For $j\in S_t$ set
$$
 c_t(j)=\sum_{i\notin S_{t-1}} M_{ij},\qquad
 H_t=\sum_{j\in S_t} h_j f_{n-t}(j).
$$
An odd factor sent by $j$ outside the previous frontier gives $c_t(j)\ge A$. Call this a leak. Set $X=h_p(1-\alpha_n(p))$. For every $1\le T\le n$,
$$
 \boxed{\sum_{t=1}^T\sum_{j\in S_t}
       (c_t(j)+B{\bf1}_{j=E})f_{n-t}(j)\le X+B.}                  \tag{5}
$$
Indeed $H_0=0$. Applying (3) to the incoming rows of $S_t$ gives
$$
 H_t=H_{t-1}+{\bf1}_{p\in S_{t-1}}h_p\alpha_{n-t+1}(p)
     +\sum_{j\in S_t}(c_t(j)+B{\bf1}_{j=E}-b_j)f_{n-t}(j).
$$
Keep the positive return term at $t=1$ and drop the others for a lower bound. Apply (4) to $H_T\le h^\top f_{n-T}$. The two ranges of $b$ terms are disjoint in time. Together they cost at most $\sum_j b_j=B$. This proves (5).

## 3. Why a leak cannot hide behind very little probability

Assume $X<\Delta$. Stop at the first $t$ with a leak, a path back to $p$, or $t=n$, whichever comes first. The sets $S_0,\ldots,S_{t-1}$ are disjoint. If two intersect at positive indices $i<j<t$, any predecessor of a shared vertex belongs to both preceding sets, since there were no leaks. Iteration reaches an earlier return to $p$.

Write $w_u(j)=h_p(P^u)_{pj}$. For each $u<t$ the total positive deficit $\sum_{j\in S_u}(h_j-w_u(j))_+$ is at most $B$, and zero if $E$ has not occurred in $S_1,\ldots,S_u$. To see this start with zero deficit. At a leak-free step (3) shows that the new deficit is componentwise bounded by the old positive deficits propagated with $P$, plus $B$ at $E$ if present. Stochasticity preserves their total before the addition. The sets are disjoint, so $E$ is charged at most once.

For every $j\in S_t$ at least one incoming edge from $S_{t-1}$ has weight at least $A$. Subtracting the propagated deficit yields
$$
 w_t(j)\ge A-B=r,\qquad
 w_t(j)\ge A\quad\text{if }E\notin S_1\cup\cdots\cup S_{t-1}.       \tag{6}
$$
The same estimates apply at every preceding positive step. No path has already returned strictly before $t$. For $1\le u\le t$, conditioning at step $u$ gives
$$
 X=\sum_{j\in S_u}w_u(j)(1-f_{n-u}(j)).
$$
At $u=t<n$ a path that hits $p$ at that step is correctly counted as a failure, since $f_{n-t}(p)=0$.

There cannot be a return at $t<n$ because that would cost at least $r$. A leak at $t$ is impossible as well.

* If $E$ did not occur at an earlier positive step, (6) makes the leak cost at least $A-X>B+X$ in (5).
* Otherwise take the first earlier occurrence of $E$. This charge and the leak together cost at least $(A+B)(1-X/r)>(A+B)/2>B+X$.

Both contradict (5). We reach $t=n$. Since $f_0(j)=0$ for $j\ne p$, (6) rules out any such endpoint. Thus $S_n=\{p\}$. The preceding sets form a cyclic partition of their union. This union must be all of $S$. Otherwise its product $U$ of exact components satisfies $U\mid\sigma(U)$ by closure under suppliers, impossible because $1<\sigma(U)/U<2$ for a nontrivial proper divisor. Since $P$ has zero diagonal the period is at least two. This proves the first-return alternative. The swap argument in [the renewal note, §2](layers/RENEWAL.md#2-a-transfer-from-first-returns-to-all-returns) gives the second inequality in (1).

## 4. The arithmetic of the exceptional partition

For such a partition let $U_j$ be the product of the prime powers in class $S_j$. Exact balance says, with cyclic subscripts,
$$
 \sigma(U_j)=2^{{\bf1}_{E\in S_j}}U_{j-1}.                          \tag{7}
$$
In particular the class containing $E$ has largest product, the preceding class has smallest product, and all products are within a factor of two. This is the periodic product identity in the [earlier project notes](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/11-Results/2050.md).

Any other vertex with deterministic first return must be a singleton of this **same** partition. Indeed a walk from it hits $p$ at the prescribed phase within $d$ steps. Starting there afresh, every member of the original vertex's class is reachable with positive probability on the next pass through that class. If it is a different member the first return to the original vertex misses time $d$. The original vertex is also reachable with positive probability at $d$, and no return is possible earlier. This excludes a deterministic first return at any time for a member of a nonsingleton class.

## 5. At most two singletons

An ordinary singleton $x^a$ whose preceding class is also ordinary has $\sigma(x^a)$ a square. Here $a$ is positive even. By [Ljunggren's square-repunit theorem, stated on page 4](https://math.colgate.edu/~integers/m34/m34.pdf#page=4), the only possible odd length greater than one is $x=3$, $a=4$, with sum $11^2$. But then the preceding class is itself the singleton $11^2$, and $\sigma(11^2)=7\cdot19$. Equation (7) would give a class with two odd exponents. This is impossible.

Thus a singleton must be either the Euler class or its immediate successor. The theorem used here concerns square values only. No general Nagell–Ljunggren conjecture is used. Without this input Sections 1–4 still prove (1) outside singleton classes. An exact periodic partition with one or both indicated singleton classes has not been excluded here.

## 6. First returns to arbitrary sets

Let $T$ be any nonempty **proper** subset of $S$, and put $H=\sum_{i\in T}h_i$. Start at $i\in T$ with probability $h_i/H$. Let $\tau_T$ be the first positive visit to any member of $T$, even a different one. For every $n\ge1$, either
$$
 H\Pr(\tau_T\ne n)\ge\Delta,                                      \tag{8}
$$
or the entire graph admits a cyclic partition with exactly $n$ classes, one of them exactly $T$. In the latter case $\tau_T=n$ surely from **every** start in $T$.

To prove this, put $S_0=T$ and $f_0={\bf1}_T$. Write $z_u={\bf1}_T\cdot(P f_{u-1})$ for $u\ge1$, using componentwise multiplication. Set $f_u=P f_{u-1}-z_u$. Then $h^\top z_u=H\Pr(\tau_T=u)$ and the first-hit probabilities $f_u(j)$ still sum to at most one at each $j$. Equation (4) starts with $H$. In the frontier recurrence the return term is now
$$
 \sum_{i\in S_{t-1}}h_i z_{n-t+1}(i).
$$
At $t=1$ this is $H\Pr(\tau_T=n)$. All later terms are nonnegative. Thus (5) holds with $X=H\Pr(\tau_T\ne n)$.

Start the forward weights at $w_0(i)=h_i{\bf1}_T(i)$ and stop at the first leak, positive visit to $T$, or time $n$. Before the stop, any overlap again propagates backward to a positive visit to $T$. The initial deficit is zero, so (6) and the conditional expression for $X$ hold unchanged. If $X<\Delta$, the two leak estimates exclude every leak through the stop. An early visit costs at least $r$, and an endpoint outside $T$ at time $n$ also costs at least $r$. Hence $S_n\subseteq T$ with no earlier visit.

The union through time $n-1$ is closed, hence is all of $S$ as in Section 3. In particular the graph is strongly connected, since the reachable set of any vertex is closed. Every member of $T$ has an incoming edge, necessarily from $S_{n-1}$. This proves $S_n=T$. The case $n=1$ would force $T=S$. Conversely a cyclic class has the stated return time. Waiting times for successive visits to a set can depend on the entry vertex. On a directed three-cycle, two adjacent vertices always return to their set at step three, but can first return at one or two. The swap bound in [the renewal note](layers/RENEWAL.md) is only used for singletons.

**How many sets can be exceptional?** Let $D$ be the greatest common divisor of the positive lengths of closed walks at a fixed base vertex. Every period $n$ in this construction divides $D$. For such a divisor, the length modulo $n$ of a path from the base to any vertex is well defined, by appending a common path back to the base. These residues give the unique cyclic partition of that length up to rotation. All residues occur along a closed walk. Thus among the $2^{|S|}-2$ nonempty proper sets, exactly
$$
 \sum_{n\mid D,\ n\ge2} n
$$
have a deterministic first-return time. Classes for distinct divisors cannot coincide because their return times differ. All remaining sets satisfy (8) at every positive time. This count uses no theorem on square repunits.

Applying Section 5 to the partition of length $D$ gives $2D\le |S|+2$ by counting the vertices of nonsingleton classes. By (7) every exceptional set of return time $n$ satisfies $|H-(\log N)/n|<\log2$, since the class products are within a factor of two. This gives a test for the gap using the mass alone.

**A finite test for a proposed Euler class.** If its product is specified as $U$, (7) determines every preceding class. Require $U$ odd, $U>1$ and $v_2(\sigma(U))=1$. Begin at $V=\sigma(U)/2$. Require $1<V<U$. Each new ordinary product must be an odd square coprime to every earlier product, including $U$. Replace it by $\sigma(V)$ until returning to $U$ or failing a requirement, rejecting any overshoot. The ordinary products strictly increase and are bounded by $U$, so the test terminates. Conversely a successful list has pairwise coprime class products, and multiplying the identities gives an odd perfect number by multiplicativity. This checks a specified product. There is no bound here on the possible $U$.

## 7. Scope

The result is about synchronized return. It says nothing by itself about the time to exit a block. Even the exact global equations here are necessary conditions on a hypothetical odd perfect number. No argument turns (2) into an impossibility. The program tests the algebra and the renewal step on finite controls. The reasoning above needs review and has not been formally verified.
