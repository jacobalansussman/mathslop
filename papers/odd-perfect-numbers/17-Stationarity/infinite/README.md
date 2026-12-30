# How rarely the infinite prime system comes back

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. A return estimate

In the [directed construction, Sections 2–5](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/16-Distribution/Returns.md) every prime can reach every other prime. The product of abundancies can be exactly two. Nevertheless a walk tracing uniformly chosen prime copies back to their suppliers can have arbitrarily small probability of ever returning to its starting prime.

Use the Euler prime $E$, exponents $a_x$, and kernel
$$
        P_{xy}=v_x(\sigma(y^{a_y}))/a_x.
$$
Assume the construction there, including its choice of a cutoff above **all** previously introduced primes. The following argument is conditional only on the stated construction rules. It does not require quantitative bounds for finding the primes in progressions. At stage $i$, write $v_i$ for the target being assigned an exponent, $t_i$ for the fresh supplier closing the path, and $S_i$ for the previously assigned vertex being furnished one copy. Put $k_i$ equal to the number of copies already received by $v_i$ before stage $i$.

**Proposed theorem.** Let $T=t_1$ and $q=3k_1/T$. Then $0<q<1/4$ and the first positive return time $\tau_E^+$ satisfies
$$
 \sum_{n\ge1}q^{-n}\Pr_E(\tau_E^+=n)\le1,
 \qquad
 \Pr_E(\tau_E^+<\infty)\le q^3.                                \tag{1}
$$
For the start $13\to7$ one has $k_1=1$, so the second bound is $27/T^3$. The construction permits arbitrarily large $T$. For all fixed vertices $x,y$, $P^n_{xy}=O_{x,y}(q^n)$. Every finite region therefore has finite expected occupation from any start. In fact with probability one the walk eventually visits only fresh suppliers $t_j$ with strictly increasing stage indices.

The estimate applies to every output of this construction with its stated start, including the alternative start with initial cutoff at least seven. It does not classify **all** countably infinite systems with the same prime equations.

## 2. How small are the backward probabilities?

Order the vertices as $E,v_1,t_1,v_2,t_2,\ldots$. At $E$ the next state is $t_1$. Every step from $v_i$ goes to an earlier supplier with total probability
$$
             b_i=\frac{k_i}{a_{v_i}}=\frac{2k_i}{t_i-3},
$$
or goes to a $t_j$ with $j>i$. At $t_i$ the only earlier supplier is $v_i$, with probability
$$
 c_i=\frac{u_i}{a_{t_i}},\qquad
 u_i=v_{t_i}(G_{(t_i-1)/2}(v_i)),\qquad G_n(v)=\frac{v^n-1}{v-1}.
$$
Every other step from $t_i$ goes to a $t_j$ with $j>i$. Indeed every remaining deficit is supplied one copy at a time by a later $t_j$. Since $v_i<t_i$, we have $1\le u_i<t_i/2$. The construction takes $a_{t_i}=d_i e_i-1$ with $d_i\ge3$ and $e_i>t_i^{d_i}$, so
$$
                        c_i<1/(6t_i^2).                            \tag{2}
$$
We have $T\ge27$ because $4v_1$ divides $T+1$ and $v_1\ge7$. Also $k_1\le\log T/\log7$ by the Euler output. Hence $q\le 3\log T/(T\log7)<1/4$, and $b_1\le3q/4$.

Here is the estimate for later $v_i$. Denote the integer cutoff at stage $i$ by $M$ (round down if necessary). Some output prime from $G_{e_j}(t_j^{d_j})$ exceeds $e_j$ for every $j<i$. It is already on the list even if still waiting for an exponent. Therefore
$$
                M>e_{i-1}>t_{i-1}^3\ge 27^3\quad(i\ge2).          \tag{3}
$$
At its birth $v_i$ was supplied by at most two rows at one stage $j<i$, or by the initial Euler row. In the former case their log outputs total less than
$$
       \tfrac12 t_j\log v_j+d_je_j\log t_j <2M\log M
$$
since $d_j\log t_j<\log e_j$. In either case $k_i<2M\log M$.

The congruence conditions for the supplier force
$$
                \log t_i\ge M/(10\log M),\qquad t_i>M^{10}.
                                                                    \tag{4}
$$
To check this, let $\theta(M)=\sum_{p\le M}\log p$ over primes. The central binomial coefficient $\binom M{\lfloor M/2\rfloor}$ divides $\operatorname{lcm}(1,\ldots,M)$ since each prime power contributes at most one in the factorial valuation formula. Thus
$$
       \theta(M)\ge M\log2-\log(M+1)-\sqrt M\log M\ge M/2
       \qquad(M\ge10^4).
$$
The subtracted square-root term bounds all contributions from powers beyond the first. Every prime up to $M$ divides $(t_i+1)G_{d_i}(t_i)$. If $d_i\le4\log M$ the log of this product is at most $(d_i+2)\log t_i$ and proves the first bound. Otherwise the prescribed primes, all $1\bmod d_i$, contribute at most $(M/d_i)\log M<M/4$. All other primes divide $t_i+1$, again sufficient. For the second bound use $M>100(\log M)^2$ at $M\ge10^4$.

Consequently $b_i\le M^{-4}$ for $i\ge2$. By (3) we have $M>T^{3^{i-1}}$, so $b_i\le T^{-2i}$. All of this is independent of the number of tuning primes added at any one stage.

## 3. A contracting weight and its finite counterpart

Put
$$
            f(E)=1,\qquad f(v_i)=q^{2i-2},\qquad f(t_i)=q^{2i-1}.
$$
At $E$ we have $(Pf)(E)=q$. At $t_i$ the ratio $(Pf)(t_i)/f(t_i)$ is at most $c_i/q+q^2\le q/54+q^2<q$. At $v_i$ that ratio is at most $b_i/q^{2i-2}+q^3$. For $i=1$ this is at most $3q/4+q^3<q$. For $i\ge2$ use $b_i\le T^{-2i}$ and $q\ge3/T$ to get at most $q^2+q^3<q$. Hence

$$
                           Pf\le qf.                               \tag{5}
$$

By induction $P^n_{xy}\le q^n f(x)/f(y)$. Starting at $E$, stop $q^{-n}f(X_n)$ at the first return or at time $m$, whichever comes first. Its expectation is at most one by repeated conditional expectation using (5). Discard paths without a return by $m$ and let $m$ grow. The first possible return requires at least three steps, since $E\to t_1$ and $t_1$ cannot step to $E$. This proves (1).

For the final path assertion, from any vertex, the event that the next step and all subsequent steps go strictly forward in the given order has probability uniformly bounded below by
$$
       (1-\sup_i b_i)\prod_{i\ge1}(1-c_i)>0 .
$$
After the first forward step one is at a fresh supplier and the future indices increase until a backward step. The bound follows by finite induction and passage to a limit, using (2) and distinctness of $t_i$. Restart after each backward step. The probability of at least $m$ backward steps is bounded by a geometric sequence, proving the assertion.

**An arithmetic weight.** The simpler function $g(x)=1/x$ on the actual primes satisfies
$$
                         Pg\le(E/T)g .                             \tag{5a}
$$
Equality holds at $E$. To check the other vertices, every forward step from a vertex assigned at stage $i$ lands beyond $t_i^3$, contributing at most $1/t_i^2$ to $Pg/g$. The backward contribution at $t_i$ is $c_i t_i/v_i<1/(6t_i)$. At $v_i$ for $i\ge2$ it is at most $M b_i\le M^{-3}<T^{-9}$. At $v_1$ it equals $b_1v_1/E\le(E+1)/(E(T-3))$ since $k_1v_1\le v_1^{k_1}\le(E+1)/2$. These suffice because $E\ge13$, $T\ge27$. The ratio $E/T$ is below one for the construction. For a finite odd perfect number the largest prime would instead have to give $Pg/g>1$ there, because it can only be supplied by smaller primes.

**A finite test.** For any finite stochastic matrix and any strictly positive function on its states, (5) with $q<1$ is impossible at a state of minimum weight. In an odd perfect candidate it would suffice to build such a weight **on all vertices**. The two queues give one on the infinite model by guaranteeing fresh suppliers indefinitely. That availability cannot simply be assumed in a finite graph.

For a finite inspection set $A$ containing $E$, let $K=P_{A,A}$ keep the actual transition probabilities, allowing missing row mass. Then $K f\le q f$ on $A$, and the probability from $E$ of returning before exiting $A$ is at most $q^3$. The same bound applies to **any** finite stochastic extension preserving the block $K$. If such an extension is irreducible with stationary probability $\pi$, then
$$
        \sum_{x\in A}\pi_x\left(1-\sum_{y\in A}K_{xy}\right)
                           \ge (1-q^3)\pi_E.                       \tag{6}
$$
Indeed between visits to $E$ an exit occurs with probability at least $1-q^3$. Equivalently in a stationary trajectory, every visit followed by an exit before the next visit can be assigned a distinct exit. Over $n$ steps at most one assigned exit is still pending at the end. Divide expectations by $n$ and let $n$ grow. This describes a mandatory boundary cost even if the uninspected part is chosen freely.

**Location of the compensating flow.** Suppose more specifically that a finite odd perfect candidate contains every assigned prime power through stage $i$ as an exact component. Let $A_i$ denote these assigned prime bases. The block $K_i=P_{A_i,A_i}$ is fixed. Write $P'$ for the candidate walk and $\pi$ for its stationary probability. Any transition from outside $A_i$ to $y\in A_i$ requires an odd factor outside $A_i$ in $\sigma(y^{a_y})$. Write $B_i$ for the vertices $y$ with this property, and define $b(i)$ by $q^{b(i)}=\max_{y\in B_i}f(y)$. Then
$$
 (1-q)\sum_{x\in A_i}\pi_x f(x)
 \le\sum_{x\notin A_i,y\in B_i}\pi_xP'_{xy}f(y)
 \le q^{b(i)}\pi(A_i^c).                                       \tag{6a}
$$
The first inequality follows by expanding stationarity and using $K_i f\le qf$. The set $B_i$ is nonempty by the fresh output of $t_i$, and $b(i)\to\infty$ because every fixed assigned vertex eventually has all its outputs assigned. Thus in any sequence of such hypothetical finite completions stationary mass must vanish on every fixed earlier prefix, irrespective of the new exponents. The result allows this escape. It does not prove existence or impossibility of the completions.

## 4. What happens if missing copies are given self-loops?

Take the assigned vertices through stage $i$ and the restriction $K_i$ of $P$. Put all missing row mass on the diagonal, as in Section 6 of the directed construction, giving a finite irreducible stochastic matrix. Let $\pi^{(i)}$ be its stationary probability. These artificial loops have a striking effect. With $t=t_i$, we have

$$
 \pi^{(i)}_t\longrightarrow1,\qquad
 1-\pi^{(i)}_t\sim\pi^{(i)}_{v_i},\qquad
 \frac{\pi^{(i)}_{v_i}}{\pi^{(i)}_t}
     =\frac{a_{v_i}u_i}{a_{t_i}k_i}<\frac1{12t}.                 \tag{7}
$$

Write $R_{xy}=v_x(\sigma(y^{a_y}))$ on the assigned set, $m_x=\sum_yR_{xy}$ and $r_x=\pi^{(i)}_x/a_x$. After the self-loops cancel, stationarity reads
$$
                          m_x r_x=\sum_y R_{yx}r_y .
$$
At the two newest vertices, the only assigned output of $t$ goes to $S_i$ with multiplicity one, and the only assigned output of $v_i$ goes to $t$ with multiplicity $u_i$. Thus $u_i r_t=r_{S_i}=k_i r_{v_i}$, giving the ratio and its bound by (2).

Consider the old assigned vertices only. Their previous directed graph was strongly connected. For each such $x$ follow a simple **delivery** path from $S_i$ to $x$. At a step $y\to z$, $r_z\le m_y r_y\le a_y r_y$. Therefore every old $r_x$ is at most $r_{S_i}$ times the product of the old exponents. Each old exponent is $\le M^2$ by the construction, and there are $2i-1$ old vertices. From (3), $i=O(1+\log\log M)$. By (4),
$$
       \sum_{x\ {\rm old}}\pi^{(i)}_x
             \le r_{S_i}\exp(O(i\log M))=r_{S_i} t^{o(1)}.
$$
On the other hand $\pi^{(i)}_{v_i}=r_{S_i}a_{v_i}/k_i=r_{S_i}t^{1-o(1)}$ because $k_i\le 2M\log M$. This proves (7). An actual prime never supplies itself. Such concentration is a consequence of this specific way of completing a partial graph.

## 5. Conditioning on the copies already supplied

A different completion rescales each row to sum to one, leaving the diagonal zero. Put $s_x=\sum_y(K_i)_{xy}>0$ and $Q_{xy}=(K_i)_{xy}/s_x$ with stationary probability $\mu^{(i)}$. In this case
$$
                \sum_x\mu^{(i)}_x\log(1/s_x)\longrightarrow\infty. \tag{8}
$$
Thus the discrepancy is still visible in a stationary average. This conclusion concerns the mean logarithm, with no claim that most of the individual fractions tend to zero.

First $\mu^{(i)}_x\to0$ for every fixed $x$. Otherwise a diagonal limit would be a nonzero measure of mass at most one. Each column has only finitely many possible entries, from the prime divisors of a single fixed output. Each corresponding row eventually has full mass. Stationarity would pass to the limit. Normalization then contradicts (5) by summing against the bounded positive $f$.

For arbitrary $L>0$, define $g$ by the formula for $f$ with $q$ replaced by $w=e^{-2L}$. The estimates in Section 2 give $b_i/w^{2i-2}\to0$ and $c_i/w\to0$ by $b_i\le T^{-4\cdot3^{i-1}}$ for $i\ge2$. Thus $Pg/g\le e^{-L}$ off a finite set. On that finite set this ratio has a fixed finite upper bound. Jensen's inequality and stationarity give
$$
  \sum_x\mu^{(i)}_x\log s_x
     \le\sum_x\mu^{(i)}_x\log\frac{(K_i g)_x}{g_x}
     \le\sum_x\mu^{(i)}_x\log\frac{(P g)_x}{g_x}.
$$
Indeed the average of $\sum_yQ_{xy}(\log g_y-\log g_x)$ is zero. The last sum has upper limit at most $-L$ by the pointwise escape just proved. Since $L$ was arbitrary, (8) follows.

## 6. Scope and controls

The [checker](check.py) tests the arithmetic of the initial lift, the conditional-expectation bound, the boundary inequality and the newest-pair ratio on finite controls. Synthetic kernels are identified in the code. These checks do not establish the infinite prime construction, the analytic inputs for it, or the asymptotic assertions. No contradiction for a finite odd perfect number is claimed.
