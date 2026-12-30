# How a skipped prime limits the stationary density

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. Statement

Suppose $N$ is odd perfect. Write $K=\omega(N)$, $H=\log N$, $B=\log2$, $a_i=v_i(N)$ and $s_i=\sigma(i^{a_i})$ for prime $i\mid N$. There is a unique Euler prime $E$ of odd exponent since $v_2(\sigma(N))=1$. Other vertices are ordinary, with even exponent at least two. Use

$$
 h_i=a_i\log i,\quad P_{ij}=v_i(s_j)/a_i,\quad M_{ij}=h_i P_{ij},
 \quad r_i=\pi_i/h_i
$$

where $\pi$ is the stationary probability. The walk follows a demanded prime to the component supplying a uniformly chosen copy. We describe **delivery** in the opposite direction, writing $j$ supplies $i$. The walk is irreducible. Otherwise the product $D$ of a proper nonempty set of components closed under suppliers satisfies $D\mid\sigma(D)$, whereas $1<\sigma(D)/D<2$ by strict increase of abundancy under proper divisibility.

**Proposed bound.** As $K\to\infty$,

$$
 \max\left\{\frac{\max r}{\min r},\
        1+\frac B H\max_{i,j}\mathbb E_i\tau_j\right\}
 \le\exp\left[\left(\frac58\log2+o(1)\right)\frac K{\log K}\right]. \tag{1}
$$

Here $\tau_j$ is the hitting time including time zero. The [previous estimate](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation/CUTS.md) has $11/15$ in place of $5/8$. The improvement comes from two sources. Opposite high multiplicities with exponents two and four admit a direct congruence obstruction. Also, a single transition skipping an intermediate prime prevents two consecutive cut inequalities from both being tight.

In particular $\min r=r_E$ since $r_j h_j=\sum_i M_{ij}r_i$ and the column sum strictly exceeds $h_j$ for ordinary $j$. Thus the mean first positive return to $E$ is between $H/h_E$ and $(H/h_E)$ times the right hand side of (1), by $1/\pi_E$ and $\sum h_i r_i=1$. The estimate permits very long excursions. It does not preclude stationary probability.

## 2. A common estimate for neighboring gaps

For the density estimate order the vertices by decreasing $r$. For a particular hitting target, use instead decreasing expected times $t_i$ to it, with $t_K=0$ in position notation. Ties may be resolved arbitrarily. Index positions by integers below, using prime names again in the local arithmetic arguments. Put

$$
 T_i=\{1,\ldots,i\},\quad C_i=M(T_i,T_i^c),\quad
 \delta_j=\log(s_j/j^{a_j})-B{\bf1}_{j=E}
$$

with the prime label used in $\delta_j$. Then the row and column sums of $M$ are $h_j$ and $h_j+\delta_j$. The reverse cut mass is $C_i+\delta(T_i)$, the total positive drift is at most $B$, and $C_i\ge\log3$ by irreducibility.

Choose an integer $X=\lfloor K/(\log K)^5\rfloor$ and put $L=\log X$. Define $u_i$ by either

$$
 \frac B L u_i=\log(r_i/r_{i+1}),\qquad
 \frac B L u_i=\log(V_{i+1}/V_i),\quad V_i=H+B(t_1-t_i)
$$

in the two respective orderings. In the first ordering stationarity gives

$$
 C_i(r_i-r_{i+1})+S_i\le B r_{i+1},
$$

where $S_i$ is the sum over outgoing walk edges of $M_{ab}(r_a-r_i)$ and over incoming walk edges of $M_{ab}(r_{i+1}-r_a)$. In the second ordering, summing $h_a(t_a-(Pt)_a)=h_a$ over $T_i$ gives

$$
 C_i(t_i-t_{i+1})+S_i
 =H(T_i)+\sum_{a\in T_i}\delta_a(t_a-t_i)\le V_i.
$$

Here $S_i$ sums $M_{ab}(t_{i+1}-t_b)$ on outgoing walk edges and $M_{ab}(t_b-t_i)$ on incoming ones. Both versions have nonnegative slack terms. In particular $0\le u_i\le L/C_i$.

For each cut let $w_i=\min(6,\lfloor(C_i+B)/L\rfloor)$. If $w_i<6$, at most $w_i$ copies of primes above $X$ cross in **each** direction, since such a copy weighs more than $L$. At a cut with $w_i>0$, define

$$
 d_i=\frac1{w_i}+\frac{100}L-u_i\ge0
$$

for all sufficiently large $K$, since $C_i\ge w_i L-B$.

**Skip inequality.** If a walk edge of mass at least $L$ crosses both cuts $i,i+1$ of positive labels, then

$$
                 d_i+d_{i+1}\ge\frac1{w_iw_{i+1}}.                \tag{2}
$$

Indeed one of the two cuts, say $j$, gets a slack term involving the other cut $k$. In the density ordering a walk edge going right gives slack on the second cut and one going left gives slack on the first. In the time ordering exchange these roles. Normalize by $B r_{j+1}$ or $V_j$, respectively. The main term is at least $(w_j-B/L)u_j$ by $e^z-1\ge z$. The extra term is at least $(L/B)(1-e^{-Bu_k/L})$ in each case, by comparing adjacent ratios. Both $u$ values are at most 2 for large $K$, so $w_j u_j+u_k\le1+4/L$ by $1-e^{-z}\ge z-z^2/2$. Substituting the deficits gives (2).

## 3. Cleaning the order

Call primes above $X$ large. We discard $o(K/\log K)$ cuts and work in the surviving contiguous runs.

* Discard every cut crossed by no copy of a large demanded prime in either direction. Between any two such cuts there is a small prime, since otherwise the intervening vertices would receive every copy of their demands internally. Thus there are at most $1+X$ such cuts. Every retained $w_i$ is positive.
* Discard cuts adjacent to small vertices and to $E$.
* Discard cuts adjacent to any large vertex linked to a small vertex by an edge that crosses some cut of label below six. For each small vertex, every such connection on its left passes the closest cut of label below six on its left, and likewise on its right. At such a cut the two masses together are at most $12L$, and each link has mass at least $\log3$. This costs $O(XL)$ cuts.

Inside a window bounded at both ends by labels below six, the intervening vertices are large ordinary primes and have no links to small primes. Indeed any such link has to cross one of the two bounding cuts. In particular an intervening square component has prime base $2\bmod3$ or it would supply 3. Every prime divisor of $G_3(p)=p^2+p+1$ for such a base is $1\bmod3$, by the order modulo that prime. Two such squares cannot supply each other. We use $G_n(p)=1+p+\cdots+p^{n-1}$ more generally.

## 4. Two adjacent components between narrow cuts

We first prove the following mixed multiplicity exclusion for large primes $p,q$ with $p\equiv2\bmod3$ and even $b\ge4$:

$$
             q^{b-2}\mid G_3(p),\qquad p^2\mid G_{b+1}(q)
                    \quad\text{cannot hold together}.              \tag{3}
$$

Put $m=G_{b+1}(q)/p^2$. For $b\ge6$, modulo $q^{b-2}$ we have $p^3\equiv1$ and $(1-q)G_{b+1}(q)\equiv1$. Thus $p+(q-1)m\equiv0$. But $p<2q^{b/2}$ and $m<4q^2$ since $G_3(p)<2p^2$. This positive sum is below $q^{b-2}$ for large $q$, uniformly in $b$.

For $b=4$ put $r=G_3(p)/q^2$. We have $r\ne1$ since $p^2+p+1$ lies strictly between squares, so $r\ge7$ by the residue condition. Hence $p>2q$. Since $G_5(q)$ is not a square for $q>3$ by [Bugeaud and Mihăilescu, Theorem NL](https://journals.msp.org/mscand/article/download/659/658), $m\ge3$. Thus $p<3q^2/4$ for large $q$ and $r<p$. Now

$$
              r^2\equiv q^{-4}(1+2p)\equiv q(1+2p)\pmod{p^2}
$$

because $q^5\equiv1\bmod p^2$. Both sides are positive and below $p^2$ since $p\ge2q+1$. This forces equality, hence $q\mid 1+2p$. That is impossible since $(2p+1)^2+3=4G_3(p)$ and $q>3$.

**No pattern $1,z,1$ for any middle label.** The two intermediate vertices receive at most two external copies in total. Two squares cannot do this. For a square $p^2$ and a higher power $q^b$, let $\beta$ count the copies of $p$ supplied by $q$. If $\beta=2$ we have (3). Otherwise $q$ must receive at least $b-\beta$ copies from $p$, and $p$ receives an external copy, so $\log p<2L$. We have $G_3(p)\ge X^4$ immediately if $b-\beta\ge4$. If $b=4,\beta=1$ then $q^3\mid G_3(p)$ and $G_3(p)\ne q^3$ by the length-three case of Theorem NL (the exceptional base 18 is even). Its remaining factor has a prime divisor above $X$, so again $G_3(p)\ge X^4$. Both contradict $p<X^2$ since $X$ is an integer.

For completeness, two higher exponents cannot do this either. If each receives a strict majority internally, put $U=p^{a+1},V=q^{b+1}$. We have $U\mid(V-1)^2$ and $V\mid(U-1)^2$. Replace the larger, say $V$, by $(U-1)^2/V<U$. The replacement is inverse to $V$ modulo $U$, so the divisibilities persist, and its square class is unchanged. Each move strictly decreases the maximum since the two numbers are coprime and cannot tie above one. Descent to one is impossible since both initial exponents in $U,V$ are odd. Thus one component, say $p^4$, needs both external copies and the other $q^b$ is fully supplied by $p$. Now $p^2\mid G_{b+1}(q)$ and $q^b\mid G_5(p)$, hence $q<p$ by size. The odd integer $m=G_5(p)/q^b$ is congruent to $q(p+1)$ modulo $p^2$. This residue is even, positive and below $p^2$, so $m\ge p^2+q(p+1)>G_5(p)/p^2$. Hence $q^b<p^2$, forcing $G_{b+1}(q)=p^2$ by size. The square case of Theorem NL excludes this. This last argument is the two-vertex calculation of the previous estimate.

Also $112$ and $211$ are impossible. Both intervening vertices would be squares, needing four external copies from a budget of three.

## 5. What a narrow cut costs its neighbors

Here a skip across two cuts means a single edge crosses both and has mass at least $L$. The arguments work also in reverse order of the labels. We use reversal only to detect the existence of a skip, since (2) is symmetric.

**The pattern $212$.** The two intervening vertices are squares and cannot supply one another. They need all four external delivery slots. Some large copy crosses the middle cut by Section 3. It cannot be sent from one exterior to the other as that would use a slot, so it skips across a neighboring pair of cuts. The sum of the three deficits is at least $1/2$ by (2).

**The pattern $w,3,1,1$ for $2\le w\le5$.** Name the three intervening primes $q,A,p$ in that order. The last is a square base receiving one copy from each side. It also sends one copy to each side, since the cuts allow at most one per side and a single prime output would exceed $X^2$ in a cut of label one.

There is a skip across either $w,3$ or $3,1$. Otherwise $A$ has only the two neighbors $q,p$, and $p$ exchanges one copy with $A$. The unit cut beyond $p$ is saturated in both directions by $p$, so $A$ cannot connect past it either. In particular $A\equiv1\bmod3$, so $A$ has exponent four since its incoming capacity is four. Thus $A^3\mid G_n(q)$ where $n=a_q+1\le w+4$, and $G_5(A)=p q^u$ with $1\le u\le3$ by size and capacity ($p<X^2$ while $G_5(A)>X^4$). Reducing modulo $A$, $q^u$ has order three since $p$ does. Hence $3\mid n$ and $q\equiv2\bmod3$ or it would supply 3. As $G_5(A)\equiv2\bmod3$, the exponent $u$ is even, giving $u=2$. Now $q$ has order three modulo $A$, because its order is odd and its square has order three. The quotient $G_n(q)/G_3(q)$ is congruent to $n/3\bmod A$, nonzero since $n$ is bounded. We obtain $A^3\mid G_3(q)$ and $q^2\mid G_5(A)$, contradicting (3). The skip costs at least $1/(3w)$ in the first three deficits by (2).

**The pattern $113311$.** The two adjacent labels three can share a skip, so a separate calculation is needed. Name the five intervening primes $x,A,Q,C,y$ in order. We show that the **middle four** deficits sum to at least $1/6$.

If a skip crosses either middle $1,3$ or $3,1$, (2) already gives $1/3$. Otherwise $x$ and $y$ are square bases exchanging one copy each way with $A$ and $C$ respectively, by the preceding slot argument. This uses both directions across each bounding cut of the middle triple $A,Q,C$. Thus this triple has no other links outside. Both $A,C$ are $1\bmod3$ and have exponent four. Put $f,g$ for the multiplicities delivered from $A$ to $C$ and from $C$ to $A$, and $u,v$ for those from $A,C$ to $Q$. Then

$$
 G_5(A)=x Q^u C^f,\quad G_5(C)=y Q^v A^g,\quad
 G_{a_Q+1}(Q)=A^{3-g}C^{3-f},\quad
 u+v=a_Q,\quad u+f\le3,\quad v+g\le3.
$$

If $f=g=0$, there is no skip across the two threes, contradicting the preceding pattern with $w=3$. Thus $a_Q$ is two or four. The right side of the last geometric sum is $1\bmod3$, forcing $Q\equiv2\bmod3$. The first two sums now force $u,v$ even.

If $a_Q=4$, both $u,v$ are two and $f,g\le1$. If $f=0$, the order of $Q^2$ modulo $A$ is three by the first sum. But $A\mid G_5(Q)$ forces that order to divide five. Likewise $g=0$ is impossible. Now $f=g=1$ makes $G_5(Q)$ a square, impossible by Theorem NL.

If $a_Q=2$, exchange sides if needed to get $u=0,v=2$, hence $g\le1$. If $f=3$, then $G_3(Q)=A^{3-g}$, excluded by Theorem NL. Otherwise $x C^f=G_5(A)>X^4$ with $f\le2$. Thus $x$ or $C$ exceeds $X^{4/3}$. A copy of $x$ crosses the middle left unit cut and a copy of $C$ the middle right unit cut. On at least one of these $C_i+B\ge (4/3)L$, so $u_i\le L/((4/3)L-B)$, costing at least $1/4$ in its deficit for large $L$. This proves the claim.

## 6. Adding the losses

Write the adjusted score of a position as $s_i=1/w_i-d_i=u_i-100/L$ for this section. We prove that on each run the sum of scores is at most $5/8$ times its length plus $O(1)$. By Section 4 runs of ones have length at most two, and any two of them have at least two intervening nonunits. Attach the immediate flanks to each run of ones, obtaining disjoint groups. For a singleton one use the whole three-position group. Split a double one into two sides, each containing one unit and the nonunit next to it. Each such flank has label at least three. Boundary effects from groups missing a flank or one additional exterior position cost $O(1)$ per run, since at most a bounded number of groups touch the ends.

* A singleton group has budget $15/8$. If both flanks are two its raw score is 2 and its deficits sum to at least $1/2$. Even reserving up to $1/12$ of each flank's deficit for a neighboring group leaves enough. Otherwise its raw score is at most $1+1/2+1/3<15/8$ and both flank deficits are available. A flank of at least five also frees at least $1/12$ of raw budget beyond these deficits, even with another flank of two.
* A double side has budget $5/4$. With a flank of four it fits exactly before deficits. With a flank of five or six it frees respectively $1/20$ or $1/12$ before deficits. With a flank of **three** it still needs $1/12$. The only positions left outside groups are nonunits, each with spare raw budget $5/8-1/w$.

For a side needing $1/12$, look outward one position beyond its three, of label $w$. There are only the following possibilities.

1. It meets another double side with flank three. The middle four deficits of $113311$ pay for both sides by Section 5.
2. It meets another double side with flank four or five. For four the three-position skip bound gives $1/12$ across the two sides. For five it gives $1/15$, which together with $1/20$ spare suffices. For six the spare alone suffices.
3. It meets a singleton flank. If $w=2,3,4$, the skip bound supplies at least $1/12$ using the requesting side and at most $1/12$ from the singleton flank. For $w=5,6$ use spare raw budget from the singleton. If both singleton flanks are at least five, their combined spare is at least $15/8-1-2/5>2/12$.
4. It meets an ungrouped nonunit. That cut's spare raw budget suffices for even two requests if $w\ge3$, and for one if $w=2$. For two requests at $w=2$ the skip bound on just one requesting side and this cut already gives $1/6$ in deficits.

Each side looks only outward, so no resource in this accounting is used twice. In particular the joint calculation for two threes spends neither of the other two unit positions of $113311$. The [checker](check.py) verifies the numerical cases by rational arithmetic.

Finally the discarded cuts contribute $o(K/\log K)$ to the log bound, since each contributes at most $\log(1+B/\log3)$. The number of runs is at most one more than the number discarded. On the retained cuts add back $100/L$ per position, multiply the score by $B/L$ and telescope. Since $L\sim\log K$, this proves (1) for both orderings. All estimates are uniform in the hitting target.

## 7. An independent finite-state certificate

The checker also proves the word bound without the grouping argument. For each prefix, lower-bound the cumulative deficit by starting at zero and, at each position, taking the maximum of the previous bound and the bound just before each interval ending here plus its required deficit. The rules are $1/2$ over $212$, $1/6$ over the middle four positions of $113311$, and $1/(3w)$ over the first three positions of $w311$ or last three of $113w$ for $2\le w\le5$. All these lower bounds follow by induction since true deficits are nonnegative.

One symbol of lookahead suffices. On appending a digit, finalize the bound increment at the preceding position, retaining the suffix needed by any still active rule and its already finalized increments. A terminal unprocessed deficit can be ignored. The transition reward is the reciprocal of the appended digit minus this new increment. The cumulative reward bounds the adjusted score above. The program constructs a nonnegative credit function $F$ by repeated maximization and then checks

$$
                \text{reward}+F(\text{next})\le 5/8+F(\text{current})
$$

on all 435 transitions of the 77 reachable states, in integer units of $1/360$. The initial credit is $3/4$. Thus the bound for each retained run is $(5/8)$ times its length plus $3/4$. This computational proof uses the same local arithmetic lemmas as the direct proof.

## 8. Scope

The proof uses finite exact valuation balance, elementary congruences and the classical cases of the geometric-sum equation cited in Section 4. It makes no assumption on a bound for exponents. The numerical coefficient is an upper bound and may admit further improvement. The finite checks exercise the accounting, mixed multiplicities and transition inequalities. They are not a certification of the asymptotic theorem or a nonexistence argument.
