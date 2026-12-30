# A finite group of primes cannot keep the walk indefinitely

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. Local bounds independent of the rest of the number

Suppose $N$ is odd perfect. For each prime $i$ of exponent $a_i$ write
$$
 h_i=a_i\log i,\quad s_i=\sigma(i^{a_i}),\quad
 P_{ij}=v_i(s_j)/a_i,\quad M_{ij}=h_iP_{ij}.
$$
The walk goes from a demanded copy to its supplier. Fix a nonempty proper set $S$ of $k$ primes and put
$$
 H_S=\sum_{i\in S}h_i,\quad J_S=\sum_{i\in S,j\notin S}M_{ij},
 \quad A=\log3,\quad B=\log2,\quad b_k=1+\log(3k)/A .
$$
Use $C_k=4^k-k2^k-1$ and $\rho=1+B/A$. Our proposed estimates are
$$
 \begin{aligned}
 H_S &\le C_k(J_S+\log(3k)),\\
 \min_{i\in S} h_i &\le (2^k-1)(J_S+\log(3k)),\\
 \max_{i\in S}\mathbb E_i\tau_{S^c}
   &\le L_k=\frac{4^k b_k}{1-\rho/4}.
 \end{aligned}                                                     \tag{1}
$$
The third estimate remains true with $b_k$ replaced by $\log4/\log3$ by applying a published bound of Nielsen instead of the first line. Here $\tau_{S^c}$ counts steps until first leaving $S$. In particular the time bound depends only on $k$, even for sets containing virtually the entire support. The same argument gives the estimates for each finite set in a countably infinite system of the [earlier kind](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/16-Distribution/Returns.md) with exact copy balance, one factor of two and total abundancy two.

Here are two consequences covering arbitrary exponents, including those at the Euler prime.

* A prescribed simple cycle in $S$ visiting its $k$ vertices once before returning has probability $u$ satisfying
$$
          1-u\ge \frac{1}{\rho+(2^k-1)b_k}.                         \tag{2}
$$
* In the finite case the stationary probability of any proper $k$-set satisfies
$$
                 \pi(S)\le L_k/(L_k+1).                             \tag{3}
$$

These are restrictions on specified sets and paths. Many paths through different sets could still return to a starting prime at the same time. In particular (2) does not contradict a nearly certain four-step return with a dispersed intermediate step.

## 2. Two scales per prime

Write $Y=\prod_{i\in S}i^{a_i}$, $I(Y)=\sigma(Y)/Y=T/D$ in lowest terms. Exact copy counts give $\log D=J_S$, since each deficit is precisely the portion supplied from outside $S$. We have $1<I(Y)<2$ by multiplicativity. Thus $D$ is odd and at least three. Also $J_S\le H_{S^c}+B$ in the finite case by the total size of the outside divisor sums. For instance, along any unbounded sequence of candidates, any fixed $k$ exact components have combined log share at most $1-1/(4^k-k2^k)+o(1)$, whenever they form a proper subset.

Let $x_i=\log i$ and $y_i=(a_i+1)x_i$. Process all $2k$ values in increasing order. They are distinct by unique factorization. A component is ignored before its $x_i$ event, open between its two events, and complete after its $y_i$ event. Approximate $I(Y)$ by the product $Q$ of the factors
$$
                    1,\qquad i/(i-1),\qquad s_i/i^{a_i}
$$
respectively. Before each event $Q\ne I(Y)$. With an open component, the valuation at two of $Q$ is strictly smaller than that of $I(Y)$, since each open denominator contributes at least one factor of two, while omitted actual factors have nonnegative valuation at two. Without an open component a proper subproduct has strictly smaller abundancy.

If the next event has value $t$, let
$$
 U=J_S+\log(3k)+\sum_{\rm open}x_i+\sum_{\rm complete}h_i .
$$
**The next event always satisfies $t\le U$.** Indeed put $D_* = \prod_{\rm open}(i-1)\prod_{\rm complete} i^{a_i}$. The rational difference $d=|Q-I(Y)|$ is at least $1/(DD_*)$. For each open component the actual factor divided by its approximation equals $1-e^{-y_i}$. For each ignored component the approximation divided by its actual factor is at least $1-e^{-x_i}$. Dividing the smaller product by the larger and dropping multipliers above one therefore gives
$$
                 d\le k e^{-t}\max(Q,I(Y))\le k e^{-t}(2+d).
$$
Consequently $e^t\le k(1+2DD_*)\le 3kDD_*$, as required.

For the minimum bound put $U_0=J_S+\log(3k)$. Before the first completion there are $r\le k$ openings, in increasing order $x_1,\dots,x_r$ with $x_i\le2^{i-1}U_0$. The first completed component has height at most $U_0+\sum_{i=2}^r x_i$, since its own opening cost is subtracted. This proves the second line of (1).

## 3. Optimizing the event order

Initially $U=U_0$. Opening a component at $x$ adds $x\le U$. Closing it at $y$ adds $y-2x\le U-2x$. Finally $U=U_0+H_S$. For an upper bound allow the more generous closing operation $U\mapsto2U-2x$, and drop order constraints except that each opening precedes its closing.

All openings can now be moved ahead of all closings without decreasing the final bound. To see this, take a closing at stored price $x$ immediately followed by an opening at price $v\le2U-2x$. Reverse them, using the reduced opening price $v'=\min(v,U)$. As $v\le2U$, this gives
$$
                2(U+v')-2x\ge2U-2x+v .
$$
Each subsequent step can still be performed, with the new opening price no larger when it is finally subtracted. Nonnegative states are preserved by this comparison.

Once all components are open, it is best to close them in increasing order of price, since earlier subtractions are doubled more often. Write the sorted prices as $x_1\le\dots\le x_k$. Still $x_i\le2^{i-1}U_0$, since all of the first $i$ openings cost at most $2^{i-1}U_0$ each. Thus
$$
 U_{\rm final}
 \le 2^k U_0+\sum_{i=1}^k(2^k-2^{k-i+1})x_i
 \le (4^k-k2^k)U_0.
$$
This proves the first line of (1). The argument is a relaxation of the arithmetic. It does not claim the maximizing schedule comes from a number.

A related general bound is [P. P. Nielsen, *An upper bound for odd perfect numbers*, Theorem 1](https://mathdept.byu.edu/~pace/upper_bound_web.pdf). Applied to the odd $T/D$-perfect number $Y$, it gives $Y<(D+1)^{4^k}$. Thus $H_S\le4^k J_S\log4/\log3$. For fixed $k$ and growing $J_S$, the event calculation reduces the leading coefficient to $C_k$. For small $J_S$ the published bound may be preferable. Neither comparison claims priority.

## 4. Following a single cycle

Label its vertices $1,\dots,k$ in walk order, ending back at 1, with $h_1$ minimal. Put $r_i=P_{i,i+1}$ cyclically and $u=\prod r_i$. Assume $u>0$. An edge satisfies
$$
 h_i r_i\le h_{i+1}+\beta_{i+1},\qquad
 \beta_j=\log(s_j/j^{a_j}),\qquad \sum_j\beta_j=B .
$$
This follows from the total log size of the supplier's divisor sum. Iteration through the end of the cycle gives $h_i\prod_{j=i}^k r_j\le h_1+B$. Hence
$$
 J_S\le\sum_{i=1}^k(1-r_i)h_i
 \le (h_1+B)\sum_{i=1}^k\frac{1-r_i}{\prod_{j=i}^k r_j}
 =(h_1+B)(1/u-1).
$$
Applying (1) and $J_S\ge A$ proves (2).

There is an additional direct arithmetic test. Now use the actual prime $i$ as label and denote its successor on the walk cycle by $j(i)$. Set $D_i=i^{a_i-v_i(s_{j(i)})}$ and $T_i=s_{j(i)}/i^{v_i(s_{j(i)})}$. Then $\prod T_i/D_i=I(Y)$ and $L=\sum\log D_i=\sum (1-r_i)h_i$. Take $R=S$, optionally omitting the Euler prime $E$ when its exponent is one. In the latter case set $t_E=h_E$, and for every retained prime set $t_i=y_i$. Then
$$
             L\ge\min_{i\in S}t_i-\sum_{i\in R}x_i-\log k.          \tag{4}
$$
Indeed dividing $I(Y)$ by $\prod_{i\in R}i/(i-1)$ gives a rational with denominator dividing $\prod D_i\prod_{i\in R}i$. The quotient is the product of $1-e^{-y_i}$ for retained vertices, and additionally $1+1/E$ if $E$ was omitted. It differs from one by at most $k\exp(-\min t_i)$, and differs nontrivially by parity since $R$ is nonempty on a cycle. This proves (4). In particular when $k$ is fixed, all heights are asymptotic to $h\to\infty$ and the retained bases have logarithms $o(h)$, the cycle must lose at least $h-o(h)$ in total log deliveries. The preceding telescoping estimate gives $u\le1/2+o(1)$ then.

## 5. Exit and exploration times

The argument below adapts the [earlier nested cut calculation](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/15-Circulation/CUTS.md). The change is to bound the actual mass of **each prefix** using its own deficit, instead of charging the whole number at every step.

Every nonempty subset of $S$ has a positive exit since its deficit is at least $A$. Every state in the finite set $S$ thus admits a path to the outside in at most $k$ steps. The minimum among the probabilities of one such path per state is positive, so the expected exit times $t_i$ are finite. Extend them by zero outside. Sort $t_1\ge\dots\ge t_k\ge t_{k+1}=0$, using position indices. Let $F_j$ be the first $j$ vertices in this order. The column sums of $M$ are $h_v+\delta_v$ with $\delta_v=\beta_v-B{\bf1}_{v=E}$, whereas the row sums are $h_v$. Sum $h_i(t_i-(Pt)_i)=h_i$ over $F=F_j$ to obtain
$$
 H_F=\sum_{i\notin F,v\in F}M_{iv}t_v
       -\sum_{i\in F,v\notin F}M_{iv}t_v-\sum_{v\in F}\delta_v t_v .
$$
The first two terms have total crossing weights $J_F+\sum_{v\in F}\delta_v$ and $J_F$ respectively. Hence
$$
 J_F(t_j-t_{j+1})\le H_F+\sum_{v\in F}\delta_v(t_v-t_j)
                    \le H_F+B(t_1-t_j).
$$
The first line of (1) gives $H_F/J_F\le 4^j b_k$. Therefore
$$
               t_1-t_{j+1}\le \rho(t_1-t_j)+4^j b_k.
$$
Iterating the geometric sum proves the third line of (1), with the stated alternative from Nielsen.

For the finite stationary distribution $\pi$, sum $\pi_i(t_i-(Pt)_i)$ over all states. The result vanishes, so
$$
 \pi(S)=\sum_{i\notin S,j\in S}\pi_iP_{ij}t_j
       \le L_k\sum_{i\notin S,j\in S}\pi_iP_{ij}
       \le L_k(1-\pi(S)).
$$
This yields (3) and also bounds the expected stationary residence time per entry by $L_k$.

Finally suppose the support contains at least $k+1$ vertices. From **any** start let $T$ count steps until at least $k+1$ different vertices have been visited, including the initial one. At the first visit to a new vertex the expected time until the next discovery is at most $L_j$ when $j$ vertices have been seen, by the Markov property applied to the visited set. Thus
$$
        \mathbb E T\le\sum_{j=1}^k L_j\le(4/3)L_k.
$$
Each block of $\lceil(8/3)L_k\rceil$ steps has conditional probability at least one half of seeing $k+1$ vertices even if the count restarts at its first state. Thus the probability of still seeing at most $k$ vertices after $m$ blocks is at most $2^{-m}$. The estimate is compatible with the infinite construction and with a finite support of size greater than $k$. It cannot be applied at the full size of a finite support.

[Exact checks](check.py) exercise the rational gaps on odd integers, event schedules and the walk identities on finite controls. The asymptotic and unbounded claims rest on the proofs above.
