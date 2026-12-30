# A trapped supplier walk forces alternating copy imbalances

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

[The earlier limit theorem, Section 5](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/18-Short-Returns/flow/README.md) left an infinite all-even system as a possible obstruction. We obtain two results about this step.

* Any such system must have infinitely many components whose divisor sums contain **more** prime copies than the component, and infinitely many with **fewer**. The same holds simultaneously as a theorem for every integer weighting specified below. There is an explicit finite version.
* Replacing primes by multiplicatively independent positive real bases permits an infinite all-even example with an actual stationary probability. It satisfies the geometric-sum equations exactly. Thus a proof using only those equations, positive integer multiplicities, uniqueness of monomials and the abundance bound would still face a counterexample.

## 1. Two orders on the same vertices

In the infinite case assume distinct odd primes $p$, positive finite even exponents $a_p$ and $s_p=1+p+\cdots+p^{a_p}$. Every factor of every $s_p$ lies in the system. Write $m_{pq}=v_q(s_p)$ and assume $\sum_p m_{pq}=a_q$. A **delivery** goes from $p$ to $q$ when $m_{pq}>0$. The supplier walk goes backwards with $P_{qp}=m_{pq}/a_q$. Assume strong connectivity, a stationary probability $\pi$ and $\sum_p\log(s_p/p^{a_p})\le B=\log2$. The finite case is the prime system of an odd perfect number, counting only odd outputs. Then the unique factor 2 in the product of the divisor sums is omitted. The earlier paper proves strong connectivity in this case.

Give each prime a positive integer weight $w_p$. Define
$$
 g_p=a_pw_p,\quad h_p=a_p\log p,\quad
 t_p=h_p/g_p,\quad z_p=\pi_p/g_p,\qquad
 D_p=\sum_q m_{pq}w_q-a_pw_p .
$$
Thus $D=gP-g$ is integral and $\delta=hP-h$ satisfies $\delta(U)\le B$ on every finite set $U$. We write $D(U)=\sum_{p\in U}D_p$. In the infinite case assume $t_p\to\infty$ as $p\to\infty$, equivalently $w_p=o(\log p)$. All bounded positive integer weights qualify.

Fix a root $x$. Form sets by following **deliveries** from $x$, including $x$, using only allowed vertices along the path.

1. Allow vertices with $z_p\ge u$, where $0<u\le z_x$, and call the reachable set $A(u)$. If it is proper, then $D(A(u))\ge 1$.
2. Allow vertices with $t_p\le T$, where $T\ge t_x$ and $T>B$, and call the reachable set $C(T)$. Then $D(C(T))\le 0$.

Both sets are finite. In the first case $\pi_p\ge u$ on the set. In the second case use the assumption on $t$.

**Proof.** For a finite $U$, let $I$ and $O$ be the sums of $g_iP_{ij}$ on supplier edges entering and leaving $U$, respectively. Then $D(U)=I-O$. Multiplying edge terms by their source's $z_i$ gives stationary flow with equal incoming and outgoing totals. For $U=A(u)$ every entering edge has $z_i<u$, since its reverse is a delivery from the reachable set. Every leaving edge has $z_i\ge u$. For a proper set both directions occur. Therefore $uI>uO$, and integrality gives the first claim.

Multiplying instead by the source's $t_i$ gives incoming minus outgoing equal to $\delta(U)$. For $U=C(T)$ every entering edge has $t_i>T$ and every leaving edge has $t_i\le T$. Hence $T D(U)\le\delta(U)\le B<T$. This proves the second claim.

**Alternation.** Start with $u_0=z_x$. Given a proper $A_k=A(u_k)$ put
$$
 T_k=\max\{\log3,\max_{p\in A_k}t_p\},\qquad
 C_k=C(T_k),\qquad u_{k+1}=\min_{p\in C_k}z_p .
$$
Reachability gives $A_k\subseteq C_k\subseteq A_{k+1}$. Thus $A_0$ contains a positive row if proper, $C_k\setminus A_k$ contains a negative row, and $A_{k+1}\setminus C_k$ contains a positive row whenever $A_{k+1}$ is proper. The same reasoning works for any positive $u_{k+1}$ at most the displayed minimum. In an infinite system no finite set is the whole system. This proves infinitely many rows of **each** sign.

With $w_p=1$, a negative row satisfies $\Omega(s_p)<a_p$ in the all-even system, where $\Omega$ counts factors with multiplicity. It must deliver to some
$$
 q>p^{a_p/(a_p-1)}
$$
since otherwise $s_p\le p^{a_p}$. A positive row must deliver to some $q<p$ since $s_p<2p^{a_p}$. The sign argument further shows that from any positive row there is a delivery path to a negative row using only primes at most the starting prime. Apply the second cut to that root with $T=\log x$.

## 2. A finite bound for stationary escape

Use unit weights. Suppose $r_x=\pi_x/h_x\ge\rho>0$ and there are at most $m$ positive rows **or** at most $m$ negative rows. Here $D_p$ counts only odd outputs. Define
$$
 u_0=\rho\log3,\quad K(u)=\lceil 1/u\rceil,\quad
 X(u)=3^{K(u)}/\rho,\quad n(u)=\lceil\exp X(u)\rceil,\quad
 u_{k+1}=u_0\,3^{-n(u_k)} .
$$
Then the finite candidate satisfies
$$
                 \log N\le X(u_m).
$$
The bound is large. Its point is uniformity in every prime and exponent. In particular, along any sequence with $\log N\to\infty$ and either sign count bounded, $\max_x r_x\to0$. Hence stationary mass leaves each bounded-height region, and the finite-horizon reversal comparison in the earlier paper has vanishing error. For the latter use $\sum_p\pi_p/h_p\le \#\{p\le e^T\}\max_x r_x+1/T$ and then let $T\to\infty$.

**Proof.** On every delivery $i\to j$, $r_j\ge r_i/3$ by the earlier edge bound (5), since $1-B/\log3>1/3$. To see this directly when $r_j<r_i$, take the supplier cut $U=\{k:r_k>v\}$ for $r_j<v<r_i$. Subtracting stationary flows from $v$ times the $h$ flows gives $v\delta(U)$ as the sum of nonnegative edge terms, one of which is $h_jP_{ji}(v-r_j)\ge (\log3)(v-r_j)$. Take $v\uparrow r_i$.

Use the preceding construction with the new $u_k$. Since $|A_k|\le K(u_k)$, a simple path inside $A_k$ gives $r_p\ge 1/X(u_k)$ throughout it. Thus $\sum_{A_k}h_p\le X(u_k)$, and $T_k\le X(u_k)$. There are at most $n(u_k)$ primes up to $\exp X(u_k)$, so the same path estimate inside $C_k$ gives $z_p=r_p\log p\ge u_{k+1}$ there. This verifies the nesting used above. If all $A_0,\ldots,A_m$ were proper, their successive differences with the intervening sets would give at least $m+1$ rows of each sign. Some $A_k$ is therefore the entire support by $k=m$. The $u_k$ are nonincreasing, which proves the bound.

## 3. A real-base example with exact geometric sums

We now change one hypothesis. The bases $p_j>3$ will be real numbers whose logarithms are linearly independent over the rationals. We prescribe nonnegative integer multiplicities and obtain simultaneously
$$
  a_j=\sum_i m_{ij}\in 2\mathbb Z_{>0},\qquad
  1+p_j+\cdots+p_j^{a_j}=\prod_i p_i^{m_{ji}},
  \qquad 1<\prod_j(1+p_j^{-1}+\cdots+p_j^{-a_j})<2 .
$$
The supplier walk is irreducible and has a stationary probability. These are formal multiplicities, with no assertion of prime divisibility for the real bases.

Write $x_n=2n$, $y_n=2n+1$ for successive indices. Put $L=10^{14}$ and $l_n=2(L+n)+1$. The only deliveries run in both directions between consecutive indices. Set
$$
 m_{x_n,y_n}=4,\qquad m_{y_n,x_n}=2,\qquad
 m_{y_n,x_{n+1}}=2l_n,\qquad m_{x_{n+1},y_n}=4(l_n-8).
$$
The column sums are positive and even. For a stationary weight $\pi_j=a_j z_j$, detailed balance asks for $m_{j,j+1}z_{j+1}=m_{j+1,j}z_j$. Take
$$
 z_{x_0}=1,\qquad z_{y_n}=z_{x_n}/2,\qquad
 z_{x_{n+1}}=(1-8/l_n)z_{x_n}.
$$
The product for $z_{x_n}$ cancels all but four factors above and below since $l_k-8=l_{k-4}$, extending the same formula to negative $k$. Thus $z_{x_n}=O((L+n)^{-4})$ with $L$ fixed. As $a_{x_n},a_{y_n}=O(L+n)$ the weights $a_j z_j$ have finite sum and can be normalized.

Let $t_j=\log p_j$, $X_n=t_{x_n}$ and $Y_n=t_{y_n}$. Choose $20<X_0<21$ and write
$$
 b_j=\log(1+e^{-t_j}+\cdots+e^{-a_j t_j}),\qquad F_j=\sum_{i=0}^j b_i .
$$
Recursively solve
$$
 m_{j,j+1}t_{j+1}-m_{j+1,j}t_j=F_j .
$$
Subtracting the preceding equation, with initial flux zero, gives exactly the logarithm of the required geometric-sum identity at $j$. Explicitly,
$$
 Y_n=X_n/2+F_{2n}/4,\qquad
 X_{n+1}=(1-8/l_n)(X_n+F_{2n}/2)+F_{2n+1}/(2l_n).
$$

**Abundance.** For $t_j\ge 1$, $e^{-t_j}/2\le b_j\le2e^{-t_j}$. In particular $F_0>10^{-10}$. If $F_{2n}\ge d\ge10^{-10}$ and $X_n\ge X_0$, then
$$
                    X_{n+k}\ge X_0+kd/12\quad(k\ge0).
$$
Indeed $8/l_{n+k}\le4/(L+n+k)$. In the induction step the loss on $X_0$ is at most $84/L<d/100$, the loss on $kd/12$ at most $d/3$, and the retained contribution from $F_{2(n+k)}/2$ at least $0.49d$. This more than covers $d/12$. Use $n=0,d=10^{-10}$ first. Then all $X_n\ge20$, $Y_n\ge10$ and both diverge.

If $F_{2n}$ never reaches $1/10$, the abundance bound follows. Otherwise take the first such $n$ and apply the estimate with $d=1/10$. The total contribution before pair $n$ is at most $1/10+2e^{-10}$, including the preceding odd index if present. From pair $n$ onwards the sum is at most
$$
          \sum_{k\ge0}4e^{-10-k/240}
             =\frac{4e^{-10}}{1-e^{-1/240}}<0.05 .
$$
Here $e^{10}>20000$ and $(1-e^{-1/240})^{-1}\le241$. Thus $0<\sum b_j<\log 2$.

**Multiplicative independence.** Allow $X_0$ to vary over all positive reals. Each fixed $t_j$ is real analytic there and $t_j=z_j X_0+o(1)$ as $X_0\to\infty$, by induction in the recursion with the unnormalized $z$ above. Consequently $b_j\sim e^{-z_j X_0}$. The $z_{x_n}$ decrease strictly and are ratios of odd integers, while the $z_{y_n}$ are half such ratios. Thus the rates are pairwise distinct. No nonzero linear combination of $X_0,b_0,\ldots,b_{k-1}$ vanishes identically, by taking the leading term at infinity. The recursion gives an invertible triangular linear change from this list to $t_0,\ldots,t_k$. Each nontrivial rational relation between the latter can hold at only countably many $X_0$, since the zeros of a nonzero real analytic function are isolated. Avoid their countable union in $(20,21)$. This proves independence and finishes the construction.

The actual odd-prime case remains open. The example separates the geometric-sum constraints from the requirement that the bases be primes. The [checks](check.py) test the finite cut logic, the chain's rational identities and numerical bounds. The infinite statements use the proofs above.
