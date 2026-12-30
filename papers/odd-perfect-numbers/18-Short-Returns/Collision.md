# A collision bound for two-step returns

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. Two routes to the same concentration test

Use the notation of the [short return argument](Return.md). Fix any prime $p^a\parallel N$ of a hypothetical odd perfect number. Write $s=a\log p$, $H=\log N$, $\pi$ for stationary probability, and
$$
          w_x=P_{px},\qquad r=\sum_x w_xP_{xp},\qquad
          \epsilon=1-r,\qquad \Delta=\epsilon+1/s.
$$
The first-step probabilities $w_x$ sum to one. Their sum of squares is the probability that two independent runs choose the same supplier. The following bounds have absolute implied constants.

**Proposed theorem.**
$$
 \boxed{\displaystyle
 \sum_x w_x^2+
 \left(\sum_x\frac{w_x}{a_x}\right)^2+
 \frac{1}{1+\omega_{\rm odd}(p-1)}
 \ \ll\ \Delta .}                                                    \tag{1}
$$
Here $\omega_{\rm odd}$ counts distinct odd prime factors. More precisely, all but $O(\sqrt\Delta)$ of the first-step probability is on ordinary suppliers of full order $d_x=a_x+1=\operatorname{ord}_p(x)$. Assign each of those suppliers to **any one** prime divisor of its order. The sum of the squared probabilities of the resulting groups is $O(\Delta)$, uniformly in the assignment.

Furthermore,
$$
        \epsilon\le 1/\pi_p-2,\qquad
        \epsilon\le (H-2s+2\log2)/s.                               \tag{2}
$$
Thus concentration near one half, in either sense, forces dispersion at the very next step. In particular as $s\to\infty$ with $\epsilon\to0$, every fixed exponent ceiling carries vanishing first-step probability. A list of $k$ primes, even chosen adaptively, can cover at most $O(\sqrt{(k+1)\Delta})$ of the probability in the sense of the short return argument.

The main local input below is the elementary two-base calculation of [Star, Sections 1–2](https://github.com/jacobalansussman/mathslop/blob/93cb6bc32fb3be8823e67b8a6201b277b81f593f/papers/odd-perfect-numbers/05-Harmonic/Star.md). We detail it to identify the loss charged to each supplier. We use no simultaneous logarithm estimate here.

## 2. Both losses are small on the returning rows

Write $h=h_x=a_x\log x$ within a row and set
$$
 u_x=w_x s,\qquad v_x=h_x P_{xp},\qquad
 l_x=\log s_x-u_x,\qquad D_x=h_x-v_x .
$$
Here $v_x$ measures the delivery back from $p$ and $l_x$ is the log cofactor after removing every copy of $p$. We have
$$
 \sum u_x=s,\quad 0\le v_x\le h_x,\quad
 \sum v_x\le s+\log2,\quad
 u_x\le h_x+b_x,\quad \sum u_x D_x/h_x=s\epsilon .
$$
Restrict sums to $x\ne p$. With $G=\{x:u_x>0,\ v_x\ge h_x/2\}$, the omitted supply is at most $2s\epsilon$. For $x\in G$ put $u'_x=\min(h_x,u_x)$. Then
$$
 D_x\le u_x(1-v_x/h_x)+v_x(1-u'_x/h_x).
$$
For $u_x\le h_x$ the difference of right and left sides is $(2v_x-h_x)(1-u_x/h_x)$, and otherwise the first term suffices. Summing, including all rows on the nonnegative right, gives
$$
       \sum_G D_x\le2s\epsilon+2\log2,\qquad
       \sum_G l_x\le4s\epsilon+4\log2,                               \tag{3}
$$
since $l_x=D_x+v_x-u_x+b_x$.

For (2), in three consecutive stationary positions the excess of the number of visits to $p$ above one is at most the indicator that both endpoints equal $p$. Hence $3\pi_p\le1+\pi_p r$. Also $\sum v_x\ge s-\log2$ since only the factor two is omitted, so $\sum D_x\le H-2s+\log2$. Bounding $u_x/h_x$ by $1+b_x/h_x$ proves the other assertion.

## 3. Charging a collision to an arithmetic loss

We show that for each row with $u_x>0$,
$$
                  u_x^2\ll s(D_x+l_x) \quad\text{when } l_x>0.     \tag{4}
$$
Write $c=a_x$, $s_x=m p^e$, $p\nmid m$, $A=a+1$, $V=x^{c-v_x/\log x}$ and $u=u_x=e\log p$. Thus $\log m=l_x$ and $\log V=D_x$. We have
$$
           x^c\mid V(p^A-1),\qquad m(1-x)p^e=1-x^{c+1}.
$$
Choose $1\le t\le3$ and $j\ge1$ with $z=je-tA$, $|z|\le e/4$, by the shortest circular gap among the fractional parts of $iA/e$ for $0\le i\le3$. Since $e\le a$ this gives $1\le j\le7s/u$. Reducing the last identities gives
$$
 x^c\mid V[C+J(1-x)^j],\quad C=p^{\max(-z,0)},\quad J=-m^j p^{\max(z,0)} .
$$
The bracket is odd. If $c=1$, reduce it to $C+J$ modulo $x$ instead. This is still odd since $m$ is even in this case. Its size gives $\log x\le D_x+u/4+O(j\log(2m))$.

For $c\ge2$ set $M=\lceil c/2\rceil$. If $j\le M$ direct estimation gives
$$
            c\log x\le M\log x+D_x+u/4+O(j\log(2m)).               \tag{5}
$$
For $j>M$, take the polynomial pairs below with $(i,k)=(M-1,M),(M,M-1)$ for even $c$, or $(M-1,M-1),(M,M-2)$ for odd $c$. In each case $i+k=c-1$. Define
$$
 \begin{aligned}
 U_{ik}(T)&=\sum_{b=0}^i\binom{i+k-b}{k}\binom{j-k+b-1}b T^b,\\
 W_{ik}(T)&=\sum_{b=0}^k(-1)^b\binom{i+k-b}i\binom{j+i}b T^b.
 \end{aligned}
$$
Then $U_{ik}(T)(1-T)^j\equiv W_{ik}(T)\pmod{T^c}$. Extract the coefficient of $Y^i$ in $(1-T+Y)^{j+i}(1+Y)^{k-j}$. Expanding first in $T$ gives the second polynomial through degree $c-1$. Substituting $Y=(1-T)Z$ and dividing the coefficient of $Z^i$ by $(1-T)^i$ gives the first expression. The determinant is divisible by $T^c$ and has degree exactly $c$, since the two products have degrees $c-2,c$ and nonzero leading coefficients. Thus at least one of the integers $V(CU_{ik}(x)+JW_{ik}(x))$ is nonzero, and both are divisible by $x^c$. Their polynomial degrees are at most $M$ with coefficient norm $\exp(O(j))$ by the formulas. This proves (5) again.

Since $M/c\le2/3$, $c\log x\ge u-\log2$ and $j\le7s/u$, we get (4) using $m\ge2$. The same conclusion follows from the separate $c=1$ estimate.

When $m=1$, $c$ is even and $v_x^{\rm ar}(p^e-1)=1$, where $v_x^{\rm ar}$ denotes valuation at $x$. This follows from $s_x-1=xG_c(x)$. Lifting at $x$ gives
$$
     c\le v_x^{\rm ar}(V)+v_x^{\rm ar}(p^{eA}-1)
       =v_x^{\rm ar}(V)+1+v_x^{\rm ar}(A).
$$
Consequently the **sum** of $u_x$ over such rows in $G$ is at most $2\sum_G D_x+2\log A+\log2$. Each $x$ charges a different prime part of $A$. Squaring this sum and using $(\log A)^2\ll s$ gives a normalized square cost $O(\Delta)$ by (3). Summing (4) on the remaining rows in $G$ gives the same cost, and the omitted rows have mass at most $2\epsilon$. This proves $\sum w_x^2\ll\Delta$.

## 4. Grouping repeated orders

Remove from $G$ the Euler row, the rows with $l_x>h_x/10$, and the rows of non-full order. The Euler row costs $O(\sqrt\Delta)$ by the collision bound. The others cost $O(\Delta)$ by (3), $u_x\le h_x+b_x$, and the proper-order calculation of Section 4 of the short return proof. Call the remaining rows good. For the bounded exponents $a_x=2,4,6,8$, the total weight of the good rows is $O(\sqrt\Delta)$. Indeed at each length there are at most $d_x$ residue classes modulo $p$ and in each class the logs grow geometrically by a factor at least $0.9a_x\ge1.8$, by simple root lifting. The total is therefore at most an absolute constant times the largest single weight. We can set these rows aside too.

On the rest $u_x\ge0.9 h_x\ge(9/11)d_x\log x$. Within any one assigned group the orders share an odd prime. The [common-order inequality](dispersion/README.md) implies that the ordered values $d_x\log x$ increase by a factor at least $3(18/11-1)>1.9$. Since $u_x\le d_x\log x$, the sum of the group's weights is at most an absolute constant times its largest. These groups are disjoint. Hence their squared masses sum to $O(\Delta)$ by the collision bound. Adding back the set-aside good rows preserves the bound by their total mass.

For the list claim assign every covered good supplier to a prime from the list. Cauchy–Schwarz gives $O(\sqrt{k\Delta})$ for their combined probability. The full group count is at most $\omega_{\rm odd}(p-1)$, proving the last term of (1) by applying Cauchy–Schwarz to all groups and including the omitted mass as one more group. Finally a supplier assigned to $\ell$ has $a_x\ge\ell-1$. Applying Cauchy–Schwarz with the square-summable weights $1/(\ell-1)$ proves the middle term.

## 5. What must happen near one half

If $\pi_p\to1/2$ along any sequence, then $s\to\infty$. Indeed $r\to1$ by (2). If $s$ were bounded on a subsequence, fix $p,a$ there. Every supplier must have $P_{xp}\to1$ uniformly because $P_{px}\ge1/a$. Its height is bounded by $2(s+\log2)$ eventually. Thus every one of these transitions must eventually be exactly one. The resulting closed star is the whole support by irreducibility. Its two sides have odd products $p^a$ and $D$, each supplying precisely the other, with one factor two on the Euler side. The product $n$ on the side without the Euler prime would satisfy $\sigma(\sigma(n))=2n$ and one of $n,\sigma(n)$ would be a prime power. This is excluded by [Dandapat, Hunsucker and Pomerance, Theorem 3](https://math.dartmouth.edu/~carlp/PDF/paper10.pdf).

Thus either $\pi_p\to1/2$ or $s/H\to1/2$ with $H\to\infty$ forces $\Delta\to0$. The probability of a given first step vanishes uniformly and a growing number of distinct odd prime factors of $p-1$ is required. Also
$$
 \log\operatorname{rad}(\sigma(p^a))
 \le 2\log2+\sum_G h_x/a_x+\sum_{x\notin G}v_x
 \ll s\sqrt\Delta.
$$
Here $\operatorname{rad}$ is the product of distinct primes. Indeed $\sum_{x\notin G}v_x\le s+\log2-\sum_G u_x+\sum_G D_x+\sum_G b_x=O(s\Delta)$ and $h_x\le u_x+l_x$. In the log-size case, $\sum_{x\ne p}D_x=o(H)$ and $\log p/s=1/a\le\sum w_x^2$. Hence $\log\operatorname{rad}(N)=o(H)$ as well. Neither case is excluded by the inequalities.

The analysis is uniform in the starting prime. It gives a separate restriction from a bound on the size of the largest individual prime. [Checks and scope](Learning.md) describe the finite controls.
