# How much of a prime power can return through its suppliers?

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd and perfect, $p^a\parallel N$, and $s=a\log p$. For distinct primes $x,p$ of $N$ define
$$
 d_x=v_x(N),\quad b_{xp}=v_p(\sigma(x^{d_x}))\log p,\quad
 c_x=d_x\log x .
$$
Exact balance gives $\sum_{x\ne p}b_{xp}=s$ and $b_{px}\le c_x$. Thus $b_{xp}$ measures how much of $p^a$ comes from $x$, while $c_x-b_{px}$ measures how much of $x^{d_x}$ comes from sources other than $p$.

**Theorem 1.** For every $p^a\parallel N$,
$$
  \boxed{\displaystyle
  1+\sum_{x\ne p}\min\{b_{xp},\,c_x-b_{px}\}\ \ge\ \Psi(s),}
  \qquad
  \Psi(s)=c\,s^{2/3}
  \exp\!\left[-C(\log(3+s))^{2/3}(\log\log(10+s))^{1/3}\right] .  \tag{1}
$$
Here and below $c,C>0$ are absolute constants, with $c$ sufficiently small and $C$ sufficiently large. The left side is one plus the minimum, over **all subsets** of primes other than $p$, of the omitted supply to $p$ plus the included demand supplied from outside $p$. In particular the estimate survives arbitrary numbers of primes outside the chosen subset.

**Corollary.** Write $q$ for the largest prime of $N$. For all sufficiently large $N$, after adjusting constants,
$$
       \boxed{\displaystyle
       \max\left\{q^3,\ \max_{p^a\parallel N}p^{2a}\right\}
                \le N\exp[-\Psi(\log N)].}                       \tag{2}
$$
As $z\to\infty$, $\Psi(z)\gg_\epsilon z^{2/3-\epsilon}$ for every fixed $\epsilon>0$. We strengthen the size term of [CubeGap](CubeGap.md) and include every prime-power component. The proof uses elementary parts of that note, followed by Gaudron's simultaneous lower bound. No unverified conjectural input is used.

A prime whose suppliers receive most of their own factors from other primes can satisfy (1) very easily. Equation (2) still allows an unbounded number of components of intermediate size. Neither result proves finiteness or nonexistence.

## 1. An inequality without perfectness

Let $p$ be any odd prime, $A\ge2$ an integer, and $X$ an odd positive integer coprime to $p$ with at most one odd exponent. Write $G_n(y)=1+y+\cdots+y^{n-1}$ and set
$$
\begin{aligned}
 L&=\log p,\quad S=AL,\quad H=v_p(\sigma(X))L,\quad
 W=\sigma(X)/p^{v_p(\sigma(X))},\\
 V_x&=x^{\max(0,d_x-v_x(G_A(p)))},\qquad d_x=v_x(X)\quad(x\mid X\text{ prime}),\\
 D&=\log(2W\max_{x\mid X}V_x).
\end{aligned}
$$
Take the maximum over prime divisors, or 1 if empty. In particular $D$ charges only the **largest** missing prime power, even if many are missing.

**Theorem 2.** If $H>0$, then
$$
                   (1+S/H)D\ \ge\ \Psi(H).                      \tag{3}
$$
There is no assumed relation between $A$ and $v_p(\sigma(X))$.

For each $x^d\parallel X$ put $n=d+1$, $G_n(x)=wp^e$ with $p\nmid w$, $E=eL$, $v=\log w$, $Z=\log x$. Then $\prod w=W$, $\sum E=H$, and $dZ=E+v-\log I(x^d)$ where $I(b)=\sigma(b)/b$. We consider rows with $e>0$.

## 2. Two local estimates

**Pure rows.** If $w=1$, then $d$ is even, since odd $d$ gives even $G_n(x)$. Also $v_x(p^e-1)=1$ since $G_n(x)-1=xG_d(x)$. Now $x^d\mid V_x(p^A-1)$. Raising $p^e$ to the power $A$ and lifting the exponent at the odd prime $x$ gives
$$
           d\le v_x(V_x)+v_x(p^{eA}-1)=v_x(V_x)+1+v_x(A).
$$
Hence $(d-1)Z\le D+\log A$ and $E\ll D+\log A$ on every pure row.

**All rows.** We claim
$$
                 E\ll D+(1+S/E)\log(2w).                         \tag{4}
$$
Choose $1\le h\le3$ and $j\ge0$ with $r=je-hA$, $|r|\le e/4$, by taking the shortest circular gap among the four fractional parts of $iA/e$ for $0\le i\le3$, allowing coincident points. Then $j\ll 1+S/E$. As $w(1-x)p^e=1-x^{d+1}$ and $x^d\mid V_x(p^A-1)$, we get
$$
 x^d\mid V_x(C_0+J(1-x)^j),\qquad
 C_0=p^{\max(-r,0)},\quad J=-w^j p^{\max(r,0)} .                \tag{5}
$$
When $j=0$ the bracket is $p^{hA}-1\ne0$. When $j>0$ it is odd. For $d=1$, reduce the bracket modulo $x$ to $C_0+J$. This is nonzero because $w$ is even when $d=1$ and the case $j=0$ was checked separately. Thus $Z\le E/4+O(D+j\log(2w))$, proving (4) here.

Suppose $d\ge2$, and put $M=\lceil d/2\rceil$. For $j\le M$ the ordinary size bound in (5) gives
$$
                   dZ\le MZ+E/4+O(D+j\log(2w)).
$$
For $j>M$ use the Padé identities in [CubeGap, Section 3](CubeGap.md). If $d$ is even use the two pairs there. For odd $d=2M-1\ge3$ take $(a,b)=(M-1,M-1)$ and $(M,M-2)$. Both have $a+b=d-1$. The same coefficient extraction proves $P_{a,b}(T)(1-T)^j\equiv Q_{a,b}(T)\bmod T^d$. The products in the determinant have degrees $d-2$ and $d$, so it is a nonzero multiple of $T^d$. Thus at least one $V_x(C_0P(x)+JQ(x))$ is nonzero and divisible by $x^d$. The degree bound $M$ and coefficient bound $\exp(O(j))$ give the same size inequality. As $M/d\le2/3$ and $dZ\ge E-O(1)$, this proves (4).

## 3. Keeping comparable contributions

Put $\rho=1+S/H$ and $B=\rho D$. We may assume $H$ large and $B\le H^{2/3}$, since otherwise (3) already holds after choosing constants. Thus $\log A\ll\log H$, because $A=S/L\le BH/(D L)$.

As in [CubeGap, Section 2](CubeGap.md), take all rows with $e>0,w>1$ and only a row of largest $E$ at each pure length. This keeps a sum $\gg H$ by the counting lemma there, which applies to every pure length. The sum of $\log(2w)$ over these representatives is $O(D+\log H)$. Indeed the nonpure rows cost $O(D)$, and if any pure row occurs then $L\le E\ll D+\log H$ there, so there are at most $O(D+\log H)$ pure prime lengths dividing $p-1$.

On each nonpure row (4) implies $E\ll D+\sqrt{SD}$ by multiplication by $E$. Thus
$$
                 H\ll (D+\log H)^2+D\sqrt{SD}.
$$
If $D\le\log H$, this is impossible for large $H$, since $SD\le BH\le H^{5/3}$. Hence the cost of the representatives is $O(D)$.

Keep only those with
$$
                    E\ge c_0(H/D)\log(2w)
$$
for a sufficiently small absolute $c_0>0$. The loss is $O(c_0H)$. By (4) each survivor has $E\ll D+SD/H=B$. We can delete the possible odd-$d$ row at cost $O(B)=o(H)$. Put $Q=H/B$. The surviving even-$d$ rows have
$$
          \sum E\gg H,\qquad E\ll B,\qquad
          v\ll E/(\rho Q)\le E/Q,\qquad E\gg Q .                \tag{6}
$$

## 4. Many equations with the same power

We state the argument separately to apply it twice. Suppose (6) holds with $H=BQ$, $Q\ll B$, $B$ sufficiently large, and $d\ge2$ even. Then
$$
 Q\le \sqrt B\exp\!\left[O\!\left((\log B)^{2/3}
                                     (\log\log B)^{1/3}\right)\right]. \tag{7}
$$
Only $v\ll E/Q$ is needed. We can suppose $Q>\sqrt B\log B$. Then $v=o(\sqrt E)$ uniformly. By the length test and counting lemma of [CubeGap, Section 2](CubeGap.md), the lengths are primes $n\mid p-1$ and each length contributes $O(B)$ to the sum. Discard lengths at most $c_1 Q\log B$. This costs $O(c_1 QB)$ by $\pi(y)\ll y/\log y$, so for small fixed $c_1>0$ the remaining sum is $\gg H$. At least a constant times $Q$ distinct prime lengths remain. Their product divides $p-1$, giving $L\gg Q\log B$.

There are $O(B/(Q\log B))$ possibilities for $e$. Some $e$ has multiplicity $\gg Q^2\log B/B$. This exceeds
$$
                 m=\left\lfloor(\log B/\log\log B)^{1/3}\right\rfloor
$$
for large $B$. Choose $m$ such rows, indexed from $0$ to $m-1$, with common $E=eL$. Put $u_i=(x_i-1)w_i$ so $x_i^{n_i}-1=u_i p^e$. For $1\le i<m$ form
$$
 \Lambda_i=n_i\log x_i-n_0\log x_0-\log(u_i/u_0)
          =\log(1-x_0^{-n_0})-\log(1-x_i^{-n_i}).
$$
Their absolute values are $O(\exp(-E))$. Their **values** are rationally independent. Indeed the logs of $1-x_i^{-n_i}$ are independent. A relation, cleared of denominators and split by sign, would equate two products of positive powers over disjoint sets. Their reduced denominators are coprime, forcing both products to be integers. Every nonempty product lies strictly between zero and one. Independence of the differences follows.

### Checking the simultaneous logarithm theorem

Use [Éric Gaudron, Théorème 1.1, p. 2](https://arxiv.org/pdf/1004.3652#page=2) in the real embedding of $\mathbb Q$. The theorem requires independence of the input logarithms. Choose a maximal rationally independent sublist of the $2m-1$ logarithms of the $x_i$ and $u_i/u_0$ ($i>0$ for the quotients). Write $r$ for its size. The heights of the arguments and absolute values of the logs are $O(E/Q)$, since $n_i\gg Q\log B$, $d_i\log x_i\le E+v_i$ and $v_i\ll E/Q$. Here the height of a positive reduced fraction is the logarithm of the larger of numerator and denominator.

For positive rational arguments, rational linear relations of their real logarithms are precisely relations of the prime valuation vectors by unique factorization. Choose $r$ prime coordinates giving an invertible minor on the sublist. All entries have modulus $O(B)$. Cramer's rule and the determinant bound $r!(O(B))^r$ give rational change-of-basis coefficients of logarithmic height $O(m\log B)$ with a common denominator. Since $n_i\ll B$, the transformed forms have this same height bound for their coefficients. Their matrix has full row rank $t=m-1$ by independence of the values, so $t\le r\le2m-1$.

For clarity, take Gaudron's exponential parameter equal to $\exp(1)$, field degree one, all constant terms zero, $\log a=C_2 E/Q$ and $\log b=C_3m\log B$ for sufficiently large absolute constants. These dominate respectively the heights and $\exp(1)$ times the absolute logarithms of the arguments, and the coefficient heights and 1. The auxiliary integer in his theorem is $O(\log B)$. Therefore the bound there gives
$$
\begin{aligned}
 E-O(1)&\le-\log\max_{1\le i<m}|\Lambda_i|\\
 &\le (4r)^{91r^2}(C_4\log B)^{1/t}
             (C_4m\log B)(1+C_2 E/Q)^{r/t}\\
 &\le \exp\!\big(O(m^2\log(2m)+\log\log B)\big)
          (E/Q)^{2+1/(m-1)} .
\end{aligned}
$$
In the last line we used $E/Q\gg1$ and $r/t\le2+1/(m-1)$. Rearranging and using $E\ll B$ gives
$$
 \log Q\le \tfrac12\log B+
 O\!\left(\frac{\log B}{m}+m^2\log(2m)+\log\log B\right).
$$
The choice of $m$ gives (7).

In Section 3 we have $Q\ll D\le B$ because there are $O(D)$ representatives contributing $O(B)$ each. Thus $H\ll B^2$, so $B$ grows with $H$. Applying (7) and using $B\le H^{2/3}$ gives $B\ge\Psi(H)$, proving Theorem 2. $\square$

## 5. From local divisibilities to every prime in a perfect number

Fix $p^a\parallel N$. For any subset of the other primes, take $X$ to be the product of their full powers in $N$. Write
$$
 R_X=\sum_{x\mid X}(c_x-b_{px}),\qquad
 T_X=\sum_{x\not\mid X,\ x\ne p} b_{xp}
$$
with sums over prime divisors of $N$. Take $A=a+1$. Then $S\le2s$, $H=s-T_X$, and $\log V_x=c_x-b_{px}$ on $X$. Moreover
$$
 \log X=R_X+\sum_{x\mid X} b_{px}
             \le R_X+\log G_A(p)\le R_X+s+\log(3/2).
$$
Since $I(X)\le I(N)=2$, this gives $\log W=\log\sigma(X)-H\le R_X+T_X+\log3$. In particular $D\le 2R_X+T_X+\log6$.

If $T_X\ge s/2$ we already have $1+R_X+T_X\gg\Psi(s)$. Otherwise $H\in[s/2,s]$ and $1+S/H\le5$, so (3) gives the same conclusion. Minimize over the subset independently at every prime to obtain (1) after adjusting $c$. $\square$

For the component bound choose all other primes. Then $T_X=0$. All odd prime factors of $G_A(p)$ occur in $X$ with sufficient multiplicity, and $v_2(G_A(p))\le1$. Hence
$$
               R_X\le\log N-2s+\log2 .
$$
For $s\ge(\log N)/4$ use (1) and absorb the fixed additive constants for large $N$. For smaller $s$ the fixed power saving suffices.

For the largest prime $q$, use [CubeGap, Sections 1–5](CubeGap.md) with **that note's notation**. The case $q^4\le2N$ already suffices. In the remaining case put $B=D=\log(12N/q^3)$ and use $H=AL$ in Section 4 of the present argument. If $A=1$, then $\log N\ll D$ there. Otherwise the representatives in (8) of CubeGap satisfy (6) here with $Q=H/B$, $\rho=1$ and $Q\ll B$ by its elementary bound. Thus (7) yields $D\ge\Psi(H)$ after adjusting constants when $H$ is large. Since $\log N\ll H+D$, either $D\gg\log N$ or $H\gg\log N$. Also $H\ll\log N$ directly from $A\le a+1$. This proves the other bound in (2). $\square$

## 6. Two steps in the stationary walk

Use the [supplier walk](../17-Stationarity/README.md) on the primes of $N$. From $p$ move to $x$ with probability $b_{xp}/s$. These probabilities sum to one, and a prime cannot supply itself. Write $r_p$ for the probability, starting at $p$, of returning at step two, and write $\pi$ for any stationary probability distribution.

**Corollary.** As $s=a\log p$ grows, uniformly in the other components,
$$
             1-r_p\gg \Psi(s)/s,\qquad
             \pi_p\le \frac1{3-r_p}\le\frac12-c_2\Psi(s)/s         \tag{8}
$$
for an absolute $c_2>0$ and sufficiently large $s$.

Indeed, put $u_x=b_{xp}$, $v_x=b_{px}$ in this section, so $0\le v_x\le c_x$. Set
$$
       Z=s(1-r_p)=\sum_{x\ne p} u_x(1-v_x/c_x).
$$
Choose the subset in Section 5 by the rule $v_x>c_x/2$. The omitted supply $T_X$ is at most $2Z$. To estimate the included demand, write $u'_x=\min(u_x,c_x)$. Then
$$
 \sum_{x\ne p}(u_x-u'_x)\le\sum_{x\ne p}\log I(x^{d_x}),\qquad
 \sum_{x\ne p} v_x\le s+\log I(p^a).
$$
For an included prime we have
$$
              c_x-v_x\le u_x(1-v_x/c_x)+v_x(1-u'_x/c_x).
$$
Indeed when $u_x\le c_x$, the right side minus the left is $(2v_x-c_x)(1-u_x/c_x)\ge0$. When $u_x>c_x$, the first term alone suffices. Each omitted term is at most twice its contribution to $Z$. Adding gives
$$
\begin{aligned}
 T_X+R_X &\le 2Z+\sum_{x\ne p} v_x(1-u'_x/c_x)\\
     &\le 2Z+s+\log I(p^a)-\sum_{x\ne p}v_x u_x/c_x+
                    \sum_{x\ne p}(u_x-u'_x)\\
     &\le 3Z+\log2
\end{aligned}
$$
by multiplicativity and $I(N)=2$. Conversely $Z\le T_X+R_X+\log2$ for **every** subset, since each omitted term is at most $u_x$ and each included term is at most $c_x-v_x+(u_x-u'_x)$. Thus the minimum in Theorem 1 and the weighted probability $Z$ control each other up to absolute factors and additive constants. In particular (1) gives $\Psi(s)\le 1+3Z+\log2$, proving the first bound of (8).

In three consecutive positions a prime can appear twice only in the first and last positions. In stationarity the expected number of visits to $p$ among those positions is $3\pi_p$, hence $3\pi_p\le1+\pi_p r_p$. This proves (8) since $1/2-1/(3-r_p)\ge (1-r_p)/6$. $\square$

The lower bound on the escape probability in (8) tends to zero. Walks which spread among many suppliers or return via longer cycles are still possible under these inequalities.

[Exact checks](source/Star-source/verify.py) use standard Python 3. They cover both exponent parities, the zero multiplier, pure powers, the subset and two-step inequalities, and examples of the independence and rank steps. They do not certify an asymptotic estimate.
