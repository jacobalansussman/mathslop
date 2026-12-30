# A uniform gap for the exponent-two case

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The extra condition imposed by the complement

Let $Y>1$ be an odd square. Use natural logarithms. Write
$$
 \frac{\sigma(Y)}Y=\frac AD,\qquad
 1<A/D<2,\qquad (A,D)=(A,Y)=1,
$$
and put
$$
 H=\log Y,\quad b=\log(A/D),\quad J=\log D,\quad K=\log A,\quad
 R(Y)=\frac{JK}{bH}.
$$
Call these the basic conditions. For a product of full components of an odd perfect number, we also have
$$
                         \sigma(A)\le 2D.                            \tag{C}
$$
Indeed, write $N=YZ$ with $(Y,Z)=1$. Then $A\sigma(Z)=2DZ$, hence $A\mid Z$ since $A$ is odd. The abundancy of $A$ is at most that of $Z$, namely $2D/A$. The same reasoning works for every finite subproduct of the infinite all-even system in [the extraction paper, Section 6](https://github.com/jacobalansussman/mathslop/blob/f25d7ba510e1c28393ebfa89872e44666f4b6ae9/papers/odd-perfect-numbers/19-Feedback/Feedback.md). The outside prime powers there contain $A$ by the copy equations, and their abundancy product is at most $2D/A$. Condition (C) can be checked using $Y$ alone. We do not assume every square meeting the basic conditions satisfies it.

**Theorem 1.** If $Y$ is the square of an odd squarefree integer and satisfies the basic conditions and (C), then
$$
             \boxed{R(Y)>c_*=\frac{\log3}{2\log(4/3)}>1.90.}        \tag{1}
$$
Without (C) we still obtain the alternative
$$
                   R(Y)>c_*\quad\text{or}\quad
                   bR(Y)>\tfrac12\log3.                             \tag{2}
$$
In particular any counterexample to $R(Y)>1$ in this exponent class must have $\sigma(Y)/Y>\sqrt3$ and violate (C). The proof uses elementary inequalities and a small exhaustive calculation. No conjectural height or representation theorem is required.

## 2. Two roots and the largest prime

Write $F(x)=x^2+x+1$. Call a prime divisor of $Y$ of residue one modulo three a member of $G$, and let $k=|G|$. Write $Z_2$ for the product of the squares of the prime divisors of residue two. Every prime divisor of $F(x)$ is 3 or one modulo three, by the order of $x$ modulo that prime. Thus $Z_2\mid D$. Each $x\in G$ contributes exactly one factor 3, by expansion around one. No other base contributes 3.

If $3\mid Y$ then $k\le2$ by $(A,Y)=1$. Otherwise $v_3(A)=k$. If $G$ is nonempty let $P=\max G$. At most one copy of $P$ can come from the rows of $G$. Indeed $P\nmid F(P)$ and $F(x)<P^2$ for $x<P$. Two distinct such roots would have $x+y+1=P$, impossible modulo three. At least one of the required two copies must therefore come from $D$, from $F(3)=13$ if present, or from some $F(x)$ with $x^2\mid Z_2$.

In the last case $F(x)\le x^2 e^b\le A$. Thus
$$
 P\le \max(A,13),\qquad 3\nmid Y\ \Longrightarrow\ P\le A.
$$
All other bases are 3 or at most $\sqrt D$ if outside $G$. Consequently
$$
 \begin{array}{ll}
 3\mid Y: & H\le4\max(K,\log13)+J+2\log3,\\
 3\nmid Y: & H\le2kK+J .
 \end{array}                                                       \tag{3}
$$
These bounds include $k=0$.


## 3. Proof above the finite cutoff

Write $l=\log3$, $b_0=\log(4/3)$, $B=\log2$. Suppose $D\ge2048$, so $K>J>7.6$. If $3\mid Y$, (3) gives
$$
 R(Y)\ge\frac{K(K-b)}{b(5K+2l-b)}
      \ge\frac{7.6(7.6-B)}{B(38+2l-B)}>1.91>c_* .
$$
The fraction increases with $K$ and decreases with $b$. Below we have $3\nmid Y$.

When (C) holds and $k\ge1$,
$$
 b\le b_k=b_0-\log(1-3^{-k-1}),                                    \tag{4}
$$
by $3^k\mid A$. For $k\le6$, $bR\ge J/(2k+1)>l/2$. Under (C), for $k\le2$ divide by $B$, and for $3\le k\le6$ divide by $b_3<0.301$. Both give $R>1.91$.

Take $k\ge7$. If $A\ne 3^k$, then $K\ge kl+\log5$, because the remaining odd factor is prime to 3. Thus
$$
 bR\ge J/(2k+1)\ge l/2+
                   \frac{\log5-B-l/2}{2k+1}>l/2.
$$
Under (C) the added term exceeds $c_*(b_k-b_0)$, giving (1). Indeed $b_k-b_0\le 2\cdot3^{-k-1}$ and the comparison holds at seven with the right side decreasing faster thereafter.

It remains to treat $A=3^k$, so $K=kl$. If $b\le1/4$, then $R\ge(kl-1/4)/((2k+1)/4)>1.91$. Assume henceforth $b>1/4$. We prove the improvement
$$
                  \sum_{p\in G}(J-\log p)>J/2+0.4.                 \tag{5}
$$

If $1<Z_2<D$, then $P$ either divides $D/Z_2$ or comes from an $x^2\mid Z_2$ with $F(x)<2Z_2$. Since $Z_2\ge25$ and $D/Z_2\ge7$ (all its prime divisors are in $G$), we have $P\le2D/7$. If $Z_2=D$ contains two or more distinct primes then $P\le 2D/25$. Both bounds imply (5) since $J<kl$.

In the remaining cases $Z_2=1$ or $D=x^2$ for one residue-two prime $x$. Put $d=\sqrt D$. Then $P\le D+d+1$. If all $p\in G$ exceeded $d/2$, spacing by at least six would give
$$
 b\le \frac1{d-1}+\sum_{i=0}^{k-1}\frac1{d/2-1+6i}<1/4,             \tag{6}
$$
using $\log(F(p)/p^2)<1/(p-1)$. Here $d>45$ at $k=7$, and $d>\sqrt{3^k/2}$ for $k\ge8$. For $k=7,8$ use $d>45,57$ respectively in the displayed sum. For $k\ge9$ bound the sum by $k/(d/2-1)$, which with the lower bound for $d$ already suffices at nine and decreases thereafter. This contradicts $b>1/4$.

One member therefore has log at most $J/2-B$. Each other member costs at most $1/d+1/d^2$ in negative contribution to (5). The sum of these costs is below $0.2$, by the same lower bounds on $d$. This proves (5).

It follows that $H\le2kJ-0.8$. Thus $bR>l/2$. Under (C), $2kJ(b_k-b_0)\le 4k^2l/3^{k+1}<0.8 b_0$ for $k\ge7$, so $bH<2kJ b_0$. Now $K=kl$ gives (1).


## 4. Exact small denominator check

The independent [exponent-two check](layer.py) covers all 1,023 odd $D$ from 3 through 2,047. There is no cutoff on $Y$. We obtain 30 solutions of the basic conditions in this class, of which 25 also pass (C). All 30 have $R>2$.

Here is the completeness argument. Start with every prime divisor of $D$ required inside. If $I$ is the set already inside, inspect the factorization of
$$
                       D\prod_{p\in I} F(p).
$$
In a completion this divides $AY$. Any prime marked outside must divide $A$ with at least its observed multiplicity. Each prime inside must have multiplicity at most two. For any new prime branch on inside or outside, enforcing these tests, the cap $A<2D$, and the bound $p\le\max(13,2D)$ from Section 2 for inside primes. At each step at least one prime is decided and all possible inside primes are bounded. Trial division is sufficient.

If all factors have been decided, any further inside components would have to supply all their own copies. Their product $T$ would satisfy $T\mid\sigma(T)$ and $1<\sigma(T)/T<2$ if $T>1$. This is impossible. Hence all inside multiplicities at a solution leaf must equal two. The checker verifies the resulting integers independently.

For the comparison use $\log x=2\sum_{j\ge0}z^{2j+1}/(2j+1)$ with $z=(x-1)/(x+1)$ after removing a power of two. Keeping 12 terms leaves error at most $2z^{25}/(25(1-z^2))$ for $1\le x\le2$. The check uses rational endpoints. This finishes the proof of Theorem 1. $\square$

The same inverse search with variable even exponents is much harder. The [learning experiment](learning/README.md) studies that search with a height cutoff. Its training decisions play no role in the finite exhaustiveness claim above.


## 5. Mixed exponents and an overlap test

Write $W$ for the product of components with exponents at least four, $w=\log W$ and $m$ for the maximum log size of **one** such component, zero if there is none. In this section $G$ consists only of the exponent-two bases one modulo three, $k=|G|$ and $Z_2$ is the product of the squares of exponent-two bases two modulo three. A component at 3 of exponent two is handled separately. Write $h_3=v_3(Y)\log3$, and let $\Lambda$ be the largest log of an internal target prime supplied by a row of $W$, or zero if there is none. Thus $\Lambda\le m+B$.

We have
$$
 \begin{aligned}
 \log Z_2&\le J+w+B,\qquad
 kl\le\begin{cases}K&3\nmid Y,\\ h_3&3\mid Y,\end{cases}\\
 H&\le 2w+J+B+2l+
           2k\left(\max(J,2\Lambda)+\log13\right).
 \end{aligned}\tag{7}
$$
In fact all copies at $Z_2$ must come from $D$ or $\sigma(W)$, and the $k$ copies of 3 must fit either in $A$ or in $Y$. To bound the largest member of $G$ apply the two-root argument again. A copy coming directly from $W$ costs at most $\Lambda$ in log size. A supplier $x$ from $Z_2$ either has $x^2\mid D$ or is supplied by $W$, so $\log F(x)\le\max(J,2\Lambda)+B$. The other possibilities are a copy in $D$ or the output 13. Adding the bounds proves (7).


**Theorem 2.** Suppose (C) holds along a sequence with $H\to\infty$ and
$$
      \max(h_3,\Lambda)\le(1/4+o(1))\sqrt H .
$$
In particular it suffices that $m\le(1/4+o(1))\sqrt H$. For any fixed $0\le u\le 1/2-b_0/l$,
$$
 \boxed{\displaystyle \limsup w/H\le u
             \quad\Longrightarrow\quad
             \liminf R(Y)\ge c_*(1-2u).}                           \tag{8}
$$
In particular, a family with $R\le1+o(1)$ under this size restriction needs
$$
               \liminf w/H\ge 1/2-b_0/l>0.238 .
$$
This excludes a range of mixed exponents even with unboundedly many fourth and higher powers and no fixed exponent ceiling.

**Proof.** Pass to any subsequence with $R\to r< c_*(1-2u)$ if one exists. Put $\rho=c_*(1-2u)\ge1$. Since $K=J+b$, we have $K,J\le(\sqrt{B\rho}+o(1))\sqrt H$ and $KJ=RbH$. If $3\mid Y$ throughout a further subsequence, (7) gives
$$
             (1-2u)l/2\le \tfrac14\sqrt{B\rho}<b_0\rho,
$$
a contradiction to $(1-2u)l/2=b_0\rho$. Here $\sqrt B/4<b_0$. If $3\nmid Y$, (7) requires $k\gg\sqrt H$ and $3^k\mid A$, so $b\le b_0+o(1)$ by (C). Thus
$$
              b_0\rho\le\limsup\frac{K\max(J,2\Lambda)}H
                  \le\max\left(b_0 r,\tfrac12\sqrt{b_0 r}\right)
                  < b_0\rho ,
$$
because $b_0>1/4$. This proves (8). For the stated necessary condition pass to a subsequence realizing any smaller limit of $w/H$ and apply (8). $\square$


**A version detecting overlapping outputs.** For $S_p=\sigma(p^{a_p})$ put
$$
     C_{\rm sh}=\sum_{q\mid\sigma(Y)}
              \left(\#\{p:q\mid S_p\}-1\right)\log q .
$$
Under the consecutive height input (AC) in [the length argument](height/README.md), one may replace $w$ in the hypothesis of (8) by $2 C_{\rm sh}$. Indeed the first-copy count in [the diagonal-box calculation, (4)–(5)](geometry/README.md) gives
$$
     K+C_{\rm sh}\ge H-2\log\operatorname{rad} Y-o(H)
        =\sum_{p\mid Y}(a_p-2)\log p-o(H)\ge w/2-o(H).
$$
On any subsequence of bounded score $K=O(\sqrt H)$, as required. In particular with the size restriction in Theorem 2, a low-score family satisfying (C) needs $C_{\rm sh}/H$ at least $1/4-b_0/(2l)-o(1)$. This is a requirement on **different** suppliers. High multiplicity in a single row does not count toward it.

The diagonal box formula gives a simultaneous way to test these inequalities while retaining multiplicities. Align copies at each prime in order, with $v_q(Y)$ positions on the demand side and $v_q(\sigma(Y))$ on the supply side, padding by zeros. Write $z$ for the difference of their indicator vectors weighted by $\sqrt{\log q}$. Then $\|z\|^2=J+K$. A projection on just the outside copies of 3 measures at least $kl$ when $3$ is absent. For $R>1$ the full squared norm must exceed $\sqrt{b^2+4bH}$. The [box proof](geometry/README.md) bounds the error in reading every such projection simultaneously. It uses the definitions and the stated chart axioms, without invoking a Langlands conclusion. The [inverse search](learning/README.md) learns a choice of the next multiplicity to resolve from the recursion costs. All its completed leaves are also checked by the separate quadratic-character calculation. This joins the tests while keeping their logical roles separate.


## 6. A partial transfer back to the walk

The results above give a comparison of stationary visits and log size **without assuming a lower bound on every mixed square**. For an odd perfect number $N$ put $a_p=v_p(N)$, $h_p=a_p\log p$, $L=\log N$, $\nu_p=h_p/L$. Let $\pi$ be stationary for the supplier walk, with transition from $q$ to $p$ of probability $v_q(\sigma(p^{a_p}))/a_q$. Write $E$ for the Euler prime, $r_p=\pi_p/h_p$ and $\theta=Lr_E$. Let $V$ consist of ordinary components with $a_p\ge4$. For $p\in V$ let $\lambda_p$ be the largest $\log q$ for $q\mid N$ supplied by $p$, zero if none. Put
$$
       \mathcal B=\sum_{p\in V}(\pi_p-\theta\nu_p)
           \left(1+\frac{\lambda_p^2}{h_p}+{\bf1}_{p=3}h_p\right).
$$
The weights are nonnegative since $r_E$ is the minimum density. One may truncate $\mathcal B$ at one in the result below.

**Theorem 3.** For each fixed $0<\alpha<1-1/c_*$ and every set $S$ of prime divisors,
$$
              \boxed{\pi(S)\ll_\alpha \nu(S)^\alpha+\mathcal B.}     \tag{9}
$$
For example $\alpha=0.47$ works. Thus if $\nu(S)\to0$ and visits to $S$ persist then the weighted excess on higher powers must persist as well. The weights can be large. This statement does not assert that $\pi(V)$ alone is bounded below.

**Proof.** Put $d=1-\alpha>1/c_*$. For every upper-level square $Y$ in the extraction argument we claim
$$
 H\le d\,\frac{JK}b + C_d
    \sum_{p\in V,\ p\mid Y}
          (h_p+\lambda_p^2+{\bf1}_{p=3}h_p^2).                      \tag{10}
$$
For $W=1$ this is Theorem 1. Otherwise write $Q=JK/b$ and $v=\max_{p\in V,\ p\mid Y}\lambda_p$. Then $J\le\sqrt{B Q}$ and $K\le J+B$. If $3\mid Y$, (7) has $kl\le h_3$, so
$$
       H\le 2w+O\big((1+h_3)\sqrt Q+1+h_3^2+v^2\big).
$$
Apply $xy\le\epsilon x^2+y^2/(4\epsilon)$ with $\epsilon$ sufficiently small. The constant and $h_3^2$ when $a_3=2$ can be absorbed by $w\ge4\log3$. This proves (10) in this case.


If $3\nmid Y$, (7) gives
$$
 H\le 2w+2kJ+O((1+v)(1+\sqrt Q)).
$$
Choose $k_0$ large enough that $2b_{k_0}/l<d$. For $k\ge k_0$ one has $2kJ\le (2b_{k_0}/l)Q$ by (4), valid also with the extra rows. For smaller $k$ this term is $O_d(\sqrt Q)$. Absorb the errors as before, proving (10).

For clarity we use the upper-tail inequality of [the cycle matching proof, Theorem 1](https://github.com/jacobalansussman/mathslop/blob/f25d7ba510e1c28393ebfa89872e44666f4b6ae9/papers/odd-perfect-numbers/19-Feedback/Feedback.md). Its levels are $U_u=\{p:r_p>u\}$ for $u\ge r_E$, with $Y_u$ the product of their full components. Let $H(u)=\log Y_u$ and $Q(u)$ be the associated cost above, both zero for empty sets. The inequality is $\int_t^\infty Q(u)\,du\le\pi\{r>t\}$. Put
$$
           F(t)=\int_t^\infty H(u)\,du=\sum_p h_p(r_p-t)_+ .
$$
Integrating (10) for $u>t\ge 1/L$ and using $r_E\le1/L$ gives
$$
        F(t)\le d\big(F(t)-t F'(t)\big)+C_d\mathcal B
$$
almost everywhere. Indeed each error weight integrates over length at most $r_p-r_E$. Thus $t^{\alpha/d}(F(t)-C_d\mathcal B/\alpha)$ is nonincreasing by differentiation between the finitely many jumps and continuity. Since $F(1/L)\le1$ this yields
$$
             F(t)\le(tL)^{-\alpha/d}+C_d\mathcal B/\alpha .
$$
For nonempty $S$ use $\pi(S)\le tL\nu(S)+F(t)$ with $tL=\nu(S)^{-d}$. The empty case is immediate. $\square$

The unresolved possibility in (9) is a population of higher powers with sizeable weighted excess. The estimate also allows simultaneous dispersion of both measures. It gives no contradiction to the existence of an isolated odd perfect number.

