# Incoming divisor sums at a growing set of primes

**Jacob Sussman** · AI-assisted proof draft for review

We ask how much of $\log N$ can be concentrated at primes $r$ for which the odd part of $r-1$ has no small prime divisor. This argument works even if the prime factors of each $\sigma(r^{a_r})$ are spread over an unbounded list. The number and total log size of the targets must satisfy the bounds below.

We assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) for the main results. Its [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) is a hypothesis here. The counting lemma in Section 3 is elementary.

## 1. Statements

Let $N>1$ be an odd integer. Use natural logarithms and put
$$
 L=\log N,\qquad a_p=v_p(N),\qquad W_p=a_p\log p,\qquad
 S_p=1+p+\cdots+p^{a_p}\quad(p\mid N).
$$
Let $\mathcal R$ be any nonempty finite set of odd primes, possibly depending on $N$. Write
$$
 t=|\mathcal R|,\quad T=\sum_{r\in\mathcal R}\log r,\qquad
 R_p=\sum_{r\in\mathcal R}v_r(S_p)\log r .
$$
Thus $R_p$ counts **all copies at all the targets together** in one row of the divisor sum. Write $x_+=\max(x,0)$.

**Theorem 1.** Assume (F). For every $\epsilon>0$ there is a constant $C_\epsilon$ such that
$$
   \sum_{p\mid N}(R_p-\log p)_+
       \le\epsilon L+C_\epsilon \exp(C_\epsilon t)T .
 \tag{1}
$$
Moreover for every $\epsilon,\eta>0$ there are $A,C$ depending only on them such that
$$
       \sum_{p\mid N:\ a_p>A}R_p
            \le \epsilon L+C \exp(\eta t)T .
 \tag{2}
$$
The constants need not be effective.

In particular the left side of (1) is $o(L)$ along any sequence satisfying
$$
              T=o(L),\qquad t=o(\log(L/T)).
 \tag{3}
$$
This includes a fixed number of primes each with $\log r=o(L)$. It also includes $o(\log L)$ primes with $\log r\le L^{1-\delta}$ for any fixed $\delta>0$. The conclusion
$$
 \lim_{A\to\infty}\limsup_{N\to\infty}
        \frac1L\sum_{p\mid N:\ a_p>A}R_p=0
 \tag{4}
$$
holds even with $t=O(\log(L/T))$ and $T=o(L)$, by choosing $\eta$ sufficiently small in (2).

**Theorem 2.** Assume (F) and let $N$ run through odd perfect numbers or odd harmonic numbers with $\tau(N)\equiv2\bmod4$. Assume the unique prime $E$ of odd exponent has $\log E=o(L)$. Take $\mathcal R\subseteq\{r:r\mid N\}$ satisfying (3). Write $\lambda(r)$ for the least odd prime factor of $r-1$, with value $\infty$ if none exists. For every fixed integer $B\ge3$,
$$
        \boxed{\displaystyle\sum_{r\in\mathcal R}
                        \min(B,\lambda(r)) W_r\le L+o(L).}
 \tag{5}
$$

* The product of the full prime powers at these targets is at most $N^{1/3+o(1)}$.
* If every target is $2\bmod3$, the bound is $N^{1/5+o(1)}$. More generally for $B=5$ one can count the two classes together, with coefficient 5 where $3\nmid r-1$ and coefficient 3 otherwise.
* If $\min_{r\in\mathcal R}\lambda(r)\to\infty$, the product is $N^{o(1)}$. In this last assertion it suffices that $T=o(L)$ and $t=O(\log(L/T))$.

There is no assumption on the factorization of $a_r+1$ or the sizes of the largest primes in $S_r$. The conclusion concerns the incoming rows at $r$. The [three-generation estimate](Splitting.md) uses additional information about the outgoing rows.

## 2. Large exponents and shared sets of targets

We use two consequences of (F). For every $\delta>0$, if $a_p$ is sufficiently large in terms of $\delta$ then
$$
              \log(S_p/\operatorname{rad} S_p)\le\delta W_p .
 \tag{6}
$$
Indeed on any countersequence with $a_p\to\infty$ take $Y=p^{a_p+1}$, $H=W_p$. The sparse coordinate $Y$ is transcendental over the small-height field. Use the frame $Y$, changing to $Y-1$ at the primes dividing $Y-1$. The logarithmic derivative is $Y/(Y-1)$. Its gains sum to $\log(Y-1)$ at those primes, at cost $\log\operatorname{rad}(Y-1)$ plus at most $\log p=o(H)$ elsewhere. This proves (6) since $S_p\mid Y-1$.

Second, for every $\gamma>0$ there is $A_\gamma$ such that for distinct $p,p'$ with both exponents above $A_\gamma$,
$$
           \log\gcd(S_p,S_{p'})<\gamma\max(W_p,W_{p'}).
 \tag{7}
$$
Otherwise the two weights on a countersequence with both exponents tending to infinity are comparable, by $\log S_p\le W_p+\log 2$. Put $Y=p^{a_p+1}$ and $Y'=(p')^{a_{p'}+1}$ and take $H=\max(W_p,W_{p'})$. The two powers are sparse and multiplicatively independent modulo the small-height field, by their distinct prime supports. Thus they are algebraically independent by [Jets, Lemma 3](Jets.md). Use their joint logarithmic frame, replacing each coordinate by its difference from 1 at primes dividing the difference. The two replacements may occur together. The determinant gains add up to $\log((Y-1)(Y'-1))$, with total charge at most
$$
           \log\operatorname{rad}((Y-1)(Y'-1))+\log p+\log p'.
$$
The last two terms are $o(H)$. By (F) the log weight lost to repetitions in the product is $o(H)$, contradicting the shared weight. This is the empty-chain case of [Branches, Theorem 1(2)](Branches.md) with a direct proof. Neither (6) nor (7) requires perfectness.

**Proof of (2).** Take $0<\epsilon<1$. Rows with $R_p\le\epsilon W_p$ contribute at most $\epsilon L$. For the others, once $a_p$ is sufficiently large, (6) with $\delta=\epsilon/2$ gives
$$
              \sum_{r\in\mathcal R:\ r\mid S_p}\log r
                   \ge \epsilon W_p/2 .
$$
Choose $0<\rho<1/2$. From each such row select the $\lceil\rho t\rceil$ largest distinct targets occurring in it, or all if fewer. Their log weight is at least $\rho\epsilon W_p/2$, by averaging after padding the list with zeros. Two rows with the same selection would violate (7) with $\gamma=\rho\epsilon/2$ once the exponent threshold is large enough. This gives a distinct small subset for each of these rows.

The number of subsets of size at most $\lceil\rho t\rceil$ is at most
$$
          \frac{1-\rho}{\rho}\exp(t h(\rho)),\qquad
 h(\rho)=-\rho\log\rho-(1-\rho)\log(1-\rho).
$$
Indeed bound their sum of binomial coefficients by $(1+x)^t x^{-\lceil\rho t\rceil}$ at $x=\rho/(1-\rho)$. Choose $\rho$ so $h(\rho)<\eta$. Each row has $W_p\le 2T/\epsilon$, and $R_p\le W_p+\log 2$. This proves (2). $\square$

## 3. Small exponents and residue classes

**Elementary counting lemma.** Fix $A\ge1$ and $0<\delta<1$. In a band $X\le\log p<(1+\delta/4)X$ with $X>0$, the number of rows with $a_p\le A$ and
$$
                        R_p>(1+\delta)\log p
$$
is at most $C\exp(Ct)$, with $C$ depending only on $A,\delta$.

**Proof.** Put $h=\delta X/(4t)$. Round each $v_r(S_p)\log r$ down to a multiple of $h$. The total remains above $(1+3\delta/4)X$. We can thus retain nonnegative integer numbers of units $j_r$ with
$$
     j_rh\le v_r(S_p)\log r,\qquad
     \sum_{r\in\mathcal R} j_r=J=\lceil (1+\delta/2)X/h\rceil .
$$
There are at most $\binom{J+t-1}{t-1}\le\exp(O_\delta(t))$ vectors, since $J=O_\delta(t)$. For each vector form
$$
              m=\prod_{r\in\mathcal R}
                         r^{\lceil j_rh/\log r\rceil}.
$$
Then $m\mid S_p$ and $\log m\ge Jh>\log p$. For fixed $a_p=a$ we have $p^{a+1}\equiv1\bmod m$. The group of units modulo an odd prime power is cyclic, so there are at most $(a+1)^t$ choices by the Chinese remainder theorem. Each class contains at most one positive integer below $m$. Summing over the vectors and the exponents proves the lemma. $\square$

**Proof of (1).** Apply (2) with half the desired error and $\eta=1$, fixing $A$. For the rows with $a_p\le A$ use the counting lemma with $\delta=\epsilon/2$, reducing $\epsilon$ if needed. Rows failing the strict inequality in that lemma cost at most $\delta L$ in positive excess.

It remains to bound the sizes of the bands needed for the other rows. Here we use (F). For fixed $a\le A$ and growing prime $p$, the frame argument for (6) at scale $\log p$ still applies to $Y=p^{a+1}$ with the full charge $\log p$ retained. It gives
$$
                 \log(S_p/\operatorname{rad} S_p)
                            \le \log p+o(\log p).
$$
This bound is uniform for the finitely many $a$. Since $R_p$ is at most the left side plus $T$, the rows counted by the lemma have $\log p\le C_{A,\delta}T$, absorbing bounded primes as $T\ge\log3$. Cover this range by geometric bands of ratio $1+\delta/4$. On each such band $R_p\ll_A X$ for bands containing primes. Summing the band sizes as a geometric series gives total cost at most $C\exp(Ct)T$. This proves (1). $\square$

## 4. Which exponents can supply a target?

**Proof of Theorem 2.** Write $\sigma(N)/N=U/D$ in lowest terms. For perfect numbers $U=2,D=1$. For harmonic numbers $U\mid\tau(N)$, $D\le U$, so $\log U+\log D=o(L)$ by the elementary divisor bound. Consequently
$$
           \sum_{r\in\mathcal R}
             \left|W_r-\sum_{p\mid N}v_r(S_p)\log r\right|=o(L).
 \tag{8}
$$
The right side stays negligible with any fixed bounded weights on the targets.

By (1) and (3) the rows with $p\in\mathcal R$ or $p=E$ contribute at most $T+\log E+o(L)=o(L)$ in total to the targets. Exclude these rows. For an ordinary prime $p$ and a target $r$ dividing $S_p$, if $p\equiv1\bmod r$, lifting the exponent gives $v_r(S_p)=v_r(a_p+1)$. All such terms together cost at most $\log\tau(N)=o(L)$. Otherwise the multiplicative order of $p$ modulo $r$ is greater than 1 and divides both $r-1$ and the odd integer $a_p+1$. We therefore have
$$
          c_r:=\min(B,\lambda(r))-1\le a_p .
$$
This inequality applies to every remaining contribution, regardless of multiplicity. Put $m_p=\max c_r$ over targets receiving these contributions from $p$, taking zero for no targets. We get
$$
  \sum_{r\in\mathcal R} c_r W_r
      \le \sum_{p\notin\mathcal R,\ p\mid N,\ p\ne E} m_p R_p+o(L)
      \le \sum_{p\notin\mathcal R,\ p\mid N,\ p\ne E} m_p\log p+o(L)
      \le L-\sum_{r\in\mathcal R}W_r+o(L).
$$
The middle inequality uses the positive parts in (1), as $m_p\le B-1$. This proves (5). In fact the last inequality can retain the savings $(a_p-m_p)\log p$ for the displayed rows.

For the final assertion with $t=O(\log(L/T))$ take any fixed exponent cutoff $A$. For sufficiently large indices all $\lambda(r)>A+1$. No ordinary row with exponent at most $A$ contributes except through the negligible length terms just counted. The odd row, when its exponent is at most $A$, has $\log S_E\le A\log E+\log 2=o(L)$. Thus (8) and (4) imply $\sum_{r\in\mathcal R}W_r=o(L)$ by sending $A$ to infinity. $\square$

## 5. What the estimate leaves open

If even one prime power $r^{a_r}$ has log size comparable to $L$ with $a_r\to\infty$, the least odd prime factor of $r-1$ must stay bounded under the hypotheses of Theorem 2. This is a restriction on the **base** $r$, independent of the least prime factor of $a_r+1$ in [Splitting](Splitting.md).

In a different regime, a positive fraction of $L$ may be distributed over far more targets than (3) allows. Applying (1) separately to pieces of such a list can spend the same $\log p$ repeatedly. Neither (5) nor the three-generation estimate rules out that regime. This conditional proof draft has not been peer reviewed or formally verified.
