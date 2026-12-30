# A branching bound with unbounded exponents and a repunit obstruction

**Jacob Sussman** · AI-assisted proof draft for review

Let $N>1$ be odd and write
$$
  L=\log N,\quad a_p=v_p(N),\quad W_p=a_p\log p,\qquad
  \frac{\sigma(N)}N=\frac UD\quad\text{in lowest terms}.
$$
Call a row at a prime divisor $p$ good if $a_p$ is even and
$$
                 S_{a_p}(p)=r_p q,\qquad
         S_a(x)=1+x+\cdots+x^a,\quad 1\le r_p\le R
 \tag{1}
$$
for a prime $q$ and an integer $r_p$. The bound $R$ is fixed. Choose one such target $q$ per good row. For a set $T$ of at most $b$ exceptional primes put
$$
         C_T(N)=\sum_{\substack{p\mid N,\ p\notin T\\p\ \mathrm{not\ good}}}W_p .
$$
All results here are unconditional. There is no assumption of $abc$ or of a uniform height inequality.

## 1. Statements

**Theorem 1.** For each fixed $R$, and $|T|\le1$,
$$
                   \boxed{L\ll_R 1+\log D+C_T(N).}
$$
No exponent bound is imposed anywhere.

**Theorem 2.** Fix $b\ge1,R$. Suppose there is a sequence with $L\to\infty$, $|T|\le b$ and
$$
                     \log D+C_T(N)=o(L).
 \tag{2}
$$
There must be at least two members of $T$ eventually. For a prime $Q\mid N$ let
$$
 m(Q)=\#\{x\mid N:\ x\text{ prime},\ S_{a_x}(x)=Q,\
                a_x+1\text{ prime},\ a_x\ge\log x\}.
$$
Then with $\theta=10^{-7}/(b+1)^2$,
$$
                \max_{Q\mid N,\ Q\ {\rm prime}}
                 \frac{m(Q)}{a_Q^\theta}\longrightarrow\infty .
 \tag{3}
$$
In particular one prime must have unboundedly many repunit representations in distinct prime bases. A stronger conclusion in the case of weight spread over small rows is given in Section 6.

**Theorem 3.** With $H=\log Q$ tending to infinity, the number of pairs of primes $(x,\ell)$ with $\ell$ odd satisfying $Q=S_{\ell-1}(x)$ and $\ell-1\ge\log x$, with no divisibility condition on $x$, is $O(H^{1/2+o(1)})$. The sum of the logarithms of their bases is
$$
                    O\left(H\frac{\log\log H}{\log H}\right).
 \tag{4}
$$


**Consequences.** Consider odd perfect numbers or odd harmonic numbers with divisor count twice an odd number. There is a unique prime with odd exponent. In either family $\log D=o(L)$ because $D=1$ in the first case and $D\le U\mid\tau(N)$ in the second, with $\tau$ the divisor count. Here $\log\tau(N)=o(L)$ follows by using $a+1\le p^{\epsilon a}$ at large primes and allowing a constant at each smaller prime.

Taking just the odd-exponent prime in $T$, Theorem 1 forces a positive fraction of $L$ on the remaining rows whose divisor sums are not a bounded multiple of a prime. A proper prime power with large base counts toward this fraction. Compare [the separate prime-power result](Secondary.md), which imposes different hypotheses.

For any fixed number of exceptions, (3) gives the following unconditional finiteness statement in both families. Outside $T$ require (1) with even exponents and require that the number of inputs with $a_p\ge\log p$ sending to the same target be bounded. There are only finitely many such numbers. In particular one may let every exponent outside $T$ grow up to $a_p<\log p$. One may also allow arbitrarily large exponents if the specified multiplicity bound holds.

These claims concern a restriction of the [Goormaghtigh equation](https://arxiv.org/abs/2410.03677). A uniform bound on the number of prime-length repunit representations of a prime would suffice to omit the multiplicity restriction. We do not assume or prove such a bound.

## 2. Incoming rows with moderate exponents

We first record an elementary collision estimate. For distinct sufficiently large positive integers $x,y$ and even integers
$$
                   2\le a<\log x,\qquad 2\le j<\log y,
$$
one has $S_a(x)\ne S_j(y)$.

Indeed suppose there is equality, put $a=2d$, $j=2e$ and take $e>d$, since equality of exponents would force $x=y$. Thus $x>y$. Put $c_i=\binom{2i}{i}/4^i$ and $P_d(X)=\sum_{i=0}^d c_i X^{d-i}$. For $x\ge16$,
$$
      \frac{c_{d+1}}{2x}
             <\sqrt{S_{2d}(x)}-P_d(x)<\frac{2c_{d+1}}x.
$$
Use the binomial series of $(1-1/x)^{-1/2}$ multiplied by $x^d$. The correction from $(1-x^{-2d-1})^{1/2}$ is at most $2x^{-d-1}$, smaller than $c_{d+1}/(2x)$ by $c_{d+1}\ge 1/(2d+3)$ for $d\ge2$, and by $c_2=3/8$ for $d=1$.

Both polynomials evaluated at the integers have denominator dividing $4^e<y^{\log 2}$. Their difference is $O(1/y)$ so it vanishes for large $y$. Comparing the two remainders gives $x/y<4c_{d+1}/c_{e+1}\le4e/d$ by the recurrence for the $c_i$. But the original equality implies
$$
      x/y>2^{-1/2} y^{(e-d)/d}>2^{-1/2}\exp(2e/d)>4e/d .
$$
Here $S_{2d}(x)<2x^{2d}$, $\log y>2e$ and $e-d\ge1$. This proves the estimate.

Three consequences will be used throughout. We count only good sources outside $T$.

1. For large $q$, at most $R$ inputs with $a_p<\log p$ send to $q$, by the estimate at each $r_p$. Bounded inputs with these exponents give bounded outputs.
2. For each fixed $M$, at most one input with $a_p\le M$ sends to a sufficiently large $q$, by the unconditional part of [Ends, Lemma 4](Ends.md), which also handles different multipliers.
3. The number of inputs of **any** exponent sending to $q$ is at most $\sum_{r=1}^R\omega(rq-1)=o_R(\log q)$ as $q\to\infty$, since each input divides $r_p q-1$. Here $\omega$ counts distinct prime factors and the estimate follows from the factorial lower bound on a product of distinct primes. Thus the total incoming weight, counting just the designated copy of each target $q$ with $a_q\ge\log q$, is $o(L)$. Indeed each such target has weight at least $(\log q)^2$, and any bounded set of targets contributes only bounded designated weight.

## 3. A version of the chain estimate allowing additional inputs

**Lemma 4.** Suppose $L\to\infty$, $\log D=o(L)$ and the primes of $N$ consist of at most $b$ disjoint ordered lists together with additional primes called leaves. At each nonfinal position $x$ the exponent is even and (1) holds with target the next label. Each leaf $z$ also satisfies (1) with target a list label $x$. Suppose
$$
     \sum_{z\ \mathrm{leaf}}\log z=o(L),\qquad
     m_x+\mathbf 1_{\{x\ \mathrm{not\ first}\}}\le a_x ,
 \tag{5}
$$
where $m_x$ counts the leaves at $x$. Suppose also $m_x\le C a_x^\theta$ with $C$ fixed and $\theta$ as in Theorem 2. Then no such sequence exists.

We give the changes to [the proof of the chain estimate](Variable.md), using its notation for grid points and heights. Include all leaves at a label in its abundancy factor. With $I_f(z)=S_f(z)/z^f$, $f=a_z$, $t_z=r_z(z-1)$, one has
$$
            I_f(z)=\frac{z}{z-1}\frac{x}{x+1/t_z}.
 \tag{6}
$$
Extract all constants $z/(z-1)$ into a single rational factor $A$. Its log height is $o(L)$. The new factor at a label $x$ is
$$
           J_x=I_{a_x}(x)\prod_{z\to x}\frac{x}{x+1/t_z},
$$
with product over leaves only. These factors multiply to $\rho/A$ for $\rho=\sigma(N)/N$.

Use the lower height scale
$$
       E=1+\log(2L)+h(\rho)+\sum_{\rm nonfinal}\log r_x+
                          \sum_{\rm leaf}\log(2Rz)=o(L).
$$
Here $h$ is rational log height. The bound follows from $\log U=o(L)$ and $\omega(N)=o(L)$. The log scale interval is $[\log E,\log L]$. Mark its endpoints and, for each list, the scales $\log\log x$ of its first and last labels and $\log((a_x+1)\log x)$ of its last label.

We need a center $t$ far from the marks and a width $w\to\infty$ as in [Variable, Section 1](Variable.md). Each active list must be uniformly dense in the sense there throughout $[t-3w,t+3w]$. On each inactive list, the gap $(u,v)$ containing $t$ in its label scales, clipped at the endpoints of the log scale interval, must satisfy
$$
               u+\theta(v-u)\le t-10w,\qquad v\ge t+10w .
 \tag{7}
$$
The extra term on the left controls the leaves at the last low label.

### Choosing the interval

For each list adjoin the two endpoints to its label scales within the interval. The open intervals between successive distinct points are its gaps. Treat all lists as unresolved initially. Maintain an interval $I$ of length $h\to\infty$ on which every unresolved gap meeting the interior has length at most $B h$, with $B=100(b+1)$. This holds at the start.

If all unresolved gaps meeting the interior of the middle half of $I$ have uniformly bounded lengths, stop and call the unresolved lists active. Otherwise, passing to a subsequence, start at a point in that middle half in an unresolved gap of length $g\to\infty$. While $g<h/8$ and some point within $g/20$ belongs to an unresolved gap of length greater than $2g$, move there and use the new length. The total motion is less than $h/80$ by doubling. The process terminates.

If $g\ge h/8$, take a one-sided interval $J$ of length $h/32$ from the current point into the chosen gap, using the longer side. Otherwise take one of length $g/40$ in the same way. Write $j=|J|$. Then $j\to\infty$ and every unresolved gap meeting the interior of $J$ has length at most $B'j$, with $B'=100(B+1)$. In the first case use the invariant on $I$, in the second use the stopping rule.

For each unresolved list at most three gaps of length at least $j$ meet the interior of $J$. Remove their endpoints and their initial $\theta$-fractions from $J$, measuring the fractions in the original gaps. The total removed length is at most $3b\theta B'j<j/10$. The remaining set has at most $6b+1$ interval components of positive length. Use the middle half of a longest component as the new $I$. Its length is at least $j/B$, with margins at least $j/(2B)$ to the discarded parts and to the ends of $J$.

Declare inactive each unresolved list for which this new interval is inside a gap of length at least $j$. This resolves the chosen list at a minimum and gives margins tending to infinity for both inequalities in (7). All gaps still unresolved meeting the new interior have length less than $j$, restoring the invariant. The procedure takes at most $b$ rounds, allowing subsequences to fix the choices of lists. At the stop take $t$ in the middle half away from its ends and all the finitely many marks by distances tending to infinity. Taking $w\to\infty$ slowly gives (7), distances at least $10w$ to the marks, and the required density on active lists. The adjoined endpoints are too far away to supply this density.

### Inactive factors and prefixes

Set $H=e^t$. On an inactive list use the exact $J_x$ at low labels, with the same possible replacement of the final low **base factor** $I_{a_x}(x)$ by $x/(x-1)$ as in [Variable, Section 2](Variable.md). Keep its leaf corrections in either case. Omit all high $J_x$.

Here are the height details. For a prefix ending just before a label $x$, the total log weight of its list entries is $O(\log x+E)$ by telescoping (1). The leaves there add at most this much plus $O(E)$ because
$$
        W_z\le\log(r_z y)\quad(z\to y),\qquad m_y\le a_y .
$$
For the last low label $x$, $\log x\le e^u$ and $a_x\log x\le e^v+O_R(1)$ using the next label or the endpoint $\log L$. Thus its leaf corrections have combined height bounded by
$$
      O(E+m_x\log x)\ll E+\exp((1-\theta)u+\theta v)
                      =O(E+He^{-10w}).
$$
If the base factor is kept exactly its height is also $O(He^{-10w})$, by the mark at a final power or by replacement before a high successor. Since $E\le He^{-10w}$, the required small-height estimate follows.

All approximation errors remain $O_M(\exp(-MHe^w))$ for each fixed $M>0$. There are $O(L)$ factors, $\log L\le E$ and every omitted normalized correction at a high target is $1+O(1/x)$ with $\log x\ge He^{10w}$. If there are no active lists, the height bound forces equality with the rational approximant. Restoring $A$, each omitted correction means the original leaf factor was replaced by $z/(z-1)$. This and any replacement of a base factor strictly lower the 2-adic valuation. Omission of an entire high base factor cannot increase that valuation. Thus there were no replacements. Every omitted original factor exceeds one, so none could have been omitted either. The prefix and last-label estimates would give $L=o(L)$.

### Active transitions

Use the grid of [Variable, Section 3](Variable.md), taking the product ratio $\rho/A$, and the $J_x$ instead of the original factors in the definitions of the prefix and tail quantities. Their height and approximation estimates follow as above. For a step starting at $X$ of exponent $a$, the extra coordinate is multiplied by
$$
             \frac{X^{a-1-m_X}}{r_X}\prod_{z\to X}(X+1/t_z).
 \tag{8}
$$
The grid lies past the first label. By (5) the multiplier is polynomial of degree $a-1\ge1$. The label still maps by $P(X)=S_a(X)/r_X$.

For the compactness argument record the bounded number of leaves on each active step as well as its bounded exponent. For any fixed number of steps the coefficients $1/t_z$ belong to the field of small rational sequences since their total log height is $O(E)$. The Laurent approximation of [Variable, Section 5](Variable.md) remains valid. The factors $J_x$ have leading term one, and the tail after $u$ ordinary steps starting at $X$ has relative error $O(L X^{-(3/2)^u})$. The factor $L$ is absorbed in $\exp(o(\log X))$. The count, algebraic dependence and bounded-degree returns are unchanged.

In the final slice argument choose at each grid transition a root $\zeta$ of (8) for its first step in the first coordinate. Every such root is in $[-1/2,0]$, and for even $a$ we have
$$
                0<S_a(\zeta)\le1<S_a(s)\qquad(s>0).
$$
Pull back the slice at this root to the initial time. Roots from different times have disjoint preimages because all subsequent images are positive. At a common final time their images are distinct, since the image from the earlier root is positive when the later root is used, and becomes strictly larger on the next step. All subsequent maps preserve that strict inequality. This gives the same unbounded number of linear factors in a bounded-degree polynomial as in [Variable, Section 6](Variable.md), proving Lemma 4.

## 4. Rows of positive limiting weight

We now assume (2). We may first delete the bad rows outside $T$, removing their exact prime powers as a unitary divisor $w$ of log size $o(L)$. For $n=N/w$ we have $D(n)\mid D(N)\sigma(w)$ and $\sigma(w)\le w^2$. Renaming $n$ as $N$ preserves (2), and every representation among retained rows is still present in the original number. All nonexceptional rows now satisfy (1). We have $\log U=o(L)$ as well.

An arrow $p\to q$ in (1) sends weight $\log q$. At rows in $T$ count all prime factors of $S_{a_p}(p)$ with their multiplicities, weighted by log prime. Keep only transfers to primes dividing $N$. These transfers balance the row and column weights $W_p$ up to a total absolute error $o(L)$ on each side. Indeed the row surpluses before any omissions sum to $\log(\sigma(N)/N)=o(L)$, external transfers cost at most $\log U$, and the designated arrows omit cofactors of total logarithm at most $\omega(N)\log R=o(L)$. Before omissions the total column deficit and surplus over primes of $N$ are at most $\log D$ and $\log U$. Thus every cut has incoming and outgoing weights agreeing up to $o(L)$, uniformly over the cut.

Order the primes by decreasing $W_p$, passing to a subsequence on which the normalized weights at each fixed position tend to limits $w_i$, padding with zeros. Put
$$
                     \lambda=\sum_i w_i\le1.
$$
Call a position with $w_i>0$ a positive position. At each such position fix the exceptional status by subsequences and either keep its exponent constant or let it tend to infinity. Call the former regular and the latter singular. A regular position has $\log p\asymp L$ and a singular one has $\log p=o(L)$. Take all fixed-position transfer limits simultaneously by diagonal extraction.

Every nonexceptional positive position has its chosen target at a regular positive position, since the log of the target is $W_p+O_R(1)$ and no external prime has comparable log size. The target index is bounded and can be fixed by extraction. A regular position has at most one regular nonexceptional predecessor by Section 2, and the number of nonexceptional positive predecessors is at most its exponent. Indeed a single excess copy would cost a positive fraction of $L$ in $\log U$. A regular nonexceptional input sends to a label whose limiting normalized logarithm is at least twice its own. Hence every such forward path reaches a member of $T$ after finitely many steps.

Consequently the regular positions form at most $b$ lists ending at exceptional regular positions, possibly infinite in the reverse direction. Singular nonexceptional positions are leaves on these lists. Singular exceptional positions are singleton lists. All these statements describe the limiting positions and every fixed finite part holds for sufficiently late members of the subsequence.

## 5. If the positive positions exhaust the weight

First suppose $\lambda=1$. Assume contrary to (3) that $m(Q)\le B_0 a_Q^\theta$ at all targets along a subsequence.

For an input of exponent $a\to\infty$ satisfying (1), the length $a+1$ is eventually prime. Indeed a composite length has a proper divisor $d$ between $\sqrt{a+1}$ and $(a+1)/2$, and factoring the geometric sum at $d$ gives two factors tending to infinity. That is impossible in $r_p q$ with $r_p\le R$. For prime length $\ell>R$, no prime divisor $s\le R$ of the output is possible. It would require either $s=\ell$ or order $\ell$ modulo $s$. Thus $r_p=1$ eventually.

At a fixed regular position of exponent $a$, its singular leaves therefore have eventual multiplicity at most $B_0 a^\theta+R$. Those with $a_z\ge\log z$ are counted in $m(Q)$ and the others are covered by Section 2. Select increasing finite sets of positive positions exhausting them, closed under taking the designated successor of every nonexceptional position included. Such sets exist by finite forward paths. Take a diagonal subsequence on which these finite sets have total weight $(1-o(1))L$, all their fixed arrow and capacity conditions hold, and their leaf log labels sum to $o(L)$. This is possible since each finite set has limiting weight given by its finite sum and all its leaves are singular. Delete the complementary unitary divisor at cost $o(L)$ as in Section 4. Lemma 4 gives a contradiction.

For Theorem 1 we also need to exclude $\lambda=1$ when $|T|\le1$ **without** assuming a multiplicity bound. A singular nonexceptional leaf at a positive position cannot receive positive limiting transfer from another nonexceptional positive position. All such transfers go to regular positions. Since $\lambda=1$, tails past sufficiently many positive positions have arbitrarily small total weight in the limit. Thus this leaf must receive positive limiting transfer from the unique exceptional endpoint $P$ of its path. In particular $P$ is regular.

Let the leaf be $z$, its exponent $f\to\infty$ and its multiplier $r$. The path gives $P=F(S_f(z)/r)$ for a fixed composition $F$ of the subsequent maps $S_a(X)/r'$ with even exponents, allowing the identity. All multipliers on a fixed path can be fixed by extraction. Put $g=a_P$ and take $B(X)=cS_g(F(X/r))$ with a fixed positive integer $c$ clearing all coefficient denominators. The congruence
$$
           (1-z)S_f(z)\equiv1\bmod z^f
$$
implies that $z^{\min(f,v_z(S_g(P)))}$ divides the integer
$$
                      (1-z)^{\deg B} B(1/(1-z)).
$$
This integer is nonzero. The initial input $1/(r(1-z))$ lies strictly between $-1$ and 0, and every subsequent even geometric sum is positive there and on positive inputs. The final sum is positive also if $F$ is the identity. Its cleared value has absolute size $O_B(z^{\deg B})$. The log transfer up to the leaf's capacity is $O_B(\log z)=o(L)$. Excess beyond capacity costs at most $\log U=o(L)$. This is the required contradiction.

Thus when $|T|\le1$ there are no singular nonexceptional leaves in the positive positions if $\lambda=1$. Selecting finite sets as before, now without leaves, contradicts Lemma 4.

## 6. When some weight is spread over small rows

We treat $\lambda<1$. There exist sets $P_N$ consisting of increasing finite initial segments of the positive positions, with complements $V_N$, such that
$$
   \sum_{p\in V_N}W_p=(1-\lambda+o(1))L,\qquad
   \max_{p\in V_N}W_p=o(L).
$$
If there are finitely many positive positions take them all. Otherwise choose the segments growing slowly by convergence of the fixed initial sums and $w_i\to0$. The exceptional weight in $V_N$ is $o(L)$ because there are at most $b$ exceptions.

We show that the incoming transfer to $V_N$ from $P_N$ cannot be $o(L)$ even along a subsequence. Otherwise all but $o(L)$ of the demand in $V_N$ is supplied by its own nonexceptional rows. Fix $M$ and divide those rows into three classes
$$
     A:\ a_p\le M,\qquad
     B:\ M<a_p<\log p,\qquad
     H:\ a_p>M,\quad a_p\ge\log p .
$$
Use $W(A),W(B),W(H)$ for their total weights. The third observation of Section 2 implies $W(H)=o(L)$. Into $B$, inputs from $A$ or $B$ supply at most $R$ copies per target apart from bounded labels for fixed $M$, since the finitely many small inputs in $A$ give bounded outputs. Hence
$$
                W(B)\le (R/M)W(B)+o(L).
$$
Choose $M>R$. Then $W(B)=o(L)$ as well. Inputs from $A$ supply at most one copy into each sufficiently large target in $A$. The demand there is at least two copies per target, giving $W(A)\le W(A)/2+o(L)$. This contradicts the weight of $V_N$.

By cut balance, a positive proportion of $L$ must therefore go from $V_N$ to $P_N$. This transfer reaches some fixed positive position with weight $\gg L$ after passage to a subsequence. Indeed the tail weight inside $P_N$ beyond any fixed initial segment tends to $\lambda$ minus that segment's limiting sum, and all column excess is $o(L)$. Denote the chosen target by $Q$. It is singular, since no row of $V_N$ can supply even one copy to a fixed regular position. The exceptional sources in $V_N$ cost $o(L)$ in total. Thus $\gg a_Q$ different nonexceptional sources send designated copies to $Q$.

We have $Q\to\infty$ by Section 2, since bounded targets have bounded numbers of inputs. At most $R$ sources have $a_x<\log x$. For all the others the exponents tend uniformly to infinity, since $a_x\ge\log x$ and bounded exponents would then give bounded outputs. By the factorization argument in Section 5 they have prime length and $S_{a_x}(x)=Q$. This gives the stronger conclusion
$$
     m(Q)\gg a_Q,\qquad a_Q\to\infty,\qquad a_Q\log Q\asymp L .
 \tag{9}
$$
In particular (3) follows in this case.

Finally, the sources just obtained have aggregate demand $\gg L$ and receive $o(L)$ from nonexceptional sources by Section 2. They must receive a positive proportion from exceptional sources. Each $x$ divides $Q-1$. We check that the exceptional endpoint $P$ of the path beginning at $Q$ cannot supply this much.

* If $P=Q$, any such $x$ hit by $S_{a_Q}(Q)$ divides $a_Q+1$. There are $o(a_Q)$ such primes.
* Otherwise $P$ is regular and $P=F(S_{a_Q}(Q)/r)$ with fixed intervening composition as in Section 5. A returning $x$ divides a fixed nonzero integer polynomial evaluated at $a_Q+1$. Indeed clear fixed denominators in $S_{a_P}(F(X/r))$ and substitute $S_{a_Q}(Q)\equiv a_Q+1\bmod x$. The evaluation is nonzero by positivity and has logarithm $O(\log(a_Q+1))$. Again there are $o(a_Q)$ possible primes.

Each hit can fill demand at most $\log Q$ since $x^{a_x}<Q$. Excesses cost at most $\log U=o(L)$. Thus another member of $T$ is necessary, excluding $|T|\le1$. Together with Section 5 this proves Theorem 2. Failure of Theorem 1 would give a sequence as in (2) by unboundedness of the ratio of the two sides, so Theorem 1 follows too.

## 7. Counting the repunit representations

Write $H=\log Q$ and consider $Q=1+x+\cdots+x^{\ell-1}$ with $x,\ell$ primes, $\ell$ odd and $\ell-1\ge\log x$. Each length gives at most one input. We have
$$
             (\ell-1)\log x=H+O(1),\qquad
                    \sqrt{H-O(1)}\le\ell\ll H .
$$
Each length satisfies $\ell\mid Q-1$. Indeed $Q$ is prime with $Q>x$ and $Q>\ell$, so $x\not\equiv1\bmod\ell$, and Fermat's theorem gives the assertion.

Take any represented length $j$, with base $y$. For every other represented length $\ell\ne y$,
$$
                   y^{j-1}\equiv1\bmod\ell
$$
by $(y-1)Q=y^j-1$ and $Q\equiv1\bmod\ell$. Thus the order $d$ of $y$ modulo $\ell$ divides $j-1$. For lengths $\ell\le B$, each fixed $d$ gives at most
$$
        \min\left(\frac{d\log y}{\log 2},\frac{B}{d}\right)
$$
possibilities by divisibility of $y^d-1$ and $\ell\equiv1\bmod d$. With $j$ the largest represented length and $B=j$, this gives at most $2+O(\tau(j-1)\sqrt H)$ representations, proving the count by the elementary divisor bound.

For the log sum, split the lengths into dyadic intervals $[M,2M)$ containing $k>0$ of them. Choose a represented $j$ there minimizing $\tau(j-1)$. Then $\tau(j-1)\ll M\log M/k$ by summing divisors over the interval. In the preceding minimum use $\log M$ in place of $\log 2$, and take $B=2M$. This yields
$$
     k\le 2+O\left(\frac{M\log M}{k}\sqrt{\frac{H}{\log M}}\right),
      \qquad
     \frac{k}{M}\ll\left(\frac{\sqrt H\sqrt{\log M}}{M}\right)^{1/2}.
$$
Also $k/M\ll1/\log M$ by the elementary prime counting bound. The first $O(\log\log H)$ intervals, up to $M=\sqrt H(\log H)^3$, contribute $O(\log\log H/\log H)$ to the sum of $k/M$. The remaining intervals contribute $O((\log H)^{-5/4})$ by the geometric bound. Multiplying by $O(H)$ proves (4).

## 8. How large an exceptional prime must be

**Corollary 5.** For each $\epsilon>0$,
$$
       L\ll_{\epsilon,b,R}
       \left(1+\log D+C_T(N)+\sum_{p\in T}\log p\right)^{3/2+\epsilon}.
 \tag{10}
$$
If every row outside $T$ is good and $N$ tends to infinity in either family of Section 1, some exceptional prime satisfies
$$
                  \log p\ge L^{2/3-o(1)} .
$$

First delete the bad rows outside $T$ as in Section 4. Their log size is $C_T(N)$ and they increase the log denominator by at most $2C_T(N)$. So for (10) it suffices to treat $C_T(N)=0$. Put
$$
         S=\sum_{p\mid N}\log p,\qquad H_q=\log q.
$$
For each large target $q$, the sum of the log labels of inputs in (1) outside $T$ is at most $(1/2+o(1))H_q$. Indeed the inputs with $a_x\ge\log x$ have prime length and multiplier one for large $q$ by Section 5 and contribute $o(H_q)$ by (4). Of the remaining at most $R$ inputs, for each fixed $M$ at most one has exponent at most $M$ for large $q$. This gives the claimed estimate by taking $M$ large after bounding the other contributions by $R(H_q+\log R)/M$.

All external target primes together have log sum at most $\log U$. Each bounded target has only boundedly many possible inputs. Summing the preceding estimate with coefficient $3/4$ for sufficiently large targets gives
$$
                   S\ll_R 1+\log U+\sum_{p\in T}\log p .
 \tag{11}
$$
The number of incoming rows at $q$ is $O_R(H_q^{1/2+o(1)})$ as $H_q\to\infty$ by Theorem 3 and Section 2. Each contributes $W_x\le H_q+\log R$. Thus with $V=1+S+\log U$ the nonexceptional log weight is $O_{\epsilon,R}(V^{3/2+\epsilon})$ by summing over targets. Apply [Variable, Theorem 1](Variable.md) to the product of the exceptional powers with singleton lists. Its log denominator is at most $\log D$ plus twice the nonexceptional log weight. Consequently
$$
                          L\ll_{\epsilon,b,R} V^{3/2+\epsilon}.
 \tag{12}
$$

Now $\log U=\log D+O(\log(2+S))$ by $\sigma(N)/N\le\prod_{p\mid N}p/(p-1)$ and summation over distinct integers. This absorbs the last error in (11) and proves (10).

For harmonic $N$ with $C_T(N)=0$, one has the stronger $\log U=o(V)$. Indeed the sum of $\log(a_x+1)$ over inputs to a large $q$ is $O_R(H_q^{1/2+o(1)}\log(2+H_q))=o(H_q)$. The bounded targets contribute $O(1)$ at a fixed cutoff. The exceptions contribute $O_b(\log(2+L))=o(V)$ by (12). Hence $\log U\le\log\tau(N)=o(V)$. For perfect $N$ this follows directly from $U=2$. Equations (11) and (12) now give the asserted growth of an exceptional prime.

## 9. What remains open

A bound on the number of exceptions remains a substantive hypothesis. The estimates permit an unbounded collection of outputs that split into several substantial factors. Even for boundedly many exceptions, (4) controls the size of the inputs of a repeated repunit, while (3) concerns their number. The former does not contradict the latter. These results therefore give neither the restricted Ore conjecture nor a proof of nonexistence of odd perfect numbers.

The argument depends on [Ends, Lemma 4](Ends.md) in its unconditional fixed-exponent case and on the compactness and degree arguments of [Variable](Variable.md). For background on repunits see J. Grantham, [*No new Goormaghtigh primes up to ten to the power 700*](https://arxiv.org/abs/2410.03677). This is a research draft. It has not been formally verified or peer reviewed, and no claim of priority is intended.
