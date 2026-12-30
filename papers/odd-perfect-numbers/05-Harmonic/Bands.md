# Branching when an odd perfect number has few prime divisors

**Jacob Sussman** · AI-assisted proof draft for review

For an odd integer $N\ge3$ write $K=\omega(N)$, $L=\log N$, $a_p=v_p(N)$ and
$$
          S_a(x)=1+x+\cdots+x^a,\qquad
          \rho=\frac{\sigma(N)}N=\frac{U}{D}
$$
in lowest terms. Call an output branching if it has at least two distinct prime factors.

**Theorem 1.** Fix $A\ge2$ and $R\ge1$. Count a prime $p\mid N$ once in $b$ if any of the following holds.

* $a_p$ is odd.
* $a_p>A$.
* $S_{a_p}(p)$ is branching and cannot be written $c q$ with $1\le c\le R$ integral and $q$ prime.

For each $\epsilon>0$ there is a constant $C_{\epsilon,A,R}$ such that
$$
 \boxed{\displaystyle
       \log N \le (1+\log D)
                  \exp\big(\epsilon\,\omega(N)+C_{\epsilon,A,R}(1+b)\big).}
 \tag{1}
$$
The constant is not effective. The theorem is unconditional.

**Corollary 2.** For every fixed $A,R,C$, in sufficiently large odd perfect numbers with
$$
                    \omega(N)\le C\log\log N
$$
a positive fraction of the ordinary prime divisors either have exponent greater than $A$ or have branching output with no cofactor at most $R$ as above. The same conclusion holds for odd harmonic numbers with $\tau(N)\equiv2\bmod4$ under the same bound on $\omega(N)$.

Indeed in each family there is only one odd exponent. In the perfect case $D=1$. In the harmonic case $U\mid\tau(N)$, so $\log D\le K\log(1+L/\log3)=O_C((\log L)^2)$. Take logarithms in (1) with $\epsilon=1/(4C)$ to obtain $b\gg_{A,R,C}\log L$ for large $L$. This gives the assertion after subtracting one. In particular, with bounded ordinary exponents, sublinear branching count along a sequence in either family forces
$$
                     \log\log N=o(\omega(N)).
$$

The classical upper bound $N<2^{4^{\omega(N)}}$ of [Nielsen](https://mathdept.byu.edu/~pace/upper_bound_web.pdf) is a useful comparison for odd perfect numbers. Here the coefficient of $\omega(N)$ in the upper bound for $\log\log N$ can be made arbitrarily small if $b=o(\omega(N))$. The coefficient need not improve the classical one when $b$ is a positive fraction of $\omega(N)$.

## 1. A local observation

Use the scales
$$
       t_p=\log\log p,\qquad u_p=\log((a_p+1)\log p),\qquad
       T=\log L,\qquad T_0=\log\log(3U).
$$
Define
$$
 F(t)=\sum_{p\mid N}
       \left(e^{-|t-t_p|/2}+e^{-|t-u_p|/2}\right).
 \tag{2}
$$
Its integral over $\mathbb R$ is $8K$. The first term tracks the bases, the second the scales at which replacing $S_a(p)/p^a$ by $p/(p-1)$ becomes inaccurate.

By [Lemma 4 of the bounded branching argument](Ends.md), using only the unconditional fixed-exponent case, one can draw paths as follows. Declare the $b$ counted primes to be ends, as well as a bounded number of additional primes. At each remaining prime $p$ choose $q$ with $S_{a_p}(p)=c_p q$, $1\le c_p\le R$. The additional ends remove proper-power exceptions to this description, collisions at the same $q$, and labels $p\le\max(3,R^2)$. If $q$ is outside the support of $N$, make $p$ an end too. These last ends have $q\mid U$ and $p<q$, so their scales and those of all their predecessors are at most $T_0$.

Draw all the remaining arrows $p\to q$. They partition the vertices into paths with every step satisfying
$$
        p^{3/2}\le q\le p^{A+1},\qquad
        \log(3/2)\le t_q-t_p\le \log(A+1).
 \tag{3}
$$
Here the indegree and outdegree are at most one and the labels increase. There are at most $b+O_{A,R}(1)$ paths ending at the initially declared ends, regardless of how many paths end because their next prime is absent.

Mark the following points of the real line.

* Mark $T_0$.
* For each path ending at an initially declared end, mark the scale $t_p$ of its first and its last vertex, and $u_p$ at its last vertex.

There are at most $3b+O_{A,R}(1)$ marks. For a path ending because the next prime is absent, all vertices satisfy $u_p\le T_0+\log(A+1)$ since their exponents are bounded.

**Lemma 3.** Fix $M>0$. Every $t\in[T_0,T]$ with $F(t)\le M$ lies within a bounded distance of a mark. The distance bound depends only on $M,A,R$.

The proof will use [Sections 3–6 of the transcendence argument](Chains.md). A long interval without marks and with bounded $F$ at its center gives a bounded number of paths running all the way through the interval. Their approximate abundancy product obeys the same polynomial recurrences as in that argument. Labels far below the interval can be included in a rational factor of controlled height, and those far above it can be ignored to very high accuracy.

## 2. A hypothetical interval without marks

Otherwise take a sequence with centers $t\in[T_0,T]$, $F(t)\le M$ and distances to every mark tending to infinity. Write the shortest distance as $10w$ and put $H=e^t$. Thus $w\to\infty$, $t\to\infty$, $H\le L$, and the logarithmic height of $\rho$ is at most $\log U\le H e^{-10w}$.

Consider all paths with a vertex in $[t-6w,t+6w]$ in the $t_p$ scale. Call them active. Each must start below $t-10w$ or at that point, and finish at or above $t+10w$. Indeed paths stopping for an absent prime lie entirely below, and all other starts and ends are marked. Each active path therefore has a label within $\log(A+1)$ of $t$ by (3). By (2) the number of active paths is bounded in terms of $M,A$. Pass to a subsequence on which it is fixed, say $m$.

Every vertex on all the other paths lies below $t-6w$ or above $t+6w$. Among the lower vertices, $u_p$ is either below $t-5w$ or above $t+5w$ for all sufficiently late terms. This follows from $u_p-t_p\le\log(A+1)$ outside the initially declared ends, and from the marks at those ends.

Form a rational number $B$ from the lower vertices on these other paths. Include $S_{a_p}(p)/p^{a_p}$ if $u_p<t-5w$ and include $p/(p-1)$ if $u_p>t+5w$. Let $J$ be the exact product of the abundancies on all the other paths. Then
$$
        h(B)=O_M(H e^{-5w/2}),\qquad
        J/B=1+O_{M,B_1}(\exp(-B_1 H e^w))
                          \quad\text{for every fixed } B_1>0.
 \tag{4}
$$
Here $h$ is the log of the larger absolute reduced numerator or denominator.

For the height, an exact factor costs at most $e^{u_p}$ and a replacement costs $e^{t_p}$. For either scale $v\le t-5w$ we have $e^v\le H e^{-5w/2} e^{-|v-t|/2}$. Sum using (2). A replaced factor incurs log error $|\log(1-p^{-a_p-1})|\le2\exp(-e^{u_p})$, and a discarded upper label costs at most $2\exp(-e^{t_p})$. For either relevant scale $v\ge t+5w$,
$$
 \exp(-e^v)\le e^{-|v-t|/2}
       \sup_{s\ge5w}\exp(s/2-H e^s)
       = e^{-|v-t|/2}\exp(5w/2-H e^{5w}).
$$
This proves (4) even if there are very many faraway primes.

If $m=0$ we have $J=\rho$. Then (4) forces $B=\rho$, since distinct rationals of the indicated heights differ by at least $\exp(-h(B)-h(\rho))$. No replacement is possible in this equality. The 2-adic valuation of every actual factor is nonnegative, whereas replacing it by $p/(p-1)$ makes that valuation negative. If there are no replacements, no upper labels may be omitted either, since each has abundancy greater than one. But then
$$
                L\le\sum_{u_p<t-5w} e^{u_p}\le M H e^{-5w/2},
$$
contrary to $H\le L$. This proves $m\ge1$.

## 3. Transitions inside the interval

For $t'\in[t-w,t+w]$ put $H'=e^{t'}$. Use a grid starting at $t-w$ with spacing $\log(A+1)+1$. In each active path take the first label $X_i$ with scale at least $t'$. Then
$$
                  H'\le\log X_i\le (A+1)H'.
$$
Let $D_i$ here denote $X_i$ divided by the product of the abundancies **strictly before** $X_i$ on its path, and let $Z_i$ denote $X_i$ times the product from that label to the end, including both. Put
$$
                       Y=\frac{\rho}{B}\prod_i D_i.
$$
Then $Y$ is rational and $\prod_i Z_i=(\rho/J)\prod_i D_i$. Thus
$$
          Y=\left(\prod_i Z_i\right)
                 \big(1+O_{B_1}(\exp(-B_1 H'))\big)
 \tag{5}
$$
for every fixed $B_1>0$, uniformly on the grid (with $M,A,R$ fixed). Moreover $h(Y)=O(H')$. In fact $h(\rho)+h(B)=o(H')$ by (4), and the logs of labels before $X_i$ on a path have geometric sum $O(\log X_i)$ by (3). Each preceding factor has height at most $(A+1)\log p$.

The number of grid points tends to infinity. Each transition takes a positive bounded number of steps on every path and sends
$$
              (X,Y)\longmapsto(P_1(X_1),\ldots,P_m(X_m),G(X)Y).
$$
The $P_i$ compose maps $S_a(x)/c$ with $2\le a\le A$, $1\le c\le R$. The multiplier is the polynomial obtained by multiplying $x^{a-1}/c$ over the steps at their successive inputs. This follows directly from the definition of $D_i$ and the fact that $\rho/B$ is constant on the grid. It vanishes at any coordinate zero. The maps range over a fixed finite set.

For clarity, the use of the transcendence proof on finite lists requires only the following features.

1. By [Section 4 of that proof](Chains.md), closing the sets of states with arbitrarily many transitions remaining gives an irreducible component returning dominantly to itself under a nonempty composition, and a generic sequence on it. Its projection $V$ to the labels, taking the closure, is preserved by a finite dominant coordinatewise map $P$. All label coordinates are nonconstant.
2. For each fixed number of future steps, pass to a subsequence where those steps are fixed. The Laurent approximation of Section 5 there holds unchanged for (5). Indeed the omitted part after $h$ steps on a path contributes relative error $O(X_i^{-(3/2)^h})$ by (3) and the upper bound $p/(p-1)$, even if the last exponent is arbitrarily large. The selected states have arbitrarily many future steps. Therefore the monomials $X_I^\gamma Y^j$ for $0\le\gamma_l,j\le n$ on $\dim V$ independent coordinates admit approximants to error $\exp(-B_2 nH')$ up to a constant depending on $n,B_2$, with Laurent exponents $O_{B_2}(n)$ for every fixed $B_2$. The approximants span only $O_{B_2,V}(n^{\dim V})$ dimensions on $V$. Cancelling them and using $h(Y)=O(H')$ forces an exact polynomial relation, as in that proof. In this rational case a denominator bound alone suffices.
3. The constant term $f$ of the minimal monic polynomial of $Y$ on the returning component satisfies $f(P(X))=G(X)^d f(X)$ for a positive integer $d$, with $G$ now the multiplier of the return. This is impossible by [Section 6](Chains.md). The first coordinate of $P$ has infinitely many forward and backward images of zero, and $G$ vanishes at the intervening zero while the rational function can be finite and nonzero on both outside fibres.

This contradiction proves Lemma 3. The reduction uses the proof for finite lists of states and does not require extending any prime path to an actual infinite sequence.

## 4. Integration

By (2) the length of the set $F(t)>M$ is at most $8K/M$. Lemma 3 covers the rest of $[T_0,T]$ by intervals of bounded length about the marks. Thus, also when $T<T_0$,
$$
             T\le T_0+8K/M+O_{M,A,R}(1+b).
 \tag{6}
$$
To replace $U$ by $D$, use
$$
        U\le D(1+L),\qquad \log(1+L)\le T+\log 2
$$
by the harmonic sum over all integers up to $N$ and $L>1$. Take $M=8$ in (6) and use $b\le K$. Then
$$
            T\le O(K+1)+\log(1+\log D)+\log(1+T)
$$
up to an absolute additive constant, since $\log(1+L)\le T+\log 2$ and $T>0$. Using $\log(1+T)\le T/2+O(1)$ first gives $T=O(K+1+\log(1+\log D))$. Substituting this into $\log(3U)\le\log 3+\log D+\log(1+L)$ gives
$$
         T_0\le\log(1+\log D)+O_{A,R}(1)+\log(1+K).
$$
Finally take $M=16/\epsilon$ and absorb $\log(1+K)\le\epsilon K/2+O_\epsilon(1)$ to prove (1).

## 5. Scope

The argument applies the algebraic return in [Transcendence of products along chains of geometric sums](Chains.md) on intervals where neither the number of paths nor the transition degrees grow. It uses the fixed-degree prime-output facts in [Odd perfect numbers with a bounded number of branching primes](Ends.md). No conjectural height estimate is used. The constants from the return argument are qualitative. The result does not preclude candidates with many branches or many prime factors, and it does not settle nonexistence or the restricted Ore conjecture. This is an AI-assisted proof draft for review without formal verification or a priority claim.
