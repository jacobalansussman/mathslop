# Common paths and finiteness for a bounded number of graph weights

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be an odd perfect number, $E$ its prime of odd exponent and $Y,P$ its smallest and largest prime divisors. At each $p\mid N$ let $a_p=v_p(N)$, $n_p=a_p+1$ and $S_a(p)=1+p+\cdots+p^a$. The primes other than $E$ are ordinary. Use the primitive positive integer [weights](Weights.md) given by

$$
      M_{pq}=v_q(S_{a_p}(p)),\qquad
      \sum_{q\mid N} M_{pq}w_q=a_pw_p .
$$

Write $T(N)=|\{w_p:p\mid N\}|$. A bound on this number allows the values themselves and their ratios to vary.

**Theorem 1.** For each fixed integer $t$, only finitely many odd perfect numbers satisfy all three conditions

* $Y>1000$,
* every ordinary length $n_p$ has all its prime factors in $\{3,7\}$,
* $T(N)\le t$.

There is no restriction on the Euler exponent. In particular, if every ordinary exponent is 2 or 6, then $T(N)$ tends to infinity along any sequence with $P\to\infty$. In this last assertion $Y>1000$ follows from [the finite exclusion of small primes](Lengths37.md).

A stronger statement is proved in Section 5. For any fixed number of intervals of the form $[b,Lb]$ with fixed $L$, only finitely many candidates can have their ordinary weights covered by those intervals. The witnesses to failure of such a cover can be found among primes bounded in terms of the number of intervals and $L$. Section 6 gives an explicit size bound under a restriction on the prime factors of the Euler length.

The earlier [bounded-ratio estimate](Powers.md) gives $\log P<7501\max w_p/\min w_p$ under the first two conditions. It also gives a small prime supplied by the Euler row. We use that prime to bound $E$. To pass from bounded $E$ to finiteness we compare **different numbers with the same Euler prime**. An intersection of their ordinary supports forces a common directed path, even when the exponents at its vertices differ. This is the part that deals with a possibly unbounded Euler exponent.

## 1. The common path lemma

There is a useful version with an arbitrary pair of odd primes.

**Lemma 2.** Let $r,s$ be distinct odd primes. Suppose two odd perfect numbers $N,N'$ have the same Euler prime $E$, neither has a prime factor in $\{r,s\}$, and all ordinary lengths in both have prime factors only in $\{r,s\}$. If an ordinary prime $p$ occurs in both and is 1 modulo $r$ or $s$, there is a directed path from $p$ to $E$ every arrow of which occurs in **both** graphs. The same assertion holds for any finite collection with the same hypotheses.

**Proof.** Call a prime eligible if it is 1 modulo $r$ or $s$. Every ordinary output prime $q$ is eligible. Indeed the order of the input modulo $q$ divides its length. Order one would force $q$ to divide the length, which is impossible. Any prime factor of the order divides $q-1$.

At an eligible ordinary prime $q\equiv1\bmod r$, its length cannot be divisible by $r$, since this would put $r$ in the output. Thus its length must be a power of $s$. The symmetric conclusion holds for $q\equiv1\bmod s$. A prime in both classes cannot be ordinary. In particular the lengths at any common eligible ordinary prime are ordered by divisibility.

At each such $q$ let $b_q$ be the **minimum exponent** in the collection. Since $b_q+1$ divides each length there, $S_{b_q}(q)$ divides every actual output at $q$. Draw arrows from $q$ to all primes of this smaller output. They are either common eligible ordinary primes or $E$.

If $E$ is unreachable from $p$, let $C$ be the finite set reachable from $p$, including $p$ itself. Put $G=\prod_{q\in C}q^{b_q}$. Its divisor sum is odd and supported on $C$. It divides $\sigma(N_i)=2N_i$ for each member $N_i$ of the collection, by multiplying the row divisibilities. Hence at each $q\in C$ its exponent is at most $\min_i v_q(N_i)=b_q$. We have $\sigma(G)\mid G$, impossible for $G>1$. This proves the lemma. $\square$

**Corollary 3.** In the same family, fix $E$ and an eligible ordinary prime $p$. If any member contains $p$, one directed path from $p$ to $E$ works simultaneously for every member containing $p$.

Indeed choose a simple path in each finite intersection as above. Restrict the candidates to the finitely many simple paths in one reference member. The finite intersection property on this finite set gives the assertion.

## 2. From a path to bounds on weights

We recall three facts from [Integer weights in the prime divisor graph, Section 1](Weights.md). The graph is strongly connected. The maximum of $\log p/w_p$ is at $E$. For $x\to y$ the cut identity gives
$$
           \left|\log y-\frac{w_y}{w_x}\log x\right|<\log2. \tag{1}
$$

For clarity, the column sums of $M$ are $a_q$. The flow $M_{pq}w_q$ has both margins $a_pw_p$. The weighted increment of $\log p/w_p$ in a row is $g_p-[p=E]\log2$, where $g_p=\log(S_{a_p}(p)/p^{a_p})>0$ and $\sum g_p=\log2$. Summing below a level of $\log p/w_p$ cancels internal contributions. An arrow crossing the level contributes its flow times the absolute distance of the target from the level. Taking the level at the source, by a one-sided limit, gives (1).

**Lemma 4.** In the family of Lemma 2 with $E$ fixed, for every fixed prime $p$ there is a finite constant $C(E,p)$ such that

$$
       \frac{\log p}{\log E}\ \le\ \frac{w_p}{w_E}
                    \ \le\ C(E,p)
$$

whenever $p\mid N$. This needs no bound on $T(N)$.

**Proof.** The lower bound is the maximum principle. The upper bound is immediate for $E$. If $p$ is ineligible, all its copies must come from $E$, and (1) gives $w_p/w_E<\log(2p)/\log E$. For an eligible ordinary $p$ use the fixed path of Corollary 3. On each arrow $x\to y$ we have $w_x/w_y<\log x/\log(y/2)$ by (1). Multiplying these fixed bounds proves the result. $\square$

## 3. Uniform control of the primes at infinity

We give details for lengths supported on 3 and 7. In fact this section requires only that each ordinary length be divisible by at least one of them. Put $Z=\log X$. Uniformly in $N$,

$$
       \sum_{p\mid N,\ p>X}\frac1p=O(Z^{-0.996})\qquad(X\to\infty). \tag{2}
$$

Assign type $j=3$ when $3\mid n_p$ and type 7 otherwise. For primes $\ell$ coprime to 42 take $\nu(\ell)=1+(j-1)[\ell\equiv1\bmod j]$. The exclusions are zero and residues of order $j$. Omit **every** prime of $N$ from the sieve. At a retained prime the order residues are impossible, since they would put $\ell$ in $S_{a_p}(p)$.

Write $f(\ell)=\nu(\ell)/(\ell-\nu(\ell))$ with multiplicative extension on squarefree indices supported on these primes. Let $F_j(u)=\sum_{k\le e^u}f(k)$ including 1 before omissions, and $F_j^*$ after omissions. Splitting indices into omitted and retained factors gives

$$
     F_j(u)\le F_j^*(u)\prod_{\ell\mid N,\ (\ell,42)=1}(1+f(\ell))
            \le F_j^*(u)\exp\left(20\sum_{\ell\mid N}1/\ell\right).
$$

Here $f(\ell)\le20/\ell$, immediate for $\ell=5$ and from $\ell\ge11$ otherwise. Since $\log(1+1/\ell)\ge1/(2\ell)$ and total log abundancy is $\log2$, the loss is uniformly bounded. The [integer denominator bound, equation (6)](Finite.md) yields $F_j(u)\gg u^{1.996}$ for $u\ge32$.

For $x$ large, take $z=\sqrt{x/1680}$ and discard inputs at most $z$. In each reduced class modulo 42 the [integer large sieve, Proposition 1](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf) bounds the remaining count through $x$ by $1+(x/42+z^2)/F_j^*(\log z)$. Including the discarded inputs, the primes of 42 and $E$ gives $O(x/(\log x)^{1.996})$ in total. Summing on dyadic intervals proves (2). This proof uses no zero conjecture.

**Lemma 5.** In any sequence of distinct odd perfect numbers with the type condition of this section, one can pass to a subsequence on which infinitely many prime labels are eventually present.

**Proof.** By diagonal extraction take each prime's exponent, including zero for absence, to be eventually constant or to tend to infinity. Call the labels with positive limiting exponent the persistent set. Their limiting abundancies multiply to 2. Indeed, for any exponent the log contribution at $p$ is at most $1/(p-1)$, so (2) makes the tails uniformly negligible.

If the persistent set were finite, split its product into the factors with finite exponents and the factors $p/(p-1)$ for divergent exponents. If a divergent exponent occurs, the denominator before reduction includes a factor 2. The numerator has at most one factor 2, since the finite divisor sums occur together in the actual numbers and $\sigma(N)$ has exactly one factor 2. Thus the product cannot equal 2. If all persistent exponents are finite, the corresponding fixed integer has abundancy 2 and eventually divides every number in the subsequence. Any proper multiple has strictly larger abundancy, again impossible. $\square$

**Proposition 6.** With ordinary lengths supported on 3 and 7, $3,7\nmid N$ and $E$ fixed, every fixed upper bound on $T(N)$ gives finiteness.

**Proof.** In a hypothetical sequence of distinct numbers with $T(N)\le t$, take the infinite persistent set of Lemma 5. Choose $p_1$ in this set. Having chosen $p_i$, take a persistent $p_{i+1}$ so large that

$$
             \log p_{i+1}/\log E>C(E,p_i).
$$

Lemma 4 forces $w_{p_{i+1}}>w_{p_i}$ whenever the two labels occur together. The first $t+1$ chosen labels eventually all occur together, a contradiction. $\square$

## 4. Bounding the Euler prime when the number of weights is fixed

First, at any fixed ordinary base $p$, the length is bounded in terms of $p,t$ if $T(N)\le t$ and the lengths are supported on 3 and 7. Indeed for $j=3,7$ and each $k$ with $j^k\mid n_p$, a [primitive prime divisor](https://mathworld.wolfram.com/ZsigmondyTheorem.html) of $p^{j^k}-1$ has order $j^k$ and occurs in the output at $p$. The primitive divisor exceptions do not apply. It is between $j^k+1$ and $p^{j^k}$. By (1) two targets of the same weight have ratio less than 4.

For an explicit bound start at $k_1=1$ and choose $k_{i+1}$ to be the first larger integer satisfying $j^{k_{i+1}}>4p^{j^{k_i}}$. If $j^{k_{t+1}}\mid n_p$, the $t+1$ corresponding targets have different weights. Thus $v_j(n_p)<k_{t+1}$. The same bound holds uniformly for $p\le X$ on replacing $p$ by any integer at least $X$. Write $A_t(X)$ for the product of the resulting two upper bounds on the prime powers in $n_p$, using $\lceil X\rceil$ for the base. In particular $a_p\le A_t(X)$ for all ordinary $p\le X$.

**Lemma 7.** Suppose $T(N)\le t$, the ordinary lengths are supported on 3 and 7 and $E$ has an arrow to some prime $p\le X$. Then $E$ is bounded in terms of $X,t$ alone.

**Proof.** Identify vertices of equal weight and keep the resulting arrows. This quotient is strongly connected. For a weight $w$ put $H(w)=w\log E/w_E$. Every prime of this weight has logarithm at most $H(w)$ by the maximum principle. The starting weight satisfies $H(w_p)<\log(2X)$ by (1).

Choose a simple path of classes from $w_p$ to $w_E$, of length at most $t-1$. Each step $w\to w'$ is realized by a row at an ordinary prime $q$ since the Euler class has not yet been reached. The row equation gives $w'\le a_q w$. Therefore

$$
     H(w')\le A_t(e^{H(w)})\,H(w).
$$

Starting from $\log(2X)$ and iterating this increasing bound at most $t-1$ times bounds $H(w_E)=\log E$. Representatives may change within a class. The maximum principle bounds **all** of them by the same quantity, which is why a path of classes suffices. $\square$

For ordinary exponents 2 and 6 one may use the constant 6 in place of $A_t$ and obtain $\log E<6^{t-1}\log(2X)$.

**Proof of Theorem 1.** The [reciprocal estimate in Theorem 2 of the bounded-ratio argument](Powers.md) gives a prime $p<e^{7500}$ which is 2 modulo 3 and different from 1 modulo 7. It is ineligible in the terminology of Lemma 2, so $E$ supplies it. Lemma 7 bounds $E$ in terms of $t$. There are only finitely many choices for $E$, and Proposition 6 applies to each. $\square$

## 5. Separation already at bounded prime labels

Set $h_p=w_p\log E/w_E$, so $h_p\ge\log p$ and $h_E=\log E$. We continue under the first two hypotheses of Theorem 1, without assuming any bound on the weights or their number.

**Theorem 8.** For each real $H\ge7501$ there is a finite $B(H)>H$ such that, apart from finitely many $N$ in this family, some ordinary prime satisfies

$$
                      H<h_p\le B(H).
$$

If $\log E>14He^H$ then one can always take $B(H)=14He^H$ for this case, with no exceptions.

**Proof.** By the small prime supplied from $E$ there is an ordinary $p$ with $h_p<7501$. Suppose first that $\log E>14He^H$. The nonempty set $C=\{p:h_p\le H\}$ excludes $E$. We show that if the interval $(H,14He^H]$ contains no $h_q$ then $C$ is forward closed.

For any $p\in C$, if $n_p>2e^H$, take a chain of divisors of $n_p$ starting at 1 with successive ratios 3 or 7. The first divisor $d>2e^H$ satisfies $d\le14e^H$. A primitive divisor $q$ of $p^d-1$ occurs in $S_{d-1}(p)$ and satisfies $q\ge d+1$. Since $q\le S_{d-1}(p)<p^d/2$, equation (1) gives

$$
       H<\log q\le h_q
          < h_p\frac{\log(2q)}{\log p}<d h_p\le14He^H ,
$$

a contradiction. Thus every $p\in C$ satisfies $a_p<2e^H$. Its row equation gives $h_q\le a_p h_p<2He^H$ at every target, so all its targets belong to $C$ if the specified interval is empty. This contradicts strong connectivity. The target found in the interval is ordinary because $E$ lies above it.

It remains to handle the finitely many possible Euler primes with $\log E\le14He^H$. There is a finite $Z(H)$ such that, apart from finitely many candidates, an ordinary label occurs in $(e^H,Z(H)]$. Otherwise for each increasing integer cutoff we could take a distinct counterexample and pass to a subsequence with constant $E$. Lemma 5 would give infinitely many persistent labels although all persistent ordinary labels would be at most $e^H$.

At each of the finitely many pairs $(E,p)$ now under consideration we have $h_p\le C(E,p)\log E$ by Lemma 4. Taking the maximum of these bounds and $14He^H$ proves Theorem 8. $\square$

**Corollary 9.** For every integer $k\ge1$ and real $L\ge1$ there is a finite $Z(k,L)$ with the following property. Except for finitely many members of the family, there are $k+1$ ordinary primes at most $Z(k,L)$ whose weights, in increasing order, satisfy

$$
                    w_{p_{i+1}}>Lw_{p_i}\qquad(1\le i\le k).
$$

In particular there are only finitely many members whose ordinary weights can be covered by $k$ intervals $[b_j,Lb_j]$, even if all the positive endpoints depend on the member. The Euler weight is unrestricted.

**Proof.** Start with the small target from $E$ and $H_1=7501$. Set $H_{i+1}=B(LH_i)$ for $1\le i\le k$. Outside the union of the finitely many exceptional sets take $h_{p_{i+1}}\in(LH_i,H_{i+1}]$. The common normalization preserves ratios. Since $\log p\le h_p$ we may take $Z(k,L)=e^{H_{k+1}}$. No one of the intervals can contain two of these weights. $\square$

## 6. An effective variant

Suppose additionally that every prime factor of the Euler length $n_E$ is at most $D$, with $D\ge7$. Write $f_D(H)=2DHe^H$. For every $H\ge7501$ with $\max_p h_p>H$, there is a weight in normalized units in $(H,f_D(H)]$. Indeed the forward-closure proof in Theorem 8 works also at $E$. Use successive ratios at most $D$. The first divisor $d>2e^H$ is large enough to avoid the primitive divisor exceptions and its primitive prime is odd. The same bound $q\le S_{d-1}(E)<E^d/2$ holds, and (1) holds on Euler arrows.

In particular for $T=T(N)$ we get the explicit bound

$$
                \log P\le f_D^{\circ(T-1)}(7501).
$$

The superscript indicates iteration. Begin with one level below 7501. Each time the current upper bound is below the largest level, the interval just proved supplies another strictly larger level. This argument takes at most $T-1$ iterations.

## 7. What the argument uses

The bound on $E$ allows growth of the Euler exponent. The subsequent comparison across different numbers avoids putting any bound on that exponent as an input. The fixed-path argument uses a reference member containing the chosen prime and does not give an explicit upper bound for the largest prime in Theorem 1.

The restriction to two length primes matters. With three available primes, a target congruent to 1 modulo one of them may still have lengths supported on two others. The smaller exponent need no longer give a divisor of the larger divisor sum. When 3 or 7 divides $N$, the residue exclusions used to obtain comparable lengths can also fail. Finally, no bound on $T(N)$ has been established in the general problem. This draft has not been peer reviewed or formally verified.
