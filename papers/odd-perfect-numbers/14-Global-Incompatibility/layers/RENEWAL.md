# First arrivals and returns through different exponents

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

The first-arrival method replaces the block argument in [Section 6](README.md#6-full-layers-via-disjoint-time-windows) at the cost of weaker constants. More importantly, it works across different exponents. The argument below was derived mathematically, with a small finite control. No claim of priority is made.

## 1. Paying the height error just once

Assume $N$ is an odd perfect number. Work on **any** subset $C$ of its ordinary primes, meaning primes with even exponent $a_x=v_x(N)$. Let
$$
 P_{yx}=\frac{v_y(\sigma(x^{a_x}))}{a_y},\qquad h_x=a_x\log x,\qquad
 b_x=\log\frac{\sigma(x^{a_x})}{x^{a_x}} .
$$
Row sums are at most one. The missing probability goes to a cemetery state. By summing the log factors of each divisor sum,
$$
 h^\top P\le h^\top + b^\top,\qquad \sum_{x\in C} b_x \le \log2.
$$

Fix $p\in C$. Let $g_t(x)$ be the probability of first hitting $p$ at time $t$ starting at $x$, counting time zero. Then $g_0$ is the indicator of $p$, and $g_{t+1}$ equals $P g_t$ with the entry at $p$ set to zero. In particular $\sum_{t\ge0}g_t(x)\le1$ for each $x$. Iterating gives
$$
 \boxed{\sum_x h_x g_t(x) \le h_p+\log2}                   \tag{1}
$$
for every $t$. In fact if $a_j^*$ is the first **positive** return probability at time $j$ from $p$, we have
$$
 \sum_x h_x g_t(x) + h_p\sum_{j=1}^t a_j^*\le h_p+\log2.
$$
This follows because the deleted entry at step $j$ is exactly $a_j^*$. Unlike an unrestricted time sum of occupancy probabilities, this charge has no multiplier growing with time.

Suppose $p$ has a saturated row, with distinct suppliers $x_i$ and multiplicities $m_i$, $\sum m_i=a_p$. If $\sum h_{x_i}\ge (h_p+\log2)/(1-\alpha)$ for some $0<\alpha<1$, then (1) gives some $g_{t-1}(x_i)\le1-\alpha$ at every $t\ge1$. Since all these suppliers are distinct from $p$,
$$
 a_t^*=\sum_i \frac{m_i}{a_p}g_{t-1}(x_i)\le1-\alpha/a_p.       \tag{2}
$$

## 2. A transfer from first returns to all returns

For any substochastic walk let $A=\sup_{j\ge1}a_j^*$. For every $n\ge1$,
$$
 \boxed{(P^n)_{pp}\le\frac{2}{3-A}.}                           \tag{3}
$$

Use independent waiting times between successive returns, with an infinite waiting time for no return. This gives the correct visit law by restarting the walk at $p$ after each finite return. Draw $n+1$ waiting times in advance. A visit at $n$ occurs precisely when a partial sum equals $n$, at a unique index $k\le n$. Write $u=(P^n)_{pp}$. The probability of such a visit with the $k$th and $(k+1)$st waits different is at least $u(1-A)$ by independence of the next wait. Swap these two entries. If the new $k$th wait is longer, the sum overshoots $n$ at $k$. If shorter it overshoots at $k+1$. Thus the new sequence misses $n$ and has the same probability as the old one, also when the next wait was infinite. Each miss with first overshoot index $j$ has at most two preimages, corresponding to $k=j$ or $k=j-1$. Therefore $u(1-A)\le2(1-u)$.

This argument does not require a bound on the number of states. It separates the arithmetic problem of a concentrated first return from the probability of any return.

## 3. A uniform bound across mixed composite lengths

Fix $D\ge2$. Take **any** subset $C$ of ordinary primes with $a_x\le D$ and $a_x+1$ composite at every $x\in C$. The exponents can differ, and the lengths need have no common prime factor. Put
$$
 B=2^D,\qquad L=2^{D^2+1},\qquad \gamma=1/(2D^L).
$$
Then for every $p\in C$ and every $n\ge1$,
$$
 a_n^*\le1-\gamma,\qquad (P^n)_{pp}\le\frac{2}{2+\gamma}.
$$
The very small explicit gap is intended only to exhibit uniformity. For $p>B$ the first-return gap can be replaced by $1/(2D^2)$ and the return bound adjusted accordingly.

For $p>B$, every supplier $x_i$ has $p\nmid (a_{x_i}+1)$. If the row is deficient the gap is at least $1/D$. Otherwise the composite factor argument from [Section 2](README.md#composite-lengths) gives $p^{m_i}<x_i^{a_{x_i}-1}$ without any residue assumption on $x_i$. Thus
$$
 \sum_i h_{x_i} > \frac{D}{D-1} h_p,\qquad
 \frac{h_p+\log2}{\sum_i h_{x_i}}
 < (1+1/(2D))(1-1/D) \le 1-1/(2D).
$$
Use (2) and (3).

For $p\le B$ use the following small-target argument, which works even with prime lengths. No nonempty subset of $C$ can carry all of its own supply. Otherwise for the product $M$ of those exact prime powers, $M\mid\sigma(M)$ while $1<\sigma(M)/M<2$ since $M$ is a nontrivial proper divisor. From every state there is therefore a positive probability of eventually exiting. In particular a positive return at a fixed time cannot be certain, as restarting would give infinitely many such returns with probability one.

For $n\le L$, a missed first return has probability at least $D^{-n}$ by taking a single missing trajectory, with a transition to the cemetery included if necessary. For $n>L$, suppose $a_n^*>1-\gamma$. Follow a positive-probability prefix of length $L$ from $p$. Every such prefix avoids loss and avoids $p$ at all positive times through $L$, since a failure would already cost $D^{-L}$. For a vertex $x$ reached in $j$ steps, $1\le j\le L$, conditioning on the prefix gives $g_{n-j}(x)>1-\gamma D^L=1/2$. The same vertex cannot occur at two of these times, since its first-hit probabilities sum to at most one. Among the $L$ distinct bases there must be some $x>L$ because all are at least three. But
$$
 h_x\ge 2\log x>2(D^2+1)\log2\ge 2(h_p+\log2),
$$
contradicting (1). This proves the asserted bound for small targets and completes the proof.

The source factor estimate is the only use of composite length in the large-target argument. In particular, (1)–(3) also apply to large targets of arbitrary ordinary exponent if one has a sufficient **distinct-supplier height gain**. This does not yet handle mixed prime lengths or an excursion through the exceptional prime of odd exponent. Uniform loss at a prescribed time does not exclude many returns at different times.

Run `python3 check.py` here to test the renewal inequality on finite distributions and enumerate swap preimages in a small control. The proof above covers arbitrary waiting times.
