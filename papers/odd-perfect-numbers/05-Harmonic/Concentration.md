# Bounds on height from the parity of the divisor sums

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd and perfect. Write $k=\omega(N)-1$, $a_p=v_p(N)$, $S_p=\sigma(p^{a_p})$ and $h_p=\log p$. Let $E$ be the unique prime of odd exponent, which exists since $v_2(\sigma(N))=1$. Call $p$ quadratic if $a_p=2$, put $T=\{p\mid N:a_p\ne2\}$ and $t=|T|$, and define
$$
 r=\operatorname{rank}_{\mathbb F_2}\big(v_q(S_p)\bmod 2\big)_{p\ne E,\ q\mid N},
 \qquad L=\log N,\qquad H=\max_{p\mid N}h_p .
$$
Assume the [rational higher $abc$ hypothesis (A)](Triangular.md#1-the-rational-height-input). We have not independently replayed its [reported verification](https://math.mit.edu/~drew/abc/).

**Theorem.** With absolute implied constants under (A),
$$
                        L\le e^{O(t+r)}\log(2k).                     \tag{1}
$$
Moreover, on every sequence with $k\to\infty$,
$$
        r=O(\log k)\quad\Longrightarrow\quad
             \log L\le k^{o(1)},\qquad L/H\le k^{o(1)} .             \tag{2}
$$
Here a positive quantity bounded by $k^{o(1)}$ is at most $k^\delta$ eventually for each fixed $\delta>0$. In particular, if either $\log\log N$ or $\log N/\log P$ is at least $k^\delta$ for fixed $\delta>0$, where $P$ is the largest prime divisor, then $r/\log k\to\infty$.

The first restriction in (2) bounds the absolute size. The second forces a large share on the log scale at a single prime. Both are compatible with unbounded $k$. The proof controls weights even when exceptional rows contribute most of $L$.

## 1. Three consequences of the height input

Use $S_x=c_x U_x^2$ with $c_x$ squarefree.

* Applying ordinary $abc$ to $1+(p-1)S_p=p^{a_p+1}$ gives, uniformly for every fixed $\xi>0$,
$$
 \log\operatorname{rad}S_p
       \ge ((1-\xi)(a_p+1)-2)h_p-O_\xi(1).                        \tag{3}
$$
* On quadratic rows $x$ mark some prime divisors of $S_x$ from a common set of $j$ primes. If the distinct **unmarked** prime divisors have total log size at most $(1-\alpha)h_x$ for fixed $\alpha>0$, the number of such rows is $O_{\alpha,\beta}(e^{\beta j})$ for any fixed $\beta>0$. Indeed [Triangular, Section 2](Triangular.md#2-a-column-meeting-few-rows) chooses a new marked column and removes at most a fraction $1-e^{-\beta}$ of the remaining rows each time until their number falls below a fixed threshold. There are at most $j$ steps. A fixed additive constant in the log bound can be absorbed by decreasing $\alpha$ and excluding bounded $x$.
* Fix $\epsilon=1/64$. By [Projection, Sections 3–4](Projection.md#3-a-fixed-curve-for-the-common-divisors) there is a constant $0<\eta<1/8$ such that for all sufficiently large quadratic $x$ and quadratic $y$,
$$
  y\mid S_x,\quad h_y\ge\epsilon h_x
       \quad\Longrightarrow\quad
  \log c_x\ge\eta h_x\quad\text{or}\quad\log c_y\ge\eta h_y .         \tag{4}
$$
Indeed a sequence violating (4) with $\eta\to0$ would have $\log(c_xc_y)=o(h_x+h_y)$ and $\log\gcd(y,S_x)=h_y\gg h_x+h_y$.

Let $D$ consist of the quadratic rows with an odd entry in any quadratic column. A basis of the quadratic columns over $\mathbb F_2$ contains at most $r$ columns, each supported on at most two ordinary rows by $\prod S_p=2N$. Thus $|D|\le2r$. For a quadratic row outside $D$, any quadratic target $y$ receives both copies from the row, so $h_y\le h_x$ since $y^2\le S_x<(x+1)^2$. No two such rows have a common quadratic target.

## 2. A bound at every cutoff

Put
$$
 F(z)=\sum_{x\ {\rm quadratic},\ h_x\le z}\sqrt{h_x}.
$$
List in decreasing order the primes $q_1,\ldots,q_m$ of $T$ with $h_q\le3z$. We claim
$$
       F(z)\ll 1+\sum_{x\in D,\ h_x\le z}\sqrt{h_x}
                          +\sum_{i=1}^m 2^i\sqrt{h_{q_i}} .         \tag{5}
$$
Among the rows in the sum outside $D$, consider first those with
$$
                    \sum_{q\in T,\ q\mid S_x} h_q\ge\eta h_x.
$$
All these $T$ factors occur on the list, since $S_x<x^3$. Choose the smallest $i$ such that the weight from positions $i+1$ through $m$ is at most $\eta h_x/4$. Then
$$
                         h_x\le(4/\eta)\sum_{j\ge i} h_{q_j}.
$$

Mark the factors from the first $i$ positions. The unmarked radical has log at most
$$
 \tfrac12(\log S_x-\eta h_x)+\eta h_x/4
             \le (1-\eta/4)h_x+O(1)
$$
because every quadratic target receives two copies. By Section 1 there are $O(2^i)$ rows assigned this $i$, using $\beta=\log 2$. The total contribution is therefore
$$
 \ll\sum_i2^i\sqrt{\sum_{j\ge i}h_{q_j}}
 \le\sum_j\sqrt{h_{q_j}}\sum_{i\le j}2^i
 \ll\sum_j 2^j\sqrt{h_{q_j}}.
$$

Every remaining row outside $D$ has $\log c_x<\eta h_x$. By (3), its quadratic targets $y$ satisfy $\sum_y h_y\ge h_x/2$ for sufficiently large $x$. If some $h_y\ge\epsilon h_x$, (4) implies $y$ is in $D$ or was counted in the first group, since outside $D$ all odd entries are at $T$. Charge $\sqrt{h_x}\le\epsilon^{-1/2}\sqrt{h_y}$ to one such target. Each is charged at most once.

Otherwise
$$
             \sqrt{h_x}\le2\sum_y h_y/\sqrt{h_x}
                            \le2\sqrt\epsilon\sum_y\sqrt{h_y}.
$$
Summing these rows costs at most $F(z)/4$ by uniqueness of supply. Absorb that term and include bounded $x$ in the constant. This proves (5).

## 3. Bounding growth between the exceptional primes

Form the partial product
$$
 Q_z=\prod_{h_p\le z}\frac p{p-1}
             \prod_{(a_p+1)h_p\le z}(1-p^{-(a_p+1)}).
$$
Until the last factor has entered, $Q_z\ne2$. With an unfinished row the 2-adic valuation is at most zero, while with none the product is strictly below two. As in [Prefixes, Section 1](Prefixes.md#1-two-events-per-prime), the omitted factors give $|\log(Q_z/2)|\le4(k+1)e^{-z}$. If $z>\log(8(k+1))$, then
$$
  1/\operatorname{den}(Q_z)\le |Q_z-2|\le16(k+1)e^{-z}.
$$
Consequently for every such proper cutoff, including smaller $z$,
$$
            z\le\log(16(k+1))+\log\operatorname{den}(Q_z).
$$

List in increasing order the times $E_1,\ldots,E_s$ given by $h_q,(a_q+1)h_q$ for $q\in T$, and $h_x$ for $x\in D$. Thus $s\le2t+2r$. A completed row has denominator dividing $p^{a_p}$ and an unfinished row has denominator dividing $p-1$. Therefore
$$
        \log\operatorname{den}(Q_z)
          \le\sum_{E_i\le z} E_i+2F(z)^2 .
$$
Use $z=E_j/4$. Every $T$ prime on the list in (5) has opening time $E_i\le3z<E_j$, and its position on the decreasing list is at most $j-i$. Taking square roots gives
$$
          \sqrt{E_j}\le C\left(\sqrt{\log(2k)}
                        +\sum_{i<j}2^{j-i}\sqrt{E_i}\right).
$$
Divide by $2^j$ and bound the running sum by induction. At each step $\sqrt{\log(2k)}+\sum_{i<j}2^{-i}\sqrt{E_i}$ increases by at most a factor $1+C$. Thus $\sqrt{E_j}\le [2(1+C)]^j\sqrt{\log(2k)}$. Apply (5) at $z=H$ and use $L\le\sum_i E_i+2F(H)^2$ to prove (1).

## 4. Concentration at the largest prime

Suppose $r=O(\log k)$. By [Triangular, Section 2](Triangular.md#2-a-column-meeting-few-rows), $t=k^{o(1)}$ and all but $k^{o(1)}$ quadratic rows satisfy $c_x\le x^{1/4}$. Thus (1) gives the first part of (2).

Let $B\subseteq T$ consist of $E$ and all members of $T$ with an odd entry in a quadratic column. The same column argument as for $D$ gives $|B|\le1+2r$. For $p\in T\setminus B$ all odd entries are at $T$, so
$$
   \log\operatorname{rad}S_p\le\tfrac12\log S_p+\tfrac12 tH .
$$
Combine this with (3) at $\xi=1/20$ and $\log S_p\le a_ph_p+\log 2$. The coefficient remaining on $h_p$ is at least $3a_p/16$ since $a_p\ge4$. Hence
$$
                    \sum_{p\in T\setminus B}a_ph_p\ll t^2 H.        \tag{6}
$$

Discard the quadratic rows violating the indicated bound on $c_x$. On each remaining quadratic row sending log weight
$$
                 \sum_{q\in B}v_q(S_x)h_q\ge h_x/2
$$
to $B$, mark every prime factor in $B$. Its unmarked radical has log at most
$$
           \tfrac12(\log S_x-h_x/2+\log c_x)
                           \le (7/8)h_x+O(1).
$$
By Section 1 these rows number $k^{o(1)}$, since $\beta$ there is arbitrary and $|B|=O(\log k)$. Discard them too. Fix any $0<\delta<1$. Also discard quadratic rows with any prime factor of $S_x$ at least $x^\delta$. By [Projection](Projection.md), this still costs only $k^{o(1)}$ rows for each fixed $\delta$.

Write $G(Z)=\sum_{x\ {\rm quadratic},\ h_x\le Z}h_x$, including discarded rows. Each remaining row with $h_x\le Z$ sends at least $3h_x/2$ of log weight outside $B$. Its quadratic targets satisfy $h_q<\delta Z$, and each such column in total receives only two copies. The remaining targets are covered by (6). Restoring the discarded rows to the left gives
$$
                   G(Z)\le\tfrac43 G(\delta Z)+k^{o(1)}H
$$
uniformly in $Z$. Take $Z=H$ and iterate $j=\lceil\log k/\log(1/\delta)\rceil$ times. Since $G(\delta^j H)\le H$,
$$
              G(H)\le k^{\log(4/3)/\log(1/\delta)+o(1)}H.
$$
Letting $\delta$ decrease after taking the upper limit shows $G(H)\le k^{o(1)}H$.

Now $\log\operatorname{rad}(2N)\le\log 2+G(H)+tH\le k^{o(1)}H$. By (3) and $S_p\mid 2N$, every $a_p h_p$ is $O(1+\log\operatorname{rad}(2N))$ for $a_p\ge2$, and an exponent-one row costs at most $H$. Summing over $T$ and adding $2G(H)$ proves (2). $\square$

In fact $L/H=\exp(o(r))$ at **any** rank under (A). When $r=O(\log k)$ this follows from (2) and $r\gg\log k$ by [Triangular, Section 3](Triangular.md#3-the-leading-coefficient-for-quadratic-rank). If $r/\log k\to\infty$, the same single-row bound gives $L/H\ll(k+1)^2$, which suffices. Any countersequence has a subsequence in one of these two regimes.

## 5. Separating large exponents from large rank

There is a refinement of (1). Let $d$ be the rank on rows $p\ne E$ with $a_p\ge4$. Put $s(A)=\#\{p\ne E:a_p>A\}$. Uniformly for $A\ge4$,
$$
          \log L\ll r+d\log A+s(A)+\log\log(3k)+1 .                 \tag{7}
$$
When $d=0$ the term involving $A$ vanishes.

### 5.1. A basis in order of squarefree part

For the rows defining $d$, write $W_p=a_ph_p$ and $w_p=\log c_p$. By (3) with $\xi=1/20$ and $\log\operatorname{rad} S_p\le(\log S_p+w_p)/2$,
$$
                     W_p\ll1+w_p,\qquad w_p\le W_p+1 .
$$
Select a basis greedily in nondecreasing $w_p$, retaining a row each time the span grows. Write the selected weights as $w_1,\ldots,w_d$ and $V_i=\sum_{\ell\le i}w_\ell$. With $j=\#\{i:w_i\le Z\}$ counting selected weights,
$$
  \sum_{\substack{p\ne E,\ a_p\ge4\\ w_p\le Z}}\sqrt{W_p}
            \ll 1+\sum_{i=1}^j2^{j-i}\sqrt{w_i}.                    \tag{8}
$$
To prove this, omit bounded $W_p$, costing $O(1)$. Every remaining parity vector in the sum is in the span of the first $j$ basis elements. Thus $w_p\le V_j$ since its support is contained in their union. Assign the row to the least $i$ with $w_p\le16V_i$.

Mark all entries of multiplicity one outside the union of supports of the first $i-1$ basis elements. The unmarked log radical is at most
$$
              \tfrac12\log S_p+V_{i-1}\le(9/16)W_p+O(1).
$$
For large $W_p$ this is below $(a_p-1-a_p/8)h_p$. Apply [Triangular, Section 2](Triangular.md#2-a-column-meeting-few-rows) with removal fraction $1/2$ on this group. The resulting minor has diagonal ones and is contained in the columns outside that union. Their rank on the group is at most $j-i+1$, since projection kills the first $i-1$ basis vectors. Thus the count is $O(2^{j-i})$. Each such row has $\sqrt{W_p}\ll\sqrt{V_i}$, since nonzero basis weights are at least $\log 3$. Reversing the geometric sum proves (8).

### 5.2. The shorter list of times

Put $G=\{E\}\cup\{p\ne E:a_p>A\}$, and call the remaining members of $T$ moderate. Split the first group of Section 2 according to whether the **distinct** moderate targets have log sum at least $\eta h_x/16$. If so, bound $\sqrt{h_x}$ by a constant times the sum of $\sqrt{h_q}$ over these targets. Each moderate $q$ appears at most $a_q$ times and $a_q\sqrt{h_q}=\sqrt{a_q W_q}$. Since $h_q\le3z$, we can apply (8) at $Z=3Az+1$. The moderate primes of bounded $W_q$ cost only $O(1)$ even after multiplication by $\sqrt{a_q}$. Thus the cost is at most a constant times
$$
                  1+\sqrt A\sum_{i=1}^j 2^{j-i}\sqrt{w_i},
                  \qquad j=\#\{i:w_i\le3Az+1\}.
$$

For the rest of the first group use the decreasing list in (5) restricted to $G$. Choose the least tail cutoff with weight after it at most $\eta h_x/16$. Such rows have at least $15\eta h_x/16$ from $G$. The omitted moderate targets and tail cost at most $\eta h_x/8$ together, so the same marked-column argument applies. The other rows in Section 2 are handled as before. This proves (5) with the restricted list and the additional displayed cost.

Now use only the following times in increasing order, breaking ties consistently with the basis order.

* Include $h_q$ for $q\in G$, and the completion time of $E$.
* Include $h_x$ for $x\in D$.
* Include $w_i/(4A)$ for each basis element in (8).

Write these times as $E_1,\ldots,E_n$ with $n\le s(A)+2+2r+d$. At $z=E_\ell/4$, the cutoff is proper. Indeed even a basis time is smaller than the completion time of its own row. If $E_\ell\ge1$, every basis time needed at $Z=3Az+1$ is strictly below $E_\ell$. This same $Z$ includes every completed ordinary nonquadratic row and every opened moderate prime. An unfinished member of $G$ costs only its opening time in the log denominator. The completed Euler row is covered by its completion time.

Use the denominator estimate of Section 3 with these costs. For the square root of the sum of $W_p$ over the ordinary nonquadratic rows just specified, use (8). As in Section 3 the reverse indices on each list are bounded by distances back from $\ell$. A term $\sqrt A\sqrt{w_i}$ costs $2A$ times the square root of the corresponding basis time. We obtain
$$
 \sqrt{E_\ell}\ll\sqrt{\log(2k)}+
      \sum_{j<\ell}2^{\ell-j}A^{b_j}\sqrt{E_j},
$$
where $b_j$ is one for a basis time and zero otherwise. Times below one satisfy this directly.

For $\sqrt L$ the same upper bound holds with $\ell=n+1$, using all rows in (8) and the modified (5) at a cutoff above every completion. No proper-prefix estimate is needed for this last step. Divide by $2^\ell$ and iterate the running sum, now weighting each term by $A^{b_j}$. The running sum grows by a factor at most $1+C A^{b_j}$ per step, and $b_j=1$ only $d$ times. Thus
$$
            \sqrt L\le C_1^{n+1} A^d\sqrt{\log(2k)}
$$
for an absolute $C_1$, proving (7). $\square$

The remaining cost $s(A)$ counts primes that can enter the product long before their powers do. Neither the filtration by parity rank nor the cutoff estimate precludes many such primes. The results give no contradiction for general odd perfect numbers.

[Finite checks](source/Concentration-source/verify.py) exercise the parity arguments, geometric sums and weighted recurrences. They do not verify (A).
