# Counting both directions of the divisor-sum equations

**Jacob Sussman** · AI-assisted proof draft for review

We combine the restrictions on incoming orders in [Targets](Targets.md) with the outgoing prime counts in [Splitting](Splitting.md) and [Forests](Forests.md). A prime already counted in an outgoing divisor sum might supply one of the starting powers. The positive part in (5) below accounts for this overlap.

All results assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input), whose [source development](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) has not been audited here. Let $N$ tend to infinity through odd perfect numbers or odd harmonic numbers with $\tau(N)\equiv2\bmod4$. Write
$$
 L=\log N,\qquad a_p=v_p(N),\qquad W_p=a_p\log p,\qquad
 S_p=\sigma(p^{a_p}),\qquad \sigma(N)/N=U/D
$$
in lowest terms. Then $\log U+\log D=o(L)$. Assume that the unique prime $E$ with odd exponent satisfies $\log E=o(L)$. Call a prime large when its logarithm is comparable to $L$. As in [Splitting](Splitting.md) we may fix all normalized size limits on a nonprincipal ultrafilter. Write
$$
       \lambda(q)=\min\{\ell:\ell\text{ is an odd prime},\ \ell\mid q-1\},
$$
with value $\infty$ for the empty set.

## 1. A constraint on large prime powers

**Proposition 1.** Under (F), for every fixed $\epsilon>0$ there is a constant $K_\epsilon$ such that, for sufficiently large $N$ in the sequence,
$$
         q\mid N,\quad W_q\ge\epsilon L
                  \quad\Longrightarrow\quad \lambda(q)\le K_\epsilon .
 \tag{1}
$$
This holds whether the power is large because of the base, the exponent, or both.

**Proof.** Suppose there is a countersequence with $\lambda(q)\to\infty$. If $\log q=o(L)$, use [Targets, Theorem 2](Targets.md) with the singleton target $q$. Otherwise pass to a sequence on which $q$ is large. Then $q$ is ordinary, $a_q\ge2$ and $v_q(\sigma(N))=a_q$ since $q$ avoids $UD$. Rows with bounded exponents cannot supply $q$. Indeed the odd row with bounded exponent has negligible log size. In an ordinary row at $p\ne q$ we would have either $q\mid a_p+1$ or a nontrivial odd order dividing $a_p+1$ and $q-1$. Neither is possible for bounded $a_p$.

Every supplying row therefore has exponent tending to infinity and weight comparable to $L$. By [Targets, (6)](Targets.md) each supplies just one copy, while by [(7) there](Targets.md) two distinct such rows cannot share $q$. This contradicts $a_q\ge2$. $\square$

There is a related estimate without any bound on the number of primes being tested. For $0<\delta<1$ put
$$
  D_\delta=\sum_{p\mid N}
     \sum_{\substack{q\mid N,\ q\text{ prime}\\v_q(S_p)=1,\ \log q<\delta W_p}}
         \log q .
$$
For every fixed $\delta$, as $K\to\infty$ through integers,
$$
   \sum_{\substack{q\mid N,\ q\text{ prime}\\\lambda(q)>K}}
                      (a_q-1)\log q
                  \ \le\ D_\delta+o(L).
 \tag{2}
$$
The error in (2) denotes a normalized upper limit of at most zero for the difference, taking $N\to\infty$ first and then $K\to\infty$. Replacing target weights by incoming weights costs at most $\log(UD)=o(L)$. Terms with $p\equiv1\bmod q$ cost at most $\log\tau(N)=o(L)$ by lifting the exponent. At the odd row $E$, if $a_E$ stays bounded the row has negligible size. If $a_E$ grows, its repeated copies have total weight $o(L)$ by [Targets, (6)](Targets.md). Any target of log size at least $\delta W_E$ from this row must be counted together with the other sources in the uniqueness argument below.

For ordinary rows still under consideration the order condition forces $a_p\ge K$. By [Targets, (6) and (7)](Targets.md), for sufficiently large $K$ a target with $\log q\ge\delta W_p$ in such a row is simple, and there is at most one such row per target. The same applies jointly with the odd row when its exponent exceeds that fixed threshold. For smaller targets with repeated copies the full weight is at most twice the loss on passing to radicals, which divided by $L$ tends to zero in the stated iterated limit by (6) there. Thus after subtracting one copy at every target the remaining weight is bounded by the small single-copy sum and these errors. This proves (2).

## 2. A joint estimate

Fix an integer $B\ge3$ and put
$$
         b(q)=\min(B,\lambda(q)),\qquad c(q)=b(q)-1.
$$
Choose a nonempty set $\mathcal R$ of primes dividing $N$ with
$$
       T=\sum_{r\in\mathcal R}\log r=o(L),\qquad
              |\mathcal R|=o(\log(L/T)).
 \tag{3}
$$
Write $W_{\mathcal R}=\sum_{r\in\mathcal R} W_r$. From $\mathcal R$ choose a fixed finite list of starting primes $r$ with $W_r\asymp L$ and $\operatorname{lpf}(a_r+1)\to\infty$, where $\operatorname{lpf}$ denotes the least prime factor.

Use either of the following constructions at each start.

* Use [Splitting, Sections 2 and 5](Splitting.md), taking $Z_r=r^{a_r+1}-1$, the full outputs of the selected first primes, and the full outputs of the selected second primes from square rows.
* Use [Forests, Theorem 2](Forests.md) with initial output $Z_r$. At each later output require the chosen order to divide the exponent plus one at that vertex, so that the output divides its divisor sum.

Write $M$ for the product of these outputs, with each row represented once. Let $\mathcal P$ be the selected first primes, that is, the children of the starts. Let $\mathcal X$ contain all large prime vertices selected in the constructions other than the starts themselves. We may also include any fixed finite number of other large prime factors of $M$ in $\mathcal X$. Use sets, counting a prime only once. Define
$$
               J=\log M-\sum_{x\in\mathcal X}\log x .
 \tag{4}
$$
Thus $J$ measures the remaining output weight, up to negligible repetitions.

**Theorem 2.** Under (F),
$$
\begin{aligned}
 L\ \ge\ &\sum_{r\in\mathcal R} b(r)W_r
           +\sum_{x\in\mathcal X} W_x\\
         &+\sum_{p\in\mathcal P} c(p)(a_p-1)\log p
           +2(J-W_{\mathcal R})_+-o(L).
\end{aligned}
 \tag{5}
$$

We explain exactly what is needed from the constructions. By the proofs of [Splitting](Splitting.md) and [Forests](Forests.md),
$$
               \log\operatorname{rad} M=\log M+o(L).
$$
For distinct starting powers use [Branches, Theorem 1(2)](Branches.md) between their paths. The cyclotomic factors on any such path divide the geometric sums of the corresponding fixed lengths. The joint ring $A$ of [Splitting, Section 7](Splitting.md) contains $M$ and retains every $p\in\mathcal P$ as a mark. The extension by irreducible polynomials in [Forests, Section 2](Forests.md) uses the same ring properties. In particular it does not affect the ordered specialization at a first prime. This specialization puts the relevant $Z_r$ and $p$ equal to zero and extends through every later split by assigning one variable the value 1.

All $x\in\mathcal X$ divide $N$ and are ordinary, since $M$ divides $\sigma(N)$ up to the factors $r-1$ of the starting rows, of negligible log size. Moreover,
$$
                 \sum_{x\in\mathcal X}\sum_{r\in\mathcal R}
                              v_r(S_x)\log r=o(L).
 \tag{6}
$$
Indeed every $x$ is on a fixed path from a starting power, appending it as a last divisor if needed. Its own output satisfies [Branches, Theorem 1(1)](Branches.md) since $\mathcal R$ has log radical $o(L)$. All these large primes have bounded exponents and the lists are finite.

## 3. Proof of the joint estimate

Write $R_v=\sum_{r\in\mathcal R} v_r(S_v)\log r$. By [Targets, Theorem 1](Targets.md), we have
$$
                     \sum_{v\mid N}(R_v-\log v)_+=o(L).
 \tag{7}
$$
Together with (6), this allows us to omit the rows at $\mathcal R$, at $\mathcal X$ and at $E$ in supplying $\mathcal R$, at total cost $o(L)$. As before discard all contributions with $v\equiv1\bmod r$, at cost at most $\log\tau(N)$. Every remaining contribution to $r$ comes from an ordinary exponent $a_v\ge c(r)$, by multiplicative order.

Each $p\in\mathcal P$ needs exactly $a_p-1$ more copies after its starting row. Every additional supplier $v$ is large and ordinary by [Splitting, Section 6](Splitting.md), using distinct-root separation for a supplier of growing exponent. There are boundedly many. The same ordered-specialization argument there shows that such a supplier is transcendental over $\operatorname{Frac} A$. Indeed otherwise it belongs to $A$ by the integral ring theorem, and the mark $p$ would divide $S_v$ in $A$. An ordered specialization at $p=0$ contradicts the strict positivity of $1+X+\cdots+X^{a_v}$ for even $a_v$. Put
$$
                  P_v=\sum_{p\in\mathcal P} v_p(S_v)\log p
$$
for these additional suppliers only, and set $P_v=0$ for all other rows.

We need a simultaneous version of [Splitting, (14)](Splitting.md). For every additional supplier,
$$
             v\nmid M,\qquad P_v+R_v\le\log v+o(L).
 \tag{8}
$$
Use exactly the frames of that proof on the joint ring, with the last independent coordinate $v$. At supplied first primes the base frame adapted to $M=0$ covers the truncation charge, also at $v$ if $v\mid M$. At primes in $\mathcal R$ use the usual base chart frames and replace the last coordinate by $S_v$ wherever this increases the determinant. The extra charges here are at most $T=o(L)$. The determinant factor $vS'_{a_v}(v)/S_{a_v}(v)$ gains at least $R_v-O(1)$ in total there by the fixed resultant of $S_{a_v}(X)$ and $XS'_{a_v}(X)$, writing $S_a(X)=1+\cdots+X^a$. The small targets are disjoint from the large first primes and the additional supplier. Thus (F) gives $P_v+R_v\le\mathbf1_{v\nmid M}\log v+o(L)$. The positivity of $P_v$ at scale $L$ proves (8). Also $a_v\ge c(p)$ at any supplied $p$, since a bounded $a_v+1$ cannot be divisible by a large $p$.

Sum now over the remaining ordinary rows $v$ outside $\mathcal R\cup\mathcal X$. Assign cost $c(q)\log q$ to each of their retained copies at $q\in\mathcal R$ and to each additional copy at $q\in\mathcal P$. Let $C_v$ be the total cost at $v$. By (7), (8), and the bound $c(q)\le\min(a_v,B-1)$ for every such copy, we have
$$
 \sum_v (C_v-W_v)_+=o(L),\qquad
 \sum_v C_v=
   \sum_{r\in\mathcal R}c(r)W_r+
   \sum_{p\in\mathcal P}c(p)(a_p-1)\log p+o(L).
 \tag{9}
$$
The second equality uses $\log(UD)=o(L)$ and the omitted contributions just estimated.

There is a further cost among these same rows with $v\mid M$. Their log base weights sum to $J+o(L)$ since the output radical misses only $o(L)$, and removing primes outside $N$, the small targets and $E$ costs $o(L)$. None supplies an additional first copy by (8). For such $v$,
$$
              W_v-C_v\ \ge\ 2(\log v-R_v)_+
                                  -(B-1)(R_v-\log v)_+ .
$$
Indeed the largest assigned coefficient at $v$ is at most $a_v$, at most $B-1$, and $a_v\ge2$. Since the total of $R_v$ over all rows is $W_{\mathcal R}+o(L)$, the sum of these remaining costs is at least $2(J-W_{\mathcal R})_+-o(L)$. Negative remainders elsewhere are negligible by (9). Finally add back the full weights on $\mathcal R$ and $\mathcal X$, which are disjoint. This proves (5). $\square$

## 4. Two examples of the coefficients

Take $\mathcal R$ to consist of the fixed list of starting primes. Use the construction and coverage assumptions (5) in [Splitting](Splitting.md), and take $B=5$ here. Let $\mathcal Q$ be the selected second primes from square rows. Write $W=W_{\mathcal R}$. Then
$$
  \sum_{p\in\mathcal P}\log p=W+o(L),\qquad
  \sum_{q\in\mathcal Q}\log q=2\sum_{p\in\mathcal P:\ a_p=2}\log p+o(L).
$$
With $\mathcal X=\mathcal P\cup\mathcal Q$, (5) gives
$$
\begin{aligned}
 L\ge\ &17W
       +2\sum_{r\in\mathcal R:\ 3\nmid r-1} W_r\\
      &+2\sum_{p\in\mathcal P:\ 3\nmid p-1}(a_p-1)\log p
       +2\sum_{p\in\mathcal P:\ a_p\ge4}\log p-o(L).
\end{aligned}
 \tag{10}
$$
Indeed at the baseline $b=3$ we may replace $(J-W)_+$ by $J-W$. With $\log M=W+\sum_{p\in\mathcal P}W_p+\sum_{q\in\mathcal Q}W_q+o(L)$ this recovers exactly the count before [Splitting, (6)](Splitting.md). Each coefficient increase from 3 to 5 then adds the indicated term. In particular if all starting primes are $2\bmod3$ the bound improves to $W\le L/19+o(L)$ even when all selected first rows have exponent two.

The finite lists allow a stronger form of (10). By (1) we may take a single fixed $B$ large enough to use the actual $\lambda$ at every $r$ and $p$ in those lists, as each has weight comparable to $L$. Thus the first two correction sums can use $\lambda(r)-3$ and $\lambda(p)-3$ instead of the respective factors $2\mathbf1_{3\nmid r-1}$ and $2\mathbf1_{3\nmid p-1}$. Retaining the full surplus in the baseline count also replaces the last correction sum by
$$
          \sum_{p\in\mathcal P:\ a_p\ge4}(5a_p-18)\log p
                     +3\sum_{q\in\mathcal Q}(a_q-2)\log q .
$$

For a second example suppose in addition that the selected first and second rows all have exponent two. Suppose a fixed finite list of large primes covers the third outputs up to log weight $o(L)$. Add them to $\mathcal X$. The three generations now have log base weights $W,2W,4W$ up to $o(L)$, by the radical estimate. Even at $B=3$ we get
$$
           L\ge 3W+2(W+2W+4W)+2W-o(L)=19W-o(L).
$$
If also every starting prime is $2\bmod3$, use $B=5$ to obtain $21W\le L+o(L)$.

These examples require coverage assumptions. Proposition 1 and (2) do not. None of these results excludes a distribution over many primes whose predecessors have small odd factors. This conditional draft has not been peer reviewed or formally verified.
