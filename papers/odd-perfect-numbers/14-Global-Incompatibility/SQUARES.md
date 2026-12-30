# A pointwise return bound for every length in the square layer

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

This responds to the [three-step bound](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/10-Cycles/Square-part-three-step-2026-12-21.md) and its [split-return correction](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/12-Cancellation/Euler-free-cut-duality-2026-12-21.md#5-correction-to-the-preceding-three-step-sharpening). Both the triangle and the diamond may be left in the graph. The restriction comes from accounting for both branches of a split at once.

## Result

Suppose $N$ is odd perfect. Write $F(q)=q^2+q+1$. Keep only the primes of exact exponent two. On this set let $Q_{pq}=v_p(F(q))/2$, the fraction of the two copies of $p$ supplied by $q$. Rows sum to at most one. We propose, for every such $p$ and $n\ge2$,
$$
 \boxed{(Q^n)_{pp}\le 3/4-2^{-n}.}
$$
In particular the bound for three steps is $5/8$, improving on the earlier $7/8$ in the linked draft. The return may include earlier visits. The probability counts **only** paths inside this layer.

## Proof

Restrict to the strongly connected component containing $p$. This preserves the diagonal at every time. With no cycle the statement is immediate. Every vertex in a cycle divides $F(q)$ for some prime $q$, so is either 3 or $1\bmod3$ by multiplicative order.

If the component contains 3, at most two other vertices are possible. Each such vertex supplies 3 once, and the capacity of 3 is two. The only possible predecessor of 3 in this walk is 13 since $F(3)=13$. Then $F(13)=3\cdot61$ makes 61 the only possible third vertex by strong connectivity. As $F(61)=3\cdot13\cdot97$, every entry is at most $1/2$, a bound inherited by every positive power by substochasticity.

Otherwise all members are $1\bmod3$. Every supplier $q$ in this component pays a factor of 3 outside it. Thus with $h_q=\log q$,
$$
 \prod_i i^{2Q_{iq}}\le F(q)/3<q^2,\qquad
 h^\top Q<h^\top,\qquad h^\top Q^t\le h^\top\quad(t\ge0).
$$

Follow rows with one full supplier. Each step strictly increases the prime since $y^2\mid F(q)$ implies $q>y$. If all $n$ steps are of this form no return is possible. A row with mass below one leaves return probability at most $1/2$. Otherwise the first different row is a split at $y\ge p$ with distinct suppliers $q_1<q_2$. We have
$$
 q_1^2>y,\qquad q_2>y .
$$
The first follows from $y\mid F(q_1)/3$. For the second, if both were below $y$ they would be the two distinct roots of $F$ modulo $y$. Then $q_1+q_2+1=y$, impossible modulo 3. Neither supplier can equal $y$.

Let $t$ be the remaining time after this split and $f_i=(Q^t)_{q_i p}$. The height inequality gives
$$
 f_1\log q_1+f_2\log q_2\le\log p.
$$
For a positive return this implies $f_1/2+f_2<1$. The return probability is $(f_1+f_2)/2<3/4$ since $f_1\le1$. Its denominator divides $2^n$, proving the stated inequality. No choice of disjoint routes is made.

## What survives if higher powers intervene?

Let $P$ be the full walk in [Returns](RETURNS.md). Let $D$ consist of starting squares whose deterministic full-square steps eventually reach a prime $y$ supplied by two distinct squares. Every step before this split is deterministic in the full walk as well. Now the two suppliers can have arbitrary residues modulo 3. For any $K\ge1$ we have the simultaneous bound
$$
 \sum_{p\in D} 2\log p\,\left(\max_{1\le n\le K}(P^n)_{pp}-3/4\right)_+
 \le (K-1)\log2 .                                                    \tag{1}
$$
Unlike the square-only result, all later transitions may pass through arbitrary powers and the Euler prime.

Here are the needed size facts. If $q_1<q_2$ are two distinct odd prime suppliers at $y$, then $q_2^2>y$ and $q_1^2q_2>y^2$. For $q_2<y$ the root sum gives $q_2\ge y/2$. Equality $F(q_1)=y$ would imply $q_2=q_1^2$, impossible. Hence $F(q_1)\ge3y$ and $q_1^2>2y$. This proves both facts since the existence of two smaller odd primes forces $y>4$. If $q_2>y$ and $q_1^2>y$ both are immediate. Otherwise $F(q_1)=y$, since $F(q_1)<2y$ and $y$ divides it. The two roots below $y$ are $q_1$ and $q_1^2$, both odd. An odd supplier above $y$ must be greater than $2y$, while $q_1^2>y/2$.

With $h_i=a_i\log i$ now, set $d^\top=\sum_{u=0}^{K-2} b^\top P^u$, using (3) of Returns. Then $\sum_i d_i=(K-1)\log2$ and $h^\top P^t\le h^\top+d^\top$ for any $0\le t<K$. If $x=(P^n)_{pp}>3/4$ we must have passed the split. Write $x=(f_1+f_2)/2$ as before with $P$ in place of $Q$. Since $f_1\le1$,
$$
 h_p+d_p\ge h_{q_1}f_1+h_{q_2}f_2
 \ge h_{q_1}+\tfrac12 h_{q_2}+2(x-3/4)h_{q_2}
 > h_p+(x-3/4)h_p .
$$
Use the same $d_p$ for all times and sum the positive excesses. This proves (1).

For fixed $p$ the first-hit version has a time-independent right side $\log2$ in place of $d_p$, by [the renewal note](layers/RENEWAL.md). The more general [frontier argument](RETURNS.md) does not require a square split. It gives a different bound. No estimate here treats failure to return as escape from the graph.
