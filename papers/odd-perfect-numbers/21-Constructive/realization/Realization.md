# Which supplier graphs can actual divisor sums realize?

Jacob Sussman · AI-assisted research draft · 31 December 2026

**Result.** Every finite directed graph without loops occurs as the full internal divisibility graph of some odd square. This includes arbitrary directed cycles. There are realizations with no internal surplus and with the complement inequality. For four vertices we also verify all 4,096 patterns with unit multiplicities, adding five isolated vertices to bring three abundancy ratios within $10^{-9}$ of 2. None gives an odd perfect number.

[Exact checker](check.py) · [Output](replay.txt) · [Prime search](search.py)

## 1. Problem and scope

For an odd square $Y=\prod_i p_i^{a_i}$, let $n_i=a_i+1$ and $s_i=\sigma(p_i^{a_i})$. The arrow $i\to j$ is present precisely when $p_j\mid s_i$, with weight $v_{p_j}(s_i)$. This graph records only factors **inside** $Y$. Write
$$
 \frac{\sigma(Y)}{Y}=\frac AD,\quad (A,D)=1,\quad
 H=\log Y,\quad b=\log(A/D),\quad K=\log A.
$$
Write (C) for $\sigma(A)\le 2D$. If $(A,Y)=1$, then $\sigma(AY)/(AY)=\sigma(A)/D$, so equality in (C) would construct an odd perfect number. In the special prime completion case one seeks $A=2D-1$ prime.

[Paper XIII, §8 of the arithmetic tensor curve series](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/paper.tex#L2074-L2220) permits arbitrary nonzero rows in the indicated Tate extension construction. Here we ask which off-diagonal patterns of such a matrix arise from the valuations of real geometric sums. The results below use elementary arithmetic and classical prime distribution. They require no claim in that series. The diagonal exponents are free, and the construction does not prescribe or eliminate the exterior rows. These qualifications matter.

## 2. A finite certificate with exact valuations

Use the prime bases

$$
 (p_1,p_2,p_3,p_4)=(400000000006637,\;400000000039517,\;
 400000000141109,\;400000001985293).
$$

Put $m_j=(p_j-1)/4$, let $E=500000000000057$, and set $F=\{3,5,17,257,65537\}$. The checker proves primality of these 14 integers by trial division. For each $i\ne j$ it verifies
$$
 p_i\not\equiv1\bmod p_j,\quad
 p_i^{m_j}\equiv1\bmod p_j,\quad
 p_i^{m_j}\not\equiv1\bmod p_j^2.
$$
Since $m_j$ is prime, the order is precisely $m_j$. Given the desired graph on four labelled vertices, choose
$$
 n_i=\prod_{i\to j}m_j
$$
for a nonempty outgoing set, and $n_i=E$ otherwise. Form the odd square
$$
 Y=\prod_{f\in F}f^{E-1}\ \prod_{i=1}^4 p_i^{n_i-1}.
$$
All graph multiplicities are exactly 0 or 1 as specified. This follows by order and lifting the exponent, or by the direct modular tests for all 32 possible rows. Every row of length $n$ and base $p$ has $\gcd(n,p-1)=1$. Thus each prime divisor $q$ of that row has order $d>1$ for $p\bmod q$, with $d\mid n$. In particular $q\equiv1\bmod 2d$, since $q,d$ are odd. No such $q$ is a member of $F$. No row from $F$ can hit a listed vertex because $E>\max p_i$. This proves isolation and $(A,Y)=1$, since every internal target receives at most three copies.

**Uniform estimates.** For a row of base $p$ and a fixed order $d$, its distinct factors $q$ of that order have product at most $p^d$. There are at most $L=d\,\operatorname{bitlength}(p)$ of them. In increasing order the $j$th satisfies $q-1\ge 2dj$. Their contribution to $\log(\sigma(A)/A)$ is bounded by
$$
 \sum_q\frac1{q-1}\le\frac{1+\log L}{2d}
 \le\frac{1+\operatorname{bitlength}(L)}{2d}.
$$
This uses $\sigma(q^a)/q^a<q/(q-1)$ for every exponent. Sum the last bound over all nontrivial divisors of each length and all rows, allowing overcounting, and call the result $U$. For $B=\prod_{p\mid Y}p/(p-1)$ one has
$$
 B(1-9/2^{48})<\sigma(Y)/Y<B,\qquad
 \sigma(A)/A\le e^U\le1/(1-U)
$$
since each row length exceeds 48 and $U<1$. Using rational arithmetic, [check.py](check.py) verifies for **all 4,096 graphs** that
$$
 2-10^{-9}<\frac{\sigma(Y)}Y\le\frac{\sigma(A)}D<2-10^{-10},
 \qquad 2-10^{-9}<\frac{\sigma(EY)}{EY}<2-10^{-10}.
$$
The second number $EY$ has Euler's prime-exponent shape since $E\equiv1\bmod4$ and $E\nmid Y$. The first completion $AY$ need not have that shape. Running `python3 check.py` with Python 3.10 or later checks these bounds without writing out any giant number. The optional `python3 search.py` uses SymPy to rediscover the four large bases.

**Why the decimal closeness is misleading.** The five fixed factors already give $\prod_{f\in F}f/(f-1)=2-2^{-31}$. This accounts for most of the accuracy. No factor 3 is supplied, so $D\ge3^{E-1}$ and $2D-A>D/10^{10}$. The prime completion test would require this last integer to equal **one**.

## 3. Arbitrary finite graphs, including cycles

**Theorem.** Fix $k\ge1$. For arbitrarily large $z$ there exist increasing primes $p_1,\ldots,p_k>z$ on which every directed graph without loops on these vertices can be realized by suitable even positive exponents. The support does not change with the graph. Each desired multiplicity on $i\to j$ can be any integer at least a support-dependent $c_{ij}\ge1$, independently. For $i>j$, $c_{ij}=1$. The exponents can all be taken arbitrarily large. The construction satisfies $(A,Y)=1$, all exterior primes exceed $z$, and
$$
 1< A/D\le\sigma(A)/D=1+o_k(1)\qquad (z\to\infty).
$$
Thus (C) holds eventually. There is no general unit-multiplicity claim on increasing arrows.

### 3.1 Choosing compatible prime bases

We impose $p_i\equiv5\bmod8$ and write $m_i=(p_i-1)/4$. These odd numbers have all prime factors $>z$, are pairwise coprime and are coprime to every $p_j$. We require each $p_i$ to be a nonidentity fourth power modulo each $p_j$ for $i\ne j$. It follows that $1<d_{ij}=\operatorname{ord}_{p_j}(p_i)\mid m_j$. In addition we arrange
$$
 c_{ij}=v_{p_j}(p_i^{m_j}-1)=1\quad(i>j),
 \qquad \log p_i=O_k(z).
$$
Take $z>10$. Given the earlier primes, choose a new prime $p$ congruent to 5 modulo 8 and to $-1$ at every odd prime $\le z$ and every prime dividing an earlier $m_j$. At each earlier $p_j$ prescribe a nonidentity fourth power, and lift it modulo $p_j^2$ to a residue $>p_j$ avoiding $x^{m_j}=1\bmod p_j^2$. There is just one forbidden lift since the derivative is a unit. These Chinese remainder requirements are compatible and make the list increasing. Denote the class by $a\bmod M$ with $M$ the product of the coprime moduli.

To impose fourth powers in the opposite direction also require $p$ to split completely in
$$
 L=\mathbb Q(\mathrm i,\sqrt[4]{p_j}:\ j\text{ earlier}).
$$
Over $\mathbb Q(\mathrm i)$ the Galois group is the product of independent cyclic groups of order four. Indeed adjoining each new root has degree four by Eisenstein at a prime above its base, which is unramified in the preceding field by the polynomial discriminants. All fourth roots of unity are already present. Complex conjugation fixes the chosen real fourth roots and acts by inversion on the group. The commutator subgroup is therefore its subgroup of squares. The maximal abelian subfield over $\mathbb Q$ is $\mathbb Q(\mathrm i,\sqrt{p_j}:j\text{ earlier})$. This lies in $\mathbb Q(\zeta_M)$ since $4p_j\mid M$ and $p_j\equiv1\bmod4$. Hence it is exactly the intersection of $L$ with that cyclotomic field. The automorphism $\zeta_M\mapsto\zeta_M^a$ fixes the intersection by the quadratic residue conditions and $a\equiv1\bmod4$. It extends to an automorphism of $L(\zeta_M)$ fixing $L$. Its conjugacy class gives the required splitting and congruences.

**Size control.** Use [Thorner and Zaman, Theorem 1.1](https://arxiv.org/pdf/1604.01750#page=3) with base field $\mathbb Q$, full extension $L(\zeta_M)$ and abelian subgroup fixing $L$, which meets this conjugacy class. The degree $[L:\mathbb Q]$ is bounded in terms of $k$. By induction $\log M=O_k(z)$, using $\sum_{r\le z,\ r\ {\rm prime}}\log r=O(z)$. The discriminant of $L$ has logarithm $O_k(z)$ by using the integral power-product basis of the order generated by the displayed radicals and $\mathrm i$. Its conjugate entries have log size $O_k(z)$ and the field discriminant divides the order discriminant. Each character of the abelian subgroup extends to a character of $(\mathbb Z/M)^\times$ since it is a subgroup of this finite abelian group. On ideals coprime to $M$ the character acts through the ideal norm modulo $M$, so its conductor divides $M\mathcal O_L$. Thus the largest conductor norm is at most $M^{[L:\mathbb Q]}$. The cited least-prime estimate now gives $\log p=O_k(z)$, closing the induction. This step uses no Riemann hypothesis.

### 3.2 Lengths and valuations

For $i\ne j$ put $c_{ij}=v_{p_j}(p_i^{m_j}-1)$. Choose an odd auxiliary prime $\ell>z$ coprime to all bases and all $m_j$, with $\log\ell=O_k(z)$. For example take a prime factor of one plus the product of all primes at most $z$, all bases and all $m_j$. Given desired arrow multiplicities $e_{ij}\ge c_{ij}$, set
$$
 n_i=\ell^{T_i}\prod_{i\to j}m_j p_j^{\,e_{ij}-c_{ij}},\qquad a_i=n_i-1,
$$
where $T_i$ are sufficiently large positive integers. For a missing arrow $i\to j$ we have $\gcd(n_i,m_j)=1$, so $d_{ij}\nmid n_i$ and there is no delivery. For a prescribed arrow, $p_j\nmid p_i-1$ and $m_j\mid n_i$. Lifting the exponent gives
$$
 v_{p_j}(s_i)=c_{ij}+v_{p_j}(n_i/m_j)=e_{ij}.
$$
Take $a_j$ at least the requested incoming total at each target to ensure $(A,Y)=1$. All primes dividing any length exceed $z$, so all factors of all rows exceed $z$, by the order criterion or by the order-one case $q\mid n_i$. The fixed number of large bases ensures $A/D=1+O_k(1/z)$.

### 3.3 Bounding the abundance of the exterior factors

We show $\log(\sigma(A)/A)=O_k((1+\log\log z)/\log z)$ uniformly in the requested multiplicities and $T_i$. Each length $n$ has $\log\operatorname{rad} n=O_k(z)$. For its prime factors $r$ one therefore has
$$
 \sum_{r\mid n}\frac1r=O_k(1/\log z),\qquad
 \sum_{r\mid n}\frac{\log r}{r}=O_k(1).
$$
In these two sums $r$ ranges over primes. Primes of order one cost at most $O_k(1/\log z)$ in the reciprocal sum. For each divisor $d>1$ of the length, use [the Brun–Titchmarsh inequality, Lemma 11.1](https://math.dartmouth.edu/~carlp/aks040111.pdf#page=36) to obtain
$$
 \sum_{\substack{q\le d^2z^2\\q\ {\rm prime},\ q\equiv1\bmod d}}
       \frac1{q-1}
 \ll\frac{1+\log\log(dz)}{\varphi(d)}.
$$
Indeed in $2^j d<q\le2^{j+1}d$ the cost is $O(1/((j+1)\varphi(d)))$ for $j\ge0$. Among factors of order $d$ in the row, the remaining primes $q>d^2z^2$ cost $O_k(1/(dz))$ since they divide $p_i^d-1$ of log size $O_k(dz)$.

For clarity the divisor sums needed to add these estimates are
$$
 \sum_{d\mid n,\ d>1}\frac1{\varphi(d)}=O_k(1/\log z),\qquad
 \sum_{d\mid n}\frac{\log d}{\varphi(d)}=O_k(1).
$$
The first follows by bounding the product of local sums by $\prod_{r\mid n}(1+r/(r-1)^2)$ and subtracting one. For the second expand $\log d$ into prime contributions and use $\sum_{j\ge1}j/\varphi(r^j)=O(1/r)$ on the marked prime. Now $\log\log(dz)\le\log\log z+(\log d)/\log z$. Adding over $d$ and the fixed number of rows proves the claim by $\log(\sigma(A)/A)\le\sum_{q\mid A}1/(q-1)$ over prime divisors. This proves the theorem.

## 4. The same supports impose a large denominator

Here is a limitation for **every** choice of positive even exponents on the supports of §3.1, even if the lengths are chosen differently. We claim
$$
 K\ \ge\ (H+b)/k-O(kH/z).
$$
At each internal target $p_j$ keep up to $a_j$ copies of this prime across the rows, keeping exactly $\min(a_j,v_{p_j}(\sigma(Y)))$. Write $W_{ij}$ for the log weight kept from row $i$ in column $j$. Discarded factors, including exterior primes, have log weight $K$. Write $h_i=a_i\log p_i$, $b_i=\log s_i-h_i$, $k_i$ for discarded log weight in row $i$, and $j_i$ for unfilled log weight in column $i$. Then
$$
 \sum_j W_{ij}=h_i+b_i-k_i,\qquad
 \sum_j W_{ji}=h_i-j_i,\qquad
 \sum_i j_i=K-b.
$$

A descending arrow $i>j$ needs $d_{ij}\mid n_i$. Every such $d_{ij}>z$ since $d_{ij}>1$ divides $m_j$. The baseline is one, so lifting at $d_{ij}$ gives $W_{ij}\le\log p_j+\log n_i\ll h_i/z$. Here $p_i>p_j>z$ and $(\log n_i)/(n_i-1)\ll(\log z)/z$. Write $B_-$ for total kept descending weight. Then $B_-\ll kH/z$. Each ascending arrow increases the index by at least one and each descending arrow decreases it by at most $k-1$. Consequently
$$
 H+b-K-kB_-\le\sum_{i,j}(j-i)W_{ij}
  =\sum_i i(k_i-b_i-j_i)\le(k-1)K.
$$
This proves the claim. For the specific lengths of §3.2 the loss is stronger still. Since each $n_i\ge \ell m_j$ for an outgoing arrow, even an ascending arrow carries at most $m_j\log p_i+\log n_i\ll h_i/z$. Thus $K/H\to1$ for fixed $k$ in that construction.

## 5. Relative abundance arbitrarily close to two

Fix any prescribed finite graph and any $\epsilon>0$. It can occur as an induced subgraph with isolated additional vertices in an odd square satisfying
$$
 (A,Y)=1,\qquad 2-\epsilon< A/D\le\sigma(A)/D<2.
$$
Choose a finite list of sufficiently large odd primes $f$ with $\prod_f f/(f-1)$ strictly between $2-\epsilon$ and 2. One can cross an intermediate threshold with small steps by divergence of the reciprocal prime sum. For a common prime $L>\max f$ form $Y_0=\prod_f f^{L-1}$. Its abundance tends to this product. Each prime factor of $\sigma(Y_0)$ has order $L$ for its row base, so it is $1\bmod 2L$. The harmonic bound of §2 gives $\sigma(\sigma(Y_0))/\sigma(Y_0)\to1$ as $L\to\infty$ for this fixed list. Therefore $\sigma(\sigma(Y_0))/Y_0<2$ for a suitable $L$.

Now use §3 with $z$ greater than every prime of $Y_0\sigma(Y_0)$. No cross-deliveries or common exterior primes occur between the two blocks. Both ratios multiply across blocks, and both graph ratios approach 1. This proves the assertion. The normalized defect can tend to zero while the integer $2D-A$ tends to infinity. In fact after fixing each core there is a strictly positive limiting relative gap, and $D$ can grow without bound on the graph block by §4.

**Conclusion.** Internal graph realization and even very accurate normalized abundance tests permit far more freedom than exact completion. For existence one still needs $\sigma(A)=2D$ or another exact completion. These constructions give no such example.
