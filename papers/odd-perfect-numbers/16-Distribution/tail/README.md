# How much reciprocal mass can a fixed number of multiplicative directions carry?

Jacob Sussman · AI-assisted mathematical draft for review · 30 December 2026

This argument uses exact geometric sums. It gives an upper bound on the mass of sources whose outputs consist of a small cofactor and a part in a low-rank multiplicative group. It also explains why a count of recipients by itself is too weak. Even a single direction can involve arbitrarily many different prime factors.

## 1. A uniform upper bound

Let $G_n(x)=1+x+\cdots+x^{n-1}$. For a subgroup $\Gamma$ of the positive rationals, its rank means the dimension over $\mathbb Q$ of the span of the prime valuation vectors of its elements. Fix $r\ge1$, $A\ge0$ and $0<\epsilon\le1$. A prime $p$ qualifies if it is odd and there exists **any** odd $n\ge3$ for which
$$
 G_n(p)=w\gamma,\qquad 1\le w\le p^A,\qquad
 \gamma\in\Gamma,\quad \gamma\ge p^\epsilon,                       \tag{1}
$$
where both factors are integers. No coprimality is imposed. The group may change with the problem instance.

**Proposition.** For every $\Gamma$ of rank at most $r$ and all $X\ge3$ there is a uniform estimate
$$
 \#\{p\in[X,2X):p\text{ qualifies}\}\ll_{r,A,\epsilon}X^{1-\delta},
 \qquad \sum_{\substack{p\ge X\\p\text{ qualifies}}}\frac1p
                \ll_{r,A,\epsilon} X^{-\delta}                    \tag{2}
$$
for some $\delta=\delta(r,A,\epsilon)>0$. For groups supported on at most $r$ primes the count improves to
$$
                 O_{r,A}\big(X^{1-\epsilon}(\log X)^{O_r(1)}\big).
                                                                    \tag{3}
$$
For $w=1$ the count is polylogarithmic even for general rank $r$.

For example, if $T$ is any list of at most $r$ primes, take $\gamma$ to be the full part of the sum on $T$. Except for the reciprocal tail in (2), **simultaneously for all odd lengths**, either the part on $T$ is below $p^\epsilon$ or the part outside $T$ exceeds $p^A$. The estimate allows the lengths, the target primes and their multiplicities to be arbitrarily large.

## 2. Separating very large sums

Choose one witness $(n_p,w_p,\gamma_p)$ per qualifying prime in $[X,2X)$. Write $H=\log(2X)$ and $h_p=\log G_{n_p}(p)$. We first prove that apart from $O_{r,A}(1)$ witnesses,
$$
                  h_p\le T=C_{r,A} H^{4r+4}.                    \tag{4}
$$

We use the following fixed-dimensional consequence of Matveev's lower bound, in [Yamada, Lemma 2.1](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=5). If a nonzero linear form $\Lambda$ in at most $s$ logarithms of integers $z_i\ge2$ has integer coefficients of modulus at most $B\ge2$, then
$$
         -\log|\Lambda|\ll_s \log(2B)\prod_i\log(2z_i).
$$
Put the largest argument last in the weighted version. The argument below adapts the elimination idea of Yamada's Lemma 4.1. Here the group may have many support primes, we have variable cofactors, and we do not assume comparable lengths.

Sort the rows with $h_p>T$ in increasing order of height. Increase $C_{r,A}$ as necessary, keeping $T\ge H$ and $T>2$. Each multiplicative dependence among at most $r+1$ of the $\gamma_p$ of heights at most $L$ has a nontrivial integer relation available with coefficients of modulus at most $r!(L/\log2)^r$. Indeed take a minimal dependent subset, project its independent rows onto a nonsingular coordinate minor, and use determinants. Each valuation entry is bounded by $L/\log 2$. The coefficients can be signed.

**All rows above the threshold are independent.** If they are dependent take a minimal dependence, of size at most $r+1$, with the bounded coefficients $c_p$ above. Use $L$ for its maximum height. Split the ordered dependence at its **last** jump from a height $M$ to one greater than $M^{4r+5}$. Call the rows after this jump high and the others low. If there is no such jump call every row high. With $m$ the minimum high height we have
$$
             \log L\le(4r+5)^r\log m .
$$
Keep the low logarithms unchanged in $\sum c_p\log\gamma_p=0$ and replace the high logarithms only, obtaining
$$
          \Lambda=\sum_{\rm low}c_p\log\gamma_p+
          \sum_{\rm high} c_p\big(n_p\log p-\log((p-1)w_p)\big).
$$
This form is nonzero. Indeed the original relation gives
$$
             \exp(-\Lambda)=\prod_{\rm high}(1-p^{-n_p})^{c_p}.
$$
If this product were one, moving the negative powers across the equality would give two equal rationals. Their reduced denominators divide products of powers of disjoint sets of primes, so both would be integers. At least one is strictly between zero and one. This proves nonvanishing even when bases divide other rows' cofactors. The modulus of $\Lambda$ is bounded above by $2(r+1)r!(L/\log2)^r e^{-m}$. Since $n_p\le1+L/\log3$, all coefficients are polynomially bounded in $L$ for fixed $r$.

If all rows are high, the lower bound for at most $2r+2$ logarithms gives
$$
                m\ll_{r,A} H^{2r+2}\log(2L)
                   \ll_{r,A} H^{2r+2}\log(2m).
$$
Using $\log(2m)\ll\sqrt m$ implies $m\ll_{r,A}H^{4r+4}$, contradicting the choice of $T$. If there are low rows, all arguments have logarithms $O_A(M)$ since $H\le T<M$. The same estimate with $M$ replacing $H$ gives $m\ll_{r,A}M^{4r+4}$. This contradicts $m>M^{4r+5}$ for sufficiently large $T$. At most $r$ rows exceed the threshold. This proves (4).

## 3. Counting the shorter sums

Project the valuation subspace onto at most $r$ prime coordinates on which projection is injective. Such a projection exists by a basis minor. Each projected valuation of an integral $\gamma_p$ with $h_p\le T$ lies between zero and $T/\log2$. There are at most $(1+T/\log2)^r$ distinct choices of $\gamma_p$ and at most $1+T/\log 3$ possible lengths. In particular for $w=1$ we get the asserted polylogarithmic count, since $G_n(p)$ is strictly increasing in $p$.

For other $w$ fix $\gamma,n$. We count roots using $p^n\equiv1\bmod\gamma$. Every prime dividing $\gamma$ is odd. The multiplicative group modulo an odd prime power $q^a$ is cyclic, so the number of roots there equals $\gcd(n,q^{a-1}(q-1))$. If $\gamma$ has at most $r$ prime divisors, there are at most $n^r$ residue classes and at most $n^r(1+X/\gamma)$ bases in the interval. This proves (3).

For arbitrary support put $\alpha=\epsilon/4$. If $\gamma$ contains a prime $q\ge X^\alpha$, use at most $n$ classes modulo $q$, giving $O(n X^{1-\alpha})$ bases. Otherwise multiply prime factors with multiplicity until obtaining a divisor $D$ with $X^\alpha\le D<X^{2\alpha}$. Write $L_0=\log X$ and fix $K=4r+6$, so $n\le L_0^K$ for large $X$. By the Chinese remainder theorem the root count modulo $D$ is at most
$$
                      n\prod_{q\mid D}\gcd(n,q-1).                \tag{5}
$$
Indeed the extra factors $q^{v_q(n)}$ have product at most $n$.

Call a prime in (5) exceptional when $(q-1)/\gcd(n,q-1)<\sqrt{L_0}$. There are at most $\sqrt{L_0}\,\tau(n)$ such primes by writing $q-1=ab$ with $a\mid n$ and $b<\sqrt{L_0}$. Here $\tau(n)$ counts divisors and $\tau(n)\ll_K n^{1/(4K)}\le L_0^{1/4}$ up to a constant. This elementary divisor estimate follows by bounding $j+1\le q^{j/(4K)}$ for all large primes $q$ and absorbing the finitely many other local constants. Each exceptional prime is at most $1+L_0^{K+1/2}$, so their product is $X^{o(1)}$. For the others
$$
 \gcd(n,q-1)\le\min(L_0^K,q/\sqrt{L_0})\le q^{1-1/(2K+1)}
$$
by geometric interpolation. Thus (5) is at most $D^{1-1/(2K+1)}X^{o(1)}$. Multiplying by $1+X/D$ and summing over the polylogarithmically many choices proves (2), for instance with $\delta=\epsilon/[8(2K+1)]$. The reciprocal estimate follows by summing over doubled intervals.

## 4. Consequences for odd perfect numbers

Write $a_p=v_p(N)$, $I(N)=\sigma(N)/N$ and $E$ for the unique prime of odd exponent. At each ordinary prime choose any divisor $n_p>1$ of $a_p+1$, possibly the full length. Let $M$ be the matrix of valuations of $G_{n_p}(p)$ at the primes of $N$. Each selected output divides $\sigma(p^{a_p})$.

**Unbounded rational rank.** Along any sequence of odd perfect numbers tending to infinity, the rational rank of $M$ tends to infinity uniformly in the choices, even after deleting boundedly many rows and columns. More strongly, for every fixed $r$, a positive reciprocal mass of ordinary sources must have outputs outside any rank-$r$ subgroup, uniformly for sufficiently large $N$.

Suppose to the contrary that along some sequence the sum of $1/p$ outside a moving rank-$r$ group tends to zero. On a diagonal subsequence each fixed prime either disappears or persists. For each persistent prime fix its Euler status and let its actual exponent and, when ordinary, selected length separately be constant or tend to infinity. Each persistent ordinary output eventually belongs to the group, since the missed reciprocal mass tends to zero.

There are only finitely many persistent ordinary bases with length tending to infinity. Indeed take any finite number of these bases, put $X$ above them all and repeat the large-height argument with $w=1$. The proof in Section 2 uses only the upper bound $p\le2X$. For sufficiently late members of the sequence all these rows exceed the same threshold, so their number is at most $r$.

The outputs from persistent bases with fixed selected lengths together have rank at most $r$, by considering arbitrary finite subsets. They all have support contained in the finite union of supports of a rational row basis. The primitive divisor theorem bounds $n_p$ by the largest supporting prime, since $n_p$ is odd and $p\ge3$. Fixed length and fixed finite support then give finitely many bases, by [Yamada, Lemma 2.3 and Remark 3.4](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf). In particular only finitely many bases persist.

Apply (2) with $w=1$. The contribution of nonpersistent captured primes to $\log I(N)$ tends to zero, by cutting at an arbitrary fixed threshold and then sending the threshold to infinity. The missed contribution tends to zero as well, since $\log I(p^{a_p})\le 3/(2p)$. A moving Euler prime contributes $o(1)$. The remaining finite list would give a product equal to 2 of fixed factors $I(p^a)$ and limits $p/(p-1)$ for growing exponents. The [deletion argument, §3](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation/WIDTH.md) excludes both possibilities. Each infinite-exponent factor reduces the 2-adic valuation below one, while fixed powers alone would form a perfect proper divisor.

Deleting a row or column lowers rank by at most one. Allowing any fixed bound $w\le B$ in the capture statement also preserves the conclusion, by adjoining the finitely many primes at most $B$ to the group. This last step cannot be used for arbitrary growing cofactors.

**Growing cofactors and moving targets.** Suppose instead that the least integer greater than one in the varying group tends to infinity (take this minimum as infinity if none exists). For any fixed $A,\epsilon$ a positive reciprocal mass of ordinary sources must fail (1) for their selected lengths. Indeed the same diagonal argument works with (2). For each persistent ordinary prime every witnessing length must tend to infinity, since $G_n(p)\ge\gamma$ and the least possible $\gamma$ tends to infinity. Section 2 then allows at most $r$ persistent ordinary primes. Thus once again the limiting abundancy identity is impossible.

In particular a bounded list of recipient primes all tending to infinity must, on a positive reciprocal mass of sources, receive less than $p^\epsilon$ of the selected output or leave more than $p^A$ outside the list. For the full lengths there is a further case where moving targets are unnecessary. If every persistent prime on the diagonal subsequence has bounded exponent, even groups with small fixed elements cannot capture all but vanishing reciprocal mass under (1). Otherwise pass to a subsequence fixing the witnesses for each persistent prime, which is possible since each full length is fixed. All persistent $\gamma$ have finite joint support by the basis argument. Each prime in this support must persist in $N$ by exact valuation balance. Its bounded exponent limits how many persistent ordinary rows it can receive, leaving only finitely many such rows in total. This leads to the same contradiction.

**A least-prime consequence.** Let the smallest prime $Y$ of $N$ tend to infinity. Delete any bounded number of exact components, write $X$ for the remaining product and $W=\gcd(X,\sigma(X))$. Then
$$
                         \log W\ge (2-o(1))Y^2.                 \tag{6}
$$
For each remaining ordinary prime use the full length. In (1) take $\gamma$ to be the part of the output supported on the deleted primes. Fix $0<\epsilon<1$. Since $G_{a_p+1}(p)>p^2$, any row with $w\le p^{2-\epsilon}$ qualifies with $A=2$. Its contribution, summed over all such rows, is $O(Y^{-\delta})$. Omitted components and the Euler prime contribute $O(1/Y)$. The other bases $S$ therefore satisfy
$$
 \sum_{p\in S}\frac1p\ge\log2-o(1/\log Y),\qquad
 \log W\ge(2-\epsilon)\sum_{p\in S}\log p.
$$
The first inequality uses $\log I(p^{a_p})=1/p+O(1/p^2)$, the second that the product of the surviving $w$ divides $W$ by exact valuation balance.

For fixed $0<c<1$, summation by parts in the [prime number theorem with classical error, §3.2](https://cs.uwaterloo.ca/journals/JIS/VOL18/Deleglise/deleglise3.pdf#page=8) gives
$$
 \sum_{Y\le p\le cY^2}\frac1p
 =\log2+\frac{\log c}{2\log Y}+o(1/\log Y).
$$
This is smaller than the required mass for large $Y$. Since $p\log p$ increases, replacing primes in that interval by primes further out at equal or greater reciprocal mass can only raise the log cost. Thus $\sum_{p\in S}\log p\ge(c-o(1))Y^2$ by the same prime number theorem. Letting $c$ tend to one and $\epsilon$ to zero proves (6).

For the largest prime $P$, (6) also implies $\log(N/P^3)\ge(2-o(1))Y^2$. At Euler exponent one with $P=E$, delete $P$ and its unique supplier and use $N/P^3>W/6$ from the linked deletion argument. Otherwise delete $P$ alone and use $N\ge P^4W/2$.

## 5. Scope and checks

The rank here is over the rationals. Nothing in this proof establishes the analogous result modulo two. The tail bound excludes concentration into low rank. It allows groups growing in rank and does not prohibit globally distributed circulation. The adjacent [checker](check.py) tests the elementary reductions and rank controls. It does not verify the analytic inputs or the unbounded statements. No priority claim is made.
