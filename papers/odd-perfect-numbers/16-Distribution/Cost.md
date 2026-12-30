# The cost of reducing the rank of divisor sums

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. A test that allows errors

Assume $N$ is odd with $\sigma(N)=2N$, and write $a_p=v_p(N)$. Exactly one prime $E$ has odd exponent, by the 2-adic valuation of the product of the divisor sums. At every other prime $p$, choose **any** divisor $n_p>1$ of $a_p+1$. Put

$$
 G_n(p)=\frac{p^n-1}{p-1},\qquad
 M_{pq}=v_q(G_{n_p}(p)),\qquad
 D_p(C)=\sum_{q\mid N}|M_{pq}-C_{pq}|\log q .
$$

The columns are the prime divisors of $N$. Each selected output divides $\sigma(p^{a_p})$ and is odd, so the product of the selected outputs divides $N$. We allow a comparison matrix $C$ of **signed integers** and take rank over the rationals. If a row of $C$ represents a fraction $\gamma_p=\prod q^{C_{pq}}$, then $G_{n_p}(p)/\gamma_p=u_p/w_p$ in lowest terms costs $D_p(C)=\log(u_pw_p)$. This permits both adding and removing factors. All logarithms are natural.

**Theorem A.** Fix $r$, $A>0$ and $0<\epsilon<1$. For every sufficiently large odd perfect $N$, uniformly in the choices of lengths and all $C$ of rank at most $r$,

$$
 \sum_{\substack{p\ne E\\ D_p(C)>\min(A,n_p-2-\epsilon)\log p}}\frac1p
        \ge c(r,A,\epsilon)>0 .                                      \tag{1}
$$

For example set $A=1-\epsilon$. Even after arbitrary signed edits costing at most $(1-\epsilon)\log p$ in each row, the rank must tend to infinity along any unbounded family. The same holds after any bounded number of row and column deletions. Restore the erased entries exactly at an additional rank cost of at most one per row or column. At $n_p=3$ the output costs just over $2\log p$, so this budget approaches half of the smallest possible scale.

**Theorem B.** Set aside the first $s$ prime powers of $N$ in increasing order of base, with $s$ fixed, and let their product be $B$. For $s=0$ take $B=1$. Put

$$
 Y=\min\{p:p\mid N/B\},\quad H=\log Y,\quad
 \Delta=2B/\sigma(B),\qquad X=Y^\Delta .
$$

For sufficiently large $Y$ and constants $c_0,c_1>0$ depending only on $s$, every signed integer matrix $C$ of rank at most $c_0H/\log H$ satisfies

$$
 \boxed{\displaystyle
 \sum_{\substack{p\ge X/e\\p\ne E}}D_p(C)\ \ge\ c_1 XH .}             \tag{2}
$$

Sums over rows use only primes dividing $N$. In particular at $s=0$ the cost is $\gg Y^2\log Y$. The [earlier size argument](https://github.com/jacobalansussman/mathslop/blob/3a2ae83fe5d165414055a608acf708ad36a51416/papers/odd-perfect-numbers/05-Harmonic/Horizon.pdf) already gives a bound of that order for $\log N$. The point of (2) is that an error of that order **remains** after the best fit by the indicated number of independent multiplicative patterns. We do not compare the error to a fixed fraction of $\log N$, which might be much larger.

Two companion estimates, [WeightedRank](https://github.com/jacobalansussman/mathslop/blob/081986b2363af9c064d4d840c99102d0dc128688/papers/odd-perfect-numbers/05-Harmonic/WeightedRank.md) and [Definable](https://github.com/jacobalansussman/mathslop/blob/081986b2363af9c064d4d840c99102d0dc128688/papers/odd-perfect-numbers/05-Harmonic/Definable.md), allow a whole target of unrestricted size to be erased in each row. The budgets here charge for every changed copy and allow changes at several targets. Neither rule contains the other in general.

## 2. A uniform bound for the tallest rows

Work with distinct odd primes $p\le 2U$, any odd $n_p\ge3$ and positive rational numbers
$$
              \gamma_p=G_{n_p}(p)\,w_p/u_p,\qquad
              \log(u_pw_p)\le b,\qquad b\ge1
$$
with $u_p,w_p$ positive integers. Let $R\ge1$ bound the rational rank of the valuation vectors of the $\gamma_p$. Put $L=\log(2U)$ for $U\ge3$. For a sufficiently large absolute $K$, at most $R$ rows satisfy

$$
     h_p=\log G_{n_p}(p)>T=\big[K(R+1)(L+b)\big]^{K(R+1)}.           \tag{3}
$$

This is a signed, dimension-uniform version of the [reciprocal tail argument](tail/README.md). Suppose the tall rows are dependent and choose a minimal dependence, with at most $d=R+1$ rows. Let $F$ be their largest height. Entries of the corrected vectors have absolute value at most $(F+b)/\log2$. Clearing a nonsingular minor gives coefficients $c_p\ne0$ of size at most $d!(4F)^d$ with $\sum c_p\log\gamma_p=0$.

Order these rows by height. Split just after the last jump from a height $M$ to one greater than $M^{8d}$. Call the rows after the split high, with minimum height $m$, and all preceding rows low. If there is no jump, all are high. Then $\log F\le(8d)^d\log m$, and each low height is below $m^{1/(8d)}$. Replace only the high logarithms by the main terms

$$
 \Lambda=\sum_{\rm low} c_p\log\gamma_p+
 \sum_{\rm high} c_p\big(n_p\log p+\log w_p-\log((p-1)u_p)\big).
$$

Since $\exp(-\Lambda)=\prod_{\rm high}(1-p^{-n_p})^{c_p}$, this form cannot vanish. Otherwise moving the negative powers to the other side gives equal fractions whose reduced denominators are coprime. Both would be integers, and at least one is strictly between zero and one.

Each high correction $|\log(1-p^{-n_p})|$ is at most $2e^{-m}$ since $p^{n_p}>G_{n_p}(p)$. Hence
$$
              m\le -\log|\Lambda|+O(d\log(dF)).
$$
Apply [Matveev's estimate as stated by Yamada, Lemma 2.1](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=5) to at most $3d$ integer logarithms, splitting each low rational into its numerator and denominator, skipping arguments equal to one. The high log heights are at most $L+b$. The two per low row are at most $m^{1/(8d)}+b$. Order the largest height parameter last and use $n_p\le1+F/\log3$. The log coefficient bound is $O(d\log(dF))$. Including the dimension constant gives

$$
 m\le \exp(O(d\log(2d)))\,(L+b)^{3d}m^{1/4}\log(2m).
$$

Indeed the low heights contribute at most $m^{2d/(8d)}$ beyond the common height factor, and the jump factor $(8d)^d$ has been absorbed. Using $\log(2m)\ll m^{1/4}$ contradicts $m>T$ for large enough absolute $K$. This proves (3).

## 3. A reciprocal tail for signed edits

Call a row inexpensive if it fails the strict test in (1). Its corrected fraction $\gamma_p$ is greater than $p^{1+\epsilon}$. In a dyadic interval $[U,2U)$ apply (3) with $R=\max(1,r)$ and $b=1+A\log(2U)$. Apart from at most $R$ rows, heights are polynomial in $J=\log U$ with fixed exponents. Project the corrected vectors to at most $r$ prime coordinates giving an injective projection on their span, using a basis minor. The coordinates are integers of modulus at most $(T+b)/\log2$. Thus there are only polynomially many choices in $J$ for $\gamma_p$ and $n_p$.

For each pair let $D$ be the reduced numerator of $\gamma_p$ and $n=n_p$. It is important that $D$ need not divide the output. In lowest terms $\gcd(u_p,w_p)=1$, so

$$
  D=\frac{G_n(p)w_p}{\gcd(G_n(p),u_p)},\qquad
  \frac{D}{w_p}\mid G_n(p),\qquad D/w_p>p^{1+\epsilon}.              \tag{4}
$$

Choose a fixed integer $k\ge2$ with $\log D,n\le J^k$ for large $U$. If any prime $q\ge U^{1/4}$ of $D$ divides the output, count at most $n(1+U/q)$ integers by $p^n\equiv1\bmod q$. There are $O(J^k)$ possible $q$.

Otherwise let $D_0$ be the part of $D$ on primes below $U^{1/4}$. For any fixed divisor $d'$ of $D_0$ between $U^{1/8}$ and $U^{1/2}$ the number of bases with $d'\mid G_n(p)$ is at most
$$
              U^{1-\rho+o(1)},\qquad \rho=1/[8(2k+1)].            \tag{5}
$$

Indeed the root count for $x^n\equiv1\bmod d'$ is at most $n\prod_{q\mid d'}\gcd(n,q-1)$ by cyclicity modulo odd prime powers. Primes with $(q-1)/\gcd(n,q-1)<\sqrt J$ number at most $\sqrt J\,\tau(n)\ll_k J^{3/4}$ by the elementary divisor bound $\tau(n)\ll_k n^{1/(4k)}$. They are at most $1+J^{k+1/2}$, so their product is $U^{o(1)}$. For all other primes $\gcd(n,q-1)\le\min(J^k,q/\sqrt J)\le q^{1-1/(2k+1)}$. Multiply by $1+U/d'$ to get (5).

To handle the varying lost factors put $\eta=\rho/3$ and fix an integer $m_0>2A/\eta+1$.

* If $D_0\le U^{m_0}$, it has $U^{o(1)}$ divisors by the divisor bound. By (4) multiply prime factors of $D/w_p$ until crossing $U^{1/4}$. This gives a divisor eligible for (5).
* If $D_0>U^{m_0}$, partition its prime factors with multiplicity, greedily stopping each block upon reaching $U^{1/4}$. Each completed block has product below $U^{1/2}$, so at least $m_0$ blocks are complete. Distribute the lost copies belonging to $w_p$ among the blocks and any unused factors. Some completed block loses a product at most $U^\eta$, since $w_p\le(2U)^A$. Its surviving part qualifies for (5). There are $O(J^k)$ blocks and at most $U^\eta$ possible lost products per block.

Summing these bounds over the choices proves, for some fixed $\delta>0$,
$$
             \sum_{\substack{p\ge Z\\p\ {\rm inexpensive}}}1/p
                      \ll_{r,A,\epsilon} Z^{-\delta}.               \tag{6}
$$
This follows by summing the per-interval count divided by $U$ on successively doubled intervals.

## 4. Why a fixed collection of primes cannot supply the limit

Suppose (1) fails along $N\to\infty$ with the indicated reciprocal mass tending to zero. Pass to a diagonal subsequence on which each fixed prime is absent eventually or persists, its Euler status is fixed if present, and both its true exponent and its selected length when applicable are separately fixed or tend to infinity. Each persistent ordinary prime must eventually be inexpensive. Fix its correction pair on a further diagonal subsequence since $u_pw_p\le p^A$.

At most $R$ persistent ordinary primes have growing selected length, by applying (3) simultaneously to any fixed finite list with $U$ above all its primes. For all persistent primes of fixed selected length the fixed corrected vectors have joint rank at most $r$, by considering arbitrary finite subsets. They therefore have a common finite support $S$ given by a basis. If $S$ is empty there are no such rows. Otherwise by (4) the part of $G_n(p)$ on $S$ satisfies
$$
               [G_n(p)]_S\ge G_n(p)/u_p>p^{n-1-\min(A,n-2-\epsilon)} .
$$

First $n$ is bounded in terms of $S,A$. For each $q\in S$, if $q$ divides the output, let $f$ be the order of $p$ modulo $q$. Then $f\mid n$, $f\le q-1$ and the odd-prime lifting formula gives $v_q(p^n-1)=v_q(p^f-1)+v_q(n/f)$. Hence $\log [G_n(p)]_S\le(\sum_{q\in S}q)\log p+|S|\log n$. Comparing with $(n-1-A)\log p$ proves the bound.

For each remaining $n$, the polynomial $G_n$ has degree $n-1\ge2$ and simple roots. By [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3), using exponent $(1+\epsilon/2)/(n-1)$, its $S$-part is $O_{S,n,\epsilon}(p^{1+\epsilon/2})$. This contradicts the lower bound $>p^{1+\epsilon}$ for all sufficiently large $p$. Thus there are only finitely many persistent primes.

By (6), the assumed vanishing missed mass and $\log(\sigma(p^a)/p^a)\le3/(2p)$, all other contributions to the logarithm of abundancy vanish in the limit. First cut at a fixed large $Z$ and then let $Z$ grow. A moving Euler prime contributes zero in the limit as well. The remaining fixed powers and growing powers at fixed primes would give the rational identity
$$
                 2=\prod_{\rm fixed}\frac{\sigma(p^a)}{p^a}
                        \prod_{\rm growing}\frac{p}{p-1}.
$$
The first product has 2-adic valuation at most one. Each growing power would contribute a strictly negative valuation, so none occurs. The fixed powers alone would then form a perfect proper divisor of $N$ for large $N$, impossible because abundancy strictly increases under proper divisibility. This proves (1).

## 5. How much reciprocal mass needs a large output?

We give the ingredients of the earlier size argument, pages 3–6, to make the dependence of (2) clear. For fixed $s$, $\Delta\le2$ and $\Delta\ge1+\epsilon_s$ with some $\epsilon_s>0$. Otherwise consider a sequence with the abundancy of $B$ tending to two. Pass to a subsequence in each of the $s$ positions with prime fixed or tending to infinity and, if fixed, exponent fixed or growing. The finite rational identity of Section 4 gives the same contradiction. Thus $X/e\ge Y$ for large $Y$. Put $\mathcal P=\{p\mid N:p\ne E,\ p\ge X/e\}$. Then

$$
                     \sum_{p\in\mathcal P}1/p\ge 1/(3H).             \tag{7}
$$

Indeed the mass for $p\ge Y$ is at least $(1-1/Y)\log\Delta$ from the abundancy of $N/B$. By partial summation from the prime number theorem with classical remainder, all primes between $Y$ and $X/e$ contribute $\log\Delta-1/(\Delta H)+O(H^{-2})$. The Euler prime costs at most $1/Y$.

Let $\lambda_p$ be the least prime factor of $a_p+1$ for ordinary $p$. For $U\ge X/e$ we need the bound

$$
        \sum_{\substack{p\in\mathcal P\cap[U,2U)\\\lambda_p\le M}}
                 1/p\ll_s M/H^2.                                   \tag{8}
$$

Here is a derivation. For each odd prime $\ell$ there is $T_\ell\ge\ell^8$ such that
$$
 (\ell-1)\theta(t;\ell,1)=t+O(t/\log^2 t)\quad(t\ge T_\ell),\qquad
 \sum_{\ell\le M}\log T_\ell\ll M.
$$
Here $\theta$ sums $\log q$ over primes $q\le t$ congruent to 1 modulo $\ell$. At stage $j\ge1$, mark $\ell\le2^{j/3}$ if the supremum on $[0,2^j]$ of $|\theta(t;\ell,1)-t/(\ell-1)|$ exceeds $2^j/((\ell-1)j^2)$. By [Bombieri–Vinogradov, Theorem 17 and Exercise 20](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) with exponent 6 the number marked up to $M$ is $O(M/j^4)$. The cost of removing prime powers over all eligible moduli is $O(2^{5j/6}j^2)$ and the ordinary prime number theorem error is absorbed even after summing with weight $1/(\ell-1)$. Set $\log_2 T_\ell=1+\lceil8\log_2\ell\rceil+\sum_{j:\ell\ {\rm marked}}j$. The two claims follow from the next dyadic endpoint and $\sum j^{-3}<\infty$.

For label $\ell=\lambda_p$, sieve integers in $[U,2U)$ by primes $q\le z=Y^\beta$, where $\beta>0$ is a small absolute constant. Exclude zero and, when $q>T_\ell$, $q\equiv1\bmod\ell$ and $q\nmid B$, exclude the $\ell-1$ residues of order $\ell$. They would give $q\mid G_\ell(p)\mid N$, impossible for these $q<Y$. Let $\nu(q)$ count exclusions. By partial summation of the estimate for $\theta$ with weights $1/t$ and $1/(t\log t)$,

$$
 \sum_{q\le z}\nu(q)\frac{\log q}q\ll\log z,\qquad
 \prod_{q\le z}(1-\nu(q)/q)^{-1}\gg_s
                   \log z\max(1,\log z/\log T_\ell).
$$

The zero classes supply at least the harmonic sum to $z$. If $z>T_\ell$, the extra log contribution is at least $\log(\log z/\log T_\ell)-O(1)-s$, since at most $s$ primes are omitted. Expand the product over squarefree integers with local weight $\nu(q)/(q-\nu(q))$. After normalization its mean $\log d$ is the first displayed sum. Taking $\beta$ small places at least half the weight below $Y^{1/4}$ by Markov's inequality. The [arithmetic large sieve, Theorem 45](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) with level $Y^{1/4}$ gives $O_s(U\log T_\ell/H^2)$ survivors. Summing over the labels proves (8).

Use $U_j=2^j X/e$ for $j\ge0$. Delete from each such interval the rows with $\lambda_p\le \alpha H2^{-j}$, for a small constant $\alpha>0$. By (7)–(8) we retain mass at least $1/(4H)$ on choosing $\alpha$ sufficiently small in terms of $s$. In these intervals $n_p\ge\lambda_p$ and $n_p-1\ge2\lambda_p/3$. Thus for $\kappa=\alpha/12$,

$$
 b_j=\kappa H^2 2^{-j},\qquad h_p=\log G_{n_p}(p)\ge8b_j.           \tag{9}
$$

This decreasing threshold is important. Applying the same fixed length cutoff on every interval would charge the sieve error infinitely many times.

## 6. Proof of Theorem B

Fix one $C$ as in (2) and $R=\max(1,\operatorname{rank} C)$. Among the retained rows from (9), call a row close if $D_p(C)\le b_j$. We show that their reciprocal mass is $o(1/H)$, uniformly in $C$.

In each interval set $U=U_j$, $L=\log(2U)$ and apply (3) with $b=1+H^2$, taking $\alpha<1$. The tall exceptions over all intervals cost at most $2eR/X$ in reciprocal mass. Consider the other rows.

**Intervals with $L\le H^3$.** Put $\xi=1/[8(s+1)]$. Choose $c_0$ sufficiently small in terms of $K,s$. Since $\log T=O(K(R+1)\log H)$ we have $1+T/\log3\le Y^\xi$ for all large $Y$, hence $n_p\le Y^\xi$.

If at least half the log output goes to the $s$ primes below $Y$, some such $q$ contributes a power at least $p^{1/s}$, because $h_p\ge2\log p$. This case is empty for $s=0$. Take the least power of $q$ at least $U^{1/s}$. For each length $n\le Y^\xi$ the congruence $p^n\equiv1$ modulo that power allows at most $n$ classes by cyclicity. Summing over lengths, the reciprocal cost in this interval is
$$
                      O_s\big(Y^{2\xi}(U^{-1}+U^{-1/s})\big).
$$

For the remaining rows restrict to columns $q\ge Y$ and multiply each by $\log q$. Let $V$ be the real row span of the resulting comparison matrix. Define
$$
 l_q=\sup_{0\ne v\in V}|v_q|/\|v\|_1,\qquad \sum_q l_q\le R,
$$
taking all scores zero for the zero space. To see the inequality, choose a basis maximizing the absolute determinant in fixed coordinates among tuples of vectors in the closed unit ball of $V$. Any unit vector has coefficients of modulus at most one in this basis by replacing one column. Thus $l_q$ is bounded by the sum of the absolute $q$-coordinates of this basis. Summing proves the inequality.

Let $S_p$ be the large-prime support of the true row, of weighted norm $m_p\ge h_p/2$. Its comparison row has norm at most $m_p+b_j$ and norm on $S_p$ at least $m_p-b_j$. For close rows (9) therefore gives

$$
                 \sum_{q\in S_p}l_q\ge
                    \frac{m_p-b_j}{m_p+b_j}\ge 3/5 .
$$

For a given $q\ge Y$, the number of possible bases hitting $q$ is at most $\sum_{n\le Y^\xi} n(1+U/q)$, again by the root count. Sum with weights $l_q$ and divide by $U$. The mass of close rows here is $O(RY^{2\xi-1})$ per interval. All these bounds remain $o(1/H)$ after summing over $O(H^3)$ intervals.

**Intervals with $L>H^3$.** For each close row of height at most $T$, its projected signed coordinates as in Section 3 have at most $O(T)$ choices apiece. There are at most $e^{2b}$ choices for the correction pair and $O(T)$ for the length. These data determine $G_n(p)$ and then $p$ by strict monotonicity. The log count is at most

$$
          2b+O\big((R+1)^2\log(K(R+1)(L+b))\big)=o(L),
$$

uniformly because $L>H^3$, $R=O(H/\log H)$ and $\log L/L$ decreases. Thus the count is at most $U^{1/2}$ for large $Y$. These intervals also cost $o(1/H)$ in total.

This leaves reciprocal mass at least $1/(5H)$ with $D_p(C)>b_j$. Since $p\ge 2^j X/e$, we have $b_j\ge\kappa H^2 X/(ep)$. Summation proves (2).

## 7. What survives a deletion

Delete any $h\le c_0H/(2\log H)$ complete prime powers and write $Z$ for the remaining product. Take $C$ equal to $M$ on all deleted rows and columns and zero elsewhere. It has rank at most $2h$. The product of the remaining selected factors after stripping deleted primes divides both $Z$ and $\sigma(Z)$ by exact balance. Thus

$$
                  \log\gcd(Z,\sigma(Z))\gg_s XH .                 \tag{10}
$$

For largest prime $P$ this gives $\log(N/P^3)\gg_s XH$. Indeed for $v_P(N)\ge2$ delete $P$ and use $N\ge P^4\gcd(Z,\sigma(Z))/2$. For exponent one delete $P$ and its unique supplier and use $N/P^3>\gcd(Z,\sigma(Z))/6$. Both cut inequalities are derived in [the deletion paper, Sections 4–5](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation/WIDTH.md).

These results allow additional rank and large errors. They leave open the possibility of many independent rows satisfying exact simultaneous balance. The integer restriction on comparison rows is essential to this proof. The analytic estimates and limiting arguments have not been formally verified.

