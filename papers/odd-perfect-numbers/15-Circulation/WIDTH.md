# Prime factors after deleting divisor sums

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. Statements

Write $\sigma(n)$ for the sum of all positive divisors of $n$, $I(n)=\sigma(n)/n$ and $\omega(n)$ for the number of distinct prime divisors. Limits below refer to **every** sequence of odd integers $N\to\infty$ with $\sigma(N)=2N$. No existence or infinitude is presumed. Put $a_p=v_p(N)$. There is one prime $E$ of odd exponent, since the total 2-adic valuation of the divisor sums is one.

Draw an arrow from $p$ to each odd prime dividing $\sigma(p^{a_p})$. This direction follows factors from supplier to recipient. It reverses the walk used to trace a demanded copy to its source.

**Theorem 1.** Fix any integer $h\ge0$. Delete at most $h$ primes and their incident arrows. The number of distinct remaining recipients tends to infinity uniformly in the deletion. Equivalently, for a product $Y$ of the deleted exact prime powers and $X=N/Y$,
$$
 W=\gcd(X,\sigma(X)),\qquad
 \min_{\omega(Y)\le h,\;Y\mid N,\;\gcd(Y,N/Y)=1}\omega(W)\longrightarrow\infty .
 \tag{1}
$$

The graph conclusion holds even if, at each ordinary source $p$, we choose **any one** prime $\ell_p\mid a_p+1$ and keep only factors of $1+p+\dots+p^{\ell_p-1}$. In particular the number of vertex-disjoint ordinary arrows must tend to infinity. The proof uses published results on geometric sums and requires no conjectural height inequality.

**Theorem 2.** For the largest prime $P$ of $N$,
$$
                        P^3=o(N).                                \tag{2}
$$
Thus for every fixed $\epsilon>0$ only finitely many odd perfect numbers can have a prime cubing to at least $\epsilon N$. The proof gives no practical cutoff. A [quantitative estimate](RATE.md) gives a rate. For the two largest primes $b<c$ the [pair argument](pairs/README.md) also gives $b^5=o(N)$ and $(bc)^2=o(N)$.

These statements do not exclude an isolated odd perfect number. The deductions are mathematical arguments separate from the accompanying learning experiments.

## 2. Concentration of reciprocal mass

We use Tomohiro Yamada, [On finiteness of odd superperfect numbers](https://doi.org/10.5802/jtnb.1121), *J. Théorie des Nombres de Bordeaux* 32 (2020), 259–274, [Theorem 1.6, Remark 3.4 and §8](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf). The relevant theorem treats the prime factors of an arbitrary integer with a bounded number of primes in its divisor sum. Our auxiliary integer need not be perfect or superperfect.

**Lemma.** Suppose each member of a varying finite set of odd primes $p$ is assigned an odd prime $\ell_p$, and the product of all $G_{\ell_p}(p)=1+p+\dots+p^{\ell_p-1}$ has at most $K$ distinct prime factors, where $K$ is fixed. On a subsequence, apart from a bounded number of primes, the sum of $1/p$ tends to zero.

**Proof.** Use Yamada's theorem with $\prod p^{\ell_p-1}$. On a subsequence the number $k\le K$ of different output primes is fixed. Write them as $q_1<\dots<q_k$ and arrange that each is constant or tends to infinity. Assign each source to the largest $q_r$ dividing its selected sum. It belongs to Yamada's $S_{r,\ell_p}\subseteq S_r$. When $q_r$ tends to infinity, Theorem 1.6 leaves at most $r$ bases below a threshold and bounds the **entire** reciprocal sum above that threshold by a quantity tending to zero. Keep those at most $r$ exceptions.

For fixed $q_r$, all smaller outputs are fixed too. Each length $\ell=\ell_p$ is bounded. Indeed a prime divisor of $G_\ell(p)$ different from $\ell$ gives multiplicative order $\ell$ for $p$ modulo that divisor. Such a divisor exists, since $\ell$ can divide the sum only when $p\equiv1\bmod\ell$, then with valuation exactly one by binomial expansion, and $G_\ell(p)>\ell$. Thus $\ell\le q_r-1$. For a fixed length greater than two and fixed finite output support, only finitely many bases occur by Remark 3.4 of the same paper. Keep all of them. The empty family is harmless. Summing over the finitely many indices proves the lemma.

## 3. A contradiction using exact abundancy

Suppose the assertion fails along a sequence, even for the graph with one length selected at each ordinary prime. Discard the Euler prime and the deleted vertices. Every selected sum divides that source's full divisor sum. Its prime divisors lie among the bounded list of remaining recipients, the deleted primes and the Euler prime. Apply the lemma. After restoring the deleted primes and $E$, there is a list of at most a fixed number of components such that the rest contribute $o(1)$ to $\log I(N)$, since
$$
                   0<\log I(p^a)<\frac{1}{p-1}\le\frac{3}{2p}.
$$

Pass to a further subsequence with a fixed number of retained positions, ordered by prime. Each base is fixed or tends to infinity. For each fixed base its exponent is fixed or tends to infinity. Bases tending to infinity contribute a limiting factor one. This gives a rational identity
$$
          2=\prod_{\text{fixed powers }p^a} I(p^a)
                 \prod_{\text{fixed primes }p,\;a_p\to\infty}
                          \frac{p}{p-1}.                          \tag{3}
$$
The first product has 2-adic valuation at most one, as it is a subproduct of actual components. Each factor of the second product has strictly negative 2-adic valuation. Hence the second product is empty. The fixed powers alone would therefore form a fixed perfect divisor of $N$. For large $N$ it is proper, contrary to strict increase of abundancy under proper divisibility. Only the rational identity **after** taking a real limit is used for the valuation comparison.

For the full graph the remaining recipients are precisely the primes of $W$. For the matching assertion, a bounded maximal collection of disjoint arrows gives a bounded vertex cover by taking both endpoints of every arrow. Delete those endpoints and $E$ to contradict the result. In fact for fixed $h$ and all sufficiently large $N$, every set of $h$ possible recipients misses some positive total reciprocal mass of ordinary sources, uniformly in the set and the selected lengths. Otherwise the sources with all selected outputs inside that set satisfy the lemma and the missed mass tends to zero, giving (3) again.

## 4. The size of the internal product

Let $A=\gcd(Y,\sigma(Y))$. Each odd copy from $\sigma(Y)$ lands in $Y$ or $X$ and their prime supports are disjoint. At a prime of $Y$ its valuation cannot exceed demand. At a prime of $X$ it supplies exactly the part missing from $\sigma(X)$. Consequently, with $\eta=1$ if $E\mid Y$ and $0$ otherwise,
$$
 \sigma(Y)=2^\eta A X/W,\qquad
 N=\frac{Y\,\sigma(Y)W}{2^\eta A}\ge\frac{Y^2 W}{2A}.            \tag{4}
$$
This is the cut identity of [FM33](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/12-Cancellation/Exact-cut-denominators-2026-12-23-FM33.md) in product form. For a bounded collection of components with no internal arrows, $A=1$ and hence $Y=o(\sqrt N)$. In particular this holds uniformly for each exact prime power.

## 5. Why the cube appears

A prime $q$ with exponent at least two satisfies $q^4\le2N$ by (4) for a singleton. It remains to handle the Euler prime $q$ at exponent one. It has a unique supplier $p^a$. Write
$$
 \sigma(p^a)=qm,\quad k=v_p(q+1),\quad Y=qp^a,\quad X=N/Y .
$$
Here $k\le a$, $q$ occurs once in $\sigma(p^a)$, and $A=qp^k$. Formula (4) gives
$$
 \frac{N}{q^3}
 =\frac{q+1}{2q}\frac{m^2W}{p^k I(p^a)}.                        \tag{5}
$$
When $k>0$, $(p-1)qm=p^{a+1}-1$ gives $(p-1)m=1+t p^k$ with $t$ a positive integer. Modulo $p-1$ this forces $t\ge p-2$. Hence $m/p^k>1/2$ for every $k$, including zero. Since $I(p^a)<3/2$,
$$
                        \frac{N}{q^3}>\frac{mW}{6}.
$$
Apply (1) with just two deletions. Then $W\to\infty$, which proves (2).

A separate [finite-size argument](escape/README.md) gives $q^3<2.00000021 N$ and treats the exceptional three-class configuration. For comparison, the classical bound $P^3<3N$ of Acquaah and Konyagin and the two-prime bounds of Zelinsky are discussed in [Zelinsky's paper](https://arxiv.org/abs/1810.11734). We have not established priority for the deductions here. The matching conclusion concerns edges. The [project's conditional result on disjoint triples](https://github.com/jacobalansussman/mathslop/blob/8459d2d5aa0658dc61d2ba3e92684a60741666fa/papers/odd-perfect-numbers/05-Harmonic/Forks.md) requires two different recipients at one source and is stronger in that respect.
