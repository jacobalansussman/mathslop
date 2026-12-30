# Ordinary primes that cannot reach a cycle

**Jacob Sussman** · AI-assisted proof draft for review

Suppose $N$ is odd, $\sigma(N)=2N$, $E$ is the prime with odd exponent $\alpha$ and $a_p=v_p(N)$, $n_p=a_p+1$ for $p\mid N$. Call the primes other than $E$ ordinary. The **ordinary graph** has just the ordinary primes, with an arrow $p\to q$ if $q\mid\sigma(p^{a_p})$. Let $C$ be the set of vertices from which there is no directed path to a directed cycle. A vertex on a cycle counts as reaching it.

## 1. Main results

**Theorem 1.** Suppose $3,7\nmid N$ and every ordinary length $n_p$ has all its prime factors in $\{3,7\}$. Then the following statements hold.

1. If $E\not\equiv1\bmod7$, then $|C|\le1$ for arbitrary $\alpha$. Any member $x$ of $C$ satisfies $a_x=2$ and $x^2+x+1=E$.
2. If $E>10^{6001}$ and at most five copies of $E$ come from the rows in $C$, then $|C|\le2$. When there are two members they consist of a sixth-power base $z$ and a square base $x$, with
$$
      \Phi_7(z)=E^k,\qquad x^2+x+1=z^b E^c,\qquad
      k\in\{1,5\},\quad 1\le b\le6,\quad b\ \text{odd},\quad 0\le c\le5-k.
$$

The number of copies in part 2 is $\sum_{p\in C}v_E(\sigma(p^{a_p}))$. It is at most $\alpha$. The large numerical threshold is chosen for a uniform elementary polynomial estimate.

**Corollary 2.** If all ordinary exponents are 2 or 6 and the Euler exponent is 1 or 5, all but at most two ordinary primes can reach an ordinary cycle. With $E\not\equiv1\bmod7$, all but at most one can do so for **any** Euler exponent.

Indeed [the least-prime calculation](Lengths37.md) gives $Y>1000$ for the least prime $Y$. By [the Euler component estimate](Grid.md), $E^\alpha>10^{128800}$ and at least 7,532 ordinary primes are supplied entirely by $E$. If $\alpha\le5$, the size hypothesis of part 2 follows. In particular, at least 7,530 of these Euler targets can reach ordinary cycles in this case. Reachability does not require the cycles to be distinct.

**Theorem 3.** Under the ordinary length assumption of Theorem 1 and $Y>1000$, only finitely many different Euler primes $E\equiv1\bmod7$ can occur. There is no restriction on $\alpha$. In particular, in any sequence with $E\to\infty$, eventually $|C|\le1$.

This last result bounds the number of choices of $E$ in one residue class. It leaves open the possibility of unboundedly many numbers at the same $E$.

## 2. Arithmetic of the graph

An order $d>1$ dividing an ordinary length gives a factor $\Phi_d(p)$ of the odd divisor sum. Every prime $q$ of this factor belongs to $N$. Since $q$ divides neither $d$ nor $p$, the order of $p$ modulo $q$ is exactly $d$, by separability of $X^d-1$. Thus $q\equiv1\bmod d$, and factors for distinct orders at the same input have disjoint prime supports.

An ordinary prime $q\equiv1\bmod j$ for $j=3,7$ cannot have $j\mid n_q$, since otherwise $j\mid\Phi_j(q)$ and $j\mid N$. In particular a prime that is 1 modulo 21 can only be $E$. Also $E\equiv1\bmod3$ because $3\nmid N$ and $E+1\mid\sigma(E^\alpha)$.

The set $C$ is closed under outgoing ordinary arrows and has no cycles. Order it so that all ordinary outputs of a vertex occur earlier. Thus every output in this ordering is either $E$ or an earlier vertex. Call a vertex a 7-input if $7\mid n_p$. At every other vertex the length is a power of 3.

We use only the following cases of the classical [Nagell–Ljunggren theorem as stated by Bugeaud and Mihăilescu, Theorem NL](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf).

* For odd $u>1$, $\Phi_3(u)$ cannot be a proper power. The exceptional base 18 is even.
* For $u>1$, $\Phi_7(u)$ cannot be a square or a cube. These follow from the square case and the cube case with $7\not\equiv5\bmod6$.

We do not need a classification of fifth powers of length seven.

## 3. When the Euler prime is not 1 modulo 7

Before the first 7-input, if any, all outputs are powers of $E$. Indeed their prime factors are 1 modulo 3 and therefore cannot occur at earlier vertices of length a power of 3. By disjointness of orders only length 3 is possible. By Section 2, $\Phi_3(x)=E$, and there is at most one such $x$ by strict increase.

At the first 7-input $y$, every prime of $\Phi_7(y)$ is 1 modulo 7. Since $E$ is unavailable, the only possibility is the single preceding $x$ with exponent 2. As $\Phi_7(y)\equiv1\bmod3$ for either nonzero residue of $y$ and $x\equiv2\bmod3$, we must have $\Phi_7(y)=x^2$. This contradicts the square case. Thus no such $y$ occurs and part 1 follows.

## 4. An explicit square test

Write $F(T)=1+T+\cdots+T^6$. We first record a bound in the spirit of the polynomial approximation in [Cycles, Lemma 1](Cycles.pdf).

**Lemma 4.** Suppose $A(T)\in\mathbb Z[T]$ has even degree $2d$ with $1\le d\le30$, leading coefficient $u^2$ with $u=2$ or 4, and sum of absolute coefficients at most $10^8$. If $A$ is not a square over $\mathbb Q[T]$, then $A(z)$ is not a square for any integer $z>10^{1000}$.

**Proof.** Write $A(T)=u^2T^{2d}(1+B(1/T))$, where $B$ has constant term zero and sum of absolute coefficients at most $10^8$. In the expression

$$
          u T^d\sum_{j=0}^d\binom{1/2}{j} B(1/T)^j
$$

keep the terms with nonnegative powers of $T$ to form $L(T)$. Its coefficient sum in absolute value is below $10^{245}$. The coefficients have common denominator dividing $D=(4u^2)^d<10^{55}$, since $4^j\binom{1/2}j$ is integral by the binomial formula or the Catalan numbers. At $z>10^{1000}$ the discarded negative powers contribute at most $10^{245}/z$. For the tail $j>d$ use $|B(1/z)|\le10^8/z$ and $|\binom{1/2}j|\le1$. The tail after multiplication by $u z^d$ is at most $8(10^8)^{d+1}/z$. Hence

$$
       |\sqrt{A(z)}-L(z)|<10^{250}/z<1/D.
$$

If the square root is an integer this forces equality. But $D^2(A-L^2)$ is a nonzero integer polynomial of absolute coefficient sum less than $10^{610}$. It has no root larger than $10^{610}+1$, by comparison of the leading term with the lower terms. This proves the lemma.

**Lemma 5.** At a fixed integer $z>10^{1000}$, among the pairs

$$
   1\le b\le6,\qquad 0\le c\le4
$$

at most one can give an integral solution $x>1$ of

$$
                x^2+x+1=z^b F(z)^c.
 \tag{1}
$$

Its $b$ must be odd. Also $x^2+x+1=F(z)$ is impossible.

**Proof.** Put $A_{b,c}(T)=4T^b F(T)^c-3$. The value at $z$ must equal $(2x+1)^2$. If $b$ is even, Lemma 4 applies since $A_{b,c}(0)=-3$, and the degree is even. The extra equation uses $4F(T)-3$, which is not square because its reduction modulo 3 is $F(T)$, a nonconstant squarefree polynomial in that characteristic. A rational polynomial square root of an integer polynomial has integral coefficients by Gauss's lemma.

For odd $b$ each polynomial $A_{b,c}$ has odd degree. Two distinct pairs give coprime polynomials. In fact take a root $w$ in the algebraic closure of $\mathbb Q_2$ with $v_2(2)=1$. From $4w^b F(w)^c=3$ we have $v_2(w)<0$ and then $v_2(F(w))=6v_2(w)$ by the unique term of lowest valuation. Consequently

$$
                  v_2(w)=-2/(b+6c).
$$

The integers $b+6c$ are different for different pairs in the stated range. Hence no two polynomials have a common root. The product of two of these odd-degree coprime polynomials is not a square. Its leading coefficient is 16, its degree at most 60 and its absolute coefficient sum at most $(4\cdot7^4+3)^2<10^8$. Lemma 4 rules out a square value of the product. This proves uniqueness.

## 5. At most five copies supplied to a large Euler prime

It remains to consider $E\equiv1\bmod7$. The vertices before the first 7-input again consist of at most one $x$ with $\Phi_3(x)=E$. Such an $x$ cannot be 1 modulo 7 since then $\Phi_3(x)\equiv3\bmod7$.

If there is no 7-input we are done. At the first one, $z$, the preceding observation forces $\Phi_7(z)=E^k$ with $1\le k\le5$. The exclusions of squares and cubes leave only $k=1,5$. There is no factor $\Phi_{49}(z)$ or $\Phi_{21}(z)$ in the row, since its primes would be 1 modulo 7 and different from $E$ by their orders. Hence $n_z=7$ and $a_z=6$.

If $k=5$, no copies of $E$ are left in $C$ and there were no earlier vertices. Until a second 7-input, all subsequent rows can therefore only send to $z$. Disjointness and the length-three theorem allow just one $x$ with $a_x=2$, $\Phi_3(x)=z$. At a second 7-input $y$ the factor $\Phi_7(y)$ could only go to $x$, since $z\not\equiv1\bmod7$. This is impossible by the same parity and square argument as in Section 3.

Now suppose $k=1$. Since $E=F(z)<2z^6$ and $E>10^{6001}$, we have $z>10^{1000}$. Lemma 5 excludes any preceding $x$ with $\Phi_3(x)=E$. Before any second 7-input, all remaining vertices $x$ have length a power of 3 and may only send to $z$ and $E$. The factor $\Phi_3(x)$ cannot go to $E$ alone by Section 2 and Lemma 5. Thus it has the form (1) with $1\le b\le6$ and $0\le c\le4$. There is at most one such vertex. It has length 3. Indeed if $\Phi_9(x)$ occurred, disjointness would force $c=0$ and $\Phi_9(x)=E^j$. Then $\Phi_9(x)=\Phi_3(x^3)$ forces $j=1$. As $z^b=\Phi_3(x)$ and $E=\Phi_7(z)$, the equalities would give

$$
       \Phi_3(x^3)=\Phi_7(z),\qquad \Phi_3(x)=z^b .
$$

For $b=1$ we have $z>x^2$, so $\Phi_7(z)>x^{12}>\Phi_3(x^3)$. For $b\ge2$, the equation $\Phi_3(x)=z^b$ itself is excluded. This proves $a_x=2$.

Suppose $y$ is a second 7-input. The only possible factors of $\Phi_7(y)$ are $E$ and the preceding $x$, if present, because $z\not\equiv1\bmod7$. Without $E$ the parity and square argument again gives a contradiction. With $E$, the product of all available outputs gives

$$
                y^6<\Phi_7(y)\le z^6 E^4<E^5.
$$

Indeed if $x$ occurs, $\Phi_7(y)\mid x^2 E^{4-c}$ and $x^2<z^b E^c$. Otherwise the bound follows from $E^4$ alone. Hence $y<E$. The order of $z$ modulo $E$ is 7, and the nonidentity seventh roots modulo $E$ are represented by $z,z^2,\ldots,z^6$, all smaller than $E$. Since $E\mid\Phi_7(y)$, the prime $y$ must be one of these integers. Only $z$ is prime, contradicting distinctness. This finishes Theorem 1.

## 6. Finitely many Euler primes in one residue class

By [the reciprocal estimate for smooth lengths](Powers.md), if $Y>1000$ there is an ordinary prime $p<e^{7500}$ with $p\equiv2\bmod3$ and $p\not\equiv1\bmod7$. Choose $j=3$ or 7 dividing $n_p$. We show that the pair $(p,j)$ determines at most one Euler prime among all candidates with $E\equiv1\bmod7$.

Suppose two candidates give the same pair and different Euler primes. Both Euler primes are 1 modulo 21. Each is therefore absent from the other number. Any prime of $\Phi_j(p)$ is common to the two numbers and is 1 modulo 3 or 7. Call a common prime with one of those congruences eligible. All eligible primes are ordinary in both numbers. Their lengths are powers of the same prime, since one of 3 and 7 is excluded by their residue class.

For each eligible $q$ take $a'_q$ the smaller of the two exponents and put $G=\prod q^{a'_q}$ over all eligible $q$. This product is nonempty. The smaller length divides the larger, so $\sigma(G)$ divides each full divisor sum. Also $\sigma(G)$ is odd and every one of its prime factors is eligible by the order property. The exponent at each such prime is at most its exponent in $G$ because $\sigma(N)=2N$ for both numbers. Thus $\sigma(G)\mid G$, impossible for $G>1$. This is the intersection argument of [Common paths, Section 1](Paths.md) applied with different Euler primes.

There are finitely many pairs $(p,j)$, proving Theorem 3. The argument does not compute the largest possible Euler prime in this finite set.

## 7. Scope

A vertex reaching a cycle may lie well outside that cycle. Many forced paths may coalesce, and the result does not bound how many copies can circulate in the same component. The remaining possibility of a fixed Euler prime with growing exponent is also important. These arguments leave the existence question open.

This is an AI-assisted research draft without formal verification or a priority claim. The numerical estimates in Corollary 2 and Theorem 3 are inputs from the linked drafts. The two parts of Theorem 1 use only the stated size, divisibility and graph hypotheses together with the classical cases of the repunit equation.
