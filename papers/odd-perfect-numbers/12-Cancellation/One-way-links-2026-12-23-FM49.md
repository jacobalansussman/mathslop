# Every odd perfect number would need a one-way prime link

23 December 2026 · FM49 · ChatGPT research draft for Jacob A. Sussman's MathSlop project

[Cancellation series](README.md) · [FM48](Two-reciprocal-returns-2026-12-23-FM48.md) · [Checker](verify_FM49_20261223.py) · [Output](One-way-links-2026-12-23-FM49.log)

## 1. Results

For a perfect number $N$, write $a_p=v_p(N)$, $S_p=\sigma(p^{a_p})$ and draw $p\to q$ for each prime divisor $q$ of $S_p/\gcd(2,S_p)$. A link is **one-way** if $q\to p$ is absent. A reciprocal link has its reverse. Let $r$ be the total number of one-way links and set

$$
K=2\prod_{p\to q\ \mathrm{one\text{-}way}}q^{v_q(S_p)}.
$$

This credits every reciprocal prime power with no bound on the number per source. Thus $r$ here is $s$ in [ASN2](Exponent-concentration-2026-12-23-ASN2.md), which reserves $r$ for the two-choice count of FM48. For odd $N$ the 2 is the unique even contribution and $K$ is the residual after all these credits. The definition also keeps a factor of 2 for even $N$.

**Theorem 1.** A perfect number has all links reciprocal if and only if it is even. In an odd perfect number a one-way link must occur either from the Euler prime itself or from one of its immediate targets. In particular $K\ge6$.

**Theorem 2.** Suppose $N$ is odd. Let $Q^\alpha$ be its unique component of odd exponent, $k=(\alpha+1)/2$, and $t=\omega(k)$ the number of distinct prime factors of $k$. Then

$$
\boxed{\quad r\ge 2^t-t,\qquad K\ge 2\cdot3^{\,2^t-t}.\quad}
\tag{1}
$$

If $\alpha=1$, the exact integer inequality

$$
\boxed{\quad 2^{K/2}\ge Q+1\quad}
\tag{2}
$$

holds. The joint test in §4 can sharpen (1) by ruling out repeated use of a prime. Section 5 gives a more general height estimate and identifies its exceptional orders. If $Q-1$ is a power of 2, we also get $r\ge\tau(k)$, where $\tau$ counts positive divisors.

[FM48](Two-reciprocal-returns-2026-12-23-FM48.md) proved the zero-omission statement with two retained reciprocal links per row. Here we remove the degree restriction entirely for zero omissions. The proof bypasses the degree-three branching problem by testing each cyclotomic factor of a return separately. FM48's effective finiteness at a fixed positive omission count still requires the two-choice condition. No finiteness assertion for a bounded positive number of one-way links without that condition is made here.

These are proposed unconditional proofs for independent checking. There is no claim of priority or formal verification. Neither existence of an odd perfect number nor finiteness of all perfect numbers is settled.

## 2. Facts about the rows

Write $G_n(X)=1+X+\cdots+X^{n-1}$. For odd perfect $N$, multiplicativity gives the exact equations

$$
\sum_{p\mid N} v_q(S_p)=a_q\qquad(q\ \mathrm{odd}),
\qquad \sum_{p\mid N} v_2(S_p)=1.
$$

There is just one odd exponent $\alpha$. Pairing consecutive terms in $S_Q$ shows $Q\equiv\alpha\equiv1\bmod4$, so $k$ is odd. All other bases are called regular. In particular if a regular prime $z$ supplies a prime $y$, then the order of $z$ modulo $y$ divides the odd integer $a_z+1$.

We will need two elementary properties of the cyclotomic factors $\Phi_m$. They are defined by $X^n-1=\prod_{m\mid n}\Phi_m(X)$. For $m>1$, $\Phi_m(0)=1$ by induction, and $\Phi_m(X)$ divides $G_n(X)$ when $m\mid n$.

**Index and valuation rule.** For distinct odd primes $y,z$ let $e=\operatorname{ord}_z(y)$. An odd prime $z$ divides $\Phi_m(y)$ with $m>1$ only at the indices

$$
m=e>1\quad\text{or}\quad m=e z^j,\ j\ge1.
$$

At $m=e>1$ its valuation is $v_z(y^e-1)$. Each later index contributes exactly one. The same rule holds for a negative integer base prime to $z$ with absolute value greater than one.

Indeed $z\mid y^n-1$ precisely when $e\mid n$, and then its valuation is $v_z(y^e-1)+v_z(n/e)$. To see this, raising a number congruent to 1 modulo $z$ to the $z$th power raises the valuation of the difference from 1 by exactly one, by binomial expansion. Raising to an exponent prime to $z$ preserves that valuation. Summing the indicated cyclotomic valuations over divisors of $n$, including $\Phi_1$ when $e=1$, gives the same answer for every $n$, uniquely determining each valuation.

**Size of the full contribution.** If $m>1$, $m\mid n$ and $z\mid\Phi_m(y)$, then

$$
z^{v_z(G_n(y))}\ \ge\ m.
\tag{3}
$$

For $m=e>1$ use $z>e$. For $m=e z^j$ with $e>1$, the full row includes at least $j+1$ copies of $z$, and $e\le z-1$. For $e=1$ it includes at least $j$ copies. Using only the valuation in the last factor can lose (3).

## 3. Forcing a one-way link within two steps

Factor the Euler row as

$$
S_Q=G_k(Q)(Q^k+1).
$$

Let $Y$ consist of the odd prime factors $y$ of $Q^k+1$. Every such $y$ is regular and $\operatorname{ord}_y(Q)$ is even since $Q^k\equiv-1\bmod y$. In fact its 2-part is exactly 2.

For $y\in Y$ define
$$
n_y=a_y+1,\quad h_y=v_Q(S_y),\quad d_y=\operatorname{ord}_Q(y),\qquad
\mathcal M_y=\{m>1:m\mid n_y,\ v_Q(\Phi_m(y))\text{ is odd}\}.
$$

**Local rule.** If $h_y=0$ then $Q\to y$ is one-way. If $h_y>0$, every $m\in\mathcal M_y$ forces a distinct one-way link $y\to z_m$ with

$$
z_m\ne Q,\qquad \operatorname{ord}_y(z_m)\ \text{even},\qquad
z_m^{v_{z_m}(S_y)}\ge m.
\tag{4}
$$

To prove this, reduce the whole integer $\Phi_m(y)$ modulo $y$. It is 1. The odd power of $Q$ in this integer has even order modulo $y$. Products of odd-order units still have odd order since the unit group is abelian. Therefore some other prime $z_m$ in this factor must have even order modulo $y$. It is odd, because $S_y$ is odd. It cannot supply $y$ from its regular row, which has odd length. This proves the one-way conclusion, and (3) gives the size.

To see distinctness, two indices containing $Q$ have ratio a nontrivial power of $Q$ by the index rule. A common other prime $z$ would make that ratio a power of $z$ too. This is impossible. Different $y$ give different sources even if a target is shared, and the original column equation still adds all their valuations. Consequently

$$
\begin{aligned}
r&\ge \#\{y\in Y:h_y=0\}+\sum_{y\in Y}|\mathcal M_y|,\\
K/2&\ge
\prod_{\substack{y\in Y\\h_y=0}}y^{v_y(S_Q)}
\ \prod_{y\in Y}\prod_{m\in\mathcal M_y} m.
\end{aligned}
\tag{5}
$$

This counts each directed link once without asking whether different sources share its target.

**When can the test be silent?** Call $y$ silent if $h_y>0$ and $\mathcal M_y$ is empty. For $h_y>0$, $d_y\mid n_y$ is odd. If $d_y=1$, all the indices $Q^j$ for $1\le j\le v_Q(n_y)$ contribute one each, and there is at least one. If $d_y>1$, the possible indices are $d_y$ and $d_y Q^j$ for $1\le j\le v_Q(n_y)$. Each later one contributes one. Thus silence requires, and for $h_y>0$ is equivalent to,

$$
d_y>1,\qquad Q\nmid n_y,\qquad h_y=v_Q(y^{d_y}-1)\ \text{even}.
\tag{6}
$$

In particular $h_y\ge2$ and $y^{Q-1}\equiv1\bmod Q^2$. The latter is an ordinary prime-power congruence, with no assumption about its frequency. A silent prime may have other one-way links.

**Proof of Theorem 1.** If $k>1$, choose any prime $\ell\mid k$. The odd integer
$$
G_\ell(-Q)=1-Q+Q^2-\cdots+Q^{\ell-1}
$$
divides $Q^k+1$. Its prime factors are in $Y$. If all were silent, its $(Q-1)$st power would be 1 modulo $Q^2$. But
$$
G_\ell(-Q)^{Q-1}\equiv(1-Q)^{Q-1}\equiv1+Q\pmod{Q^2}.
$$
Thus (5) forces a one-way link. If $k=1$, $Y$ is nonempty because $(Q+1)/2>1$ is odd. Every $h_y$ is at most $\alpha=1$ by the column equation, so none is silent.

Finally if $N=2^a M$ with $M$ odd and $a\ge1$, put $P=2^{a+1}-1$. The perfect equation forces $M=bP$ and $\sigma(M)=b(P+1)$. The divisors $b,M$ already exhaust the sum. Thus $b=1$, $P$ is prime and the two links are reciprocal. This finishes the proof.

**Local scope.** For $k>1$ the obstruction only needs the prescribed Euler component, the presence of every prime of $Y$ with a positive even exponent, and even exponents for any other regular bases. A factor outside the proposed support would itself have no return. When $k=1$ the extra requirement $h_y\le1$ for each $y\in Y$ is enough. Perfection supplies all of these hypotheses. This gives a partial-factorization test even before the other column equations have been checked.

## 4. How much can two factors share?

For each squarefree divisor $d>1$ of $k$ use $C_d=\Phi_d(-Q)$. All its prime factors are in $Y$ and
$$
C_d\equiv 1+\mu(d)Q\pmod{Q^2}.
$$
Indeed $\prod_{e\mid d,\ e>1}\Phi_e(X)=G_d(X)$ has linear coefficient 1 for $d>1$, so the linear coefficient of $\Phi_d$ is $-\mu(d)$ by divisor inversion. Here $\mu$ is the Möbius function. Equivalently define the additive observation on integers prime to $Q$ by
$$
f(u)=\frac{u^{Q-1}-1}{Q}\bmod Q.
$$
Multiplication adds these residues because the cross term vanishes modulo $Q^2$. Thus
$$
\sum_{y\mid C_d,\ y\ {\rm prime}}v_y(C_d) f(y)=-\mu(d)\ne0\quad\text{in }\mathbb F_Q .
\tag{7}
$$
For each $d$ choose a prime with a nonzero summand. By (6) it is not silent and therefore forces a link in (5). The field calculation is used only to witness a nonzero integer obstruction. The actual charges use full integer valuations.

There are $2^t-1$ indices. A repeated prime $y$ can occur at only two of them, $e=\operatorname{ord}_y(-Q)>1$ and $ey$, since the indices are squarefree. Then $y\mid k$ and some prime of $k$ divides $e\mid y-1$. In particular $y$ cannot be the smallest prime factor of $k$. When $t\ge1$ there are at most $t-1$ possible repeats, giving $r\ge 2^t-t$. For $t=0$ use Theorem 1. The product estimate follows since every one-way link contributes at least 3. This proves (1).

There is a further test when a repeated prime is the **only** nonzero summand at both indices. Write $w=v_y(C_e)$. At $ey$ its valuation is 1. The two right sides of (7) are opposite, so $w\equiv-1\bmod Q$. The criterion needs both rows. At $Q=17$ the example of §6 shows the effect explicitly.

### A joint test on all repeated primes

We can sharpen the count without identifying all the factors of the $C_d$. Suppose $t\ge1$. Write $\operatorname{rad}(k)$ for the product of its distinct prime factors. In (7) keep every prime column with at least one nonzero summand. Call it private if it has just one nonzero entry. Every remaining column joins $e$ to $ey$ as above. Direct it from $e$ to $ey$ and put weight $w_y=v_y(C_e)$ on it. Each child has at most one parent because $y$ must be its largest prime factor. The index strictly increases, so these edges form a forest.

A component on $s$ nodes has $s-1$ edge columns and, if it has a private column, at least $s$ columns total. Columns in different components are disjoint. Every column forces a distinct link after one application of §3 per prime. Thus only components with no private column can cost us a unit in the count.

On such a component, set $W=1$ at the root and $W_{ey}=w_y W_e$ down each edge. Multiply equation (7) at $d$ by $\mu(d)W_d$ and add over the component. The two terms of each edge cancel because its coefficient at the child is one and its Möbius signs are opposite. Therefore
$$
0<\sum_{d\ \mathrm{in\ component}} W_d\equiv0\pmod Q .
$$
The sum is at most the product of $1+w_y$ over the edges of this component, by expanding the product and retaining just the distinct root paths. Each deficient component thus costs a factor of at least $Q$. If $P$ is the product of $1+w_y$ over **all** edge columns, then
$$
r\ge 2^t-1-\lfloor\log_Q P\rfloor,\qquad
P\le \operatorname{rad}(k)(\log_2 Q)^{t-1}.
\tag{8}
$$
For the last estimate use $y\ge 2e+1$, since $e$ is odd and $e\mid y-1$. From $y^{w_y}\le C_e\le(Q+1)^{\varphi(e)}$ we obtain $1+w_y\le 1+(y-1)\log_2(Q+1)/2\le y\log_2 Q$. The labels $y$ are distinct prime divisors of $k$ and there are at most $t-1$ of them. In particular $Q>\operatorname{rad}(k)(\log_2 Q)^{t-1}$ suffices to get $2^t-1$ different links. This uses no product of unbounded shared targets outside the known index $k$.

To see what individual tests miss, consider the synthetic tree $3\to21\to903$ with labels 7 and 43, both weights one, and field $\mathbb F_{17}$. With only these two columns, the demands are $(1,-1,1)$ and the observations are $(u,u+v,v)$. Every pair of equations is soluble, while all three would require $3=0$. These illustrative labels have the required divisibility pattern. No common base realizing the displayed data is assumed.

**When $Q-1$ is a power of 2.** Silence is impossible because no odd $d_y>1$ divides $Q-1$. Every $d\mid k$, $d>1$, has a prime $y$ of order exactly $d$ for $-Q$. Indeed any other prime divisor of $C_d$ occurs just once and is the largest prime divisor $P$ of $d$, by the index rule. But
$$
C_d\ge (Q-1)^{\varphi(d)}>P,
$$
by taking absolute values over the primitive roots and using $\varphi(d)\ge P-1$. These primes are distinct across $d$, and any odd prime of $Q+1$ gives another, of order one for $-Q$. This gives $r\ge\tau(k)$.

## 5. A height estimate for the Euler prime

Let $Y_0$ be the prime factors of $(Q+1)/2$. Set
$$
R=\prod_{\substack{y\in Y_0\\h_y=0}}y^{v_y(Q+1)},\qquad
J=\operatorname{lcm}\{d_y:y\in Y_0\ \text{silent}\},
$$
with empty product or lcm equal to 1. Write $D$ for the product of $d_y$ over the returning, nonsilent $y\in Y_0$.

First $K/2\ge RD$ by (5), since for any returning nonsilent $y$ at least one charged index is a multiple of $d_y$. Also $(Q+1)/(2R)$ is the product of powers of the returning primes in $Y_0$. The order of each divides $JD$. Consequently
$$
(2R)^{JD}\equiv1\pmod Q,\qquad
Q+1\le (2R)^{JD}\le 2^{RJD}\le 2^{JK/2}.
\tag{9}
$$
The middle inequality uses $2R\le 2^R$ for integers $R\ge1$. Thus (2) holds when $J=1$, in particular when $\alpha=1$. For large $Q$ with bounded $K$, (9) requires large collective order among the silent prime divisors of $Q+1$. The lcm $J$ remains uncontrolled in general. Neither (1) nor (2) contains a product of freely varying shared primes.

There is a companion bound if a common multiple $L$ of the orders of the returning primes in $Y_0$ is known. The first congruence in (9) also holds with $L$ in place of $JD$, whence $K^L\ge(2R)^L\ge Q+1$. One may take any common multiple of their row lengths. This costs an uncontrolled exponent when those lengths vary.

**A test for three choices per source.** If each source retains at most three reciprocal links, let $r_3$ count the unretained links. Certainly $r_3\ge r$. In addition the Euler row has at least $2\tau(k)-1$ different odd targets. To see this, for each $d>1$ dividing $k$ apply the primitive-order argument of §4 to both $\Phi_d(Q)$ and $\Phi_d(-Q)$. The orders for $Q$ are respectively $d$ and $2d$, and $(Q+1)/2$ gives order 2. This yields $r_3\ge 2\tau(k)-4$. At each fixed $r_3$ the number of divisors of $k$ is bounded, yet $k$ could still be a large prime. Theorem 1 rules out $r_3=0$ even if a fourth, fifth or any number of further reciprocal choices become available.

## 6. Checks on the information retained

These examples use genuine divisor sums. They are local tests, with no claim that the bases extend to a perfect number.

* **Overlapping Euler factors.** At $Q=17$, $k=21$, the prime 7 occurs once in both $\Phi_3(-17)=273$ and $\Phi_{21}(-17)$. We have $f(7)=3$ modulo 17. The shared column alone cannot meet the opposite demands of (7).
* **An even total conceals two odd layers.** At $Q=5$, $y=61$, $n_y=25$, the order of 5 modulo 61 is 30. The two factors $\Phi_5(61)$ and $\Phi_{25}(61)$ contain 5 once each. The entire row returns two units. Both indices separately force a one-way link, and the links are distinct. The order-30 condition is compatible with $k=15$.
* **An even total can also be silent.** At $Q=13$, $y=653$, $n_y=3$, the order of 13 modulo 653 is 326, compatible with $k=163$. Here $G_3(653)=7\cdot13^2\cdot19^2$. Both 7 and 19 have order 163 modulo 653. This row passes the odd-order test for both other factors and has no forced link from (4). Thus two returning units alone do not distinguish the cases.
* **Full valuation is essential.** Take $Q=73$, $\alpha=1$, $y=37$, $n_y=9$. The factor $\Phi_9(37)=3\cdot73\cdot127\cdot92251$ contains just one 3. The other primes apart from 73 have odd order modulo 37, while 3 has order 18. The forced target 3 is smaller than 9. The full row includes a second 3 from $\Phi_3(37)$, so the contribution is $3^2=9$ as required by (3).

### Transfer and remaining problems

[FM48](Two-reciprocal-returns-2026-12-23-FM48.md) used two neighboring returns at a vertex to constrain a path. A product of three residues can be one without equal orders, so that argument does not carry over directly. For instance $5,2,28$ multiply to 1 modulo 31 and have respective odd orders $3,5,15$. Here the useful refinement is to keep the index of each cyclotomic factor and to apply the same product test at two successive sources. This is an instance of retaining a shared observation across restrictions, as studied in [recursive ATG](../../recursive-atg/README.md) and [analytic proof geometry](../../analytic-geometry-of-proofs/README.md).

Coprime target groups are unnecessary. One must retain the source, the index and the prime until the overlap test is complete. The map in (7) composes by addition, independently of the order of multiplication. The vanishing of the cross term at precision $Q^2$ explains exactly which part of this observation can be discarded. Dropping the index at the next source can hide two distinct charges. No bound on rank or proof length is used as an arithmetic conclusion.

For given factorizations, each of the $2^t-1$ nontrivial squarefree indices needs a nonzero witness. The choice can be made locally, with repeated primes recorded in a set, without enumerating combinations. The basic set has at most $2^t-1$ selected entries. For the refinement (8) retain the singletons and all shared incidences instead. The weights can be propagated modulo $Q$ for the vanishing test. For the size test, the product bound in (8) controls the bit cost of the exact path products. This costs a scan of the displayed prime incidences plus modular arithmetic. Storing all the incidences can cost more than storing just one choice per index. A residue modulo $Q^2$ needs $O(\log Q)$ bits. The return indices for $y$ are read from $d_y$, $v_Q(n_y)$ and the initial valuation. This is a depth-two argument uniform in the degrees. Enumerating divisors can be exponential in the number of prime factors, and forming or factoring a whole cyclotomic integer can be expensive. No efficient general factorization or recursive closure is presumed.

The next questions are whether the silent rows in (6) can be controlled together, whether a bounded positive number of one-way links allows arbitrarily many branching vertices, and how to force growth when $k$ is a large prime or prime power. The logarithm in (2) depends on $Q$, which has no lower bound here growing with $N$. A separate argument about Mersenne primes would still be needed for finiteness of the even family.

### Reproduction

Run `python3 -B verify_FM49_20261223.py` using Python 3.9 or later with assertions enabled. Compare stdout to the [recorded log](One-way-links-2026-12-23-FM49.log). The checker tests local arithmetic, overlap counts, exceptional rows and the order inequality on finite inputs. The proofs above are needed for the infinite assertions.
