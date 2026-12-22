# How many odd valuations survive a product of geometric sums?

UL21 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted draft for independent review

**Scope.** A row-wise theorem bounds how many distinct primes occur to odd exponent. It applies with arbitrarily many sources, targets and different exponents. Its strongest structural consequences below assume exactly one shared target, a regular prime $r$. Under that hypothesis every ordinary length is prime, at least three different ordinary lengths occur, and a composite root length must be $P^2$ with $r=P^2+P+1$. These deductions have no search cutoff. They do not settle general cancellation, the square-numerator conjecture or odd perfection. No novelty or formal verification is claimed.

## 1. An odd-valuation bound with a repeated prime accounted for exactly

Write $G_n(x)=1+x+\cdots+x^{n-1}$ and let $o(b)$ count distinct primes with odd valuation in $b$. For odd integers $x,n>1$ define

$$
W(x,n)=\sum_{P^k\parallel n}
\begin{cases}
k,&P\nmid x-1,\\
\lceil k/2\rceil,&P\mid x-1
\end{cases}
-\mathbf1_{\{x=3,\ \text{largest prime of }n=5\}},
$$

where $P$ runs over primes. Set $W(x,1)=0$.

**Theorem.** $o(G_n(x))\ge W(x,n)$. In particular, apart from the single indicated debit, at least half the prime factors of the length counted with multiplicity require distinct odd valuations.

The only external Diophantine input here is the square case of [Nagell–Ljunggren, stated as Theorem NL(i) by Bugeaud and Mihăilescu](https://journals.msp.org/mscand/article/download/659/658). For odd base and odd length both exceeding one, the only square is $G_5(3)=11^2$.

**Proof.** Expand $G_{ab}(x)=G_a(x)G_b(x^a)$, processing the prime powers of $n$ in decreasing prime order. On entering a group $P^k$ let $M$ be the product of the larger prime powers and $z=x^M$. The group contributes $G_{P^k}(z)$. Its prime divisors other than $P$ have nontrivial order a power of $P$ for the base $z$, and hence exceed $P$. Every prime of the group is therefore at least $P$. If the remaining length is $d$, the entire later product is $G_d(z^{P^k})$, congruent to $d$ modulo this group. All prime factors of $d$ are smaller than $P$. Thus different groups are coprime. Also $z\equiv1\bmod P$ exactly when $x\equiv1\bmod P$, since $\gcd(M,P-1)=1$.

Within this group use layers $G_P(z^{P^i})$, $0\le i<k$. A prime other than $P$ in layer $i$ has order exactly $P^{i+1}$ for the base $z$. It cannot occur in any other layer.

* If $P\nmid x-1$, no layer contains $P$ (reduce $z^{P^i}$ modulo $P$). Each layer is nonsquare except the possible initial $G_5(3)$, giving the indicated debit.
* If $P\mid x-1$, each layer has valuation exactly one at $P$ by lifting. Group adjacent layers in disjoint pairs. Each pair is $G_{P^2}(z^{P^i})$ for its first index $i$. Its length is a square, hence different from 5. The pair is nonsquare and the valuation of $P$ in it is exactly two. A different prime must occur oddly and survives through the whole row. This gives $\lfloor k/2\rfloor$ distinct witnesses. For odd $k$ the prime $P$ itself survives with valuation $k$.

This proves the bound. For example $G_3(7)=3\cdot19$ and $G_3(7^3)=3\cdot37\cdot1063$. Counting their two occurrences of 3 as separate odd targets would be wrong. The product has valuation two at 3. Pairing rules out losing all the other odd valuations at the same time.

## 2. Consequences for simultaneous supply

Suppose $\sigma(N)=2N$ with $N$ odd. Write $a_x=v_x(N)$ for each prime of $N$, $q$ for its Euler prime and $\alpha=a_q$. Euler's form gives $q\equiv\alpha\equiv1\bmod4$, with the other exponents even. Let $e_{xz}=v_z(\sigma(x^{a_x}))$, $d_z=\#\{x:e_{xz}>0\}$ and $H=\{z:d_z\ge2\}$. Every odd valuation from any row at a regular target forces a second supplier by $\sum_x e_{xz}=a_z$. See [SF5](Shared-supply-2026-12-21-SF5.md).

For regular $x$ set $b_x=W(x,a_x+1)$. For the Euler row put $b_q=0$ if $\alpha=1$ and otherwise

$$
b_q=1+W(q,(\alpha+1)/2).
$$

Indeed for odd $m=(\alpha+1)/2>1$ we have $\sigma(q^\alpha)/2=G_m(q)(q^m+1)/2$ with coprime factors. The second factor is nonsquare by [Zhu, Le and Togbé, Lemma 2.7](https://doi.org/10.1017/S000497271200010X), since the exceptional base 23 is ineligible. This extends the split in [ES20](Euler-split-2026-12-22-ES20.md).

Let $J=H\cup\{q\}$ and $\Delta=\sum_{z\in H}(d_z-1)$. For any set $U$ of sources, assign at least $b_x$ distinct odd incidences per row. Positive incidences at each target use at least one unit each, and no source supplies itself. Consequently

$$
\sum_{x\in U} b_x \le \sum_{z\in J}\min\{a_z, |U\setminus\{z\}|\},
\qquad
\sum_x b_x \le \Delta+|J|.
$$

One may further restrict each group to its allowed targets by the order conditions in section 1. For example, a paired witness from layers $i,i+1$ must be $1\bmod P^{i+1}$. These are necessary inequalities. Distinct rows may share the same witness, so costs cannot be added as counts of distinct targets across rows. In particular $W(x,a_x+1)\le |J\setminus\{x\}|$ for every regular source independently of component sizes. The bound measures odd incidences, not their logarithmic mass.

## 3. Rigidity with a single regular shared target

Assume now $H=\{r\}$, $r\ne q$. We use only the noncomputational part of [LS19, sections 1–3](Leaf-spacing-2026-12-22-LS19.md), including its cited classifications. In particular $r-1$ has at least two odd prime factors, so $r\ge31$. The unique-supplier edges form a tree rooted at $r$, with Euler child $q$ of exponent one. An ordinary vertex is a prime other than $q,r$. Write $n_x=a_x+1$, $s=v_2(r-1)$, and $C(x)$ for the children supplied in full by $x$. For ordinary $x$ we have

$$
G_{n_x}(x)=r^{c_x}\prod_{h\in C(x)}h^{a_h},\quad c_x>0\ \text{odd},\qquad
s=v_2(n_x-1)+v_2(x+1)-1. \tag{1}
$$

The root row is $q$ times a square and $(q+1)/2=\prod_{h\in C(q)}h^{a_h}>1$. Every ordinary length is either a prime dividing $r-1$ or $P^k$ with $k$ even and $P\mid x-1$, $P\mid r-1$. These preliminary alternatives in LS19 handle the possible exceptional prefix at 3, including the forced $11^2$ component. In fact the exception at any ordinary $x=3$ with largest length prime 5 would put $11^2$ in the row in full. Its forced child would then output $7\cdot19$, impossible since neither prime can be $q$ and both would need to be shared.

**Every ordinary length is prime.** If $n_x=P^k$ in the composite alternative, the valuation at $P$ is $k$ by lifting. Since $P\ne r$ this is the full child component $P^k$, with $P$ ordinary. Apply (1) to that child and then to the parent. Even-exponent lifting yields

$$
s=v_2(k)+v_2(P+1)-1,\qquad
v_2(n_x-1)=v_2(P-1)+v_2(P+1)+v_2(k)-1>s .
$$

But (1) at the parent requires $v_2(n_x-1)\le s$. This contradiction uses both rows with the same exponent $k$.

**If the root length is composite then**
$$
n_r=P^2,\qquad P\equiv1\bmod4,\qquad
s=1,\qquad r=P^2+P+1.
$$

Indeed $o(G_{n_r}(r))=1$. Section 1 and $r\ne3$ leave only $n_r=P^2$ with $P\mid r-1$ in the composite case. This compresses the even prime powers left by [CK7](Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md). By [DC18, sections 2–3](Dyadic-component-cuts-2026-12-22-DC18.md), $P\equiv3\bmod4$ is impossible. To recall the argument, each normalized layer $G_P(z)/P$, $z=r,r^P$, is $1+2^s\bmod 2^{s+1}$ in that case by expansion about 1. Their supports are disjoint by order. At least one contains no Euler factor and consists of full ordinary components, all $1\bmod 2^{s+1}$ by (1) and lifting. This is impossible.

Now $P^2$ is a full ordinary child component since $v_P(G_{P^2}(r))=2$. Equation (1) there gives $s=1$. Moreover $r\mid G_3(P)=P^2+P+1$ and $r\equiv1\bmod P$. The cofactor is also $1\bmod P$. If it exceeded one, its product with $r$ would be at least $(P+1)^2>P^2+P+1$. Thus equality follows. The root length here refers to $a_r+1$, while the child length is 3.

## 4. Two different ordinary lengths still cannot suffice

**Claim.** At least three distinct ordinary lengths occur, regardless of the number of branches. It follows that $r-1$ has at least three distinct odd prime divisors. In the composite root case above the lengths are $3\bmod4$ by (1), so at least three distinct primes $3\bmod4$ divide $P+1$, including 3. The extra factor $P$ of $r-1$ cannot be one of them.

Assume at most two lengths occur. For an ordinary parent of length $L$, every child $h$ is $1\bmod L$ by order. A factor $L$ itself in $G_L(x)$ would have valuation one and cannot be a regular child, and $L\ne r$. Thus if $h$ is a leaf of length $D$, reducing $G_D(h)=r^{c_h}$ modulo $L$ gives $D\equiv1\bmod L$. Here $r\equiv1\bmod L$.

If there is any ordinary nonleaf, a deepest such parent forces exactly two lengths $L<D$, with $D\ge2L+1$. Every ordinary vertex of height one must have length $L$ and all its children have length $D$. If there is a vertex of height two with length $T$, its height-one child $w$ is $1\bmod T$. Reduce the row of $w$ modulo $T$ to get

$$
L\equiv\left(\prod_{h\in C(w)}h\right)^{D-1}\pmod T.
$$

For $T=L$ the right side is one. For $T=D$ it is zero or one by Fermat. Both are impossible. Greater height would contain height two. Thus assign each ordinary nonleaf one distinct leaf child $h$ of length $D$. Since $G_L(w)\ge r h^{D-1}$ and $G_L(w)<2w^{L-1}$, we have $w>h^2$. Also $h\ge 2L+1\ge7$.

For two leaves $h<k$ of equal length $D$, the LS19 spacing argument gives $k\equiv h^j\bmod r^{c_h}$ with $1\le j<D$. Indeed both are of order $D$ modulo $r$, and the two matching roots of $X^D=1$ lift uniquely since $r\nmid D$. The larger row gives $c_k>c_h$. We have $h^j<r^{c_h}$, and equality $k=h^j$ is impossible. Both representatives are odd, so the gap is at least **twice** the modulus. Thus $k>2r$ and $k>h^2$.

With $u=1/(2r-2)$, the sum of $1/(h-1)$ after the first leaf of each length is at most $u$, by summing over lower bounds $2r,(2r)^2,(2r)^4,\ldots$ as in LS19. The assigned children all have the same length, so the sum for their parents is at most $(1/6+u)/7$, using $1/(w-1)<1/[7(h-1)]$. The same bound holds when there are no such parents.

Each prime contributes less than $x/(x-1)$ to abundancy. Also $q>r$ since some child of $q$ has component $h^{a_h}>(2/3)r$ by (1) and $G_{n_h}(h)/h^{a_h}<3/2$. Write $Z$ for an upper bound on the product of $h/(h-1)$ for the first leaf of each length. Using $\prod(1-u_i)\ge1-\sum u_i$ for $0\le u_i\le1$ gives

$$
2=\frac{\sigma(N)}{N}\le
\left(\frac{r}{r-1}\right)^2 Z
\left(\frac{2r-2}{2r-3}\right)^2
\left(1-\frac{1/6+u}{7}\right)^{-1}.
$$

Unless the two first leaves are 3 and 5, take $Z=7/4$ from 3 and 7. At $r=31$ this gives $2825340/1423729<2$. Each factor is nonincreasing in $r$. In the exceptional pair, $G_{n_5}(5)=r^{c_5}\equiv1\bmod5$ implies $r\equiv1\bmod5$ by odd $c_5$. So $G_{n_3}(3)\equiv1\bmod5$ gives $n_3\equiv1\bmod4$ by the order of 3 modulo 5. Equation (1) at 3 gives $s\ge3$. Hence $r\ge1+8\cdot3\cdot5=121$. Using $Z=15/8$ at 121 gives $16770600/8511029<2$. This completes the contradiction.

## 5. Verification and limits

Run `python3 -B verify_UL21_20261222.py` with Python 3.10+ and assertions enabled. The [expected output](Paired-layers-2026-12-22-UL21.log) records checks of 2,511 odd rows, including 91 fully factored short rows, 504 Euler splits, and the two exact rational bounds. These are consistency tests. The proof above does not rely on a finite search.

The representation choice is to order the prime groups before splitting and to group adjacent layers before discarding the repeated prime. Only one leftover layer per group is needed for this count. With the length factored, the expansion has $\sum k$ layers and the count needs only the factorization, divisibility tests and the exceptional-base flag. No factoring cost or general bound on exact intermediate integers is assumed. The next step reuses a child's exact exponent in its parent's dyadic constraint. A height-two test then joins choices across all children by a product modulo the grandparent length. Neither an arbitrary change of grouping nor separate optimizations of those residues are justified.

Three or more lengths can introduce a third modulus in the height-two test, so its right side need no longer be zero or one. Several shared targets allow split returns and a single target can still fill many rows. No bound here controls the unrestricted product of large shared primes.
