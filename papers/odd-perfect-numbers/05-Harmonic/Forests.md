# Repeated cyclotomic factors and the cost of a divisor tree

**Jacob Sussman** · AI-assisted proof draft for review

Can two paths of prime divisibilities starting at the same power meet again? We give a class of paths for which the answer is negative at every fixed depth, even when one prime takes almost the entire output at several successive steps. The key is an unconditional irreducibility calculation over $\mathbb Q_\ell$. We then count starting powers at different scales simultaneously.

The arithmetic estimates assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input). We have not audited a proof of this [input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). [Finite checks](source/Forests-source/verify.py) test examples and the degree calculation.

## 1. Irreducibility through a sequence of small cofactors

Fix an odd prime $\ell$ and integers $1\le s_0\le\cdots\le s_{h-1}$. Write $\Phi_d$ for the cyclotomic polynomial and $d_i=\varphi(\ell^{s_i})$. Take positive integers $m_i=\ell k_i$ with $k_i\equiv1\bmod\ell$. Put
$$
    P_0(X)=X,\qquad P_{i+1}(X)=\Phi_{\ell^{s_i}}(P_i(X))/m_i .
$$

**Lemma 1 (unconditional).** Each $P_j$ is irreducible over $\mathbb Q_\ell$, and these polynomials are pairwise coprime.

**Proof.** It suffices to prove irreducibility for $P_h$ with $h\ge1$ since we can stop at any prefix. Use $v(\ell)=1$. Start at the final value 0, with $\alpha=v(0-1)=0$. At each inverse step, from a value $t$ with $\alpha=v(t-1)<1/(\ell-2)$, we show that every solution $z$ to $\Phi_{\ell^{s_i}}(z)=m_i t$ has
$$
                       v(z-1)=(1+\alpha)/d_i .
 \tag{1}
$$
First solve $\Phi_\ell(1+U)=\ell k_i t$. The constant after subtraction has valuation $1+\alpha$ since $v(k_i-1)\ge1$ and $\alpha<1$. The leading coefficient is 1 and all intermediate coefficients have valuation at least 1 by the binomial expansion. The line joining the endpoints lies strictly below height 1 at every intermediate index, since $(1+\alpha)(\ell-2)/(\ell-1)<1$. Thus $v(U)=(1+\alpha)/(\ell-1)$ by the Newton polygon, or by requiring the minimum term valuation to occur twice.

Next extract $s_i-1$ successive $\ell$th roots of $1+U$. For $0<v(U)<\ell/(\ell-1)$ every solution of $(1+V)^\ell=1+U$ satisfies $v(V)=v(U)/\ell$ by the same endpoint calculation. This proves (1), since $\Phi_{\ell^{s_i}}(z)=\Phi_\ell(z^{\ell^{s_i-1}})$. The new valuation is still strictly below $1/(\ell-2)$.

At any root $z$ of $P_h$ the resulting $v(z-1)$ has denominator $\prod_i d_i$ before reduction. Its numerator is the sum of the empty product and the successive products $d_{h-1}, d_{h-1}d_{h-2},\ldots$ up through length $h-1$. It is 1 modulo every prime dividing $\ell-1$, and also 1 modulo $\ell$ if any $s_i>1$ because then $s_{h-1}>1$. Thus the reduced denominator equals the full degree. The powers of $z-1$ from exponent zero through degree minus one have distinct valuations modulo $\mathbb Z$, so are linearly independent over $\mathbb Q_\ell$. This proves irreducibility. At a zero of any earlier polynomial all subsequent values are positive, proving coprimality. $\square$

Here is why these integers $m_i$ arise. If a positive integer $x\equiv1\bmod\ell$ has a prime $y\ne\ell$ dividing $\Phi_{\ell^s}(x)$, then $y\equiv1\bmod\ell$ by the order of $x$ modulo $y$. Moreover $\Phi_{\ell^s}(x)$ contains exactly one copy of $\ell$ by lifting the exponent. Every other prime factor is 1 modulo $\ell$, so the cofactor $m=\Phi_{\ell^s}(x)/y$ has exactly the required form.

## 2. Distinct primes along a fixed tree

Work as in [Splitting, Section 1](Splitting.md) in the rational sequence field at scale $H$, with $F$ the subfield of log height $o(H)$. Large means that the logarithm is comparable to $H$. Let $Y=r^n$ be a large prime power with the least prime factor of $n$ tending to infinity. Take a fixed finite tree with these rules.

* The initial output is $Y-1$. Choose distinct large prime divisors $x$ as its children, each with $(Y-1)/x$ large and $x\equiv1\bmod\ell$.
* At each vertex $x$ where we take an output, choose one fixed order $\ell^s$ with $s\ge1$. The output is $\Phi_{\ell^s}(x)$. Choose any fixed finite list of distinct large prime divisors as children, possibly none. The orders along a path are nondecreasing, with a reset allowed on passing to a child whose cofactor is large. There is no cofactor condition at these steps.

**Theorem 2.** Assume (F). For the product $M$ of the outputs including $Y-1$,
$$
                  \log(M/\operatorname{rad} M)=o(H).
 \tag{2}
$$
In particular all the chosen primes at different positions are distinct, and each occurs exactly once in its parent output.

**Proof.** We explain an extension of the marking operation in [Splitting, Theorem 1](Splitting.md). At a proper split $xy=f$ we can mark a fixed finite list of values $P(x)$, and similarly at $y$, where on each side the polynomials in $F[X]$ are pairwise coprime irreducibles of positive degree with nonzero constant terms. Require the values to be large positive integers. The proof in Section 4 there applies unchanged for the following reasons.

1. Each such $P$ remains irreducible over the ambient rational sequence field, since coefficients of a monic factor are algebraic over $F$ and $F$ is relatively algebraically closed. The quotient by $P(x)$ is obtained by extending the earlier ring by a root of $P$, letting $y=f/x$. It is a domain. At this root the opposite variable is nonconstant, so the new marks on opposite sides are nonassociate.
2. Each polynomial is squarefree in characteristic zero. Equation (9) of [Splitting](Splitting.md) applies, and projecting onto the constant term gives negligible overlap with every earlier nonzero regular function. The resultant argument there therefore gives the same valuation assertion for these new marks. Coefficients in $F$ cost only $o(H)$ in the finitely many identities involved.

Factor $Y-1$ to isolate the first children, retaining any large leftover as one more factor and dividing out a small leftover before factoring. These splits can be done two factors at a time. By the first cofactor condition every first child is produced by a proper split.

Starting at any child $x$ of a proper split, follow the consecutive steps at which the only selected child equals the output divided by a cofactor of log size $o(H)$. The cofactor is in $F$ and has the form in Lemma 1 by the congruences after that lemma. All vertices remain $1\bmod\ell$. The successive outputs along this stretch, including the output where the stretch stops if present, are scalar multiples of $P_j(x)$ from Lemma 1. For an output at which no small cofactor was specified we may use $\ell$ as the last denominator in defining the polynomial, and multiply it back out. Lemma 1 proves irreducibility over $F$ by rational specialization, and gives pairwise coprimality. Thus all these outputs can be marked at the split that introduced $x$.

At the end of a stretch either we have no further children or the last mark can again be split properly, retaining the selected children. Repeat the construction. Each output used for a split is replaced in the product by its factors, up to a small scalar. Each output used in a small-cofactor step is counted just once, even though it is associated to the selected child. Thus $M$ is, up to a small scalar, a product of distinct final marks. Their individual repeated factors and pairwise log gcds are negligible by [Splitting, (3)](Splitting.md). This proves (2). If two paths share a prime after diverging, or a path returns to an earlier prime, that prime would occur at least twice in $M$. $\square$

### Two finite checks

At order three the successive values $7,19,127,5419$ satisfy $x^2+x+1=3y$ at each step, and then $5419^2+5419+1=3\cdot31\cdot313\cdot1009$. At order five we have
$$
     \Phi_5(11)=5\cdot3221,\qquad
     \Phi_5(3221)=5\cdot11\cdot1957650063931 .
$$
Thus a blanket prohibition on finite returns would be false. Theorem 2 uses an asymptotic scale and a specified start. The [script](source/Forests-source/verify.py) checks both examples, the denominator calculation on 5,000 order sequences and rational irreducibility and coprimality in 28 test cases. These computations do not test (F) or establish the asymptotic conclusion.

## 3. Counting all starting powers at once

Let $N$ tend to infinity through odd perfect numbers or odd harmonic numbers with $\tau(N)\equiv2\bmod4$. Write $L=\log N$, $a_v=\operatorname{ord}_v(N)$ for a prime $v\mid N$, $W_v=a_v\log v$, $S_a(x)=1+x+\cdots+x^a$, and $E$ for the unique prime of odd exponent. We use fixed order $\ell$ throughout this section and set $d=\ell-1$. Call $v\mid N$ active if $v\equiv1\bmod\ell$ and $\ell\mid a_v+1$. Then $a_v\ge d$ and $\Phi_\ell(v)\mid S_{a_v}(v)$.

Fix $0<\alpha<1/2$, $0<\eta<1$ and an integer $M>\ell$. For this section $M$ denotes a cutoff. Start at every
$$
             r\in\mathcal H_M
             =\{r\mid N:\ r\text{ prime},\ \operatorname{lpf}(a_r+1)>M\}.
$$
Keep the following paths, counting a path once regardless of multiplicities.

* Generation zero consists of edges $r\to x$ with $x\mid N$ active, $x\mid S_{a_r}(r)$ and $\alpha W_r\le\log x\le(1-\alpha)W_r$.
* From any retained endpoint $v$ continue to each active $q\mid N$ with $q\mid\Phi_\ell(v)$ and $\log q\ge\eta\log v$.

Let $X_j$ be the sum of the logs of endpoints in generation $j$, counting paths. Put
$$
\begin{aligned}
 D_\eta&=\sum_{v\text{ active}}\ 
       \sum_{\substack{q\mid N,\ q\text{ prime}\\
         v_q(\Phi_\ell(v))=1,\ \log q<\eta\log v}}\log q,\\
 B&=\sum_{\substack{q\mid N,\ q\text{ prime}\\
             q\equiv1\bmod\ell,\ \ell\nmid a_q+1}}\log q .
\end{aligned}
$$
Thus $D_\eta$ only counts small transitions of multiplicity one. The second term counts distinct primes where the fixed order cannot continue.

**Theorem 3.** Assume (F). For every fixed $k\ge0$,
$$
              dX_0+(d-1)\sum_{j=1}^k X_j
                         \le D_\eta+B+o(L).
 \tag{3}
$$
For $\ell=3$ we also obtain
$$
  \boxed{\displaystyle
   \sum_{r\in\mathcal H_M} W_r+10X_0+6\sum_{j=1}^k X_j
                    \le L+4D_\eta+3\log E+o(L).}
 \tag{4}
$$
In these inequalities the notation means that the upper limit of the left side minus the right side without the error, divided by $L$, is at most zero, taking first $\limsup_{N\to\infty}$ and then $\limsup_{M\to\infty}$. No bound on the number of starting primes is imposed.

**Proof.** Fix a depth $h>k$. We first justify two uniform statements through this depth, also including the next targets with $\log q\ge\eta\log v$ that are not active, where those targets are taken from generations below $h$.

* All retained endpoints and these additional targets are distinct for sufficiently large $M$.
* The loss $\log(\Phi_\ell(v)/\operatorname{rad}\Phi_\ell(v))$ on any retained row below depth $h$ is at most $\delta_M\log v$, where $\delta_M\to0$.

Indeed any path considered here has endpoint log size comparable to the starting $W_r$, with constants depending only on $\alpha,\eta,h,\ell$. This follows by the lower thresholds and the upper bound $\log\Phi_\ell(v)\le d\log v+\log2$. In a countersequence with $M\to\infty$ the starting weights tend to infinity. Two paths with a common target would therefore have comparable starting weights. For distinct starting primes, [Branches, Theorem 1(2)](Branches.md) excludes the shared prime since $\Phi_\ell=S_d$ and $d$ is a fixed even exponent. With the same root, take the union of the two paths, identifying their common prefix. Theorem 2 applies on a filter with $H=W_r$, $Y=r^{a_r+1}$, since the upper threshold on generation zero leaves a large complementary factor. A repeated target is impossible by (2). The same argument on one path with its last output proves the uniform loss statement. We only used one or two paths at a time. In particular the number of vertices in the whole collection does not enter these uniformity arguments.

For large $M$, distinctness gives
$$
                     d\sum_{j=0}^h X_j\le L .
 \tag{5}
$$
Thus the losses in the second statement sum to $o(L)$ for fixed $h$. The full contribution of prime powers of multiplicity at least two is bounded by twice these losses. Primes outside $N$ cost $o(L)$ in total, since in lowest terms $\sigma(N)/N=U/D$ has $\log U=o(L)$ as in [Splitting, Section 5](Splitting.md), and each visited vertex contributes at most its own divisor sum once.

For any $1\le m\le h$, sum $d\log v\le\log\Phi_\ell(v)$ over generations $0$ through $m-1$. After the preceding losses, small targets are accounted for by $D_\eta$. All remaining targets are $1\bmod\ell$ since the possible exceptional factor $\ell$ is below the threshold for large $M$. The inactive ones cost at most $B$ by distinctness. The active ones lead exactly to the next generations, so
$$
              \sum_{j=0}^{m-1}(dX_j-X_{j+1})
                             \le D_\eta+B+o(L).
$$
Choose $k<m\le h$ with $X_m$ minimal in that range. By (5) it is at most $L/(d(h-k))$. Telescoping gives (3) with that extra error. First take the stated limits for fixed $h$, then let $h\to\infty$.

For $\ell=3$ an ordinary prime counted in $B$ has exponent at least four, since exponent two would make it active. Excluding the starting primes from $B$ costs at most $L/M$ in log base weight. The Euler prime costs at most $3\log E$ as a correction to the factor four. One may use $(4-a_E)_+\log E$ instead, with zero cost if $E$ is outside the sum defining $B$. Active vertices cannot be starting primes and are disjoint from those counted by $B$. Consequently
$$
       L\ge\sum_{r\in\mathcal H_M} W_r+2\sum_{j=0}^k X_j
                                  +4B-4L/M-3\log E .
$$
Use (3) to eliminate $B$ and obtain (4). $\square$

## 4. Interpreting the escape estimate

Suppose $\ell=3$, $\log E=o(L)$ and
$$
             \lim_{\eta\downarrow0}\limsup_{N\to\infty}D_\eta/L=0 .
$$
If for some fixed $\alpha$ the difference between $\sum_{r\in\mathcal H_M}W_r$ and $X_0$ is negligible compared with $L$ in the same iterated limit, then (4) at $k=0$ gives
$$
        \lim_{M\to\infty}\limsup_{N\to\infty}
            \frac{1}{L}\sum_{r\in\mathcal H_M} W_r\le\frac1{11}.
$$
The limit in $M$ on the left exists by monotonicity. In words, even many separate starting powers together can occupy at most this fraction if almost all their output weight enters the indicated active primes and small single-copy transitions have vanishing weight. Equation (4) itself makes neither coverage assumption. It charges further active generations too.

The fixed-depth statement does not give a uniform bound for every path length at once. The limiting argument uses the depth only after the other limits. A large contribution from small single-copy transitions is allowed, as are paths outside the order and initial size conditions. The estimates do not establish odd perfect nonexistence or the restricted Ore conjecture. This draft has not been peer reviewed or formally verified.
