# How much of an odd number can lie in small groups of primes?

**Jacob Sussman** · AI-assisted proof draft for review

Suppose that an odd integer $N>1$ has just one prime $E$ occurring to an odd exponent $\alpha$. Put $a_p=v_p(N)$ and call the prime divisors of $N$ other than $E$ ordinary. Use natural logarithms throughout. Define

$$
 \frac{\sigma(N)}N=\frac UD\quad\text{in lowest terms},\qquad
 L=\log N,\qquad W_p=a_p\log p.
$$

An arrow from $p$ to $q$ represents a copy of the prime $q$ in $\sigma(p^{a_p})$. Its weight is $\log q$. For a set of vertices, its weight is the sum of the $W_p$. A path of length zero is allowed when counting reachable vertices.

## 1. A bound with no restriction on the Euler exponent

**Theorem 1.** Fix positive integers $A,k$. Retain any set $V$ of ordinary primes with $a_p\le A$. From the arrows with both ends in $V$, delete any copies of total weight $B$. Suppose that in the remaining directed graph each vertex can reach at most $k$ vertices, including itself. Then

$$
 \boxed{\displaystyle
 L\ll_{A,k}1+\log D+B+\sum_{p\mid N,\ p\notin V,\ p\ne E}W_p .}
 \tag{1}
$$

There is no bound on $\alpha$, the number of retained vertices, or the number of arrows involving $E$. Arrows to or from $E$ are free in this test. The proof is unconditional and does not give effective constants.

For an odd perfect number $D=1$. For a harmonic number, meaning that $N\tau(N)/\sigma(N)$ is integral, $U\mid\tau(N)$ and $\log D\le\log\tau(N)=o(L)$. An odd harmonic number with $\tau(N)\equiv2\bmod4$ has just one prime with odd exponent, so the theorem also applies to this restricted Ore problem.

**Consequences.** In either of these two families, for bounded ordinary exponents and sufficiently large $N$ the following hold for each fixed $k$.

* Partition the ordinary primes arbitrarily into groups of size at most $k$. The total weight of the arrows **between different groups** is at least $c_{A,k} L$ for some $c_{A,k}>0$.
* The ordinary primes that can each reach more than $k$ ordinary primes in the ordinary graph have total weight at least $c_{A,k}L$. Even after any deletion of ordinary arrows of weight $o(L)$ the same conclusion holds, possibly with a smaller constant.

For the first assertion delete all arrows between groups. For the second, after the proposed deletions remove all vertices that can still reach more than $k$ ordinary vertices and apply (1). The estimate $\log\tau(N)=o(L)$ follows by bounding $a+1\le2^a\le p^{\epsilon a}$ for large primes and using a fixed power of $1+L$ for the other primes, for arbitrary $\epsilon>0$.

A bounded set of primes each receiving a factor from within their own group can be treated by [Powers of a common integer in simultaneous divisor sums](Exit.md). The additional difficulty is a prime receiving **everything** from $E$. Such a prime $p$ satisfies $p^2\mid E^{\alpha+1}-1$. The key step is to transport the integrality of this quotient into an algebraic function field. At a suitable real parameter the denominator then has a zero of order at least two and the numerator has at most a simple zero.

## 2. One group

Write $S_a(X)=1+X+\cdots+X^a$. Consider a directed graph on at most $k$ distinct primes $p_i$ with $2\le a_i\le A$. Let $M_{ij}$ count the arrows from $i$ to $j$, with column sums at most $a_j$. Suppose

$$
 S_{a_i}(p_i)=R_i E^{c_i}\prod_j p_j^{M_{ij}},
 \qquad R_i\in\mathbb Z_{\ge1},\quad c_i\in\mathbb Z_{\ge0}.
 \tag{2}
$$

Here $E\ge2$ is an integer, and $b\ge1$ is an integer. A source is a vertex without incoming arrows. Assume

$$
                     p_i^2\mid E^b-1\qquad\text{at every source}.
 \tag{3}
$$

Put $H=\sum_i a_i\log p_i$ and $B_0=\sum_i\log R_i$.

**Lemma 2.** For each $\eta>0$ there is a constant depending only on $A,k,\eta$ such that
$$
                H\le\eta b\log E+C_{A,k,\eta}(1+B_0).
 \tag{4}
$$

Assume the contrary. Pass to a sequence with $H\to\infty$, $B_0=o(H)$ and $b\log E\le H/\eta$. Fix the graph and the $a_i$ by taking a subsequence. Take limits of all $\log p_i/H$ and $c_i\log E/H$, which are bounded by (2). Write $J$ for the indices of positive limiting prime logarithm. No arrow goes from outside $J$ to $J$, by (2). Thus sources in the induced graph on $J$ still satisfy (3). Absorb factors from outside $J$ into the $R_i$ at cost $o(H)$ and discard those outside rows.

For every nonempty subset of $J$ at least one internal column has sum less than its capacity $a_i$. Otherwise, on that subset the product $m$ of the prime powers would divide $\sigma(m)$, although $1<\sigma(m)/m<2$ eventually since all its primes tend to infinity. If there is a directed cycle, take the set reachable from that cycle. Each member has an internal predecessor and there is no outgoing arrow in $J$ from this set. [Theorem 1 of the common-base bound](Exit.md) gives total prime logarithm $O(1+B_0+o(H))=o(H)$ on this set, a contradiction. There are no loops by (2).

We are left with a nonempty directed acyclic graph. It has a source, so $b\log E\gg H$ by (3). Relabel the surviving rows. Now $H$ may be replaced by $b\log E$ as the large parameter. Write $h=b\log E$ and set
$$
 \lambda_i=\lim\frac{\log p_i}{h}>0,\qquad
 \theta_i=\lim\frac{c_i}b,\qquad \theta_0=1
$$
after a subsequence. In particular $(\operatorname{diag}(a_i)-M)\lambda=\theta$ in the ordinary rows. We show this situation is impossible in Sections 3–5.

## 3. The series and the integer test

We recall the construction in [Sections 3–6 of the common-base argument](Exit.md), allowing one extra rate $\theta_0$. No incoming-arrow hypothesis is needed for that construction. We give the details relevant to its use here.

Choose a $\mathbb Z$-basis $\beta=(\beta_1,\ldots,\beta_r)$ of the additive group generated by all the $\theta_i$, including $\theta_0$, with $\beta_1>0$. Its entries are independent over $\mathbb Q$. Let $\theta_i=\nu_i\cdot\beta$ with integral vectors $\nu_i$. Write $c_0=b$, $R_0=1$. Express each $\beta_j$ as an integer combination of the rates and let $d_j$ be the same combination of the $c_i$. Then $d_j/b\to\beta_j$. Put
$$
              e_i=R_i E^{c_i-\nu_i\cdot d},\qquad 0\le i\le n
$$
where $n$ is the number of remaining vertices. The $e_i$ are positive rational sequences of logarithmic height $o(h)$, using the logarithm of the larger of the reduced numerator and denominator. At $T_j=E^{d_j}$ we have $e_iT^{\nu_i}=R_i E^{c_i}$. Every fixed $T^\gamma$ with integral $\gamma$ and $\gamma\cdot\beta>0$ specializes to an integer eventually.

Use $Q=\operatorname{diag}(a_i)-M$ on the ordinary rows. It is triangular after reordering and has nonnegative inverse by acyclicity. Set
$$
 v_i=(Q^{-1}\nu)_i,\qquad u_i=\prod_{j=1}^n e_j^{(Q^{-1})_{ij}},
 \qquad U_i=u_iT^{v_i},\qquad v_i\cdot\beta=\lambda_i.
$$
The positive real radicals $u_i$ and the $e_i$ generate a field of sequences after passing to a diagonal subsequence and taking fractions, as in [Section 4](Exit.md). Specifically, make every polynomial in these sequences over $\mathbb Q$ eventually zero or eventually nonzero. Write $K=\mathbb Q(e_0,\ldots,e_n)$, $F=K(T)$, and $\mathcal A=K[T_1^{\pm1},\ldots,T_r^{\pm1}]$. Nonzero elements of $K$ have height $o(h)$, and nonzero elements in the extension by the $u_i$ have absolute value $\exp(o(h))$ at the specializations. The latter follows by clearing bounded powers of the radicals and taking norms, since the degrees are bounded and all conjugates of each fixed polynomial are bounded by $\exp(o(h))$.

For indeterminates $T$, there are series
$$
 Z_i=U_i f_i(U_1^{-1},\ldots,U_n^{-1}),\qquad
 S_{a_i}(Z_i)=e_iT^{\nu_i}\prod_j Z_j^{M_{ij}}.
 \tag{5}
$$
Here $f_i(0)=1$, and the $f_i$ converge near zero with rational Taylor coefficients. On substitution the equations for $f$ at arguments $s_i=U_i^{-1}$ are
$\sum_{\ell=0}^{a_i}s_i^\ell f_i^{a_i-\ell}=\prod_j f_j^{M_{ij}}$,
with Jacobian $Q$ at $s=0,f=\mathbf1$. At $T_j=E^{d_j}$, $Z_i=p_i$ eventually. Indeed $U_i$ grows with logarithm $(\lambda_i+o(1))h$, and taking logarithms in (2) gives $\log(p_i/U_i)=o(1)$ by applying $Q^{-1}$ to the errors $\log(p_i^{a_i}/S_{a_i}(p_i))$. Uniqueness in the implicit function theorem gives the assertion.

Give an exponent vector $\rho$ weight $\rho\cdot\beta$. Distinct rational exponents have distinct weights. Only finitely many terms of any fixed product of powers of the series (5), including negative powers, have weight above any given real number, since all $\lambda_i>0$. This also holds after multiplying by Laurent polynomials. They can be manipulated formally in the field of series with this finiteness property and exponents in $(1/|\det Q|)\mathbb Z^r$.

Put $d_*=[F(U_1,\ldots,U_n):F]$. For each fractional class $s$ of exponents modulo $\mathbb Z^r$ define
$$
 W_s=\operatorname{span}_K\{u^m:m\in\mathbb Z^n,\ \textstyle\sum_i m_i v_i\equiv s\bmod\mathbb Z^r\}.
$$
In this section and the next $W_s$ denotes a vector space. We have $\sum_s\dim_K W_s=d_*$. Indeed monomials $U^m$ span $F(U)$ over $F$, since bounded powers of every generator lie in $F$. Within a class align their exponents by Laurent monomials, then compare coefficients over $K$ after clearing denominators. Different classes cannot cancel. Choose an $F$-basis of $d_*$ monomials $U^m$ with $m\ge0$. The corresponding $Z^m$ are $F$-independent, since in a relation cleared of denominators the terms of greatest weight would give a dependence of the leading monomials. Every series coefficient at an exponent of class $s$ in a product of integral powers of the $Z_i$ times a Laurent polynomial over $K$ belongs to $W_s$.

**Integer test.** Take finitely many expressions of the last kind that specialize to integers. A $K$-linear combination that cancels every term of nonnegative weight must vanish identically. Otherwise its highest remaining weight is $-\delta<0$. At the specialization, the sum has absolute value $\exp(-\delta h+o(h))$. To see this, truncate all converging series in the $U_i^{-1}$ at a fixed degree sufficiently high to retain all terms down to weight $-\delta$, with tails after the finitely many shifts bounded by $O(\exp(-(\delta+1)h))$. This is possible since $\min\lambda_i>0$. In the finite sum the unique leading coefficient has absolute value $\exp(o(h))$. Yet the specialized combination is rational with denominator at most $\exp(o(h))$. This is impossible.

## 4. Integrality from translations in a narrow strip

For each source $i$ put
$$
                    Y_i=\frac{e_0T^{\nu_0}-1}{Z_i^2}.
$$
It specializes to an integer by (3). We claim that $Y_i$ is integral over $\mathcal A$, meaning that it satisfies a monic polynomial with coefficients in $\mathcal A$. The variables $Z_j$ themselves are integral by (5), starting at the sinks and working back in the acyclic graph, since each $S_{a_j}$ is monic. In particular $Y_i$ is algebraic over $F$.

Suppose $Y=Y_i$ is not integral. A coefficient of its monic minimal polynomial over $F$ has a denominator divisible in reduced form by some irreducible Laurent polynomial $g$ of $\mathcal A$. Thus $Y$ is not integral over the localization $\mathcal A_{(g)}$ at the prime ideal $(g)$. Indeed this ring is integrally closed, being a localization of a unique factorization domain. If $Y$ were integral, its conjugates would be integral, and so would the coefficients of its minimal polynomial, which belong to $F$. The difference $w$ of the greatest and least weights in $g$ is positive since a single monomial is a unit.

Use a large auxiliary integer $P$ and the translations
$$
 \Gamma=\{\gamma\in\mathbb Z^r:0<\gamma\cdot\beta\le P,\
                 |\gamma_j|\le P^2\ (j>1)\}.
$$
Start with $d_*|\Gamma|$ expressions $T^\gamma Z^m$ using the basis of Section 3. These are $K$-independent. For each transverse tuple $(\gamma_2,\ldots,\gamma_r)$ in the box, take the unique $\gamma_1$ giving $0<\gamma\cdot\beta\le\beta_1$. Divide that interval into a fixed number $l$ of intervals of width less than $w$. Retain the translations in a most populated interval, a set $\Delta$ of size at least $(2P^2+1)^{r-1}/l$. This works for $r=1$ as well.

For a fixed positive integer $m_0$ add the expressions
$$
                 T^\gamma Y^j,\qquad \gamma\in\Delta,\quad 1\le j\le m_0.
$$
All expressions specialize to integers eventually. They remain $K$-independent. In a dependence using the additions, the coefficient of the highest power of $Y$ would be a nonzero Laurent polynomial supported on $\Delta$. Its weight width is less than $w$, so it is not divisible by $g$ since widths add under multiplication. It is a unit in $\mathcal A_{(g)}$. Dividing by it would make $Y$ integral over $\mathcal A_{(g)}[Z_1,\ldots,Z_n]$ and hence over $\mathcal A_{(g)}$ by transitivity. This is a contradiction.

We count the linear conditions for cancelling all terms of nonnegative weight. In the original expressions each exponent is of the form
$$
           \rho=\gamma+\sum_i (m_i-n_i)v_i,\qquad n_i\ge0.
$$
Nonnegative weight requires $\sum_i n_i\lambda_i\le P+O(1)$. Thus
$$
       0\le\rho\cdot\beta\le P+C,\qquad |\rho_j|\le P^2+CP\quad(j>1)
 \tag{6}
$$
for a fixed $C$. For the added expressions the initial shifts from $\gamma$ are of the form $u\nu_0-2jv_i$ for $0\le u\le j\le m_0$. Their weights before subtracting $\sum n_i\lambda_i$ are at most $\beta_1+m_0$. Hence (6) holds for all expressions with the same enlarged constant $C$ **independent of $m_0$** once $P$ is sufficiently large in terms of $m_0$.

In each fractional class (6) contains at most
$$
 \big(P/\beta_1+O(1)\big)(2P^2+O(P))^{r-1}
                 =|\Gamma|+O(P^{2r-2})
$$
exponents by counting the first coordinate last. Each such exponent in class $s$ costs at most $\dim_K W_s$ conditions. Thus the total number of conditions is at most $d_*|\Gamma|+C'P^{2r-2}$ with $C'$ independent of $m_0$. Choose $m_0$ large enough that $m_0|\Delta|>C'P^{2r-2}$, then $P$ sufficiently large. We obtain a nontrivial combination cancelling every nonnegative weight, impossible by independence and the integer test. This proves the claim for each source.

## 5. What happens at the first zero

Choose an integral vector $k'$ by positive rescaling of a rational approximation to $\beta$, with $v_i\cdot k'>0$ and $\nu_j\cdot k'>0$ for all $j$ with $\theta_j>0$, including $j=0$. When $\theta_j=0$ we have $\nu_j=0$. Specialize to $T_j=t^{k'_j}$ for real $t>0$ after fixing the coefficients at one sufficiently late sequence index.

Here is why we may do so. For each source clear the powers of $Z_i$ in a monic relation for $Y_i$ from Section 4. All formal coefficients of these identities lie in a single finitely generated ring over $\mathbb Q$ in the $e_i,u_i$ and finitely many inverses. The ideal of polynomial relations on its generators is finitely generated, so at all sufficiently late indices the infinitely many coefficient identities hold simultaneously. The same specialization argument is detailed in [Sections 4 and 8 of the common-base bound](Exit.md). All $e_i,u_i$ are then positive real numbers. The series converge absolutely for large $t$ since $v_i\cdot k'>0$, giving a positive solution of (5) with all the cleared identities.

Descend in $t$ along the positive solution. In reverse topological order, each equation solves $S_a(x)=u$ uniquely on $x>0$ for $u>1$, with $S'_a(x)>0$ even at zero. Every sink has $\theta_i=a_i\lambda_i>0$, so its right side eventually falls below 1 as $t$ decreases. There is a finite positive lower endpoint $\tau$ of the interval of positive solutions containing all sufficiently large $t$. The coordinates have finite nonnegative limits there by the successive continuous inverses on $[1,\infty)$. At least one coordinate vanishes, since otherwise the solution extends positively farther. All coordinates are analytic through $\tau$ by the same triangular equations and nonvanishing derivatives.

A vanishing coordinate $Z_i$ must be a source, since any incoming arrow would give a zero right side in another equation with left side at least 1. Its quotient
$$
                   Y_i(t)=\frac{e_0 t^{\nu_0\cdot k'}-1}{Z_i(t)^2}
$$
is therefore covered by Section 4. Its monic equation holds on $(\tau,\infty)$ by real analytic continuation and its coefficients are bounded near $\tau$, so $Y_i(t)$ is bounded there. But $Z_i(t)^2$ vanishes to order at least two and the numerator has at most a simple zero. This contradiction proves Lemma 2.

## 6. Adding the bounds without multiplying the Euler term by the number of groups

Now let $E$ be an odd prime and $b$ a positive integer, common to all the groups. Suppose (2) holds on an arbitrary finite graph with distinct prime labels and column sums at most $a_i\le A$, $a_i\ge2$. Assume each vertex can reach at most $k$ vertices. Let $F_i$ be the vertex set reachable from $i$. A bad source is a source violating (3).

We claim that for every $\epsilon>0$,
$$
 \sum_i a_i\log p_i\le\epsilon b\log E+
 C_{A,k,\epsilon}\left(1+\sum_i\log R_i+
                            \sum_{i\ \mathrm{bad\ source}}\log p_i\right).
 \tag{7}
$$

Cover the graph by the $F_i$ for sources and for vertices on directed cycles. This covers every vertex by following predecessors backwards. Every $F_i$ is closed under outgoing arrows. Each vertex occurs in at most $1+A+\cdots+A^{k-1}$ such sets, by following incoming arrows for at most $k-1$ steps. In particular total charges for $\log R_i$ have bounded overlap.

A set starting at a bad source has total weight $O_{A,k}(\log p_i)$ since $\log p_j\le (A+1)\log p_i$ on an arrow $i\to j$. Each other set satisfies the hypotheses of Lemma 2. Indeed if it starts on a cycle, every vertex has a predecessor inside it. If it starts at a source that vertex is the only source inside it.

For each of these other sets $F$ let $H_F$ be its weight and $B_F=\sum_{i\in F}\log R_i$. There are constants $H_0,\delta,\rho>0$ depending only on $A,k$ with the following property. Whenever $H_F>H_0$ and $B_F<\delta H_F$, there is a vertex in $F$ with
$$
                  \log p_i\ge\rho H_F,\qquad E^{c_i}\ge p_i^{3/2}.
 \tag{8}
$$
Indeed failure would give a sequence with $H_F\to\infty$, $B_F=o(H_F)$ and no such vertex even with $\rho$ tending to zero. Repeat the reduction to $J$ in Section 2, which through the exclusion of cycles used no bound on $b$. A sink in that positive-rate graph has $\log p_i\gg H_F$ and $c_i\log E=a_i\log p_i+o(H_F)$, proving (8).

Sets with $H_F\le H_0$ contribute bounded total weight by distinctness of the primes and bounded overlap. Those with $B_F\ge\delta H_F$ are paid for by the $R_i$. For every remaining set choose a witness to (8). For each fixed exponent $a$ and any $x>0$, only $a+1$ distinct witness primes of that exponent can have
$$
                         x\le\log p_i<4x/3.
$$
In fact take the smallest $c_i$ among them, say $c$. All are below $E^c$ since $c\log E\ge3x/2$. They represent distinct solutions of $X^{a+1}=1\bmod E^c$ by (2). There are at most $a+1$ such residues since the units modulo an odd prime power form a cyclic group. This count does not require $E\nmid a+1$.

Let $H_*$ be the largest weight of a remaining set, if any. Every witness logarithm is at most $H_*$. Summing the preceding count over the geometric intervals with ratio $4/3$ down from $H_*$, allowing for bounded overlap and using (8), gives
$$
                         \sum_{\mathrm{remaining}\ F} H_F\le C_{A,k} H_*.
$$
Apply Lemma 2 just to a group attaining $H_*$ with $\eta=\epsilon/C_{A,k}$. This proves (7), also when there are no remaining sets.

## 7. Proof of Theorem 1

Write $X=\sum_{p\notin V,\ p\ne E,\ p\mid N}W_p$ and $G=\log(\sigma(N)/N)$. The total weight of all arrow copies in excess of the column capacities $a_q$ is $\log U$, including primes outside $N$ with capacity zero. The total unfilled capacity is $\log D$.

On $V$ after the specified deletions, discard any extra copies needed to make the column sums at most $a_q$, at cost at most $\log U$. Reachability can only decrease. Keep all factors $E^{c_i}$ in the ordinary rows in $V$ as the common powers in (2). The remaining factors omitted from the graph form the $R_i$. Thus
$$
                     \sum_{i\in V}\log R_i\le B+X+2\log U.
$$
Indeed factors at omitted ordinary primes can fill at most $X$ in capacity, and all excess or outside factors cost at most $\log U$ in addition to the column trimming.

Set $b=\alpha+1$. Each bad source $p$ receives at most one copy from the row at $E$, because $\sigma(E^\alpha)\mid E^b-1$. As $a_p\ge2$, at least one copy is missing or came from an omitted ordinary row or a discarded arrow. The omitted ordinary rows have total output at most $X+G$, since their individual logarithmic abundancy gains are positive. Hence
$$
         \sum_{\mathrm{bad\ sources}}\log p
                       \le\log D+X+G+B+\log U .
$$
Let $W$ be the total weight of all ordinary vertices. Using $\log U=\log D+G$ in (7) gives
$$
             W\le\epsilon(\alpha+1)\log E+
                      C_{A,k,\epsilon}(1+B+X+\log D+G).
$$
The column at $E$ receives nothing from its own row. Thus $\alpha\log E\le W+G+\log D$, whence $(\alpha+1)\log E\le 2(W+G+\log D)$. Taking $\epsilon=1/4$ and absorbing yields $L\ll_{A,k}1+B+X+\log D+G$. Finally $G\le\log(1+L)$ by the harmonic sum over all integers up to $N$. This term can be absorbed for large $L$, proving (1).

## 8. Scope

In particular, a bounded number of ordinary primes of bounded exponent in each group cannot explain almost all of the cancellation by exchanging factors only with the Euler prime and with each other. The conclusion is for every **fixed** group size or reachability bound. The constant can deteriorate with that bound. The theorem allows an unbounded graph of bounded-exponent primes exchanging a large amount of weight and it allows a large share of the weight on unbounded exponents. It does not prove finiteness or nonexistence for either family.

This is a research draft dependent on the linked common-base argument. It has not been peer reviewed or formally verified. No conjectural height inequality, Langlands result or prime distribution hypothesis is used.
