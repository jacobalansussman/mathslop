# Two consecutive divisor sums force a drop in prime size

**Jacob Sussman** · AI-assisted proof draft for review

## 1. The problem and the results

When $\sigma(N)=2N$, each copy of each odd prime dividing $N$ must be supplied by a divisor sum of another prime power. Suppose we follow only **one copy per pair** of primes. Can this process continue to supply a fixed fraction of the required log size at every step?

We show that in a specified range it cannot. The argument looks at $x\to p\to q$. The first step puts the middle prime $p$ in an arithmetic progression. The second puts it in a multiplicative subgroup modulo $q$. When $q$ is nearly as large as $p$ or larger, an exponential sum estimate makes it hard to satisfy both restrictions often. A counting argument then forces successive drops that cannot continue indefinitely.

Let $N>1$ be any odd integer and set
$$
 H=\log N,\quad k=\omega(N),\quad R=\log\operatorname{rad}N,\quad
 P=\max_{p\mid N} p,\quad
 \frac{\sigma(N)}{N}=\frac UV,\quad (U,V)=1 .
$$
Here $p,x,q$ indexing components always denote primes dividing $N$. Put
$$
 a_p=v_p(N),\quad n_p=a_p+1,\quad h_p=a_p\log p,\quad
 S_p=(p^{n_p}-1)/(p-1),\quad B=\log U.
$$
Write $z_+=\max(z,0)$. For $0<z\le1$ define the cost
$$
 D(z)=B+\sum_p\big(z h_p-\log\operatorname{rad} S_p\big)_+ .
$$
In particular $B=\log 2$ for an odd perfect number. For a harmonic number, meaning $\sigma(N)\mid N\tau(N)$, $U\mid\tau(N)$, so $B\le k\log(2H)$ for large $H$. All results are asymptotic. We make no claim of priority.

**Theorem 1 (unconditional).** For any fixed $C\ge1$ there exists $\eta=\eta(C)>0$ such that, for all sufficiently large $H$,
$$
 \boxed{\quad P\le H^C,\quad k\le H^{1/2+\eta}
       \quad\Longrightarrow\quad D(H^{-\eta})\ge H^{0.9}.\quad}       \tag{1}
$$
Section 5 gives a stronger exponent on the right. In particular, for a harmonic number in this range there must be a row with
$$
 h_p\ge H^{1/4},\qquad
 \log\operatorname{rad}\big(p(p^{n_p}-1)\big)\le 2 H^{-\eta} h_p.              \tag{2}
$$
Such rows would give triples $1+(p^{n_p}-1)=p^{n_p}$ with unbounded ratio of log height to log radical. This deduction uses no assumption on $abc$.

**Theorem 2 (unconditional).** There is an absolute $c>0$ such that, without any restriction on $P$ or $k$, for all sufficiently large $H$,
$$
 \boxed{\quad R\le c\sqrt{H\log H\log\log\log H}
        \quad\Longrightarrow\quad D(1/2)\ge H/(\log\log H)^{1/2}.\quad}        \tag{3}
$$
In (3) the contribution from $B$ is negligible for harmonic numbers under the displayed radical hypothesis, since $k\le R/\log3$.

**Conditional corollary.** Take the following single inequality as an additional input, for an absolute $C_0\ge1$,
$$
                 p^n\le C_0\,\operatorname{rad}(p(p^n-1))^2
                   \qquad(p\text{ prime},\ n\ge2).                          \tag{W}
$$
For odd perfect numbers, and more generally for odd harmonic numbers, we then have
$$
 \boxed{\quad R\gg\sqrt{H\log H\log\log\log H},\qquad
             P\le H^C\ \Longrightarrow\ k>H^{1/2+\eta(C)}.\quad}              \tag{4}
$$
The same holds when $B\le H^{4/5}$. Indeed (W) implies $D(1/2)\le B+2R+\frac12 k\log C_0$, since $p^n-1=(p-1)S_p$. Under the antecedent in (3) this is too small. In (1) we have $R\le C k\log H$, so the same estimate with $D(H^{-\eta})\le D(1/2)$ suffices, taking $\eta<1/100$.

The input (W) is the $\epsilon=1$ special case on consecutive integers of the constant-multiple form of integer $abc$. [Andrew V. Sutherland's verification report](https://math.mit.edu/~drew/abc/) records the statement **abc.variants.lt_constant_mul** and the checks for the OpenAI release at d8a83e95f278. We have not replayed the external development. Only the corollary uses this input. For comparison, (W) alone applied row by row gives $H\ll kR+B$ up to a constant depending on $C_0$, and $k!\le \exp R$ then gives $R\gg\sqrt{H\log H}$ when $B=o(H)$. The growing factor in (4) and the fixed power improvement in the lower bound on the count use consecutive rows.

## 2. A bound for the number of possible middle primes

Use parameters
$$
 K=\sqrt{H/\log H},\qquad L=\log K,\qquad J=\log L.
$$
Thus $H=(2+o(1))K^2 L$. In the argument let
$$
 2\le A\le 10^{-4}\log J,\quad
 \theta=2^{-600 A},\qquad u=\theta/100 .
$$
A fixed $A$ is allowed once $H$ is large enough. Uniformly $\theta\ge J^{-1/20}$ and $A/J=o(\theta)$. Powers of $L$ of fixed degree are $K^{o(u)}$.

**Counting lemma.** For fixed $x,q$ with $K^{1.8}\le q\le K^{2A}$, at most $K^{1-50u}$ distinct middle primes $p$ satisfy
$$
 \begin{gathered}
      p\le q K^{1/4},\qquad n_p\le K^{1+6u},\\
      d=\operatorname{ord}_p(x)\mid n_x,\quad
      e=\operatorname{ord}_q(p)\mid n_p,\quad
      d,e\ge K^{0.9}.                                                       \tag{5}
 \end{gathered}
$$
Here and throughout, an order condition includes coprimality. The endpoints may coincide.

We use [Garaev's estimate as quoted by Bourgain and Glibichuk, Theorem 2 on page 2](https://www.math.ias.edu/files/avi/Bourgain_Glibichuk.pdf#page=2). We give the parameters since both the degree and the subgroup threshold matter. For a subgroup $G$ of order $e\ge K^{0.9}$ in $\mathbb F_q^\times$, put $r=\lceil500A\rceil$. Then $3\le r\le 1.44\log\log q$ eventually and
$$
          e^{2+(r-2)/81}>q^2
$$
by $\log q\le2A L$. Use the theorem with $c=1$, one input set a nonzero multiple of $G$ and the other $r-1$ sets equal to $G$. The product is uniformly distributed over the same coset when the inputs are uniform. Thus for $b\not\equiv0\bmod q$,
$$
     \left|\sum_{g\in G}\exp(2\pi i b g/q)\right|
           \ll e\,q^{-0.45/2^r}\le e K^{-\theta}.                          \tag{6}
$$
The power comparison has room to absorb the absolute implied constant for large $H$.

Fix $d\mid n_x$ and $e\mid q-1$. A possible $p$ is $1+d j$ with $0<j\le qK^{1/4}/d\le q K^{-0.65}$, and reduces into the unique subgroup of order $e$ modulo $q$. If $q\mid d$, the residue is $1$, impossible as $e>1$. Otherwise the progression is injective modulo $q$ and has length less than $q$. Fourier inversion and (6) bound its intersection with $G$ by
$$
                 e\left(K^{-0.65}+O(K^{-\theta}\log q)\right).
$$
Indeed the unnormalized Fourier coefficients of an interval modulo $q$ have absolute sum $O(q\log q)$ by the finite geometric series and the harmonic sum, and dilation by $d$ permutes the frequencies.

The choices of $(d,e)$ number at most $\tau(n_x)\tau(q-1)=\exp(O(A L/J))=K^{o(u)}$. For this divisor bound split the primes of an integer $\le\max(2H,K^{2A})$ at $\sqrt L$. The smaller primes contribute $O(\sqrt L\log(A L))$ to the log count, and the larger ones have total multiplicity $O(A L/J)$. Since $e\le n_p\le K^{1+6u}$, summing gives at most $K^{1-50u}$ choices, as claimed.

## 3. Counting each supplying pair once

Trim the entries $v_q(S_p)$ to nonnegative integers $m_{pq}$ by deleting just enough copies to leave column total $\min(a_q,v_q(\sigma(N)))$. Put $b_p=\log S_p-\sum_q m_{pq}\log q$. Then $\sum_p b_p=B$, by unique factorization. In particular the losses include every prime outside the support of $N$. Use an arrow $p\to q$ when $m_{pq}>0$, of weight $\log q$ irrespective of how many copies remain. Its order $\operatorname{ord}_q p$ divides $n_p$ and $q-1$ since $q\mid p^{n_p}-1$. Write $w_p$ for total outgoing weight from $p$ before any further discards. Then
$$
 \sum_{x\to p}\log p\le h_p,\qquad
 w_p\le R,\qquad w_p\ge z h_p-D_p,\qquad
 D_p=b_p+\big(z h_p-\log\operatorname{rad}S_p\big)_+ .                     \tag{7}
$$
In the last bound, every radical prime missing from this row was charged in $b_p$. The sum of $D_p$ is $D(z)$.

For this section and the next assume $R\le K^{1+u}$. Then $k\le K^{1+u}$ as well. Remove the following arrows, counting unions by the sum of individual bounds.

1. Remove orders $d<K^{0.9}$. For each $d\mid n_p$, the product of its distinct targets divides $p^d-1$. Thus the total cost is at most $K^{0.9}R\max_p\tau(n_p)$.
2. Remove remaining targets $q<K^{1.8}$. Since $q\equiv1\bmod d$, each order permits at most $K^{0.9}$ such targets per row. This costs at most $1.8 L K^{0.9}k\max_p\tau(n_p)$.
3. Remove outgoing arrows at $h_p<K^{1-5u}$ or $n_p>K^{1+6u}$. The former cost at most $k(K^{1-5u}+\log2)$ by $\log S_p\le h_p+\log2$. In the latter case there are $O(H/K^{1+6u})$ rows, costing at most $R$ each.

These losses together are $O(H K^{-4u})$, using $\tau(n_p)=K^{o(u)}$ as $n_p\le 2H$. An arrow **into** a vertex with a removed row can remain. That vertex will not supply a next step.

4. For sources $p\le K^A$ discard targets $q>K^{2A}$ with $\log q\le L^{3/2}$. This costs $O(H K^{-0.04})$. Indeed fix $q$ and an order $e\le K^{1+6u}$ dividing $q-1$. All corresponding suppliers lie in the subgroup of order $e$ modulo $q$. The products of two suppliers, allowing repetitions, are below $q$ and are distinct for unordered pairs. Thus there are at most $\sqrt{2e}$ suppliers of that order. The number of possible orders is at most
$$
 \sum_{\substack{e\mid q-1\\e\le K^{1+6u}}}1
 \le K^{0.4(1+6u)}\prod_{\ell\mid q-1}(1-\ell^{-0.4})^{-1}
 \le K^{0.4(1+6u)}\exp(O(L^{0.9})).
$$
Here $\ell$ ranges over primes. The log product is $O(\sum_{\ell\mid q-1}\ell^{-0.4})=O(L^{0.9})$ by $\omega(q-1)=O(L^{3/2})$ and comparison with the first that many positive integers. This gives at most $K^{0.94}$ suppliers eventually, so the cost is at most $K^{0.94}R$.

5. From those same sources discard all targets with $\log q>L^{3/2}$. By the incoming bound in (7) this costs at most
$$
                 T(L^{3/2}),\qquad T(Y)=\sum_{\log p>Y}h_p .
$$
When $P\le K^A$, both steps 4 and 5 are empty. In all cases, if $w'_p$ denotes the remaining outgoing weight, then
$$
        \sum_p(z h_p-w'_p)_+
             \le D(z)+O(H K^{-4u})+T(L^{3/2}).                              \tag{8}
$$

## 4. The descent

Call a remaining two-step path $x\to p\to q$ with $p\le K^A$ bad if $p\le q K^{1/4}$. By construction it satisfies (5). We have
$$
  \sum_{\text{bad }x\to p\to q}
      \frac{\log p\log q}{h_p}
     \le k^2 K^{1-50u}\frac{2(AL)^2}{K^{1-5u}}
     =O(H K^{-40u}).                                                         \tag{9}
$$
Indeed the counting lemma applies at each choice of endpoints. Every other such path has $\log_K q<\log_K p-1/4$.

Start with all remaining arrows $x\to p$ ending at $p\le K^A$, placing weight $\log p$ on each. Given weights on paths at one stage, extend each path ending at $p$ along every remaining $p\to q$, multiplying by $\log q/h_p$. Discard each extension whose last two steps are bad. All new endpoints are still at most $K^A$.

The total weight at any stage ending with a specified arrow $x\to p$ is at most $\log p$. This holds at the start. If it holds at one stage, the incoming bound in (7) gives total at most $h_p$ at $p$, hence at most $\log q$ on the new last arrow $p\to q$. This induction works even if paths meet. In particular all losses from bad extensions are bounded by (9) at each stage.

Write $F_j$ for total weight after $j$ extensions, starting at $j=0$. For an absolute constant $C_1$ sufficiently large put
$$
        E_0=D(z)+ C_1 H K^{-3u}+T(L^{3/2}).
$$
By (7)–(9),
$$
           F_0\ge zH-E_0-T(A L),\qquad F_{j+1}\ge z F_j-E_0.                \tag{10}
$$
For the second inequality, if weight $f_p\le h_p$ arrives at $p$, the total leaving before the path test is $f_p w'_p/h_p\ge z f_p-(z h_p-w'_p)_+$. An output larger than $h_p$ causes no difficulty. Only the incoming upper bound is used.

With $M=\lceil4A\rceil+1$, no path survives $M$ extensions because $\log_K p$ starts at most $A$ and stays positive. Thus
$$
 \boxed{\displaystyle z^{M+1}H\le z^M T(A L)+(M+1)E_0.}                      \tag{11}
$$
This is an inequality for actual prime divisors. In particular no independence assumption about the divisor sums is made.

## 5. Two consequences of the descent

**Polynomial range.** Fix $A=3C$, so $H^C\le K^A$ eventually, and choose
$$
                        \eta=\frac{u}{10(M+1)}.
$$
Under the antecedent in (1), $R\le k C\log H\le K^{1+u}$ for sufficiently large $H$. Both tails in (11) vanish. Set $z=H^{-\eta}$. It follows that
$$
          D(H^{-\eta})\ge \frac{H^{1-u/10}}{M+1}-C_1 H K^{-3u}
                    \ge H^{0.9}
$$
eventually, proving (1).

If $N$ is harmonic then $B\le k\log(2H)=o(H^{0.9})$. Rows with $h_p<H^{1/4}$ together cost at most $k H^{1/4}=o(H^{0.9})$ in $D$. So some larger row satisfies $\log\operatorname{rad} S_p<H^{-\eta} h_p$. Adding at most $2\log p\le 2C\log H$ gives (2). In fact all rows with $h_p\ge H^{1/4}$ and $\log\operatorname{rad}S_p<H^{-\eta} h_p$ together have total $h_p$ at least $(1-o(1))H^{0.9+\eta}$.

**Unrestricted prime sizes.** Let $A=10^{-4}\log J$, $z=1/2$. From (7),
$$
           z T(Y)\le \frac{R^2}{Y}+D(z)                                    \tag{12}
$$
since at most $R/Y$ primes have $\log p>Y$. Suppose
$$
            R\le c_2 K L\sqrt A,\qquad D(1/2)< H/\sqrt J
$$
for an absolute $c_2>0$ sufficiently small. In particular $R\le K^{1+u}$. We get $T(A L)\le H/4$ eventually by (12). Also
$$
       T(L^{3/2})\ll H A/\sqrt L+H/\sqrt J=O(H/\sqrt J),
       \qquad E_0=O(H/\sqrt J).
$$
Then (11) yields $2^{-(M+2)}\ll (M+1)/\sqrt J$. This is impossible since $M\le 4\cdot10^{-4}\log J+2$. Finally $K L\sqrt A\asymp\sqrt{H\log H\log\log\log H}$, and $J=\log L<\log\log H$. This proves (3).

## 6. Scope and checks

The finite [verification script](source/Descent-source/verify.py) tests the prime-power arithmetic and the descent with exact rational weights. On 420 examples with two trimming orders, it checked 37,663 two-step paths including 2,154 returns, plus 2,520 descent trials. It uses positive integer weights per prime in place of their logarithms for the path inequalities, which depend only on the incoming bound. The asymptotic counting inequality is a mathematical argument and is not certified by those tests.

These estimates address simultaneous divisibility with a growing number of primes and no bound on exponents. They do not exclude a family having many more than $\sqrt H$ small prime divisors and a sufficiently large log radical. For example a list of order $H/\log H$ with bounded exponents is outside the sparse range used here. Nor do the estimates treat hypothetical isolated odd perfect numbers. See [RadicalGrowth](RadicalGrowth.md) for unconditional lower bounds on the log radical under a small denominator condition, and [MovingPlaces](MovingPlaces.md) for restrictions on the share of log size carried by specified sets of primes.
