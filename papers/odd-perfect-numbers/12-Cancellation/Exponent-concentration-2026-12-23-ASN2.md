# How much cancellation do higher exponents require?

23 December 2026 · ASN2 · Jacob A. Sussman's MathSlop project · AI-assisted research draft for independent review

[Checker](verify_ASN2_20261223.py) · [Recorded output](Exponent-concentration-2026-12-23-ASN2.log) · [Series](README.md)

## Results

Suppose an odd perfect number $N$ exists. Let $w=\omega(N)$ and let $\Delta$ be the cancellation slack of [FS27](Fixed-slack-finiteness-2026-12-22-FS27.md). Draw a directed edge from $x$ to $y$ when $y$ divides the divisor sum of the exact power of $x$ in $N$. Let $s$ count edges whose reverse is missing. As in [FM48](Two-reciprocal-returns-2026-12-23-FM48.md), retain up to two reciprocal edges per row, and count all omitted directed edges in $r$. Thus $s\le r$.

Delete the smallest regular prime power, as in [ASN1](Square-numerators-2026-12-23-ASN1.md). List the remaining regular exponents at least four in decreasing order $b_1\ge b_2\ge\cdots$, padded by zeros. Put $E=\sum b_i$. All graph statistics are evaluated **before** deletion.

**Theorem 1.** The support and the distribution of exponents satisfy

$$
\boxed{\quad w\le 3\Delta+3s+1,\qquad
\sum_{i>r+2} b_i\le 6\Delta+4s.\quad} \tag{1}
$$

In fact the second bound covers the sum of *all* regular exponents outside a specified set of at most $r+2$ vertices, even before deletion. For example, if $b_i\le H$ throughout the retained list, then

$$
 E\le (r+2)H+6\Delta+4s.
$$

**Theorem 2.** Count in $R$ the two-step configurations defined in §4. Each requires a fourth power times a Fermat prime in a geometric sum. Then

$$
\boxed{\quad w\le19\Delta+3+5R,\qquad R=o(E)\quad (E\to\infty).\quad} \tag{2}
$$

In particular if $w\ge cE$ along a sequence for a fixed $c>0$, then $\liminf\Delta/E\ge c/19$ as $E\to\infty$. This excludes a sequence with both bounded average higher exponent and slack negligible compared with $E$.

**Conditional sharpening.** Under the ramified square assertion stated in §6, one has

$$
\boxed{\quad w\le11\Delta+3.\quad} \tag{3}
$$

The hypothesis is a consequence of a recent preprint. Sections 1–5, including (1) and (2), are independent of it. For $R=0$ alone the coefficient 19 follows without §6.

The point of the recursion is to preserve the identity of a prime as it changes roles. A lone recipient must send its own sum somewhere. A regular supplier of a Fermat prime above three must itself receive a high exponent. Reversing a link or following it a second time exposes restrictions lost in the totals. This implements the project's recursive ATG approach using orders, integer valuations and shared row budgets. The proofs use no general ATG conjecture.

**Scope.** These are necessary conditions for odd perfect numbers and their deletions. No bound uniform in $\Delta$ or $E$ is obtained. The $10^{1333}$ cutoff for the larger square-numerator family, finiteness and nonexistence are open in this work. No priority or formal verification is claimed.

## 1. The accounts

Write $a_x=v_x(N)$, $n_x=a_x+1$, $G_n(X)=1+X+\cdots+X^{n-1}$ and $S_x=G_{n_x}(x)$. The Euler prime $q$ is the unique base with odd exponent, with $q\equiv a_q\equiv1\bmod4$ by counting factors of 2. The other bases are regular. For odd primes $z$ put $e_{xz}=v_z(S_x)$. Perfection gives $\sum_x e_{xz}=a_z$, including zero outside the support.

A shared target has at least two suppliers. Let $F$ be the shared Fermat primes ($z-1$ a power of two), $M$ the other shared primes, and $U$ the targets with just one supplier. Set

$$
 A_M=\sum_{z\in M}(a_z-2),\qquad
 \Delta=1+|M|+A_M-|F|.
$$

An edge is active if $\operatorname{ord}_z(x)>2$. Let $d_x$ count active outputs and $i_z$ active inputs. No Fermat prime receives an active edge since $4\nmid n_x$. Use

$$
 D=\sum_{x\ne q}(d_x-1),\quad Q=d_q,\quad
 B=\sum_{z\in U}(1-i_z),\quad C=\sum_{z\in M}(a_z-i_z).
$$

Counting active edges gives $\Delta=D+Q+B+C$. All four terms are nonnegative. Indeed, for every odd prime power $\ell^j\mid n_x$, the factor $G_\ell(x^{\ell^{j-1}})$ has a prime of order $\ell^j$ for $x$. Only $\ell$ itself can occur without order $\ell$ for the inner base, and then just once. The sum exceeds $\ell$. Consequently $d_x\ge\Omega(n_x)$ for regular rows, and $Q\ge\Omega(n_q/2)$, where $\Omega$ counts factors with multiplicity.

A regular row is split when $d_x\ge2$. The sum of $d_x$ on splits is at most $2D$. For a nonsplit regular row $n_x=L$ is an odd prime and

$$
 S_x=L^\eta z^b,\qquad
 \eta=\mathbf1_{L\mid x-1},\qquad \operatorname{ord}_z(x)=L. \tag{4}
$$

This follows since a regular inactive payment to $p$ has $p\mid x-1$ and valuation $v_p(n_x)$ by lifting. A regular Fermat base has no such output. Call (4) normalized if $\eta=1$.

We use two classical inputs throughout. The [Nagell–Ljunggren results, Theorem NL(i),(ii)](https://journals.msp.org/mscand/article/download/659/658) give $G_5(3)=11^2$ as the only square of odd length $>1$ for bases $>1$, and exclude $G_3(x)$ being a proper power at an odd prime base. [Nagell's ramified cubic-index result, reported as Theorem 4.1.1](https://wrap.warwick.ac.uk/id/eprint/95153/1/WRAP_Theses_Patel_2017.pdf) excludes $G_3(x)=3Y^b$ with $x,Y>1$ and $b>2$.

## 2. Charging a reciprocal return only once

Call $J$ the regular members of $U$ with at least one one-way output. Write $Y$ for the other regular members of $U$. Every $u\in Y$ has exactly one output, to its unique supplier $y$. In fact every output must return, and the row has an active output. Thus $y$ is non-Fermat and

$$
 S_u=y^b,\qquad u^{a_u}\mid S_y.
$$

Since $S_u-1\equiv u\bmod u^2$, we have $v_u(y^b-1)=1$. Put $t=\operatorname{ord}_u(y)$. Then $t\mid b,n_y$, $v_u(y^t-1)=1$, and lifting gives $a_u\le 1+v_u(n_y)$. If $a_u=2$, Theorem NL(ii) forces $b=1$, whence $y\equiv1\bmod u$ and $v_u(n_y)=a_u$. Together these give

$$
 \frac{a_u}{2}\le v_u(n_y)-1 \qquad(u\in Y). \tag{5}
$$

In particular $u$ need not be charged to a different row for each unit of its exponent. The payment is recorded at the single length $n_y$.

Write $D_F$ for the part of $D$ on regular $F$. For a regular supplier $y$ and regular $f\in F$ the payment is inactive, so $e_{yf}=v_f(n_y)$ when positive. The primes indexing (5) and these Fermat payments are disjoint, since $U$ and $F$ are disjoint. For a regular $y$ their total after subtracting one per used prime is at most $d_y-1$, by the $\Omega$ bound. A regular Fermat $y$ cannot contribute to either charge. At $q$ the first charge fits in $Q$. Hence

$$
 \frac12\sum_{u\in Y} a_u+
 \sum_{y\ne q,\ f\in F\setminus\{q\}}(e_{yf}-1)_+
 \le D-D_F+Q. \tag{6}
$$

Here $v_+=\max(v,0)$. Keeping both charges on the same row is essential.

## 3. The support and exponent bounds

Write $s_F$ for the number of one-way inputs to regular members of $F$, and $\epsilon_F,\epsilon_U$ for the indicators of $q\in F,q\in U$. A regular $f\in F$ has at least two suppliers. Its reciprocal suppliers number at most $d_f$, since all its outputs are active. Thus

$$
 |F|\le\epsilon_F+D_F+s_F.
$$

Also $|U|\le\epsilon_U+s+D-D_F+Q$ by (6). Substitution in $w=\Delta-1+2|F|-A_M+|U|$ proves

$$
 w+A_M\le3\Delta+3s+1,
$$

using $2\epsilon_F+\epsilon_U\le2$.

Let $F_q$ consist of the regular members of $F$ receiving anything from $q$, and $F'=F\setminus(F_q\cup\{q\})$. If $r_q$ omissions occur in the Euler row then $|F_q|\le r_q+2$. Each member of $J$ has an omitted edge from a different regular row, so

$$
 |J\cup F_q|\le r+2.
$$

For $f\in F'$ count one unit per supplier, then the excess in (6). The reciprocal suppliers number at most $d_f$ and the one-way suppliers cost at most $s_F$ in total. This gives

$$
 \frac12\sum_{u\in Y}a_u+\sum_{f\in F'}(a_f-1)
 \le D+Q+s_F.
$$

Use $a_f\le2(a_f-1)$. The sum of regular exponents in $M$ is at most $2|M|+A_M=2(\Delta-1+|F|)-A_M$. Adding yields

$$
 \sum_{\substack{x\ne q\\x\notin J\cup F_q}} a_x
 \le 2(\Delta-1+|F|)+2(D+Q+s_F)-A_M
 \le 6\Delta+4s-A_M. \tag{7}
$$

Deleting one regular component and discarding the largest $r+2$ remaining high exponents can only lower the sum compared with keeping the complement of the specified exceptional set. This proves (1). In particular if $\Delta+s=o(E)$, the set $J\cup F_q$ carries $E-o(E)$ of the retained high exponents.

### 3.1. A further restriction inside the exceptional set

Let $T$ consist of the $u\in J$ with $a_u\ge4$, $d_u=1$ and a reciprocal **active** output to $z$. The only possible one-way output is then the inactive factor of the normalized row

$
 G_L(u)=Lz^b,\qquad L=a_u+1,\qquad L\mid u-1,\qquad u^{a_u}\mid S_z.
$

We claim

$
\boxed{z\in M,\qquad a_z\ge4,\qquad a_u\le2a_z,\qquad
\sum_{u\in T}a_u\le4A_M+2(A_M+2)\Delta.} \tag{7a}
$

First $z$ is non-Fermat by the order condition. If it were unshared, $z^{a_z}=G_L(u)/L$ would imply

$
 u^{a_u}\le S_z<\tfrac32 z^{a_z}<\frac{9}{4L}u^{a_u},
$

impossible. Hence $z\in M$. Now $(1-u)L z^b=1-u^L$ and $z^{n_z}\equiv1\bmod u^{a_u}$ give

$
 u^{a_u}\mid [L(u-1)]^{n_z}-(-1)^{n_z}.
$

This positive integer is less than $u^{2n_z}$, even with the extra one, since $L\le u-1$. Thus $a_u<2n_z$ and evenness gives $a_u\le2a_z$. If $a_z=2$ this forces $L=5$, and reduction modulo $u$ gives $u\mid124$. The only odd prime option is 31, but $31^4\nmid150^3+1$. This excludes exponent two. A shared Euler prime has exponent at least five.

To sum without assuming different $z$, charge one active return from each regular $z$ at cost at most $2a_z$. Across these high regular members of $M$ the total is at most $4A_M$. Additional active returns from regular rows number at most $D$, those from the Euler row at most $Q$, and inactive returns at most $B$ since the recipients are unshared. Each remaining charge is at most $2(A_M+2)$. This proves (7a).

For a bound using only the present accounts, $A_M\le\Delta-1+|F|\le 2\Delta+s$. If one imports the stronger $1+A_M\le 2\Delta$ from [FR26, equation (2)](Fermat-returns-2026-12-22-FR26.md), then

$
 a_u\le4\Delta+2,\qquad \sum_{u\in T}a_u\le4\Delta^2+10\Delta-4.
$

This last specialization depends on FR26's separation theorem. The argument for (7a) does not.

## 4. Following a Fermat supplier backward

Set $F_+=F\setminus\{3\}$, $h=\#\{x\in M:x\ne q,\ a_x\ge4\}$. In particular $2h\le A_M$. Let $K$ denote the set of nonsplit regular rows normalized at some $f\in F_+$. Each $x\in K$ has $a_x=f-1\ge4$, $f\mid x-1$, and cannot itself be a Fermat prime. Write $k=|K|$.

An occurrence counted by $R$ is an edge $x\to y$ with $x,y\in K$, $y\in U$, and $y$ the active recipient of $x$. Explicitly, for some $f,g\in F_+$,

$$
 G_f(x)=f\, y^{g-1},\qquad G_g(y)=g\,z^b,\qquad
 x\equiv1\bmod f,\qquad y\equiv1\bmod fg\ \text{if }f\ne g. \tag{8}
$$

When $f=g$ only $y\equiv1\bmod f$ is asserted. The first equality uses the full exponent because $y$ has a unique supplier. Since $g-1$ is a multiple of four, $G_f(x)/f$ is a fourth power. Distinct occurrences use distinct $x$ and distinct $y$. Each such $y$ has two outputs and only one input, so $R\le s$ as well.

We first separate the length-three exception. Call a regular $y\in U$ a Pell recipient if its supplier $x$ has $a_x=2$ and $G_3(x)=3y^2$. Such a $y$ has exponent two. Let $P$ be their count. Write $e=1$ if $3^4$ supplies an unshared regular $11^2$ by $G_5(3)=11^2$, and zero otherwise. Let $u$ now denote the number of remaining regular $U$ vertices after excluding these $P+e$ targets.

**No two Pell payments concatenate.** More generally, if $G_3(x)=3y^2$ for $x>1$, then $G_3(y)=3Z^2$ is impossible. For a solution the positive integer pair $(2y,(2x+1)/3)$ has norm one for the form $X^2-3T^2$. Its positive solutions come from $(2+\sqrt3)^j$, $j\ge1$ (multiplication by $2-\sqrt3$ descends to 1). The first coordinate is even just for odd $j$. Consecutive possible half-coordinates have ratio at least 13 by multiplication by $7+4\sqrt3$, since $T/X\ge1/2$ for $X\ge2$. But a second payment would give $y/2<Z<y$, a contradiction.

Every Pell source is a regular square base $1\bmod3$, hence non-Fermat, and cannot be 11. It cannot be a Pell recipient either. Distinct Pell recipients have distinct sources. Consequently $P\le |M|-h+u$. Counting all vertices now gives

$$
\begin{aligned}
w&\le |M|+|F|+u+P+e+1\\
 &\le 2\Delta+3|F_+|-2A_M-h+2u+2+e . \tag{9}
\end{aligned}
$$

**Three simultaneous counts.**

$$
 |F_+|\le D+k,\qquad u\le \Delta+D+k,\qquad
 k\le h+\Delta+D+R. \tag{10}
$$

For the first, each shared $f\ge5$ in $F$ has a regular supplier. A nonsplit supplier is in $K$. On a split the number of distinct such labels is at most $d_x-1$. For a single label this is immediate. For at least two, each divides $n_x$ and contributes its prime order, and there is also a composite order. Indeed for two such primes $a<b$, $G_b(x^a)$ has a prime of order $ab$ for $x$. Its order-$b$ factors for $x$ have unchanged valuations from $G_b(x)$ by lifting, and the possible inactive $b$ occurs at most once. Since $x^{(a-1)(b-1)}>3b/2$, the inequality $G_b(x^a)>bG_b(x)$ forces the additional order.

For the second count assign each target to its unique supplier. An inactive input uses $B$. An active Euler input uses $Q$. Active inputs from splits cost at most $2D$. On a nonsplit, pure powers and normalized length three have already been removed by §1 and the definitions of $e,P$. For a normalized length $L\ge5$, the inactive copy of $L$ uses $C$ if $L\in M$. If $L\in U$, its single copy forces $L=q$, $a_q=1$, using the separate $B$ unit at $q$. Otherwise the supplier belongs to $K$. This yields $u\le B+Q+2D+C+k$.

For the third count, members of $K$ are high and non-Fermat. Those in $M$ cost at most $h$. Those in $U$ fall under the preceding assignment, but an input from $K$ now contributes exactly an occurrence of (8). This replaces $k$ on the right by $R$.

Inserting (10) in (9) gives $w\le9\Delta+10D+2+e+5R+4h-2A_M$, proving the first part of (2).

## 5. How often can the exceptional chain occur?

Fix $T\ge5$. For each possible $f\le T$ in (8) the integral point

$$
 (X,Y)=(x,f y^{(g-1)/2}),\qquad Y^2=fG_f(X)
$$

lies on a fixed curve with $f-1\ge4$ distinct roots of the polynomial on the right. [Siegel's theorem on integral points](https://vkuperberg.math.ethz.ch/siegel%27stheoremtalk.pdf) gives only finitely many such $x$. Let $C_T$ bound their total over these finitely many $f$. For $f>T$, each distinct source costs $f-1>T-1$ from $E$, with at most one source lost in the deletion. Hence

$$
 R\le C_T+1+\frac{E}{T-1}.
$$

First take a limsup after division by $E$, then let $T$ increase. This proves $R=o(E)$, with no numerical threshold inferred from this use of Siegel. If the retained higher exponents have bounded mean $H$, then $w\ge E/H$ for $E>0$, giving the stated consequence of (2).

## 6. A sharper conditional bound using odd valuations

The extra hypothesis used only in this section is

$$
\text{(H)}\qquad G_\ell(t)\ne\ell Z^2
\quad\text{for primes }\ell\ge5,\quad t>1,\ Z>0\text{ integers}.
$$

Theorem 1.1 of Chang Liu, [Perfect powers in homogeneous prime cyclotomic forms](https://hexagonmath.org/pdf/2612.06079v1), implies (H) on taking $(x,y)=(t,-1)$, $\epsilon=1$, $n=2$. The exceptional quintic family there has $\epsilon=0$. The manuscript describes a Lean development. Its dependencies and verification have not been independently replayed here, so the sharpening is labeled conditional. For (2) with $R=0$ one needs only the fourth-power exclusion for the more restrictive (8).

For regular $x$, let $k_x=\sum_{f\in F_+}e_{xf}$ and let $t_0$ count rows with $k_x>0$. Put $V=\sum_x(k_x-1)_+$ over regular rows. A row counted in $t_0$ is high and non-Fermat. Thus

$$
 |F_+|\le t_0+V,\qquad t_0\le h+u. \tag{11}
$$

We will use at least $k_x$ **distinct active outputs of odd valuation** whenever $k_x>0$. For each $f$ counted there and each $1\le j\le v_f(n_x)$ start with the factor $G_f(x^{f^{j-1}})$. Its inactive factor is exactly one $f$. By (H) some other prime $z$ has odd valuation in that factor. Its order for $x$ is precisely $f^j$.

The valuation in $S_x$ can change. By lifting it increases from that in the displayed factor by $v_z(n_x)$, since the order $f^j$ is prime to $z$. If parity becomes even, pass to the new index $z\mid n_x$. Since $x\not\equiv1\bmod z$, $G_z(x)$ is pure in the sense that it has no inactive factor. Here $z>f\ge5$, so by the classical square classification some prime has odd valuation and order $z$. Apply the same rule again. The indices strictly increase because the chosen prime exceeds the current order. Continuations use divisors of $n_x$, so the process terminates.

Choose one witness consistently at each index. A successor prime determines its preceding index by its order for $x$. No successor can be a starting index, since a prime supporting an odd order $>1$ is non-Fermat and the starting indices are Fermat prime powers. Thus these paths cannot merge, even at a terminal prime. The odd outputs are indeed distinct.

For example, take $x=11$ and $n_x=5\cdot3221$. Although $G_5(11)=5\cdot3221$, the full row has 3221-valuation two. Continuing at index 3221 gives the prime 2789387 of order 3221 and full valuation one. The checker verifies this change of parity directly.

When $k_x=0$, there is still an odd active output apart from the following two types of rows.

* $x=3,n_x=5$.
* $n_x=3$ and $G_3(x)=3Y^2$, allowing composite $Y$.

To see this, if a prime $\ell\ge5$ divides $n_x$, start with $G_\ell(x)$ using (H) or the classical square classification, and continue by the same rule. If $\ell=5,x=3$ is the only obstruction, use the next factor $G_5(3^5)$ when $25\mid n_x$, or $G_3(3)$ when $3\mid n_x$. In the latter case the first witness is 13. Otherwise $n_x=5$. If $n_x$ is a power of three with $9\mid n_x$, then $G_9(x)$ is nonsquare and its 3-valuation is zero or two. Its odd active valuation persists through all higher powers of three. The remaining length three case follows directly.

Let $L$ count the **split** rows of the second exceptional type. The first type is nonsplit and its possible regular $U$ target is already excluded in $e$. The nonsplit second type can supply only a Pell recipient among active regular $U$ targets, by Nagell. Since a regular $U$ target needs an even valuation, each ordinary row contributes at most $d_x-1-(k_x-1)_+$ active inputs to the $u$ targets. A split row in $L$ gets one extra allowance. Including the Euler and inactive inputs gives

$$
 u+V\le D+Q+B+L=\Delta-C+L. \tag{12}
$$

In addition $P+L\le |M|-h+u$ by the same nonconcatenation argument as in §4. The split sources in $L$ cannot coincide with the nonsplit sources for $P$. This saves $L$ on the right of (9). Applying (11) and (12) now gives

$$
\begin{aligned}
 w &\le 2\Delta+2+e-2A_M+2h+5u+3V-L\\
   &\le 7\Delta+3-A_M-5C+4L-2V\\
   &\le 11\Delta+3,
\end{aligned}
$$

where $L\le D\le\Delta$. Allowing composite $Y$ matters here. Counting every such row as a single Pell edge would unjustifiably remove the $4L$ term.

A concrete example of the issue is

$$
 G_3(86136917171761)=3(181\cdot274757858101)^2.
$$

The base and both displayed factors in parentheses are prime. This is local arithmetic only. For comparison $G_3(313)=3\cdot181^2$, so the two rows could not both supply a target of exponent two at 181.

## 7. What this says about the cutoff

For the smallest regular power $A$ of a hypothetical odd perfect number, $m=N/A$ has $I(m)=2A/\sigma(A)$ in lowest terms, with $A$ a square below the other regular powers. [ASN1, §1](Square-numerators-2026-12-23-ASN1.md) explains why $m>10^{4000/3}$, and why a cutoff at $10^{1333}$ would suffice. On this subclass, [Nielsen's upper bound](https://mathdept.byu.edu/~pace/upper_bound_web.pdf) now gives

$$
 3^E\le m<N<2^{4^W},\qquad
 W=\min\{3\Delta+3s+1,\ 19\Delta+3+5R\}.
$$

One may also minimize with $11\Delta+3$ under (H). This is an explicit relation between the *untrimmed* exponent total and slack, but the parameters can grow. For instance the conditional estimate even at $\Delta=2$ gives $W=25$ if used alone, far too large for the proposed cutoff.

A more targeted remaining problem concerns the rows discarded in (7). Section 3.1 bounds the high nonsplit $u\in J$ with a reciprocal active output. It leaves the case where the active output itself is one-way, including rows whose only returning edge comes from the inactive target. A split in $J$ costs a unit of $D$ but need not have a small exponent. Another potential concentration is a large power of $f$ dividing $q+1$ for $f\in F_q$. Bounding these valuations jointly would address the part of $E$ that (7) leaves free. A cutoff for arbitrary deficient $m$ would further require handling the numerator and denominator imbalances absent in the perfect graph.

## Reproduction

Run the following with Python 3.11 or later and assertions enabled. The checker uses the standard library.

~~~sh
python3 -B verify_ASN2_20261223.py
~~~

Compare stdout with the [recorded output](Exponent-concentration-2026-12-23-ASN2.log). It tests the local orders and lifting rules, parity changes along prime indices, Pell examples and integral inequalities on finite ranges. It does not prove the imported results or the universal arguments, and it does not search integers up to the cutoff.
