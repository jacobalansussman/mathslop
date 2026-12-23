# Shared primes across successive generations of divisor sums

23 December 2026 · ASN5 · MathSlop · AI-assisted proof draft for independent review

[Series](README.md) · [Checker](verify_ASN5_20261223.py) · [Recorded run](Shared-generations-2026-12-23-ASN5.log)

## What changes when rows share their targets?

A prime can receive hundreds of contributions of multiplicity one. A bound on large individual valuations misses that case. We keep the whole incoming column when following a contribution through the next divisor sum. Three estimates work together in (14).

* **How many rows feed a set of primes?** For a set $T$ as in §1, let $E_T$ be its total incoming multiplicity. At fixed $t=|T|$, at most $O_t(1+E_T^{3/4})$ returning square and fourth-power rows outside $T$ can feed it. This includes simultaneous returns to several members of $T$. The proof combines a product congruence with the classical unit-equation bound. A version without that bound has exponent $4/5$.
* **How long can the contributions persist?** Subject to the cyclic comparison used in [ASN3](Exceptional-prime-payments-2026-12-23-ASN3.md), take any set of primes of exponent at least 1024 with at most four outputs per row inside the set. Arbitrarily many rows may meet at any target. The internal transfer contracts a weighted sum by a factor below $0.984$ per generation. The part from the initial vector remaining after 100 generations is below a fifth in this measure. External contributions are accounted for separately.
* **When do the counts alone give finiteness?** Without abc, fixed bounds on the number of one-way edges and the number of regular exponents at least six suffice if the lengths of these higher rows and the Euler row are pairwise coprime and coprime to 15. The proof also covers some shared length factors. A separate argument removes the length restrictions when the number of regular exponents at least **four** and the one-way count are bounded.

Sections 1–2 use ordinary arithmetic and the classical Beukers–Schlickewei theorem, with a separate optional improvement using Goel. Section 3 compares an abc argument with a prime-power residue argument that removes that input. Section 4 uses an explicit row inequality, and §5 combines the three bounds. This is a partial result. It gives no universal upper bound of $10^{1333}$ for a failure of the square-numerator conjecture.

## 1. Keeping the columns intact

Work with an odd number $m=Q^\alpha s$ in Euler form, with $Q$ prime, $Q\equiv\alpha\equiv1\bmod4$, $s$ a square prime to $Q$, and
$$
 \sigma(m)/m=2A/D,\qquad (2A,D)=1,\qquad A\ \text{an odd square}.
$$
This includes a hypothetical odd perfect number $N$ by $A=D=1$. The square-numerator target from [ASN1](Square-numerators-2026-12-23-ASN1.md) concerns $4/3<2A/D<2$ with $A$ smaller than every regular prime power. For the counting and cutoff arguments assume $\sigma(m)/m\le 2$. The other restrictions enter only where specified.

Write $x^{a_x}\parallel m$, $n_x=a_x+1$, $S_x=G_{n_x}(x)$ and $G_n(Y)=1+Y+\cdots+Y^{n-1}$. An odd prime $z$ receives $e_{xz}=v_z(S_x)$ copies from $x$. For every odd prime, including those off the support,
$$
 c_z=\sum_x e_{xz}=v_z(m)+v_z(A)-v_z(D). \tag{1}
$$
An arrow $x\to z$ means $e_{xz}>0$. Let $r$ count arrows between supported primes with no reverse. At most $\Omega(A)$ further arrows leave the support, where $\Omega$ counts with multiplicity. Logs are natural.

Choose any set $T$ of supported primes containing $Q$, the supported members of $\{3,5\}$, every regular base of exponent at least six, and every prime dividing both $m$ and $AD$. Write $t=|T|$ and $E_T=\sum_{p\in T}c_p$. The remaining vertices $L$ are exact squares or fourth powers with $x\ge7$ and $c_x=a_x$. Call $x\in L$ clean if **every output returns**. At most $r+\Omega(A)$ members of $L$ fail this test. A clean $x$ has at most $a_x$ distinct outputs because each uses a distinct supplier at its own column.

Let $g$ count clean members of $L$ sending to $T$. For each such $x$ put
$$
 b_p=e_{xp}\quad(p\in T),\qquad B_x=\prod_{p\in T}p^{b_p},\qquad S_x=B_x C_x .
$$
The factors of $C_x$ return from rows of length three or five. Thus $C_x^{15}\equiv1\bmod x$. Since $S_x\equiv1\bmod x$,
$$
 \boxed{x\mid B_x^{15}-1,\qquad \sum_{x\ {\rm counted}}b_p\le c_p.} \tag{2}
$$
There is no step cancelling the individual factors of $B_x$ separately.

**At most 59 rows per vector.** The primes in a class with $B_x=B>1$ are distinct odd divisors of $B^{15}-1$, so their product is at most $(B^{15}-1)/2$. If there are $u$ of them, then, since the partial abundancy product is at most 2,
$$
 B^u\le\prod S_x\le 2\left(\prod x\right)^4<B^{60}.
$$
For $C_x>1$ there are at most three nonzero entries of the vector. A vector of support four requires $a_x=4$, $C_x=1$, hence determines at most one $x$ by strict increase of $G_5$.

### The unit-equation step

For fixed odd prime $\ell$, if the primes of $G_\ell(x)$ other than $\ell$ lie in a specified set of size $j$, [ASN1, §7](Square-numerators-2026-12-23-ASN1.md) bounds the number of distinct bases by
$$
 F_\ell(j)=(\ell-1)^j\,2^{8(j+(\ell-3)/2+2)}.
$$
In fact for a primitive $\ell$th root $\zeta$ the element $u=(x-\zeta)/(\bar\zeta-\zeta)$ satisfies $u+\bar u=1$. The numerator norm is $G_\ell(x)$. There is at most one ideal over each allowed rational prime other than $\ell$ dividing the numerator, since the primitive roots are distinct there. Allow $(\ell-1)^j$ choices. The denominator uses only the place above $\ell$. The rank of the resulting group of pairs $(u,\bar u)$ is at most $(\ell-3)/2+j+1$. Apply [Beukers and Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf).

One can instead count all contained rows against the whole set $T$ once. Using all prime ideals at once and [Goel, Theorem 1.2(2)](https://hexagonmath.org/pdf/2612.01636v1#page=5) under its premise (VA), the cost is at most $C_{\ell,\epsilon}\exp(\epsilon t)$ for every fixed $\epsilon>0$ as in [ASN4, §4](Shared-targets-2026-12-23-ASN4.md). Fixed degree matters. The explicit bound below requires no (VA).

### A count uniform in the sizes and exponents of the primes

For all integers $u\ge0$,
$$
 \boxed{\displaystyle
 g\le\left\lfloor\frac{
 E_T +59\sum_{j=1}^{3}\binom tj\binom{u+1}{j+1}
 +\binom t4\min\left(\binom{u+1}5,(u+1)F_5(4)\right)}
 {u+1}\right\rfloor .} \tag{3}
$$
Also $g\le E_T$. Charge each row its vector weight $b=\sum_p b_p$ and add $(u+1-b)_+$, giving at least $u+1$. The total of the first charges is at most $E_T$. On a specified support of size $j$, the sum of the second charges over positive integer vectors is $\binom{u+1}{j+1}$ by summing the numbers of vectors of weight at most $i$, $0\le i\le u$. Use the 59 bound for $j\le3$. For $j=4$ use either uniqueness per vector or $F_5(4)$ for the specified support. This proves (3). The total last term after division can also be capped at $F_5(t)$ or the optional Goel estimate for $T$.

Taking $u=\lfloor E_T^{1/4}\rfloor$ proves the stated $O_t(1+E_T^{3/4})$ estimate. Omitting the unit-equation alternative and taking $u=\lfloor E_T^{1/5}\rfloor$ gives $O_t(1+E_T^{4/5})$ by elementary means. For example the arithmetic of (3) at $t=4$, $E_T=10^6$, $u=16$ gives $g\le108275$. This is a bound for those parameters, with no claim that they are attained.

One may keep separate prices $\lambda_p\ge0$ for different columns. The same proof charges $\sum_p\lambda_p c_p$ once plus the sum of $(1-\sum_p\lambda_p b_p)_+$ over allowed vectors, with their multiplicity bounds. Restrict $0\le b_p\le c_p$ to keep the sum finite. This form can use the order restrictions of §3 before summing.

## 2. Following the low rows one more generation

There are two useful ways to pass from a boundary count to the entire support.

**Squares and fourth powers together.** With $w=\omega(m)$,
$$
 w\le t+11(2r+\Omega(A)+g). \tag{4}
$$
This adapts [FM51, §§3–4](Mixed-branching-2026-12-23-FM51.md), retaining its local fourth-power lemma as an input. Mark the endpoints in $L$ of internal one-way arrows, the sources in $L$ of escaping arrows and the $g$ clean vertices touching $T$. There are at most $e=2r+\Omega(A)+g$ marked vertices. Every unmarked vertex has only reciprocal neighbors in $L$ and has no output to 3 or 5. Among unmarked vertices there is no pair of the same exponent, since divisibility would force the recipient to be 1 modulo its length and supply that length.

For clarity, consider an unmarked fourth power $x$ with no marked neighbor. All its neighbors $y$ are unmarked squares. A double payment to $y$ would leave $S_y=x^b$, giving $S_y^5\equiv1\bmod y^2$ by $y^2\mid G_5(x)$, contrary to $S_y^5\equiv1+5y\bmod y^2$. Thus $S_x$ is squarefree. Its factors are $11\bmod30$, and $x$ is $7,13$ or $19\bmod30$, by the order tests and missing outputs to 3 and 5. Reduction modulo 3 forces an odd number of factors, at most four. One factor would equal $G_5(x)\equiv1\bmod x$ and its return would require $x\mid3$. Three would have to return with multiplicities $2,1,1$, exactly the configuration excluded by FM51 §3.

Write $s_2,t_4$ for the unmarked square and fourth-power counts, $e_2,e_4$ for incidences from each to marked vertices. Each unmarked fourth power has a marked neighbor. Every unmarked square adjacent to an unmarked fourth power has two neighbors by the same double-payment argument. Other unmarked squares have a marked neighbor. Therefore
$$
 t_4\le e_4,\quad e_2+e_4\le4e,\quad 2s_2\le4t_4-e_4+2e_2 .
$$
These give $s_2+t_4\le10e$, proving (4). Only the correct columns at $L$ and the local lemma were needed.

**A different choice when the number of fourth powers is bounded.** Enlarge $T$ to contain every regular exponent at least four. Then
$$
 \boxed{w\le t+3(r+\Omega(A))+
 F_3(\min(2,t))\binom{t}{\min(2,t)}.} \tag{5}
$$
This proof is independent of the FM51 local lemma. Two clean remaining squares cannot be adjacent. Otherwise both are 1 modulo 3, both supply 3 once and receive back from 3, and the mutual payments must both be one by their columns. Thus $G_3(x)=3y$ and $G_3(y)=3x$, impossible at the larger base since $G_3(x)>3x$ for $x>1$. Consequently a clean square with an output outside $T$ must hit a nonclean square. Each nonclean square has capacity two. All other clean squares have support inside a subset of $T$ of size at most two. Apply the unit bound, padding subsets when necessary.

In particular odd perfect numbers with boundedly many regular exponents at least four and bounded one-way count have bounded support, regardless of the sizes of the exponents. The elementary event bound $N<(12W)^{2^{2W}-1}$ of [FM51, §5](Mixed-branching-2026-12-23-FM51.md) then gives effective finiteness for any integer upper bound $W$ on the support. No assertion of priority is made.

## 3. Order restrictions and a second congruence

For $p\in T$ define
$$
 L_p=\operatorname{lcm}\big(15,\{n_z:z\in T,\ z\ne p\}\big).
$$
Consider a clean low row supplying $p$. Write $d=\operatorname{ord}_x(p)$, $b=e_{xp}$ and $S_x=p^b C$. We have $d\mid n_p$ and $C^{L_p}\equiv1\bmod x$ since every factor of $C$ returns. Thus
$$
 \frac{d}{\gcd(d,L_p)}\mid b. \tag{6}
$$
All rows at that $p,d$ have product of bases at most $(p^d-1)/2$. Comparing their divisor sums as in (2) gives $\sum b<4d$. Hence there are fewer than $4\gcd(d,L_p)$ such rows. In particular another unconditional bound for $g$ is the sum of $4\gcd(d,L_p)-1$ over all $p\in T$ and $d\mid n_p$. In this count duplicate charges increase an upper bound.

**Two moduli.** Following [Huang, §3](https://hexagonmath.org/pdf/2612.05683v1#page=3), keep $C$ in the two identities $1-Cp^b\equiv0\bmod x$ and $1-(1-x)Cp^b=x^{n_x}$. For $j=v_x(S_p)>0$ and $s=n_p/\gcd(n_p,b)$ this gives the more precise tests
$$
 C^s\equiv1\bmod x,\qquad ((1-x)C)^s\equiv1\bmod x^{\min(j,n_x)}. \tag{7}
$$
Indeed $p^{n_p}\equiv1\bmod x^j$. These are the reduced exponents obtained by eliminating $p$ from $Y^{n_p}-1$ and $1-uY^b$, whose resultant up to sign is $(1-u^s)^{\gcd(n_p,b)}$. Powering the congruence directly avoids taking roots of a divisibility. For $C=1$ the first resultant vanishes and must not be used as a positive height bound.

### A length-independent bound when the order is absorbed by the multiplicity

Suppose $d\mid b$. Put $v=(p^b-1)/x$. This is a positive integer. Since $x^{n_x}\equiv1\bmod p^b$, raising $xv\equiv-1\bmod p^b$ to the odd length gives
$$
 p^b\mid v^{n_x}+1,\qquad x^{n_x}\le(p^b-1)^{n_x-1}. \tag{8}
$$
This uses the two directions of the return. For $n_x=3$, $C>1$ is already impossible because both factors of $S_x=p^b C$ are 1 modulo $x$, and $(x+1)^2>G_3(x)$.

Assume here **(ABC69)**, the rational inequality $Z\le K\operatorname{rad}(XYZ)^{70/69}$ for coprime positive $X+Y=Z$, with a specified $K\ge1$ as in [Huang, (1)](https://hexagonmath.org/pdf/2612.05683v1). Apply it to $1+(x^n-1)=x^n$, $n=n_x$. Because $p^b\mid x^n-1$,
$$
 p^{b-1}<K^{69/70}x^{1+n/70}
 < K^{69/70}p^{b(1-1/n)(1+n/70)}.
$$
For $n=3,5$, the gap $1-(1-1/n)(1+n/70)$ is at least $1/7$. Thus
$$
 b<7+\tfrac{69}{10}\log_p K,\qquad
 d\le b\le M:=\lceil7+\tfrac{69}{10}\log_3 K\rceil . \tag{9}
$$
For fixed $p,d$ with $d\mid b$ there are at most three rows by $\sum b<4d$. Combining with (6) gives, for every $T$,
$$
 g\le\sum_{p\in T}
 \left(3M+\sum_{\substack{d\mid n_p\\\gcd(d,L_p)>1}}(4\gcd(d,L_p)-1)\right). \tag{10}
$$
One can always count the rows at an individual $p$ by $c_p$ instead.

**A first finiteness argument under (ABC69).** In a perfect number let $P$ consist of $Q$ and the regular bases of exponent at least six. Use $T=P\cup(\{3,5\}\cap\operatorname{supp}N)$. Suppose the $n_p$ for $p\in P$ are pairwise coprime and coprime to 15. Additional members of $T$ have lengths 3 or 5 and total capacity at most eight. For each $p\in P$ the inner sum in (10) is empty. Thus
$$
 g\le3M|P|+8,\qquad
 w\le |P|+2+11(2r+3M|P|+8).
$$
Under (ABC69), fixed bounds on $|P|$ and $r$ suffice for finiteness in this class, with no cap on $\tau(n_p)$ or the exponents. The result is effective given $K$. A large shared factor of two lengths can reappear in (10), so this argument leaves that case open.


### A stronger count using the first nonzero prime-power residue

The following argument removes the abc requirement from the preceding finiteness assertion. It also works with some overlap. The inputs are (6) and the first nonconstant coefficient test from [FM51, §1](Mixed-branching-2026-12-23-FM51.md), now applied to arbitrary source rows. We explain the extra bookkeeping since the target of an imprimitive factor can occur in more than one layer.

For $p\in T$ put
$
 g_p^{\rm ord}=\gcd(n_p,L_p),\quad b_0=t+2r+2\Omega(A),\quad
 {\cal D}_p=\{d\mid n_p:d>2,\ \operatorname{rad}(d)>\gcd(d,L_p)\}.
$
We claim
$
 \boxed{|{\cal D}_p|\le b_0-1+\omega(n_p).} \tag{10a}
$

*Proof.* In the layer $P_d=\Phi_d(p)$ put $T_d=d/\operatorname{rad}(d)$. This layer divides $S_p$ and is odd. Indeed $4\nmid n_p$, and the only even cyclotomic factor at an odd base among indices $d>1$ dividing such a length is at 2. For odd $d>1$ use $G_d(p)$, and for $d=2e$, $e>1$ odd, use $(p^e+1)/(p+1)$. Since $\Phi_d(X)=\Phi_{\operatorname{rad}(d)}(X^{T_d})$ and the linear coefficient at the squarefree index is $\pm1$, we have
$
 v_p(P_d^{p-1}-1)=v_p(P_d-1)=T_d.
$
The coefficient follows by expanding the product of $1-X^i$ over the divisors with Möbius exponents.

Call a prime divisor $x$ primitive here if $\operatorname{ord}_x p=d$. If it is a clean member of $L$ **and sends back to $p$**, then (6) implies
$
 e_{xp}\ge d/\gcd(d,L_p)>T_d.
$
In particular $p\nmid n_x$, since $n_x=3$ or $5$ is prime and a payment to that same prime can have valuation at most one. From $p^{e_{xp}}\mid x^{n_x}-1$ and lifting at the order of $x$ modulo $p$ it follows that $x^{p-1}\equiv1\bmod p^{T_d+1}$. This argument also handles $p=3,5$.

When there is a primitive prime outside $L$, lacking a reverse or nonclean, charge one such prime to this $d$. Different indices use different primes since the order is unique. At most $t-1$ targets are in $T$, at most $\Omega(A)$ are off the support, and among the remaining targets at most $r$ lack a reverse and at most $r+\Omega(A)$ are nonclean. This accounts for at most $b_0-1$ layers.

Otherwise all primitive factors give the preceding congruence, so at least one nonprimitive factor must explain the exact valuation $T_d$. For an odd prime $z$ of order $e=\operatorname{ord}_z p<d$, the only possible such index is $d=e z^j$, $j\ge1$, and $v_z(P_d)=1$. This follows by differencing $v_z(p^{eu}-1)=v_z(p^e-1)+v_z(u)$ over divisors of $u$. Since $e\mid z-1$, $z$ is the largest prime factor of $d$, so there is only one such $z$. It must satisfy $v_p(z^{p-1}-1)=T_d$. At fixed $z$ the integer $T_d$ grows by a factor $z$ at each successive $j$. This explanation is available at most once per prime $z\mid n_p$. This proves (10a). $\square$

**Separated lengths without abc.** In the perfect-number situation with $P$ as above, $g_p^{\rm ord}=1$ for $p\in P$. All divisors except 1 and possibly 2 are tested. Hence
$
 \tau(n_p)\le b_0+1+\omega(n_p)\le b_0+1+\tfrac12\tau(n_p),
 \qquad g\le 6(b_0+1)|P|+8 . \tag{10b}
$
Here $2\omega(n)\le2^{\omega(n)}\le\tau(n)$ and each order accounts for at most three clean low sources by (6). The final eight again cover extra bases 3 and 5. Together with (4) this gives an explicit quadratic support bound in $|P|+r+1$ and effective finiteness at fixed $|P|,r$. The classification and comparison preprints are unnecessary for (10a)–(10b). The abc estimate (9) can still control isolated orders in a length with many untested divisors.

**Bounded overlaps.** More generally, assume $g_p^{\rm ord}\le G$ for $p\in P$ and $\operatorname{rad}(n_p)>g_p^{\rm ord}$. Then
$
 \tau(n_p)\le \max(64G^2,4G b_0).
$
Take a minimal subset of the distinct prime factors of $n_p$ whose product exceeds $g_p^{\rm ord}$. If its size is $k$, then $2^{k-1}\le g_p^{\rm ord}$. At least $\tau(n_p)/2^k$ divisors contain the whole subset, since including each prime costs at most a factor two. All of them except possibly 2 are tested. Therefore $\tau(n_p)/(2G)\le b_0+\omega(n_p)$. Use $\omega(n_p)\le\log_2\tau(n_p)\le2\sqrt{\tau(n_p)}$. If $\tau(n_p)\ge64G^2$ the last term is at most $\tau(n_p)/(4G)$, giving the bound. By (6) each order costs at most $4G$ clean rows, which proves effective finiteness for fixed $G,|P|,r$ here as well. For example a row of length $3\ell^j$ with $\ell>5$ prime absent from all other high lengths can share the factor 3. Apply the condition to every row in $P$. Prime powers supported entirely on the common factors can evade this argument.

### Why the joint test matters

For example,
$$
 G_5(131)=5\cdot61\cdot973001,\qquad
 \operatorname{ord}_{131}(5)=\operatorname{ord}_{131}(973001)=65,
 \qquad \operatorname{ord}_{131}(61)=5 .
$$
The product $5\cdot973001$ has order dividing 5 modulo 131 even though neither factor has order dividing 15. Taking both 131 and 61 with exponent four forces $21491\mid G_5(61)$. That prime is 3 modulo 4, hence regular in a perfect number, and has order 30 modulo 61. The return is impossible. Similarly, exact fourth powers at 101 and 491 force **two** one-way arrows from 491, to 191 and 603791. These are local implications. No realization in a perfect number is assumed.

## 4. A bound across arbitrarily many generations

Here we allow any number of incoming rows per target, with different valuations. Put $H_x=a_x\log x$. To handle exact cancellation even when $A$ and $m$ have prime factors in common, define for supported $z$
$$
 \theta_z=\begin{cases}
 1& c_z=0,\\
 \min(1,a_z/c_z)& c_z>0 ,
 \end{cases}
 \quad w_{xz}=\theta_z e_{xz}\log z,\qquad K_{xz}=w_{xz}/H_z.
$$
The matrix $K$ in this section is unrelated to the abc constant. Its column sums are at most one. The weights satisfy
$$
 H_z=v_z(D)\log z+\sum_{x\mid m,\ x\ {\rm prime}} w_{xz}. \tag{11}
$$
Indeed $\sum_x w_{xz}=\min(c_z,a_z)\log z$ and $A,D$ are coprime. Proportional allocation is one convenient choice for the surplus. The integer tests above use the original valuations.

Choose a nonempty set $U$ of supported primes with $a_x\ge B\ge 27$ for $x\in U$. Put $d_x=\#\{z\in U:e_{xz}>0\}$, $d_*=\max_{x\in U}d_x$. For $z\in U$ let $v_z^*$ be the fraction of its height supplied by the denominator or rows outside $U$. With $K_U$ the restricted matrix, in row-vector notation,
$$
 {\bf1}={\bf1}K_U+v^*,\qquad
 {\bf1}={\bf1}K_U^j+v^*\sum_{i=0}^{j-1}K_U^i . \tag{12}
$$
The first term on the right of the iterated identity gives the remaining fractions after following $j$ successive internal suppliers. Products of fractions define this proportional allocation through a merge. The recurrence retains the full matrix at each composition, including cycles and all simultaneous returns. It does not count overlapping paths as independent copies.

For $0<\alpha<1$ measure a nonnegative row vector by
$$
 \|f\|_\alpha=\sum_{x\in U} f_x H_x^{1-\alpha}.
$$
Write $\beta=\alpha/(1-\alpha)$. Define the repeated part of a row and its internal fraction by
$$
 J_x=\sum_{z\ {\rm odd\ prime}}(e_{xz}-1)_+\log z,\qquad
 P_x=\sum_{z\in U}w_{xz}/H_x.
$$
These definitions distinguish the sum of copies after the first at each target from the number of suppliers.

**Moment bound.** For $d_x>0$ set
$$
 R_x=d_x^\alpha\left[
 B^{-\beta}P_x+
 (1-B^{-\beta})\frac{J_x}{(1-1/B)H_x}
 \right]^{1-\alpha},
$$
and take $R_x=0$ for an empty row. Then
$$
 \boxed{\|f K_U^j\|_\alpha\le (\max_{x\in U}R_x)^j\|f\|_\alpha .} \tag{13}
$$
This part is algebraic. It is useful when the displayed factor is below one.

*Proof.* For one row put $p_z=w_{xz}/H_x$ and $k_z=w_{xz}/H_z\le\min(1,e_{xz}/B)$. The weighted row sum divided by $H_x^{1-\alpha}$ is exactly
$$
 \sum_{z\in U}p_z^{1-\alpha} k_z^\alpha
 \le d_x^\alpha\left(\sum_{z\in U}p_z k_z^\beta\right)^{1-\alpha}
$$
by Hölder. For integral $e\ge1$ use the chord on $0\le t\le1-1/B$ of the convex function $B^{-\beta}(1-t)^{-\beta}$ at $t=1-1/e$. Beyond the right endpoint the chord is at least one. Thus
$$
 \min(1,e/B)^\beta\le B^{-\beta}
 +(1-B^{-\beta})\frac{1-1/e}{1-1/B}.
$$
On multiplying by $p_z$ the last numerator charges at most $(e_{xz}-1)\log z/H_x$. This proves the row bound, and summing over sources then iterating proves (13). The same proof allows different edge restrictions at each generation with the corresponding product of factors.

### Constants from the cyclic comparison

Use **(C)**, the hexagonal comparison stated in [C. Liu, §2, (4)](https://hexagonmath.org/pdf/2612.06079v1#page=4), through the two-sign estimate [ASN3, §4, (8)](Exceptional-prime-payments-2026-12-23-ASN3.md). The precise imported consequence is
$$
 0.47 J_x < n_x\log x/3+2.95
 \quad(n_x\ge6,\ n_x\log x\ge27).
$$
Consequently $P_x\le1+1/B$ by $S_x< x^{a_x+1}$, and, since $\log x>1$,
$$
 J_x/H_x\le J(B):=\frac{(1+1/B)/3+2.95/B}{0.47}.
$$
Substitute these bounds and $d_*$ in $R_x$ to get a uniform factor $\rho$. The following are strict upper bounds, verified using rational intervals.

| Minimum exponent $B$ | Maximum outputs within $U$ | $\alpha$ | Upper bound on $\rho$ |
|---:|---:|---:|---:|
| 256 | 2 | $1/9$ | 0.956 |
| 1024 | 4 | $1/17$ | 0.984 |
| 4096 | 4 | $1/13$ | 0.964 |
| 65536 | 8 | $1/17$ | 0.975 |

For the second row $0.984^{100}<1/5$. This is a contraction of the weighted sum of the internally traced fractions. New contributions in (12) can replace what has left. In particular the statement does not say that the integer $m$ shrinks on iteration.

**Growing degrees.** If $d_*\le B^\gamma$ with fixed $\gamma<41/141$, there is a uniform contraction for all sufficiently large $B$. In the bound for $\rho^{1/(1-\alpha)}$ take $\beta=c/\log B$ for a small fixed $c>0$. Its limiting upper bound is
$$
 e^{\gamma c}\left(\frac{100}{141}+\frac{41}{141}e^{-c}\right).
$$
It equals one at zero and has negative derivative there, proving the claim. There is no bound on the number of incoming suppliers.

**Alternative input.** The same algebra works under (ABC69) independently of (C). Applying it to $1+(x^{n_x}-1)=x^{n_x}$ gives
$$
 J_x/H_x\le \frac1{70}+\frac{1+1/70}{B}+\frac{69\log K_{\rm abc}}{70 B}
$$
since $\operatorname{rad}(x(x^{n_x}-1))\le x^{n_x+1}e^{-J_x}$. The asymptotic degree threshold then becomes every $\gamma<69/70$ by the same derivative argument. The onset depends on the abc multiplier. This is not a numerical claim at $B=1024$.

## 5. The combined cutoff test

Take $U\subseteq T$ satisfying §4 with $\rho<1$. Let $g_*$ be any proved upper bound for $g$, for instance the minimum of (3), the order count following (6), the refinements (10a)–(10b) when applicable, and (10) under its separate input. For $j\ge0$, let $L(j)$ be the sum of the $j$ largest $H_x$ in $L$, using all of them if fewer exist. Put $h(V)=\sum_{x\in V}H_x$ and $H_{\min}=\min_{x\in U}H_x$. Then
$$
 \boxed{(1-\rho)H_{\min}^{\alpha}
 \sum_{z\in U}H_z^{1-\alpha}
 \le \log D+h(T\setminus U)
 +L(g_*+r+\Omega(A))+\log 2.} \tag{14}
$$
Indeed at most $g_*+r+\Omega(A)$ low rows can pay anything to $U$, including payments lacking a reverse. The other possible outside suppliers lie in $T\setminus U$. The total log size of their divisor sums is at most the sum of their heights plus $\log 2$ **once**, by partial abundancy. Add the denominator as in (11). This bounds $\sum_z v_z^* H_z$ over $U$. Now use (12) at $j=1$ and (13) to obtain $(1-\rho)\|{\bf1}\|_\alpha\le\|v^*\|_\alpha$. Multiplying through by $H_{\min}^\alpha$ proves (14).

Call the right side $F$. Since $\sum H_z^{1-\alpha}\ge h(U)^{1-\alpha}$, a sufficient test for the proposed cutoff on a potential failure is
$$
 h(T\setminus U)+h(L)+
 \left(\frac{F}{(1-\rho)H_{\min}^\alpha}\right)^{1/(1-\alpha)}
 \le1333\log 10 . \tag{15}
$$
This is a bound on the retained integer $m$. For a failure with $k$ regular rows we can substitute $\log D<\log(3/2)+\log A$ and $k\log A<\log m$. For the deletion of the smallest regular component of a hypothetical odd perfect number, ASN1 §1 gives $\log m>(4000/3)\log 10$ using [Nielsen](https://mathdept.byu.edu/~pace/BestBound_web.pdf) and [Ochem–Rao](https://www.lirmm.fr/~ochem/opn/opn.pdf). Thus a proof of (15) for all those deletions, or a different uniform bound as sharp, would suffice.

**Why the test does not yet close.** The hypotheses permit the set of large exponents to be empty or to have large internal outdegrees. Even if contraction holds, the outside terms can be large. A count of boundary rows does not bound the sum of their logarithms. For example a single copy of a very large prime can dominate the incoming weight of a small group. The numerical threshold in (15) is not obtained by fixing $t$, taking more generations, or interpreting finiteness as a small cutoff.

One quantitative target for a further step follows directly from (14). If $H_{\max}/H_{\min}\le R$ within $U$, the left side is at least $(1-\rho)R^{-\alpha} h(U)$. Hence a contradiction follows if the exterior log supply in (14) is smaller than that fraction. A bound on the exterior contribution should exploit *which* high orders the same exterior row has to satisfy. The example at 131 shows why suppressing the common order can lose the test.

## 6. Reproduction and scope

Run the following in Python 3.10 or later, with assertions enabled and SymPy 1.14.

~~~sh
python3 -B verify_ASN5_20261223.py
~~~

The program checks 1,232 first-residue computations and 22,490 length and overlap profiles. It enumerates the weighted vector sums for small cutoffs, checks local assignments using exact factorizations at odd prime bases from 7 through 3499, verifies the two second-generation examples, and checks the contraction table by rational powers and bisection. It also tests (12) through 100 iterations on a rational matrix and checks column clipping on three integers. The local assignments are necessary tests only. The program does not assume an odd perfect number to generate them.

The related [high-return calculation](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/high-returns/) uses a separate finite test in the one-way case with all lengths prime. It reports an Euler-prime lower bound of one million in that setting. The present argument uses none of that computation.

The recursive ATG interpretation is concrete here. The integer exponent vector records one joint product per source. Permuting the same target copies changes neither that product nor its total column cost. Conjugate cyclotomic factors give the unit-equation count. The last representation keeps the two normalizations $w_{xz}/H_x$ and $w_{xz}/H_z$ of each payment together, so the intermediate heights cancel exactly in a product of transfers. No complexity claim or new spectral axiom is needed for these operations.

The imported cyclic comparison, abc bound and optional truncated Vojta premise are kept separate. No external Lean builds were rerun. The finite computations do not certify the universal arguments. This note makes no claim of priority, unrestricted finiteness, nonexistence or ZFC independence.
