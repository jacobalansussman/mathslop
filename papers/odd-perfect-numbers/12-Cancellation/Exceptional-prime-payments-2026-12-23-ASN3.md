# Can exceptional primes supply each other?

23 December 2026 · ASN3 · Jacob A. Sussman's MathSlop project · AI-assisted proof draft for independent review

[Checker](verify_ASN3_20261223.py) · [Recorded checks](Exceptional-prime-payments-2026-12-23-ASN3.log) · [Series](README.md)

## Main results and dependencies

[ASN2](Exponent-concentration-2026-12-23-ASN2.md) bounded the sum of exponents after removing some exceptional primes. This note returns to those primes. Write $x^{a_x}\parallel N$, $S_x=\sigma(x^{a_x})$, and draw $x\to y$ when $y$ is an odd prime dividing $S_x$. A one-way edge lacks its reverse. A target with two or more distinct suppliers is shared. For a hypothetical odd perfect $N$ put

$$
 W=\prod_{x\to y\ \mathrm{one\text{-}way}} y^{v_y(S_x)},\qquad
 L=\log_3 W,\qquad
 \Delta=1+\sum_{z\in M}(a_z-1)-|F|,
$$

where $F$ is the set of shared Fermat primes ($z-1$ a power of two), and $M$ the other shared primes. Here $W=K/2$ in [FM49](One-way-links-2026-12-23-FM49.md). Except for the indicated base-three logarithm, logs are natural.

**I. No recent spectral or classification input.** For the Euler prime $Q$, if $y\mid Q+1$ and $y\to Q$, then $3v_y(Q+1)\le a_y$. Counting all the remaining payments gives

$$
\boxed{\Omega(N)\le16\Delta+19L+6+(2L-2)A_M,\qquad
 A_M=\sum_{z\in M}(a_z-2)\le2\Delta+L.} \tag{1}
$$

Here $\Omega(N)=\sum_x a_x$ includes the Euler exponent and every exceptional prime. In particular it bounds the retained $E$ of [ASN1](Square-numerators-2026-12-23-ASN1.md) with no trimming. With the additional project estimate $A_M\le2\Delta-1$ from [FR26](Fermat-returns-2026-12-22-FR26.md), a convenient weaker version is

$$
 \Omega(N)\le16\Delta+6+(4\Delta+19)L.
$$

**II. Using Chang Liu's classification.** Under [Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.06079v1), a regular row of exponent at least four with one active target pays just one copy to that target, apart from $3^4\to11^2$. Thus a large exponent can leave such a row by moving to a very large prime of multiplicity one. Section 3 specifies the resulting restriction on one-way links.

**III. Using the cyclic comparison in Liu, §2, equation (4).** This is a separate input, denoted (C) below. The following application to arbitrary row lengths is derived here. Call a component large when $x^{a_x-10}\ge10^{38}$. In each large row,

$$
 \boxed{\quad
 \prod_{z\ {\rm odd\ prime},\ v_z(S_x)\ge8} z^{v_z(S_x)}
 \le (x^{a_x})^{4/5}.\quad} \tag{2}
$$

The cutoff in this definition is a sufficient local threshold. The product includes all such payments simultaneously. Among large components with a single supplier, the total logarithmic size that can persist through $j$ consecutive steps within the set decays by at least the factor $(4/5)^j$ in the sense of §5.

For any odd $m>1$ with $4\nmid\sigma(m)$ let $D$ be the denominator of $\sigma(m)/m$ in lowest terms. Form the graph on its support, retaining the actual valuations. Let $w=\omega(m)$, $R=\operatorname{rad}(m)=\prod_{z\mid m}z$ over primes and

$$
 Z=\prod_{\substack{z\mid m,\ z\ \mathrm{shared}\\ z-1\ \mathrm{not\ a\ power\ of\ two}}}
 z^{(a_z-2)_+},\qquad t_+=\max(t,0).
$$

Under (C) alone, including for the deficient square-numerator problem,

$$
 \boxed{\quad m<\exp(41w)\,R^{13}(DZ)^4.\quad} \tag{3}
$$

Sections 1–2 use ordinary arithmetic and the classical Nagell–Ljunggren input identified below. Section 3 and Sections 4–6 have distinct additional dependencies. I checked the statement interfaces in Liu's released source and did not build or replay the Lean project. This note is neither a formal verification nor a priority claim. These bounds do not establish the $10^{1333}$ cutoff, finiteness, or nonexistence.

## 1. The Euler return and the one-way product

For odd perfect $N$ put $n_x=a_x+1$, $G_n(X)=1+\cdots+X^{n-1}$ and $e_{xz}=v_z(S_x)$. Every odd column sums to $a_z$ and the total 2-valuation is one. The Euler component $Q^\alpha$ has $Q\equiv\alpha\equiv1\bmod4$ and all other rows are regular with even exponents. Write $U$ for the vertices with one supplier. All odd outputs belong to the support.

**A third of the exponent.** Take an odd prime $y\mid Q+1$ that supplies $Q$. Let $t=v_y(Q+1)$, $c=(Q+1)/y^t$ and $d=\operatorname{ord}_Q(y)$. Then

$$
 d>3t,\qquad 3t\le a_y. \tag{4}
$$

Write $v=y^t$, so $Q=cv-1$ with $c\ge2$ even. Then $v<Q$ gives $d>t$. Suppose $d\le3t$. Since $cv\equiv1\bmod Q$,

$$
 y^{d-t}\equiv c\bmod Q.
$$

The two sides have different parity as integers, and $0<c<Q$. Thus $y^{d-t}\ge Q+c=c(v+1)-1$. In particular $d>2t$ and

$$
 c\le\frac{y^{d-t}+1}{v+1}\le\frac{v^2+1}{v+1}<v.
$$

The second reduction gives $y^{d-2t}\equiv c^2\bmod Q$. Now $0<y^{d-2t}\le v<Q$ and $0<c^2<Q$ since $c<v$. Equality is impossible by parity. Thus $d>3t$, and $d\mid a_y+1$ proves (4). The order bound in fact works without assuming $d$ odd. As a local check, $Q=337$, $y=13$ give $t=2$ and $d=21$. The bound is on the contribution from $Q+1$ itself. The extra copies from $n_Q/2$ are counted separately.

**Two unshared vertices cannot return to each other.** Otherwise their two full prime powers divide the product of their divisor sums. Their abundancy product would be an integer strictly between 1 and 2, since there must be another component. Two odd primes alone have abundancy product less than $(3/2)(5/4)<2$.

**A return with a cofactor.** Suppose $u\in U$ and its supplier $y$ also receives from $u$. Write

$$
 S_u=y^b C_u,\qquad b>0.
$$

Every other odd output of $u$ is one-way, and the factor 2 occurs only for $u=Q$. In particular the product of these $C_u$ over any such vertices divides $2W$. Since $u^{a_u}\mid S_y$, we have $y^{n_y}\equiv1\bmod u^{a_u}$. Raising $(1-u)C_u y^b=1-u^{n_u}$ to $n_y$ gives

$$
 u^{a_u}\mid [(u-1)C_u]^{n_y}-(-1)^{n_y},\qquad
 a_u<n_y(1+\log_u C_u). \tag{5}
$$

The positive integer on the right of the divisibility is strictly below $(uC_u)^{n_y}$ since $n_y\ge2$. This works at arbitrary outdegree. In particular all extra outputs share the same cofactor cost.

## 2. An exponent bound with no removed vertices

We include the accounts needed from ASN2. A payment to $z$ is active when $\operatorname{ord}_z(x)>2$. Let $d_x$ count active outputs, $i_z$ active suppliers, and write

$$
 D_0=\sum_{x\ne Q}(d_x-1),\qquad Q_0=d_Q.
$$

No Fermat prime receives an active payment because $4\nmid n_x$. A regular inactive payment has $z\mid x-1$ and equals $v_z(n_x)$ by lifting. Every odd prime power $\ell^j\mid n_x$ forces a prime of order $\ell^j$ for $x$ in $G_\ell(x^{\ell^{j-1}})$. Indeed only $\ell$ can occur without order $\ell$ for the inner base, and then just once, while the sum exceeds $\ell$. Consequently $d_x\ge\Omega(n_x)$ for regular $x$, $Q_0\ge\Omega(n_Q/2)$, and counting active edges gives

$$
 D_0+Q_0+\sum_{z\in U}(1-i_z)+\sum_{z\in M}(a_z-i_z)=\Delta.
$$

Let $s$ be the number of one-way links, $s\le L$. Let $D_F$ be the part of $D_0$ on regular $F$. A regular Fermat row has no inactive output, hence each regular $f\in F$ has at most $d_f$ reciprocal inputs. There must be at least two inputs. Therefore

$$
 |F|\le 1+D_F+s\le1+\Delta+s,\qquad A_M\le\Delta-1+|F|\le2\Delta+L. \tag{6}
$$

Let $w=\omega(N)$. Let $Y$ be the regular unshared vertices with only reciprocal outputs. For $u\in Y$ its only output is to its supplier $y$, with $S_u=y^b$. This supplier is non-Fermat, since a regular row has an active output. From $S_u-1\equiv u\bmod u^2$, $v_u(y^b-1)=1$. Lifting from $\operatorname{ord}_u(y)$ gives $a_u\le 1+v_u(n_y)$. If $a_u=2$, [Theorem NL(ii)](https://journals.msp.org/mscand/article/download/659/658) excludes a proper power $G_3(u)$ for odd prime $u$, so $b=1$, $y\equiv1\bmod u$ and $v_u(n_y)=2$. Hence $a_u/2\le v_u(n_y)-1$ in every case. Summing at each $y$ gives $|Y|\le D_0-D_F+Q_0$. All other regular unshared vertices have a one-way output. Keeping the Euler vertex only in its actual class, as in ASN2 §3, yields

$$
 w+A_M=\Delta-1+2|F|+|U|\le3\Delta+3s+1,\qquad w=\omega(N). \tag{7}
$$

Here the constant uses $2\mathbf1_{Q\in F}+\mathbf1_{Q\in U}\le2$.

We reuse the length counts jointly. Let $V$ be the total number of copies paid to $F$ after removing from the Euler row just the contributions $v_f(Q+1)$ for $f\in F$. Every remaining copy costs a factor of the relevant odd row length, using $n_Q/2$ at $Q$. For the Euler case the order at $f$ is one or two, so lifting gives precisely this assertion. The primes in $Y$ are disjoint from $F$. It follows that

$$
 V+\tfrac12\sum_{u\in Y}a_u\le w-1+D_0+Q_0\le w-1+\Delta.
$$

Put $T_S=\sum_{x\in S}a_x$ for a set of vertices $S$. By (4), $T_F\le\tfrac32 V+L_F$, where $L_F$ is the base-three log of the product of the $f^{v_f(Q+1)}$ with $f\in F$ and no return to $Q$. These are one-way contributions.

Partition the remaining $U$ vertices by their sole input.

* If it is one-way, the whole exponent is supplied on that link. The sum of these exponents is at most $L_U$, the base-three log of the corresponding product. We have $L_U+L_F\le L$.
* For a reciprocal input from $f\in F$, one has $u>f$. Indeed the reverse input to $f$ requires $u\equiv\pm1\bmod f$, and $u$ is odd. For fixed $f$ the product of all these $u^{a_u}$ divides $S_f<f^{a_f+1}$. Their exponents sum to at most $a_f$. Altogether this costs at most $T_F$.
* For a reciprocal input from $y\in M$ outside the already counted $Y$, (5) applies with $n_y\le A_M+3$. There are at most $s+1$ such sources $u$, since each regular one has a one-way output. Their cofactor logs sum to at most $\log_3(2W)<L+1$. Their exponents therefore sum to at most $(A_M+3)(2L+2)$.

These cases exhaust $U$ by the no-mutual-return observation. In particular an unshared Euler vertex is covered. Now $T_M=2(\Delta-1+|F|)-A_M\le4\Delta+2s-A_M$. Hence

$$
\begin{aligned}
 \Omega(N)&\le T_M+2T_F+T_Y+L_U+(A_M+3)(2L+2)\\
 &\le 4\Delta+2s-A_M+3(w-1+\Delta)+2L+(A_M+3)(2L+2)\\
 &\le16\Delta+19L+6+(2L-2)A_M.
\end{aligned}
$$

This proves (1). Substituting $A_M\le2\Delta+L$ in the positive term $2L A_M$ shows, with $t=\max(\Delta,L)$,

$
 \Omega(N)\le 6t^2+35t+6<6(t+3)^2,\qquad
 \boxed{\max(\Delta,\log_3 W)>\sqrt{\Omega(N)/6}-3.}
$

The same outgoing one-way link may also pay an unshared vertex elsewhere. The bound explicitly includes both the cofactor cost and the input cost. No distinctness across those two uses is assumed.

## 3. What the classification adds

For a nonsplit regular row ($d_x=1$), $n_x=p$ is an odd prime and $S_x=p^\epsilon z^b$ with $\epsilon\in\{0,1\}$ recording $p\mid x-1$. When $a_x\ge4$, apply Liu's Theorem 1.1 to the primitive pair $(x,-1)$ and $p\ge5$. Since $x>1$, the diagonal is excluded. For $b>1$ only $p=5,\epsilon=0,b=2$ remains. The classical [Theorem NL(i)](https://journals.msp.org/mscand/article/download/659/658) then forces $x=3,z=11$.

Thus outside that exception a nonsplit high row with one-way active output sends a **single prime**
$z>x^{a_x}/(a_x+1)$ into $W$. For the set $J$ of all these rows one obtains

$$
 \prod_{x\in J}x^{a_x/2}\le W
$$

because $a_x+1\le3^{a_x/2}$ for even $a_x\ge4$. Moreover the active target cannot be a regular unshared vertex. If shared, it belongs to $M$, and different rows consume separate copies there. At most one such row can supply an unshared Euler prime. This uses the full perfect-power classification, including odd powers, beyond the square hypothesis used in ASN2.

## 4. Two signs and a row of arbitrary length

This section assumes **(C)**, the hexagonal case of the cyclic comparison as stated in [Liu, §2, equation (4)](https://hexagonmath.org/pdf/2612.06079v1#page=4). The method adapts the two signs in §3.1. We apply the comparison directly. The prime-index perfect-power theorem does not imply the estimates below.

For any odd prime $x$, put $a\ge1$, $n=a+1$, $S=G_n(x)$, $H=\log x$, and $e_z=v_z(S)$. Define

$$
 J_x=\sum_{z\ {\rm odd\ prime}}(e_z-1)_+\log z,\qquad
 B_x=\sum_{\substack{z\ {\rm odd\ prime}\\ e_z\ge8}}e_z\log z .
$$

We prove two simultaneous-payment bounds, each using its own lower estimate on the same local gains. They are not added together. For $n\ge6$ and $nH\ge27$,

$$
 \max\{0.47J_x,\,0.46B_x\}< nH/3+2.95. \tag{8}
$$

For all $n$ with $4\nmid n$ we also use

$$
 0.47J_x\le\left(\frac n3+\frac{\mathbf1_{n=5}}6\right)H+3.7. \tag{9}
$$

### Comparison data

Take $T=7/2$, $r^2=x^n$, the pairs $(r,1),(-r,1)$ with equal weights, and the ratio set $\{\pm r,\pm r^{-1}\}$. This set is closed under conjugation and inversion, avoiding $0,1,-1$ even for even $n$. Each pair has zero finite content. In every complex embedding the archimedean cost is $\log(1+x^{n/3})$. Set $A_*=\max(9,\log(1+x^{n/3}))$.

Under (C), if $g_\ell$ bounds the average of admissible gains from below for every embedding at $\ell$, with finite support, then

$$
 \sum_\ell g_\ell\log\ell\le A_*+\log\sqrt3+\max(0,\log6+b(T)),
$$

where $b(T)=2\log T+2(T\log T/(T-1)-\log(T-1))-4.83$. We spell out the finite checks, particularly where valuations are small. Set

$$
 \rho_+=(3/4)^{1/8},\quad \rho_-=12^{-1/8},\quad
 G(t)=\frac{(\rho_++\rho_-)\sqrt{T(1-t^{-2})}-2}{T-1}\quad(t\ge1).
$$

Use the valuation $v=v_\ell$ with $v(\ell)=1$ and the approximate derivations $\mathcal D$ in Liu §2. Their addition and product rules imply $v(\mathcal D k)\ge0$ for rational integers $k$ by induction from 1, and $v(\mathcal D k)\ge v(k)-1$ for nonzero integers by factoring out $\ell$. For $r^2=x^n$ the product rule therefore gives $v(\mathcal Dr)\ge-v_\ell(2)$ when $\ell\ne x$, and $v(\mathcal Dr)\ge n/2-1$ at $x$. The same holds for the other sign.

* At $\ell=x$ the inactive rule with loss parameter 1 gives at least $-\tfrac12\mathbf1_{\ell=3}-(1-n/6)_+$. At other primes the inactive rule gives at least $-\mathbf1_{\ell=2}-\tfrac12\mathbf1_{\ell=3}$. We can always use these baseline scores.
* Suppose $\ell$ is odd and $m=v_\ell(x^n-1)\ge2$. In each embedding one ratio is close to $+1$ and the other to $-1$, both to order $m$, since the two factors differ by a unit. For the appropriate sign $\eta$, $v(\mathcal D(r-\eta))\ge m-1$ follows by applying the product rule to $(r-\eta)(r+\eta)=x^n-1$ with $r+\eta$ a unit. The same argument applies to $-r$.
* At $\ell\ne3$ the permitted depths are both $m$. Choose $c=m,d=m-1$ in the short and long estimates. Their average is $mG(m)$.
* At $\ell=3$ the depths are $m-3/2$ and $m-1/2$. For $m=2$ the light estimates give $1/2$ and 0, averaging $1/4$. For $m\ge3$ use $c=m-2,d=m-3$ in both estimates. The average is $1/2+(m-2)G(m-2)$. This uses the extra short contribution 1 before averaging.

Relative to the inactive baseline, these gains pay at least $0.47(m-1)$, and also at least $0.46m$ when $m\ge8$. Here are the details. The function $G$ is increasing and $tG(t)\ge0.47(t-1)$ for integers $t\ge1$. Check $t=1,2$ directly. For $t\ge3$ use $\sqrt{t^2-1}\ge t-1/t$ and

$$
 1.2704<(\rho_++\rho_-)\sqrt T/(T-1)<1.271,\qquad 2/(T-1)=0.8.
$$

Also $G(6)>0.45$ and $G(8)>0.46$. At 3 we gain $3/4$ over baseline for $m=2$, and $1+(m-2)G(m-2)$ for $m\ge3$. For $8\le m\le9$ use the bound at 6, and for $m\ge10$ use the bound at 8. In all cases $m\ge e_\ell$ since $S\mid x^n-1$.

Including the baseline costs gives
$$
 \max\{0.47J_x,0.46B_x\}
 \le A_*+(1-n/6)_+H+\log6+\max(0,\log6+b(T)).
$$

The last two terms together are less than 2.935. For $nH\ge27$, $A_*< nH/3+0.01$, proving (8) and covering $n=5$ with the extra $H/6$. For $nH<27$ use $J_x\le\log S<nH$ and $(0.47-1/3)27=3.69$. At $n=2,3$ with arbitrary $H$ use $\log S<(n-1)H+\log(3/2)$ and $0.47(n-1)\le n/3$. This proves (9).

For a large component as defined above, $n\ge12$ and $nH>27$. Since

$$
 \left(0.46\cdot\frac45-\frac13\right)aH-\frac H3
 \ge \frac{13}{375}(a-10)H\ge\frac{13}{375}\,38\log10>2.95,
$$

(8) proves (2).

## 5. Following the concentrated payments

Here is the recursive step. Size is measured by $h_x=a_x\log x$. For a set $S$ of vertices write $h(S)=\sum_{x\in S}h_x$. A payment of $e_{xz}$ copies weighs $e_{xz}\log z$.

In an odd perfect number take **any subset** $S$ of large components. The combined internal payments with $e_{xz}\ge8$ have weight at most $4h(S)/5$ by (2), summed once per source. Thus at least $h(S)/5$ comes from sources outside $S$ or from internal payments of at most seven copies. This counts incoming valuations exactly, even at a target with many suppliers.

Let $S_0$ consist of the large unshared vertices, and define $S_{j+1}$ as the members of $S_0$ whose unique supplier lies in $S_j$. For $z\in S_0$ that supplier pays the entire $a_z\ge11$. Therefore

$$
 \boxed{\qquad h(S_j)\le(4/5)^j h(S_0).\qquad} \tag{10}
$$

In particular at least one fifth of the log size of this set is funded from outside it, and at most $0.8^{10}<0.108$ can lie ten consecutive such steps deep. This applies to branching as well as individual paths. An edge-count version with the same constants would not follow.

For deficient $m$ one must allow the denominator. At any supported $z$ the balance is $a_z\le v_z(D)+\sum_x e_{xz}$. The same one-step statement holds for any large subset if denominator copies are counted among the possible outside contributions. One cannot drop this term when passing from $N$ to a deletion.

## 6. A bound for deficient numbers and the full square-numerator family

Now suppose only that $m>1$ is odd and $4\nmid\sigma(m)$. Let $b_z$ count distinct suppliers of $z$ among its rows. A shortfall of copies at $z$ is paid by $D$. In particular

$$
 \log m\le\log D+\sum_{x\mid m,\ x\ {\rm prime}}J_x
        +\sum_{z\mid m,\ z\ {\rm prime}}\min(b_z,a_z)\log z. \tag{11}
$$

Indeed the copies after the first at each supplier are counted by $J_x$, including any that eventually leave the support. Clipping the first copies at $a_z$ can only discard superfluous copies.

For non-Fermat targets the final sum is covered by two copies of each prime plus the excess recorded by $Z$. A Fermat prime can have at most one supplier with odd exponent. Each other input uses a distinct factor of the supplying row length, since that regular input has order one. Thus the final sum in (11) is at most

$$
 2\log R+\log Z+\sum_{x\ {\rm regular}}\log n_x.
$$

The regular sum is at most $(\log m)/25+2.2w$. To verify it maximize $\log(a+1)-a\log(3)/25$ over real $a\ge0$, using the stationary point $25/\log(3)-1$.

Apply (9) to all rows. The hypothesis on $\sigma(m)$ ensures that no $n_x$ is divisible by four. The row penalties for $n_x=5$ together cost at most $(\log R)/6$. After rearranging,

$$
 \left(0.47-\frac13-\frac{0.47}{25}\right)\log m
 \le0.47\log(DZ)+1.44\log R+4.734w.
$$

The positive coefficient on the left is $221/1875$. Dividing and rounding upward proves (3).

**Application.** In the square-numerator problem let $\sigma(m)/m=2A/D$ in lowest terms and $4/3<I(m)<2$. If $A$ is an odd square below every regular component and there are $k$ such components, then $D<3A/2$ and $A^k<m$. For $k>4$ this gives

$$
 m^{1-4/k}< (3/2)^4\exp(41w)\,R^{13}Z^4. \tag{12}
$$

For an odd perfect number use $D=1$. If $P$ is its largest prime then $R\le P^w$ and $Z\le P^{A_M}$. Thus (C) gives $N<\exp(41w)P^{13w+4A_M}$. Adding the classification input from §3, [ASN2, §6](Exponent-concentration-2026-12-23-ASN2.md) gives $w\le11\Delta+3$. With FR26's additional estimate this yields

$$
 N<\exp(451\Delta+123)\,P^{151\Delta+35}.
$$

**What remains.** Large payments to unshared exceptional vertices contract by log size, but many small payments can meet at the same shared target. Equation (12) leaves both the product of distinct primes and the weighted shared excess free to grow. Neither the lower size threshold on $m$ nor the one-way link theorem bounds these quantities. The cutoff remains open.

## 7. Inputs and reproduction

The external reference is Chang Liu, [Perfect powers in homogeneous prime cyclotomic forms](https://hexagonmath.org/2612.06079v1), Theorem 1.1 and §§2–3.1. Its §2 attributes the underlying comparison to the OpenAI cyclic spectral result. The following links pin the statement and definitions inspected in the [Lean release](https://github.com/liuchangmath/perfect-powers/releases/tag/lean-v1.0.0).

* [Expanded classification](https://github.com/liuchangmath/perfect-powers/blob/39126f1621a8d88dfb361cfc7b8d9c81d5680855/CyclotomicFormsLean/VerifyStatement.lean)
* [Comparison envelope](https://github.com/liuchangmath/perfect-powers/blob/39126f1621a8d88dfb361cfc7b8d9c81d5680855/CyclotomicFormsLean/CyclotomicForms/Section2/Comparison.lean)
* [Local gain rules](https://github.com/liuchangmath/perfect-powers/blob/39126f1621a8d88dfb361cfc7b8d9c81d5680855/CyclotomicFormsLean/OAI/NumberTheory/Beal/Cyclic/Local.lean)

Run with Python 3.11 or later and assertions enabled, using only the standard library.

~~~sh
python3 -B verify_ASN3_20261223.py
~~~

Compare stdout to the [recorded checks](Exceptional-prime-payments-2026-12-23-ASN3.log). These include interval proofs of numerical constants and finite tests of the arithmetic, accounting and recursion. They do not prove (C), verify the full classification, or replace the proofs for arbitrary rows. The terminology of recursive ATG here refers to keeping valuations together by source and then applying the resulting bound to successive sets of recipients. The two signs in §4 are averaged before summation so that the local choice of sign need not agree across primes.
