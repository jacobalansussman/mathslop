# Shared primes in divisor sums and the simple part of a power difference

23 December 2026 · ASN4 · MathSlop · AI-assisted research draft for independent review

[Series](README.md) · [Checker](verify_ASN4_20261223.py) · [Run log](Shared-targets-2026-12-23-ASN4.log)

## Findings from the December literature

The immediate question from [ASN3](Exceptional-prime-payments-2026-12-23-ASN3.md) is how many small contributions from different divisor sums can land at the same primes. There are two distinct things to estimate, the **product of primes** that must be shared and the **number of rows** that can use the same set. The recent work below offers tools for both. The numerical target for the square-numerator problem remains open.

* **Elementary result, §1.** For all eight arithmetic inputs left by [FM50](One-arrow-sieve-2026-12-23-FM50.md), every prime of a particular cofactor must have at least two suppliers. This works with composite row lengths. For seven inputs we also determine the entire one-way product.
* **Using the cyclic comparison (C), §§2–3.** Let $\operatorname{sp}(t)=\prod_{v_p(t)=1}p$ denote the product of primes occurring exactly once. For odd primes $x$ and integers $n\ge53$ we obtain $\operatorname{sp}(x^n-1)>x^{0.137n}/550$. The derivation adapts Pineda Montoya's two square roots to charge each simple prime explicitly. This gives a lower bound on contributions from other suppliers even when no large payment is individually known.
* **Using Goel's theorem under (VA), §4.** For each fixed odd prime index, the number of rows supported at $t$ specified targets in that layer is at most $C_\epsilon e^{\epsilon t}$ for every $\epsilon>0$. This sharpens the exponential dependence in [ASN1, §7](Square-numerators-2026-12-23-ASN1.md). We also give an elementary accounting rule to apply several indices together.

The comparisons (C) and (VA) are separate imported hypotheses here. The external Lean builds have not been replayed for this note. The arguments adapting them below are proof drafts. No priority claim is intended.

### What to borrow and where the assumptions matter

The search covered December preprints and revisions available by 23 December, including Hexagon, arXiv and records indexed from Zenodo. The table identifies the versions used. In particular, a statement about a prime of multiplicity one in $x^n-1$ need not say anything about its multiplicity in a specified cyclotomic factor.

| Source | Useful result or technique | Application and limit |
|---|---|---|
| [H. Huang, §§2–3](https://hexagonmath.org/pdf/2612.05683v1), posted 21 Dec | Distribute a prescribed prime power among supplier rows. Keep the remaining cofactor in two congruences. The stated $p^{28}\le C N^9$ uses rational abc at increment $1/69$. | §5 below keeps the cofactor for arbitrary exponents. Huang's small-exponent branch assumes $e=2,4$ and a size condition. The eight large rows do not meet those hypotheses. |
| [T. B. Hughes](https://hexagonmath.org/pdf/2612.05615v1), December | Reports Lean exclusions for the 38 odd primes $r\le167$ when **all** regular exponents equal $r-1$. Count bases that are 1 modulo $r$ against the same $r$-column. | Use $v_r(n_x)$ copies in mixed lengths. The column size is generally different from $r-1$. |
| [S. Pineda Montoya, Theorem B and §3.12](https://hexagonmath.org/pdf/2612.03045v2#page=40), revised 18 Dec | Part (b) gives a simple divisor of $a^n\pm b^n$ for coprime positive bases $a>b$ and $n\ge11$. Part (a) uses a Gaussian comparison for a quantitative bound. | §2 adapts the proof of (b) using the hexagonal comparison alone. A single simple prime could already lie in $x-1$ or be the Euler prime. |
| [S. Pineda Montoya, Theorem 1.2 and Corollary 7.2](https://hexagonmath.org/pdf/2612.02704v1#page=11), revised 15 Dec | Under the dihedral comparison D, the product of exact order-$p$ primes occurring once or twice in $x^p-1$ exceeds $x^{p/20}$ for prime $p\ge101$. | Uniqueness of order lets us combine layers. A double payment alone can fill a regular square, which motivates counting simple payments separately. |
| [C. Liu, §2, (4)](https://hexagonmath.org/pdf/2612.06079v1#page=4), December | Local scores and height inequality for a finite family of ratios. | This is the precise version of (C) used below. No perfect-power classification is needed for §1. |
| [D. Goel, Theorem 1.2(2)](https://hexagonmath.org/pdf/2612.01636v1#page=5), December | A subexponential bound in the number of allowed finite places for a two-variable unit equation under the truncated Vojta premise (VA). | Use all prime ideals over a chosen target set at once. Field degree must stay bounded for the stated uniformity. |
| [F. Alderliefste, coordinator, §1](https://hexagonmath.org/pdf/2612.00265v3), December | Continue sieving beyond a candidate least prime, accounting for losses at actual divisors by reciprocal mass. A bound $B^{16000}$ uses Dirichlet GRH. The $B=15$ bound $e^{58}$ is given without GRH. | The family requires every regular length to share a prime with the fixed odd squarefree $B$. FM50 allows all labels to grow. |
| [P. Wallisch](https://arxiv.org/pdf/2612.17714), revised 8 Dec | First-crossing estimates for products of finite geometric sums. In an odd perfect number $(a+1)^2<\tau(N)$ for $p^a\parallel N$. | Equivalently $\tau(N/p^a)\ge a+2$. It gives a check on concentrated exponents. The first-crossing assumptions need checking before using the estimates on a deficient deletion. |
| [R. Nazarov, abstract and status](https://aixiv.online/abs/2612.05849), 15 Dec | Proposes lower bounds on the number of high regular exponents using smooth values of $x^2+x+1$, exact valuations at 3 and finite chains. | Abstract-level lead only. The record flags outstanding replay and review. We use none of its numerical conclusions. |

## 1. A forced shared cofactor

Let $N$ be odd perfect, $x^{a_x}\parallel N$, $n_x=a_x+1$, $S_x=G_{n_x}(x)$ and $G_n(X)=1+X+\cdots+X^{n-1}$. An odd prime $q\mid S_x$ receives a contribution from $x$. It is **shared** if at least two distinct bases supply it. All primes except the Euler prime $Q$ are regular, with even exponent. An arrow is one-way if the reverse arrow is absent.

**Local lemma.** Suppose a regular $u$ has no one-way output and receives from a regular $y$. Let $d$ be the largest prime divisor of $y-1$, with $d$ odd. If $u\equiv1\bmod d$, then $u$ is shared.

*Proof.* Otherwise every output of $u$ has to go to its unique supplier $y$. Thus $G_{n_u}(u)=y^b$ with $b\ge1$. We recall the elementary reason $n_u$ must be a prime dividing $y-1$. For each prime power $\ell^j\mid n_u$, $j\ge1$, the factor $G_\ell(u^{\ell^{j-1}})$ has a prime divisor at which $u$ has order $\ell^j$. Indeed a prime divisor at which the inner base has order one can only be $\ell$, occurring once by lifting since $\ell$ is odd. The factor exceeds $\ell$. Any other prime divisor gives the required order. As the only available prime is $y$, there can be just one prime power index. Hence $n_u=k$ is prime, $k\mid y-1$ and $k\le d$. Reducing the sum modulo $d$ gives
$$
 k\equiv G_k(u)=y^b\equiv1\pmod d,
$$
impossible for $2\le k\le d$. This also proves the lemma for any common divisor of $u-1$ and $y-1$ at least as large as the largest odd prime divisor of $y-1$, when one exists. $\square$

**Application.** Consider the one-way case of FM50 with Euler exponent one. The eight triples in the table below have
$$
 Q=2y-1,\quad d=\operatorname{ord}_Q(y)\ \text{prime},\quad
 d\mid n_y,\quad v_Q(G_d(y))=1,\quad y-1\in\{12d,36d,60d\}.
$$
Here $Q$ sends to $y$, which supplies $Q$. In $G_d(y)\equiv1\bmod y$ the unique $Q$ is $-1\bmod y$. If every other prime factor had odd order modulo $y$, their product would too. Thus a regular target with even order modulo $y$ occurs, and its odd length precludes a return. This spends the only one-way arrow at source $y$.

By lifting, $v_d(G_d(y))=1$. Write
$$
 H_d=\frac{G_d(y)}{dQ}.
$$
Every prime $u\mid H_d$ has $\operatorname{ord}_u(y)=d$ and therefore $u\equiv1\bmod d$. It is regular and has no one-way output. The lemma applies even if the arrow from $y$ to $u$ itself fails to return. In particular
$$
 \boxed{H_d\ \text{is supported on shared primes},\qquad
 S_y\,\operatorname{rad}(H_d)\mid N/y^{a_y}.} \tag{1}
$$
Indeed each such prime needs another copy beyond its **full** contribution from $S_y$, including any lifts. All prime powers in $S_y$ divide $N/y^{a_y}$ by oddness and perfection. No complete factorization of $H_d$ enters the argument.

**Seven cases.** Except for $Q=679033$ the order of $d$ modulo $y$ is even. The exception is then $y\to d$. If $d^2\mid n_y$, the factor $G_d(y^d)$ contains $d$ once and no $Q$, since $y^d\equiv1\bmod Q$ and $Q\ne d$. All other primes in that factor must return and have odd order modulo $y$. This contradicts $G_d(y^d)\equiv1\bmod y$. Thus $v_d(n_y)=1$ and the one-way product $W$ of ASN3 is exactly $d$. Moreover $H_d\equiv(y-1)/d\bmod y$ has order divisible by $d$. At least one prime $u\mid H_d$ must have $d\mid\operatorname{ord}_y(u)$. Its return forces $d\mid n_u$ and $u\to d$, so $d\to u$ as well. This extends the example in FM50 to the other six inputs of this type.

The [overlap study](cycle-overlap/) makes the additional assumption that **all** lengths are prime. It excludes $679033$ under that assumption. Equation (1) allows arbitrary regular lengths. The eight inputs are survivors of necessary tests, with no assertion that they occur in an odd perfect number.

## 2. A quantitative simple part from two square roots

**Proposition under (C).** Let $x$ be an odd prime, $n\ge11$ an integer and $h=n\log x\ge54$. Then
$$
 \operatorname{sp}(x^n-1)>\frac{x^{\gamma n}}{550},
 \qquad \gamma=\begin{cases}
 0.137&n\ge53,\\
 0.115&11\le n<53 .
 \end{cases} \tag{2}
$$
The height condition holds automatically for $n\ge53$. All decimals used as bounds are exact rationals and all logs are natural.

**Construction.** Adapt the special case $A=x^n$, $J=A-1$, $C=1$ of [Pineda Montoya, §3.12](https://hexagonmath.org/pdf/2612.03045v2#page=40). We allow every simple divisor of $J$, charging it a loss of $1/2$ at that place. To see this directly choose
$$
 \xi^2=-A,\quad \eta^2=1-A,\quad r=\eta+\xi,\quad r^{-1}=\eta-\xi.
$$
The last equality follows from $\eta^2-\xi^2=1$. Both $r$ and its inverse are algebraic integers. Use the two pairs $(\sqrt r,1/\sqrt r)$ and $(-\sqrt r,1/\sqrt r)$ and ratio set $\{\pm r,\pm r^{-1}\}$. The set is stable under conjugation and inversion and avoids $0,\pm1$. At every finite place the contents vanish. At every complex embedding the larger of the absolute values of $r$ and $r^{-1}$ is $R=\sqrt A+\sqrt{A-1}$. Thus the archimedean cost is
$$
 \log(R^{1/3}+R^{-1/3})
 \le h/6+(\log2)/3+e^{-h/3}<h/6+0.24.
$$
Take $A_*=h/6+0.24\ge9$.

**Local scores.** Use the hexagon in [Liu, §2, (4)](https://hexagonmath.org/pdf/2612.06079v1#page=4), with $T=33/10$. Write $w_p=\mathbf1_{p=2}$, $D_p=\mathbf1_{p=3}/2$ and $v=v_p$ normalized by $v(p)=1$. The comparison uses an approximate derivation $\mathcal D$ whose sum error has valuation at least the minimum input valuation and whose product error has valuation at least the sum of the input valuations. All estimates below hold for each such map and each embedding.

For an integer $a\ne0$, $v(\mathcal D a)\ge\max(0,v(a)-1)$, by the product rule at 1, addition of integers and extraction of powers of $p$. In particular for $z^2=a$ we get
$$
 v(\mathcal D z)\ge \max(0,v(a)-1)-v(a)/2-w_p .
$$
Indeed the product rule gives the bound on $2z\mathcal D z$ before division. These rules also give the same lower bounds after a sign change whenever the bound is at most the valuation of the input.

For $p\ne x$ both ratios are units with derivative valuation at least $-w_p-\tfrac12\mathbf1_{v_p(J)=1}$. This follows by adding the square-root estimates, since $v_p(A)=0$. The inactive score in (C) at a unit with derivative loss $L\ge0$ is $-D_p-L$. Thus we take
$$
 g_p=-D_p-w_p-\tfrac12\mathbf1_{v_p(J)=1}\quad(p\ne x).
$$
This is where simple primes are retained. At all larger positive multiplicities of $J$ the extra loss vanishes.

At $p=x$ put $m=n/2$. One sign $\epsilon=\pm1$ has $v(\eta-\epsilon)=n$, since $(\eta-1)(\eta+1)=-A$ and $x$ is odd. Its derivative has valuation at least $n-1$, using the product rule on this identity and the integral derivative of the unit $\eta+\epsilon$. As $v(\xi)=m$ and $v(\mathcal D\xi)\ge m-1$, the two ratios have depths $(m,m-1)$ at opposite signs. Here the two entries bound the valuation and the derivative valuation respectively.

Put
$$
 \rho=(3/4)^{1/8}+12^{-1/8},\qquad
 f(t)=\frac{\rho\sqrt{T(t^2-1)}-2t}{T-1}.
$$
In Liu's notation the allowed short and long values of $\Delta$ are $m-3D_x$ and $m-D_x$. Take $c=m-3D_x$ and $d'=c-1$ in both active formulas. The stability inequality $m-2D_x>D_x$ holds and $c\ge4$. The mean of the two scores is $D_x+f(c)$. This is at least $f(m)-D_x$. For $x=3$ use $f'(t)<2/3$ on $t\ge4$ to see $f(m)-f(m-3/2)<1$. For every other $x$ the equality is immediate.

**Global estimate.** The comparison with these finitely supported scores, $|{\cal R}|\le4$ ratios and zero contents gives
$$
 f(m)\log x-\tfrac12\log\operatorname{sp}(J)-\log 2-\tfrac12\log3
 \le h/6+0.24+\tfrac12\log3+\max(0,\log6+B(T)),
$$
where $B(T)=2\log T+2(T\log T/(T-1)-\log(T-1))-4.83$. Thus
$$
 \log\operatorname{sp}(J)>
 \left(\frac{f(m)}m-\frac13\right)h-6.3.
$$
The parenthesized coefficient increases with $m$. It exceeds $0.115$ at $m=11/2$ and $0.137$ at $m=53/2$. Also $e^{6.3}<550$. This proves (2) subject to (C). The checker bounds the radicals and logarithms by rational intervals, including the small margin in the last coefficient. The proof of this proposition is a separate adaptation of the cited arguments.

## 3. What the simple part forces

For the eight inputs let $P_d=\operatorname{sp}(H_d)$ and $s_d=\operatorname{sp}((y-1)/d)$. In $y^d-1$ the prime $d$ has valuation two, $Q$ occurs once and the remaining factors from $y-1$ are coprime to $H_d$. Consequently
$$
 \operatorname{sp}(y^d-1)=s_d Q P_d,\qquad
 \boxed{P_d>\frac{y^{0.137d}}{550 Q s_d}}\quad\text{under (C)}. \tag{3}
$$
Every prime in this product is shared by (1), even if its valuation increases when going from length $d$ to $n_y$. Each needs a supplier other than $y$. Their product divides $N/(y^{a_y}S_y)$, so $N>y^{2a_y}P_d$. The last column of the table gives an integer $k$ such that (3) implies $P_d>10^k$. Only this last column uses (C).

| $Q$ | $y$ | $d$ | $\operatorname{ord}_y(d)$ | $s_d$ | $k$ |
|---:|---:|---:|---:|---:|---:|
| 6361 | 3181 | 53 | 1590 | 15 | 17 |
| 271177 | 135589 | 11299 | 67794 | 3 | 7935 |
| 287257 | 143629 | 11969 | 71814 | 3 | 8447 |
| 318841 | 159421 | 2657 | 79710 | 15 | 1884 |
| 679033 | 339517 | 9431 | 9431 | 1 | 7137 |
| 747673 | 373837 | 31153 | 186918 | 3 | 23774 |
| 949513 | 474757 | 39563 | 237378 | 3 | 30758 |
| 978217 | 489109 | 40759 | 244554 | 3 | 31760 |

### Simultaneous use in the square-numerator problem

Let $m$ have the Euler form used in [ASN1](Square-numerators-2026-12-23-ASN1.md), $\sigma(m)/m=2A/D$ in lowest terms with $A$ an odd square. Include $A=D=1$ for the perfect case. For every odd prime $q$, including those outside the support, put
$$
 c_q=v_q(m)+v_q(A)-v_q(D)=\sum_{x\mid m,\ x\ {\rm prime}}v_q(S_x),
 \qquad
 C_q=c_q-v_q(S_Q)-\sum_{\substack{x\ {\rm regular}\\q\mid S_x}}v_q(n_x). \tag{4}
$$
By lifting, a regular row with order one at $q$ contributes exactly $v_q(n_x)$. With order $t>1$ dividing $n_x$ it contributes $v_q(x^t-1)+v_q(n_x)$, since $t\mid q-1$. Therefore $C_q$ counts precisely the initial contributions of nontrivial orders in regular rows. It is nonnegative. We call these contributions active. This subtraction includes lifts at active targets as well as the entire order-one contributions.

Let $\mathcal I$ be any nonempty set of regular bases with $n_x\ge53$. Let $\mathcal M$ consist of odd primes with at least two distinct suppliers and with $q-1$ having an odd prime divisor. This includes possible primes outside $m$. Equation (2) implies the following under (C):
$$
 \boxed{
 \prod_{x\in\mathcal I}\frac{x^{0.137n_x}}{550(x-1)}
 < Q\operatorname{rad}(D)\prod_{q\in\mathcal M}q^{\min(C_q,|\mathcal I|)}.} \tag{5}
$$

Indeed, each simple factor of $x^{n_x}-1$ outside $x-1$ occurs once in $S_x$ and has odd order greater than one. Discarding primes of $x-1$ costs at most $x-1$ per row. Each remaining $q$ contributes at most once per row and at most $C_q$ times overall. If it has a single supplier, then $c_q=1$. Since $A$ is square and every exponent of $m$ away from $Q$ is even, such a $q$ must be $Q$ or divide $D$ to odd order. Each such exception costs at most one copy **in the entire product**. This proves (5). One may replace $Q\operatorname{rad}(D)$ by just the product of exceptional primes that actually occur.

For a perfect number a simple active prime in a regular row can be unshared only at $Q$. So, for a single large regular row, multiplying the extra copies back into $N$ gives $N>x^{2a_x+0.137n_x}/(550(x-1)Q)$. The factor $Q$ can be omitted when it is not a simple active output of that row.

## 4. How many rows can use the same targets?

Fix an odd prime $\ell$. Consider regular rows $x$ with $\ell\mid n_x$. Say their $\ell$-layer is contained in a set $B$ of $t$ rational primes if all factors of $\Phi_\ell(x)$ other than $\ell$ belong to $B$. The following bound counts distinct bases, independently of their exponents.

**Under (VA)**, for every $\epsilon>0$ the number of contained rows is at most
$$
 C_{\ell,\epsilon}\exp(\epsilon t). \tag{6}
$$
To prove this take a primitive $\ell$th root $\zeta$, $K=\mathbb Q(\zeta)$ and
$$
 u_x=(x-\zeta)/(\bar\zeta-\zeta),\qquad u_x+\bar u_x=1.
$$
The numerator has norm $\Phi_\ell(x)$ and the denominator is supported over $\ell$. Take **all** places above $B\cup\{\ell\}$ in a single set $S$, of size at most $(\ell-1)(t+1)$. Both coordinates are $S$-units. Apply [Goel, Theorem 1.2(2)](https://hexagonmath.org/pdf/2612.01636v1#page=5) in degree $\ell-1$ with parameter $\epsilon/(\ell-1)$. Absorb $e^\epsilon$ in the constant. Distinct bases give distinct solutions. Separately summing over the $(\ell-1)^t$ choices of a prime ideal above each target, as in the older rank estimate, would erase the gain.

**A consequence for odd perfect numbers.** Write $w=\omega(N)$ and let $b_\ell$ count regular bases with $\ell\nmid n_x$. Choose $B$ to be the primes of $N$ congruent to one modulo $\ell$. Each of these except possibly $Q$ and the $b_\ell$ exceptional rows sends at least one copy to $\ell$. Thus $|B|\le 1+b_\ell+v_\ell(N)$. Every $\ell$-layer is contained in $B$, giving
$$
 w-1-b_\ell\le C_{\ell,\epsilon}\exp\big(\epsilon(1+b_\ell+v_\ell(N))\big).
$$
It follows under (VA) that for every fixed odd prime $\ell$,
$$
 \frac{b_\ell+v_\ell(N)}{\log w}\longrightarrow\infty
 \qquad\text{along any sequence with }w\longrightarrow\infty. \tag{7}
$$
Indeed a subsequence with numerator at most $K\log w$ would have left side in the preceding inequality asymptotic to $w$, whereas choosing $\epsilon<1/(K+1)$ makes the right side $o(w)$. In the square-numerator setting use primes of $Am$ and the bound $|B|\le 1+b_\ell+c_\ell+\omega_\ell(A)$, where $\omega_\ell(A)$ counts prime factors of $A$ congruent to one modulo $\ell$ without multiplicity.

**Several indices together.** Take a nonempty finite set $J$ of odd primes. Each pair $(x,\ell)$ with $\ell\in J$ dividing $n_x$ that is not contained requires at least one prime $q\notin B$ of order $\ell$ for $x$. Different indices for the same $x$ cannot choose the same $q$. Different rows hitting the same $q$ consume separate units of $C_q$. Thus
$$
 \sum_{x\ {\rm regular}}\#\{\ell\in J:\ell\mid n_x\}
 \le \sum_{\ell\in J} F_\ell(t)
 +\sum_{\substack{q\notin B\\\exists\ell\in J:\ \ell\mid q-1}} C_q . \tag{8}
$$
Use (6) for $F_\ell$ under (VA), or use $F_\ell(t)=(\ell-1)^t 2^{8(t+(\ell-3)/2+2)}$ from ASN1 §7 with the classical Beukers–Schlickewei estimate. Formula (8) counts unrestricted overlaps with a single budget. The recursion here converts a target back into a source when bounding $|B|$. The symmetry step uses an entire Galois orbit of allowed ideals at once. There is no uniform subexponential estimate asserted as $\ell$ grows.

## 5. Retaining a cofactor at two moduli

Here is a reusable version of the local resultant test from [Huang, Lemmas 2.1 and 3.1](https://hexagonmath.org/pdf/2612.05683v1#page=3). No abc estimate is used in this paragraph. In a perfect number with Euler exponent one and $S_s=cQ$, put $e=a_s$, $U=N/(Qs^e)$, $g=\gcd(s^e,Q+1)$ and $P(Y)=G_{e+1}(Y)+c$. Then $g\sigma(U)=s^e t$ with $t$ integral, and $2gU=tP(s)$ by perfection. For $r^m\parallel U$ write $S_r=s^b h$, $b>0$. Put $j=\max(0,m-v_r(t))$. Then
$$
 r^j\mid\operatorname{Res}_Y(P,1-(1-r)hY^b),\qquad
 r\mid\operatorname{Res}_Y(P,1-hY^b)\quad\text{if }j>0.
$$
In fact $r^j\mid P(s)$, while $1-(1-r)hs^b=r^{m+1}$ and $1-hs^b\equiv0\bmod r$. Use the integer polynomial Bézout identity for the resultant. For any nonzero integer $v$ and any $b\ge1$,
$$
 0<|\operatorname{Res}_Y(P,1-vY^b)|\le |v|^e(e+1+c)^b.
$$
Every root of the binomial has modulus at most one. A zero of $P$ there would satisfy $z^{e+1}=1+c-cz$, forcing equality in the reverse triangle inequality and $z=1$, impossible. Bounding $P$ at the binomial roots gives the upper bound. The weaker constant here accommodates arbitrary exponents. It can be too expensive when $c$ is large, as in FM50.

## 6. What to try next

The estimates answer different questions. A large product in (5) can be carried by very few large primes. A bound such as (8) limits reuse of a small set of targets only at controlled indices. In particular neither estimate forces many distinct suppliers of the cofactor in (1). A concrete next test is to fix a proposed set of shared primes, subtract the order-one and lifted costs using (4), and apply (8) at several indices with the **same** residual capacities. In the one-way case, the additional suppliers to each prime in (1) also have to receive from it unless the corresponding arrow is the unique exception. Tracking the orders on these reverse arrows may control the remaining concentration.

Run **python3 -B verify_ASN4_20261223.py** in Python 3.9 or later with assertions enabled. The program checks the eight arithmetic inputs, the product thresholds with rational logarithm intervals, and small examples of the local and overlapping counts. It takes the FM50 list as input. It does not rerun the original sieve or prove any infinite assertion. No result here establishes the $10^{1333}$ cutoff, eliminates an additional FM50 input in the unrestricted-length case, or establishes finiteness or nonexistence.
