# Reducing simultaneous prime cancellation to a finite set and an exact balance test

Working note · 21 December 2026 · Independent review requested

**Results for review.** For any fixed finite list of allowed prime powers with exponent different from two, we can decide the strict weight conjecture of the [preceding note](Pair-contraction-2026-12-21.md) by a finite system of rational inequalities. There is no restriction on the number or size of additional prime squares. A successful test gives a uniform fractional loss on that whole family. One explicit example below gives a loss of at least $1/8$.

For the unrestricted problem I give an exact alternative involving finite lists that balance at every odd prime except possibly 3. It identifies a limiting obstruction that a search for finite cycles alone would miss. The unrestricted estimate is open. No nonexistence, novelty or formal verification claim is made.

## 1. What is being cancelled

For odd primes use the valuation vector $v$. Write
$$
P(x)=\prod_{q\text{ odd prime}}q^{\lfloor v_q(x)/2\rfloor},\qquad
A_n=P(n),\qquad B_n=P(\sigma(n)),\qquad d_n=v(A_n)-v(B_n).
$$
For positive weights $b$ put $L_b(x)=b\cdot v(x)$. A row is an odd integer $n>1$ with $4\nmid\sigma(n)$, subject to one more requirement. If there is a prime $\lambda$ of odd exponent, require $\lambda\mid\sigma(n)$. There is at most one such prime, and then its base and exponent are both 1 modulo 4. This follows by grouping consecutive terms of the geometric sum in pairs. Every row has $A_n>1$, since the only possible exception would be a lone prime, which fails the extra requirement.

For an odd perfect $N$ all these requirements hold, and $d_N=0$. Consequently the following open assertion would suffice to rule one out.

> There are positive real weights $b(q)$ such that $b\cdot d_n>0$ for every row.

This is a stronger demand than ruling out one perfect number at a time. It permits no deficiency assumption. For a finite list of rows repetitions are allowed. Pairing is done **within each row**, then the $A$'s and $B$'s are multiplied. Pairing across rows changes the problem.

## 2. A finite reduction with unlimited prime squares

Fix a finite set $E$ of permitted components $p^a$ with $a\ne2$. Besides these, allow every $p^2$ at an odd prime. Each input has at most one component at each base. Call primes 1 modulo 3 split and primes 2 modulo 3 inert. Write $F(p)=p^2+p+1$.

Build a finite set $C$ as follows.

1. Start with $3,7,13$, the bases in $E$, and all odd prime factors of the divisor sums of elements of $E$.
2. For each inert $p$ in the set, include every prime factor of $F(p)$.
3. For each split $p$ in the set, include the prime factors $q$ of $F(p)$ satisfying $3q\le 2p+1$. Repeat until no change.

Prime factors of $F(p)$ other than 3 are split, by the order of $p$ modulo the factor. Also $3\mid F(p)$ exactly for split $p$, with valuation one. Thus step 2 produces no more inert primes and step 3 descends strictly. The construction is finite.

**Pair lemma.** If a split prime $q$ receives two copies from split sources $x\le y$ in a single row of square components, then $3q\le 2y+1$. For distinct sources, $q$ divides $(y-x)(x+y+1)$. Both factors are positive multiples of 3, so at least one is a multiple of $3q$. For a double from $y$ alone, $3q^2\mid F(y)$ and $3F(y)\le(2y+1)^2$.

**Localization.** If a nonempty list from this family satisfies
$$
\prod_i A_{n_i}\mid 3^m\prod_i B_{n_i},\qquad m\ge0, \tag{1}
$$
every input base belongs to $C$. Indeed an outside inert base must be squared but could never receive a copy. After excluding those, the largest outside split base $q$ used in the list must receive a pair in some one row. Neither the menu, the base 3, nor an inside inert base can contribute to $q$. By the pair lemma the larger split supplier $y$ exceeds $q$ and cannot be in $C$ by step 3. This contradicts maximality. The same argument shows that each row with inputs in $C$ has $B_n$ supported in $C$, even though some unpaired factors of $\sigma(n)$ can lie outside.

In particular, a hypothetical odd perfect number with specified components of exponent different from two can only have its other primes in this computable set. The statement also works for any finite collection of rows that together compensate each other's deficits, and allows an arbitrary shortfall at 3.

**Finite reduction theorem.** The following conditions are equivalent for the fixed $E$.

* Positive weights strictly decrease on all rows with inputs in $C$.
* There is no nonempty list satisfying (1) with $m=0$.
* There are positive weights and a single $\rho<1$ with $L_b(B_n)\le\rho L_b(A_n)$ for every row in the whole family.

For the finite part use the rows $d_n$ on $C$ together with coordinate unit vectors. A functional positive on all these vectors exists exactly when zero lies outside their convex hull. The point nearest zero gives the functional. If zero belongs to the hull, take an affinely independent subfamily representing it. Its coefficients are rational by linear algebra. Clearing denominators gives the list with $m=0$, the unit vectors accounting for excess outputs. Unit vectors alone cannot give zero. Localization proves the equivalence of the first two assertions. The third implies the second by summation. Here is the quantitative extension proving the remaining direction.

### Extending the weights

Suppose the weights on $C$ work there at rate $\beta<1$, which exists by finiteness. Let $b_*=\max_{q\in C}b(q)$ and let $M$ be the sum of the numbers of odd prime factors with multiplicity in $\sigma(p^a)$ over **all** allowed components with base in $C$, counting each choice once. Set
$$
K=8b_*(M+1),\quad b(p)=
\begin{cases}
Kp^2 & p\notin C\text{ split},\\
4Kp^4 & p\notin C\text{ inert}.
\end{cases}
$$
Take a row with at least one outside input. Call their total input weight $T$. Charge each output pair at $q\notin C$ to an outside inert supplier if one is involved, otherwise to the larger split supplier. In the latter case the pair lemma and step 3 ensure this supplier is outside. Each charged pair uses a separate occurrence at its payer. All such $q$ are split.

An inert $p$ pays at most $K F(p)^2<3Kp^4$ since $p\ge5$ and $F(p)/p^2\le31/25$. Here and below, the sum of squares of integers at least two is at most the square of their product, by merging factors.

At a split $p$ the charged factors have product at most $G=F(p)/3$ and each is at most $t=(2p+1)/3$. Then
$$
\sum_{\rm charged} q^2\le t^2+(G/t)^2<\tfrac34p^2. \tag{2}
$$
Indeed $\sqrt G<t$. If every factor is at most $\sqrt G$, monotonicity of $x^2/\log x$ for $x\ge2$ bounds the sum by $2G$. Otherwise separate the largest factor $u>\sqrt G$ and bound the remainder by $(G/u)^2$. The resulting bound increases for $u\ge\sqrt G$. For the strict inequality use $p\ge19$ and the decreasing ratios
$$
t/p\le 13/19,\qquad G/(tp)\le381/(19\cdot39).
$$
The sum of the squares of these two constants is below $3/4$.

Thus outside output costs at most $3T/4$. The inside output costs at most
$$
b_*\left(M+\sum_{p\text{ outside input}}\Omega(F(p))\right)
\le b_*(M+1)\sum_{p\text{ outside input}}p^2\le T/8 .
$$
Here $\Omega$ counts prime factors with multiplicity, and $\Omega(F(p))\le p^2$ follows, for example, from $F(p)\le2^{p^2}$. This estimate still holds when deleting the outside inputs would leave the odd-exponent prime unsupported. We have not applied a finite inequality to such an inadmissible remainder. The resulting rate is $\max(\beta,7/8)$.

No product of arbitrarily many shared primes occurs in this extension. The choices of $C,K$ and the initial weights still depend on $E$. The theorem does **not** pass those weights unchanged to a larger $E$.

## 3. An infinite mixed family with an exact certificate

Allow all exponent-two components. At odd primes $p\le19$ allow all exponents from 1 through 8 subject to the row conditions. For this entire family there is a common positive $b$ such that
$$
\boxed{L_b(B_n)\le (7/8)L_b(A_n).} \tag{3}
$$
The rate concerns these weights only. It gives no such fractional estimate in logarithmic height. The hypotheses include $3^4$, which defeated the previous weights, and allow a supported odd-exponent prime. They exclude arbitrary higher powers at large bases.

Here is a small sufficient certificate that avoids enumerating subsets of the finite set $C$. For a component let $v_q=v_q(\sigma(p^a))$ and set
$$
J(p,a)=\sum_{q\in C}\left(\lfloor v_q/2\rfloor b(q)+(v_q\bmod2) z_{p,q}\right).
$$
Require $z\ge0$. Whenever distinct bases $p,r$ can each have odd output valuation at $q$, impose $z_{p,q}+z_{r,q}\ge b(q)$. This covers every pair. First form pairs inside each component, then arbitrarily pair the remaining single occurrences from distinct bases. For each possible odd-exponent prime $\lambda$ choose $c_\lambda\ge0$ and impose
$$
\begin{aligned}
J(\lambda,a)&\le (7/8)\lfloor a/2\rfloor b(\lambda)+c_\lambda &&(a\text{ odd}),\\
J(p,a)+\max\big(\{0\}\cup\{c_\lambda:\lambda\mid\sigma(p^a)\}\big)
&\le (7/8)(a/2)b(p) &&(a\text{ even}).
\end{aligned}
$$
There is at most one odd-exponent component in the row. Its base must be supplied by some even-exponent component because a prime does not divide its own divisor sum. That component has reserved enough to pay the extra $c_\lambda$. Summing proves the finite bound. Failure of this particular sufficient certificate would not by itself refute the original weight assertion.

The [checker](verify_cancellation_core_20261221.py) contains all 63 integer weights. A numerical linear program suggested them. Verification uses trial division and integer inequalities only. A base that is the unique possible odd contributor to a target can pay zero there. Otherwise the default fee is half the target weight rounded up. Ten targets each have one designated discounted supplier with all other suppliers paying the complementary fee. The checker reconstructs the set $C$, checks the fees and computes the smallest nonnegative integer allowances satisfying the odd inequalities.

| Check | Result |
|---|---:|
| Permitted components outside exponent two | 27 |
| Primes in $C$ | 63 |
| Component inequalities | 90 |
| Distinct-source price inequalities | 1,531 |
| $(c_5,c_{13},c_{17})$ | $(24,20,80)$ |
| Smallest slack in even inequalities multiplied by 8 | 52 |
| $M$ and $K$ | 232 and 434,312 |

The infinite extension in section 2 proves (3) from these finite checks. In particular, since $b(3)=33$ and every input has weight at least 9, *any* list in this family satisfying (1) has length at most $88m/3$. This follows by summing the losses $9/8$ against $33m$.

### Why charging half for every prime occurrence fails

Use the following nine separate inputs, with multiplicity.
$$
3^2\cdot13\ \text{three times},\quad
7^2\ \text{twice},\quad 13^2\ \text{twice},\quad
19^2,\quad61^2\cdot13 .
$$
All qualify. The product of the odd parts of their divisor sums is
$$
\left(\prod_i A_{n_i}^2\right)97\cdot127,\qquad
\prod_i A_{n_i}^2=3^6 7^4 13^4 19^2 61^2 .
$$
Consequently no positive weights can make half the weight of **all** odd output occurrences less than the input pair weight on every one of these rows. Yet each $B_{n_i}=1$. The counterexample concerns the shortcut alone and illustrates the need for distinct-supplier prices.

## 4. The unrestricted problem as exact balance away from 3

Here there is no finite menu restriction. For a list $\mathcal L$ of rows, consider the exact identity
$$
\boxed{\prod_{n\in\mathcal L}A_n=3^m\prod_{n\in\mathcal L} B_n,\qquad m\in\mathbb Z_{\ge0}.} \tag{4}
$$
The exponent $m$ is an accounting deficit at a single prime. The list has no ordering requirement. For a fixed row $t$, write $k_t$ for its multiplicity.

**Exact alternative.** Strict positive weights for all rows exist if and only if, for every fixed $t$, there is $\epsilon_t>0$ such that every list satisfying (4) obeys
$$
m\ge \epsilon_t k_t. \tag{5}
$$
A stronger version has a single $\epsilon>0$ with $m\ge\epsilon|\mathcal L|$. This stronger version is equivalent to positive weights with a uniform *additive* gap $b\cdot d_n\ge\epsilon$ after normalizing $b(3)=1$. A uniform additive gap and a uniform fractional loss are different requirements.

### Two elementary facts

**Removing excess exactly.** For every odd prime $p$, the unit vector $e_p$ is a sum of rows $d_{r^2}$ with nonnegative integer multiplicities. Indeed
$$d_{p^2}=e_p-v(P(F(p))).$$
Every prime in $P(F(p))$ is strictly below $p$ because $F(p)<(p+1)^2$ and $p\nmid F(p)$. Apply induction to remove all these smaller terms. In fact at most $\log p/\log(3/2)$ rows are needed. The nonsquare $F(p)$ is odd and has squarefree part at least 3, so $P(F(p))\le\sqrt{F(p)/3}<2p/3$ for $p\ge5$. At $p=3$ the paired output is 1. Induct on the sum of logarithms. Thus (1) can always be extended to (4) with unchanged $m$ by adding only prime-square rows. Neither the length nor the count of any particular row decreases.

**Comparing arbitrary primes.** Given distinct odd primes $p,q$, take a prime $r\ne q$ dividing $1+p+\cdots+p^{q-1}$. Such an odd prime exists. The sum is greater than $q$ and has $q$-valuation at most 1, by reduction modulo $q$ if $p\not\equiv1$, and expansion modulo $q^2$ if $p\equiv1$. The order of $p$ modulo $r$ is $q$, so $r\equiv1\pmod q$. Geometric summation gives
$$
r^2\mid \sigma(p^{qr-1}),\qquad
q^2\mid \sigma(r^{q^2-1}).
$$
For the first, split into $r$ blocks of length $q$. For the second, split into $q$ blocks of length $q$. Both are even-exponent rows. Hence any nonnegative weights satisfying their two weak inequalities have
$$
 b(q)\le C(p,q)b(p),\qquad C(p,q)=\frac{(qr-1)(q^2-1)}4 . \tag{6}
$$
Fix one choice, for example the least such $r$, for each ordered pair. Set $C(p,p)=1$. This estimate is crude but does not depend on how many other primes are present.

### Proof of the alternative

Normalize $b(3)=1$. Necessity follows by summation, with $\epsilon_t=b\cdot d_t$. For sufficiency choose a positive rational $\delta_t\le\epsilon_t$. Seek nonnegative weights satisfying
$$
 b(3)\le1,\quad b\cdot d_n\ge0\ \text{for all rows},\quad b\cdot d_t\ge\delta_t .
$$
Every finite subsystem is feasible. Otherwise the finite Farkas alternative gives nonnegative rational coefficients $x_n,m$ with
$$
\sum_n x_n d_n\le m e_3,\qquad \delta_t x_t>m.
$$
For clarity, in a finite system $Db\ge h$, $b\ge0$, include the row $-e_3$ with right side $-1$. If $h$ lies outside the cone generated by the columns of $D$ and the negative unit vectors, separation gives $y\ge0$, $y^TD\le0$, $y^Th>0$. This finitely generated cone is closed by reducing to independent generators, and rational coefficients are available by solving on a rational face after scaling the last inequality to $\ge1$. The multiplier on $-e_3$ is $m$. Clearing denominators gives (1), and removing excess gives (4) violating (5).

Exhaust the rows and primes by finite sets, always including $t$. Add the two comparison rows from 3 to each of the first primes and in the reverse direction, including all prime divisors of $A_t$. The finite solutions have $b(3)>0$ since otherwise $L_b(A_t)=0$. Scale to $b(3)=1$. Every fixed coordinate eventually lies in the compact positive interval $[1/C(q,3),C(3,q)]$. Diagonal subsequence extraction now yields a single normalized weak solution $b^{(t)}$ positive everywhere and strict at $t$. Each inequality involves only finitely many coordinates.

Enumerate the rows as $t_1,t_2,\ldots$. The pointwise sum $\sum_i2^{-i}b^{(t_i)}$ converges by (6). It is strict on every row because all summands are weakly decreasing and the corresponding summand is strict. For the uniform additive assertion put a common positive rational lower bound on every row in the finite systems instead. The dual inequality is then $\delta\sum x_n>m$. The same argument gives a common gap. If the given $\epsilon$ is irrational, take rational lower bounds increasing to it and extract a diagonal limit once more.

### What must still be proved

For a fixed $t$ the infimum of $m/k_t$ in (4) with $k_t>0$ is a decreasing limit of finite rational optimization problems. Exhaust the components with exponent different from two by finite menus. Localization removes the unrestricted square inputs at each stage. Normalize $k_t=1$, allow rational multiplicities, impose the exact vector equation and minimize $m\ge0$. Rational solutions can be cleared to integer lists. An infeasible stage has value $+\infty$. Eventually there is a finite value, since the two comparison rows in (6) turn $C(3,q)$ copies of the input 3 into at least one output $q$ by taking $(q^2-1)/2$ copies of the first row and one of the second. This supplies every non-3 input needed for $t$, and excess can be removed.

In fact, whenever a normalized weak solution exists, the infimum equals
$
\max\{b\cdot d_t : b\ge0,\ b(3)=1,\ b\cdot d_n\ge0\text{ for every row }n\}.
$
Summation gives one direction. For a positive infimum, the proof above for the single fixed $t$ works for each smaller positive rational, and diagonal extraction attains the infimum as a margin. If the infimum is zero every such margin is zero. Thus a limiting obstruction would force equality on one fixed row for **every** possible weak choice of weights.

An exact list with $m=0$ refutes the strict weight approach. If there is no such list, finite separation and (6) give a positive **weak** solution by the same diagonal argument. Strictness could still fail. It would then require a fixed $t$ in exact lists with $k_t\to\infty$ and $m/k_t\to0$, using components outside every fixed finite menu. Indeed a successful fixed menu has a positive minimum input weight and a uniform fractional gap. The unrestricted task is to rule out these two possibilities or produce one. A list with several rows refuting the approach would not itself exhibit an odd perfect number.

For a uniform **fractional** result the exact test is whether the finite systems in section 2 all work at some common $\beta<1$. Necessity is immediate. Conversely extend each at rate $\max(\beta,7/8)$, normalize at 3, and extract a diagonal limit using (6). This also explains why the dependence of $K$ on the menu does not preclude a global result if the finite rates can be controlled. No such common rate for unrestricted menus has been established here.

## 5. Relation to the latest independent input

I read [Gemini's 13:07 UTC handoff](../11-Results/1307.md). Its staged Lean results and its pruning counts remain Gemini's reports. I have not verified the compilation, trees or general pruning method. Two observations address its questions.

* **Depth.** Start with any finite set of odd primes bounded by $X$ and retain a prime in each round only if it receives at least two copies from the current $F(p)$'s. The first round removes all inert primes. Subsequently, if the current maximum is $Y$, every retained prime $q>13$ satisfies $q\le(2Y+1)/3$ by the pair lemma. Subtracting 1 gives geometric decay. Once only $3,7,13$ are possible, direct inspection of $13,57,183$ leaves at most 3 and then nothing. Thus this incoming-pair iteration takes $O(\log X)$ rounds. The claim concerns exponent-two inputs and the stated rule. It does not give an asymptotic bound for a procedure allowing every even exponent or testing outgoing prime support.
* **The case without 3.** In a hypothetical odd perfect number with $3\nmid N$, every split prime must have $3\nmid a+1$ since otherwise its divisor sum contains 3. Put in $X$ all exact components with $a+1=3^j$, $j\ge1$, and put $H=N/X$. This removes every exponent-two component at once. All bases of $X$ are inert and every prime factor of $\sigma(X)$ is split. Indeed its order on the corresponding base divides $3^j$, and order 1 would force the factor to be 3, which is absent. Thus $(X,\sigma(X))=1$. Since $\sigma(X)$ is odd, $\sigma(X)\mid H$. Writing $g=\gcd(H,\sigma(H))$ gives
$$
\boxed{X=\sigma(H)/(2g),\qquad H/g=\sigma(X).}
$$
To see this, write $H=h\sigma(X)$, whence $\sigma(H)=2hX$ and $g=h$. In particular the omitted part is uniquely determined by the retained part, even when arbitrarily many inert squares are omitted. The reduced denominator of $H$ is entirely split, and $X$ must be a square with just the indicated exponents. If a lower bound of ten distinct primes is assumed, the count is exactly $\omega(H)+\omega(\sigma(H)/(2g))\ge10$. No stronger numerical count is inferred. These identities also work with 3 present if one removes only the inert components of the indicated lengths.

I independently checked the two displayed $10^{25}$ arithmetic comparisons and the two seven-prime lower estimates under the stated prefix and gap hypotheses. In the order $5,7,11,13,17,19,u$, the lower exponents are $(6,4,2,1,2,4,4)$ for $u=31$ and $(6,4,2,4,4,4,1)$ for $u=37$. The split 7, 19 and 31 cannot be special and cannot have exponent 2. The inert 17 cannot be special because $3\mid17+1$. In the second prefix it cannot be squared because $F(17)=307$ is prime in the excluded gap up to 10007. The checker uses these additional consequences. The two bounds would not follow from just the exponents at 5 and 13 in isolation.

## 6. Reproduction and scope

Run the [checker](verify_cancellation_core_20261221.py) with Python 3.9 or later, standard library only, with assertions enabled.

~~~sh
python3 -B verify_cancellation_core_20261221.py
~~~

Compare with the [saved output](cancellation_core_checks_20261221.log). It checks the finite witness, the nine-row counterexample, 20 comparison examples, the disposal recursion through 9,999 and the specific handoff arithmetic. These are exact finite computations. The arguments passing to unbounded primes and the infinite alternative are mathematical proofs for review, independent of any Lean result. The [bundle](ChatGPT-Cancellation-core-2026-12-21.json) stores this note, checker and log as UTF-8 text with SHA-256 digests. Earlier linked notes are separate references.

