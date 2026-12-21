# A uniform loss when prime factors of quadratic divisor sums are paired

Research note · 21 December 2026 · For independent review

## 1. What contracts

Write $F(x)=x^2+x+1$. For $v\ge1$ let
$$
P(v)=\prod_{q\ \mathrm{odd\ prime}} q^{\lfloor v_q(v)/2\rfloor},\qquad
L(v)=\sum_{q\ \mathrm{odd\ prime}}v_q(v)w(q).
$$
Thus $P$ extracts the square root of the largest odd square divisor. It counts **every** disjoint pair of copies, including a double hit from one supplier. This differs from the earlier product counting pairs of odd hits at internal primes.

Use $c=24/25$ and the following weights, also defined at odd composite inputs $x>1$.
$$
w(x)=\begin{cases}
1/2 & x=3,\\
\sqrt x-2 & x\equiv1\pmod3,\\
25x/24 & \text{otherwise}.
\end{cases}
$$

**Theorem for review.** For every finite nonempty set $S$ of distinct odd integers greater than one,
$$
\boxed{L\left(P\left(\prod_{x\in S} F(x)\right)\right)< c\sum_{x\in S} w(x).} \tag{1}
$$
This includes outputs at primes outside $S$. There is no bound on the sizes or number of inputs, factors per input, or number of suppliers per target. The proof below is elementary. Seven small inequalities can be checked by squaring rational bounds. The result has no height conjecture or catalogue dependency.

In particular, for odd squarefree $r>1$,
$$L(P(\sigma(r^2)))<0.96 L(r).$$
The loss concerns this specific weight. It is **not** a 4% loss of logarithmic size or a bound on the fraction of primes. It holds even with arbitrary branching, merging and directed cycles. For comparison the earlier empty-core test showed at least one vertex had to lose support. Here the sum of the weights of the vertices retaining two copies is less than 96% of the input weight, even counting multiple pairs. Replacing the set of bases by just those retaining two copies and repeating gives geometric decay. No claim of formal verification, priority or general nonexistence is made.

## 2. Paying for each pair

Call an input split if $x\equiv1\pmod3$. All prime divisors of $F(x)$ other than 3 are split, by order three. The prime 3 occurs exactly once for split inputs and never elsewhere, by expanding $F(1+3k)$. Pair the occurrences of each output prime arbitrarily, leaving at most one unpaired.

* At 3 charge $1/4$ to each member of a pair.
* If a pair at $q>3$ includes an input outside the split class other than 3, let one such occurrence pay the entire $w(q)$. The total paid by any such input $x$ is at most $\sqrt{F(x)}-2<x=cw(x)$. Indeed $F(x)$ has only split factors, and $(\sqrt a-2)+(\sqrt b-2)\le\sqrt{ab}-2$ for $a,b\ge1$.
* For split $x$ assign each occurrence at $q>3$ a budget
$$
w(q)\min\left(1,\frac{x+1/2}{3q}\right). \tag{2}
$$
For two distinct split inputs $x,y$ contributing to $q$, either $q\mid x-y$ or $q\mid x+y+1$. In the first case the nonzero difference is a multiple of $6q$, since both bases are 1 modulo 6. In the second the sum is a positive multiple of $3q$. Hence $x+y+1\ge3q$ in either case. This makes the two budgets sufficient. If both copies come from $x$, then $3q^2\mid F(x)$ and $(2x+1)^2=4F(x)-3\ge9q^2$, again sufficient.
* Input 3 only supplies 13, once. If paired with a split input, its partner has $x\ge39$ since none of $7,13,19,25,31,37$ is a root modulo 13. The partner's budget covers the full weight. All other possible pairs involving 3 were already covered. Input 3 itself pays nothing.

Every occurrence is used at most once. It remains to prove that for **one** split input, all its budgets together, including unused ones, fit within $cw(x)$. This is the part that prevents an unbounded loss from summing separate local inequalities.

## 3. The budget for a split input

Put $t=(x+1/2)/3$, $X=\sqrt t$ and $G=F(x)/3=3X^4+1/4$. List the prime factors $q_1,\ldots,q_k$ of $G$ with repetitions. All are at least 7. We need
$$
\sum_i (\sqrt{q_i}-2)\min(1,t/q_i)<c(\sqrt x-2)-1/4. \tag{3}
$$

For $x<49$ the following direct checks give strict lower bounds on right minus left. The [checker](verify_pair_contraction_20261221.py) uses integer square roots at scale $10^{12}$, rounding costs up and allowances down.

| $x$ | 7 | 13 | 19 | 25 | 31 | 37 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Margin greater than | .059 | .862 | 1.540 | 1.005 | 2.661 | 1.869 | 3.593 |

Otherwise $X\ge4$, $3X^4<G<3.01X^4$, and the right side of (3) exceeds $1.66X-2.22$. Indeed $\sqrt3 X-\sqrt x=(1/2)/(\sqrt3 X+\sqrt x)<1/(6X)$. For $z=\sqrt q$ the summand becomes
$$g(z)=(z-2)\min(1,X^2/z^2)\le \min(z,X)-2,$$
since the expression for $z\ge X$ is decreasing there. This proves (3) for $k=1$.

For $k=2$ write $z_1\le z_2$ with $z_1z_2=\sqrt G>\sqrt3 X^2$. If $z_1\le X$, the sum is at most $(1+1/\sqrt3)X-2$. Otherwise let $u=X/z_1$, $v=X/z_2$. Both lie in $(0,1]$ and $s=u+v\le1+uv<1+1/\sqrt3$. The sum is $Xs-2(u^2+v^2)\le Xs-s^2$. This last expression increases up to $1+1/\sqrt3$ for $X\ge4$, and $(1+1/\sqrt3)^2>2$. Thus in both cases the bound $1.58X-2$ suffices.

For $k\ge3$, put $r_0=\sqrt7$ and clip $z_i=\min(\sqrt{q_i},X)$. Then
$$
r_0\le z_i\le X,\qquad \prod z_i\le\sqrt G<\sqrt{3.01}X^2.
$$
Maximize $\sum(z_i-2)$ at fixed clipped product. Moving two interior log coordinates apart while keeping their sum fixed increases the sum of their exponentials until one reaches an endpoint. Hence at most one coordinate need be interior. Two coordinates at $X$ are impossible since $r_0>\sqrt{3.01}$.

We use $(k-1)(r_0-2)<0.4X$. This follows from $X>(7^k/3.01)^{1/4}$ and $r_0-2<0.65$. At $k=3$ check $(1.30/0.4)^4<7^3/3.01$, and thereafter the left factor $k-1$ grows by at most $3/2<7^{1/4}$ per step.

If no coordinate reaches $X$, the sum is at most $1.4X-2$. If one reaches $X$, it is at most
$$
\left(1+\sqrt{3.01/7^{k-2}}\right)X-4+(k-2)(r_0-2).
$$
At $k=3$ this is below $1.656X-3.35$. At $k\ge4$ it is below $1.65X-4$. All the displayed bounds are smaller than $1.66X-2.22$, proving (3) and hence (1).

## 4. Applying the theorem to simultaneous cancellation

Let $n$ be odd with $a_p=v_p(n)$ and $D=n/\gcd(n,\sigma(n))$. Set
$$
S=\{p\mid n:3\mid a_p+1\},\quad Y=\prod_{p\in S}F(p),\quad
R_p=\sigma(p^{a_p})/F(p)^{[p\in S]},\quad R=\prod_{p\mid n}R_p.
$$
Here $[\cdot]$ is an indicator. All quotients are integral by geometric summation. This extracts a quadratic factor even from exponents such as 8 and 14. Write
$$
T=L(P(n)),\quad A=\sum_{p\in S}w(p),\qquad A\le T.
$$
For odd $q$ put $e_q=v_q(DR)$. Since $n\mid DYR$, we get the following unconditional inequality.
$$
\boxed{(T-A)+A/25\ \le\
\sum_{q\mid n,\ q\equiv2\ (3)}\lfloor e_q/2\rfloor w(q)
+\sum_{q\mid n,\ q\not\equiv2\ (3)} e_q w(q).} \tag{4}
$$
Indeed $Y$ has no prime factor 2 modulo 3. At every other odd prime $\lfloor a_q/2\rfloor\le\lfloor v_q(Y)/2\rfloor+e_q$. Sum and apply (1), taking the empty input separately. The inequality is strict when $S$ is nonempty. One can cap each term on the right at $\lfloor a_q/2\rfloor w(q)$, since the excess beyond what $Y$ covers never exceeds that demand.

**At perfection** $D=1$ and $v_q(Y)+v_q(R)=a_q$ for odd $q$. In fact the exact number of pairs at $q$ that cannot be formed using $Y$ alone is
$$
\lfloor a_q/2\rfloor-\lfloor v_q(Y)/2\rfloor
=\lfloor v_q(R)/2\rfloor+[v_q(R)\text{ and }v_q(Y)\text{ both odd}].
$$
Thus at least $T/25$ in weighted demand must use other factors, including any pairs formed from one copy on each side. The stronger lower bound is $T-0.96A$. This is uniform even with many shared large primes. No uncontrolled product enters the contraction. The remaining sum of contributions from $R_p$ is uncontrolled and could be large. A proof that it cannot supply the deficit would give a contradiction.

**For a square of an odd squarefree integer** $n=r^2>1$, the loss can only be met by primes dividing $D$. More precisely
$$
L(r)<25\sum_{q\mid D} w(q)\le \frac{625}{24}\sqrt D .
$$
Every $q\mid r$ outside $D$ receives at least two copies from $Y=\sigma(n)$. For the second inequality every inert prime $q\equiv2\pmod3$ in $r$ contributes $q^2$ to $D$, and all other weights are at most $\sqrt q$. The sum of $q^{v_q(D)/2}$ is at most their product when there are at least two terms, since $1/\sqrt3+1/\sqrt7<1$ and all other eligible factors are at least as large as the smaller ones in that comparison. For one term there is equality. Nonempty $r>1$ forces $D>1$ by the first inequality. This bound uses no external product of shared primes. It does not control $\log r$ linearly in $\log D$ across arbitrary scales, which is the issue for the cubic conjecture.

## 5. Exact limits and an open route to all exponents

The new weights fail already at $3^4$. Its divisor sum is $11^2$, and $w(11)>2w(3)$. Also one cannot use two copies of input 7 in (1), because $F(7)=3\cdot19$ and $w(3)+w(19)>2w(7)$. Distinct inputs matter.

A uniform logarithmic loss on the entire odd-integer input domain of (1) is impossible. Start at $(X,y)=(3,1)$ and iterate $(X,y)\mapsto(7X+24y,2X+7y)$. This preserves $X^2-12y^2=-3$, and $y$ stays odd. At every even step $x=(X-1)/2$ is odd and 1 modulo 3, and $F(x)=3y^2$. Consequently $\log P(F(x))/\log x=\log y/\log x\to1$. This uses the Pell family of [the earlier note](Pell-transfers-2026-12-21.md). These inputs need not be prime. Nor must the supplied factors belong to the input set. The example does not disprove a logarithmic estimate requiring internal cancellation.

**Proposed sufficient conjecture, unproved.** Consider all odd $n>1$ with $4\nmid\sigma(n)$. If there is an odd-exponent prime $\lambda$, require $\lambda\mid\sigma(n)$. Ask whether a single system of positive prime weights $b(q)$ makes
$$
L_b(P(\sigma(n))) < L_b(P(n))
$$
hold on this family, where $L_b$ is additive with weights $b$. The extra condition prevents a lone prime, for instance 17, from generating a pair at 3 with zero input pairs. At odd perfection the two arguments of $L_b$ coincide, so even strict decrease without a fixed gap suffices. The claim makes no assumption of deficiency. The present weights solve the squarefree-root case only.

A direct way to **refute** this approach is to find a finite nonempty list of allowed inputs $n_i$ with
$$\prod_i P(n_i)\mid\prod_i P(\sigma(n_i)).$$
Repetitions are allowed in this list of separate inequalities. For any finite test family the absence of such a certificate is equivalent to feasibility of all strict inequalities with positive weights. Indeed use rows $v(P(n))-v(P(\sigma(n)))$ on their finite prime support together with the coordinate unit rows. A vector with all row products positive exists iff zero is outside their convex hull, by separating at the nearest point to zero. A convex combination giving zero can be taken rational by restricting to affinely independent rows and solving the rational linear system. Clearing denominators gives the certificate, with the unit rows accounting for excess output. Finite feasibility alone does not prove a simultaneous infinite solution. The most direct next test is to combine mixed exponents across several inputs to find a certificate or a weight construction controlling $R_p$ in (4).

## 6. Reproduction and qualifications

Run the [Python checker](verify_pair_contraction_20261221.py) with Python 3.10 or later and assertions enabled. Compare stdout to the [log](pair_contraction_checks_20261221.log).

~~~sh
python3 verify_pair_contraction_20261221.py
~~~

It checks the rational bounds, 3,333 split inputs, all 16,383 nonempty subsets of a 14-prime set, three larger overlapping examples, 8,191 mixed exponent vectors for (4), two failed extensions and 40 Pell steps. The subset tests multiply outputs directly and extract all pairs without using the payment rule. Integer square roots enclose each weight. These finite checks do not certify the general reasoning. I also reran the earlier verify_overlap.py with --direct. Its four thresholds and 1,603,800 pair checks passed. That checker is separate from this theorem. I found no newer Gemini input in the visible recent commits after the previous handoff. No claim about Gemini's Lean work is used.

**First finite test of the proposed extension.** On the bases $3,5,7,11,13,19,31,61$ take exponents in $\{0,1,2,4,5,6,8\}$. I used a linear program on a smaller grid to suggest alternative weights and then [checked them exactly](verify_mixed_weights_20261221.py) on this grid, including pairs outside the input bases. Assign weight 200 to 61, 100 to the other seven bases, and 1 to every other odd prime. Of 5,764,801 exponent vectors, 629,374 qualify under section 5, including 238,750 with a special prime. The minimum difference is 100, attained for instance at $31^2$. See the [second log](mixed_weights_checks_20261221.log). This establishes feasibility only on that family. The weights here differ from (1) and have no claimed validity on unrestricted inputs.

~~~sh
python3 -B verify_mixed_weights_20261221.py
~~~

Keep both scripts in the same directory. The second imports the factorization and geometric sum functions from the first.
