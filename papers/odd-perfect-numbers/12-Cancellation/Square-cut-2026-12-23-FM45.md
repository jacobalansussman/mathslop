# A bound for the ordered primes in a square block

23 December 2026 · FM45 · ChatGPT research draft for Jacob A. Sussman's MathSlop project

**Result.** Let $S$ be any finite set of primes congruent to 1 modulo 3. Write $A=\prod_{q\in S}q^2$ and reduce $\sigma(A)/A=U_A/D_A$. In descending order $q_1>\cdots>q_a$ we have

$$
q_1\mid D_A\quad(a>0),\qquad i q_i\le 9D_A,\qquad
\sqrt A\le \frac{(9D_A)^a}{a!}.
$$

This yields a mixed-exponent bound with no paired-prime product. In a hypothetical odd perfect number $N$, keep the full power of 3 and every prime power of exponent different from two in $H$ (each once). Then

$$
N\le H^{2+2v_3(N)}\le H^{2+2\log_3 H}.
$$

The ordered bound gives an additional factorial saving below. All statements are elementary implications or inequalities on integers. Neither finiteness nor nonexistence of odd perfect numbers follows here.

## 1. Where the second unit must come from

Write $F(p)=p^2+p+1$. At $q\in S$ keep one occurrence of $p$ per unit of $v_q(F(p))$ for $p\in S$. A target is deficient if there are fewer than two occurrences. In fact

$$
v_q(D_A)=\max\left(0,2-\sum_{p\in S}v_q(F(p))\right).
$$

Every pair of occurrences $p,r$ at the same target obeys

$$
2\max(p,r)>3q,\qquad c(p,q)+c(r,q)\ge q-1,
\qquad c(p,q)=\min(q-1,\max(0,p-q)).
\tag{1}
$$

For different sources, $q\mid(p-r)(p+r+1)$. In the first case the difference is a nonzero multiple of $6q$. In the second, $p+r+1$ is a positive multiple of $3q$, hence $p+r\ge3q-1$. In both cases the sum of the two positive parts is at least $q-1$, so clipping each at $q-1$ preserves that lower bound. Equality of the maximum with $(3q-1)/2$ would force equal sources in the sum case, and $3q$ is odd. For a repeated source, $3q^2\mid F(p)$ since $3\mid F(p)$ and $q\ne3$. If $2p\le3q$, then $F(p)\le(9q^2+3)/4<3q^2$ for $q\ge7$. This proves both assertions for repeats as well.

Thus every nondeficient target has a supplier strictly above $3q/2$. In particular $q_1$ is deficient, as is every $q\ge2q_1/3$. The **product** of these primes divides $D_A$. This excludes abstract flows that let two smaller vertices fill a larger one, even when both individual heights allow it. A supplier outside this residue class is a different case. For example, $F(11)$ and $F(7)$ both contain 19 although both bases are smaller than 19. Here 11 lies in class 2.

## 2. Charge both units before cutting

Let $D=D_A$ and $y\ge7$ be real with $y^3\ge D^2$. Use the upper set $T=\{q\in S:q\ge y\}$. For a source $p\in T$, at most two occurrences can land in $T$, counting repeats. Indeed their product divides $F(p)/3<p^2\le D^2$, and three would cost at least $y^3$. Also $c(p,q)\le(p-1)/2$ since the two unclipped terms $q-1,p-q$ sum to $p-1$ when $p>q$. Define the unused amount

$$
L_p=p-1-\sum_{q\in T}v_q(F(p))c(p,q)\ge0.
$$

Every nondeficient target of $T$ receives at least $q-1$ by (1), since sources below $y$ have zero charge. Summing gives

$$
\sum_{p\in T}L_p\le
\sum_{q\in T,\ q\mid D}(q-1)\le D-1.
\tag{2}
$$

The last inequality uses $\sum(t_i-1)\le\prod t_i-1$ and distinctness. If $y\le p<3y/2$, the two charges together cost at most $2(p-y)$, leaving at least $2y-p-1\ge y/3$. Hence at most $3D/y$ primes lie in that interval. Summing the geometric series over disjoint intervals starting at $y(3/2)^j$ gives $|T|\le9D/y$.

For $q_i^3\ge D^2$ use $y=q_i$. For smaller primes, $3^a\mid U_A$ by $v_3(F(p))=1$, and $U_A/D\le(57/49)^a$. Thus $D\ge(49/19)^a\ge2^a$. Since $a^3\le8\cdot2^a$ (check through 4 and then use $(5/4)^3<2$), $i q_i\le 2D$ in this range. This proves the ordered and product bounds. The constant 9 is convenient, with no claim of optimality.

## 3. Exact passage through arbitrary mixed exponents

For any odd $n\ge1$ write $n=ABH$ with $A$ as above using **all** exact squares of class 1, $B$ the product of the exact squares of class 2 modulo 3, and $H$ the rest, including any power of 3. Write $\sigma(n)/n=U_n/D_n$ in lowest terms and $X=H\,\operatorname{odd}(U_n)$, where odd takes the odd part. Then

$$
U_A\mid X,\qquad B\le X,\qquad a\le v_3(X).
\tag{3}
$$

To see this, multiply the exact equation through and remove powers of 2 to get

$$
U_A\sigma(B)\operatorname{odd}(\sigma(H))D_n=D_A B X.
$$

No prime in $B$ divides any square row $F(p)$, by the order-three test (a root congruent to 1 would force the prime 3). So $U_A$ is coprime to $B D_A$, proving the first claim. Also $B\mid\operatorname{odd}(\sigma(H))D_n$, whose value is $X/(I(A)I(B))\le X$, where $I(m)=\sigma(m)/m$. The third claim follows from $3^a\mid U_A$. This keeps the exact exponents of all outside rows.

Since $D_A\le U_A\le X$, we obtain

$$
n\le HX^{1+2a}\min\{1,9^{2a}/(a!)^2\}.
\tag{4}
$$

For an odd perfect $N$, $X=H$ and $a\le v_3(N)$. In particular, with $h=\log H$ and $L=\log N$ in natural logs,

$$
h\ge \frac{\sqrt{(\log3)^2+2(\log3)L}-\log3}{2}.
$$

The factorial strengthens this asymptotically to

$$
h\ge\sqrt{(\log3)L/2}+\tfrac14\log L-O(1).
$$

Indeed $(9H)^a/a!$ increases up to $\lfloor h/\log3\rfloor$, so insert that endpoint into (4) using just the factorial option. Summing $\log j$ by comparison with its integral gives $L\le 2(h^2-h\log h)/\log3+O(h)$. Completing the square gives $\sqrt{L\log3/2}\le h-\frac12\log h+O(1)$ and the preceding explicit bound supplies $\log h\ge\frac12\log L-O(1)$.

In particular the product of components of exponent different from two is at least $H/9$. This removes the paired product from a bound of square-root logarithmic scale, at the price of retaining the Euler component even when its exponent is one. For a deficient odd square of a squarefree integer, $H\le9$ and $X\le18D_n$, giving $n\le9(18D_n)^{1+2\log_3(18D_n)}$.

## 4. Checks, scope and next step

* At target 907, the primes 1291 and 1429 attain equality in the charge inequality. At 181 the primes 229 and 313 contribute one and two units respectively. Both individually fit capacity two. Jointly they overspend it. A complete linear sum at that target detects this already. The extra information in (1) constrains which pairs are arithmetically possible before exact suppliers have been fixed.
* The argument is a common restriction of all rows to one ordered cut. Keeping only a largest supplier loses the charge when both sources are moderately large. Keeping only the total incoming count loses the congruence. Strict descent on the selected large edges terminates, with depth at most $\log_{3/2}(D/7)$ for nonempty sets. The loss estimate also handles branching. The proof uses one scalar per source on a given cut, computable by scanning the valuation entries. Testing all distinct thresholds naively takes at most $O(a^3)$ arithmetic operations given the matrix. Bit lengths still depend on the primes. Regrouping disjoint intervals changes no count. Deficits from nested cuts are never multiplied together.
* [FM43](Exponential-port-cut-2026-12-23-FM43.md) bounded the number of primes. Its checker actually enumerated 11 odd primes below 40, hence 2,047 nonempty subsets. This corrects the stated sample size of twelve. The new checker covers all 4,095 nonempty subsets through 41. [FM44](Cyclotomic-fanout-barrier-2026-12-23-FM44.md) allows unbounded fan-out below a threshold. The present bound charges the full source height above the threshold and uses the exact 3-adic count below it. See also [collective overlap, §2](../06-Overlap/Odd-perfect-collective-overlap.md) and the related root argument for restricted edges in [overlap paths](../06-Overlap/Odd-perfect-overlap-paths.md).
* **Open.** To obtain a fixed power bound by this route one needs more than the ordered tail $q_i\le9D/i$. A concrete sufficient target is $\sum_{q\in S}\log q\le C\log D_A$ for these prime sets. Even that would only force a power-sized outside part. It would still be necessary to control how the Euler and higher-exponent rows return the required factors. No hypothesis on proof complexity is used.

Run `python3 -B verify_FM45_20261223.py` with Python 3.9 or later, standard library only, assertions enabled. Compare stdout to the adjacent log. The finite checks supplement the proofs. No formal verification or novelty claim is made.
