# How much of a divisor sum must escape above ten million?

Research · 21 December 2026

## 1. Local result

Put $B=10^7$. Let $p\le B$ be an odd prime, $a\ge1$, $k=a+1$ with $4\nmid k$, and $z$ the product of the prime powers in $\sigma(p^a)$ on primes greater than $B$. The proposed computer-assisted result is
$$z=1\quad\text{or}\quad p^a\le z^{100}.$$
There is no upper bound on $a$. In particular this changes the exponent $10^7$ in section 5 of [Boundary mass](Boundary-mass-2026-12-21.md) to 100 on the domain needed here. This estimate on the **size** of the large part is different from merely finding a prime above $B$. No unproved number-theoretic conjecture is assumed. The finite checks require independent review. No Lean verification or priority claim.

Write $z_d$ for the part of $\Phi_d(p)$ supported above $B$. The identity
$$z=\prod_{d\mid k,\ d>1}z_d$$
holds with multiplicity. We will add lower bounds for different divisors of the length rather than requiring the last index by itself to do all the work.

## 2. Bounds at one index

For $d>2$, the part of $\Phi_d(p)$ contributed by primes which do not have order $d$ for the base $p$ divides $d$. Indeed, for odd $r\ne p$ and $e=\operatorname{ord}_r(p)$, the valuation of $p^n-1$ is zero unless $e\mid n$, then equals $v_r(p^e-1)+v_r(n/e)$. This follows by expanding the power one prime factor at a time. Comparing divisor products shows that beyond index $e$ the only contributions occur at $er^j$ for $j\ge1$, each with valuation one. For 2 the contributions beyond index 2 occur at powers of two with valuation one by repeated squaring. The base prime never divides the output.

We have $\Phi_d(p)\ge p^{\varphi(d)-1}$. In the Möbius product after removing $p^{\varphi(d)}$, discard denominator factors and bound the remaining product below by $1-\sum_{j\ge1}p^{-j}\ge1/2$. Let $b(x)$ denote binary length. Since $p\ge3>2^{3/2}$, the loss for the nonprimitive part is at most $\lceil 2b(d)/3\rceil$ powers of $p$.

If the product of primitive prime powers through $B$ is at most $p^{w_d}$, we may therefore credit
$$c_d=\max(0,\varphi(d)-1-\lceil 2b(d)/3\rceil-w_d),\qquad z_d\ge p^{c_d}.$$
An unexamined index can always be credited zero. We give no credit to 2.

## 3. All finite lengths through B

All divisors of interest satisfy $4\nmid d$. We compute credits as follows.

* **Direct enumeration, $3\le d\le6000$.** For every prime $r\le B$ congruent to 1 modulo $d$, find a generator $g$ of order $d$ by exponentiation and test $g^d=1$, $g^{d/l}\ne1$ for all prime $l\mid d$. Enumerate $g^j$ for $1\le j<d$ coprime to $d$, then every odd prime base $p\le B$ in that class modulo $r$. Compute $e=v_r(p^d-1)$ by successively testing powers of $r$ until the first failure. For each base sum $e b(r)$ over hits. The maximum over bases of the ceiling of this sum divided by $b(p)-1$ gives $w_d$. This uses $p\ge2^{b(p)-1}$. See [order cost](order_cost_20261221.cpp).
* **No candidates.** If no prime $r\le B$ satisfies $d\mid r-1$, take $w_d=0$.
* **Selected larger orders.** Write $C_d=\sum_{r\le B,\ d\mid r-1}b(r)$ over primes. The [lift checker](lift_orders_20261221.cpp) verifies at most one triple $(d,r,p)$ per selected $d$ has valuation at least three, and that no such triple has valuation four or higher. Consequently the primitive part through $B$ is below $2^{2C_d+24}$, so $w_d=\lceil4C_d/3\rceil+16$ suffices. This allows one full extra copy even when no cube was found.
* **Selection.** Process orders in increasing order. Above 6000 with candidates, select those giving positive credit by the preceding formula if either $d\le80000$ or the credits already available from proper divisors total less than $(d-1)/100$. Otherwise credit zero. This choice saves work. Soundness depends only on the final coverage test, which includes every admissible length.

For the lift check use $g^r\bmod r^2$ from a generator of order $d$ modulo $r$. It still has order $d$ by reduction and binomial expansion. Its powers list all the roots since each root modulo $r$ lifts uniquely by the invertible derivative. Here $r^2>B$, so a lifted residue can contain at most one base. Every candidate square hit is checked by modular exponentiation, followed by cube and if necessary fourth-power tests. In the fast multiplication step with $R=2^{64}$ and $m=r^2$, the precomputed multiplier is $gR\bmod m$ for the lifted generator $g$. For product $t$ subtract $hm$ with $h=t m^{-1}\bmod R$. The low words agree and the high-word difference lies in $(-m,m)$. An unsigned wrap is corrected by adding $m$. Six Newton steps from 1 suffice for the inverse of the odd modulus since each doubles the number of correct bits.

The [selector](select_20261221.cpp) adds each credit to its multiples. The [second coverage checker](independent_index_20261221.cpp) instead enumerates divisors of $r-1$, derives totients by prime factor recursion, and accumulates divisor sums one prime at a time. It reads the same two enumeration tables, so it does not independently establish the root searches. For each eligible $2\le k\le B$, either
$$100\sum_{d\mid k} c_d\ge k-1$$
or $k\le101$. In the latter case $z>1$ implies $z>B\ge p$, which suffices. Failure of the credit test alone is never a counterexample.

## 4. All larger lengths

For $d>B$ every prime through $B$ is nonprimitive, and $\varphi(d)\ge\sqrt{d/2}$ by the prime-power product. Thus $1+\log_p d\le\varphi(d)/2$ by checking at $B$ and the growth of $\sqrt x/(1+\log_2 x)$. Hence $z_d\ge p^{\varphi(d)/2}$.

For $k>B$, take the smallest divisor $t>B$ of $k$. It is prime or is a product of two proper divisors each at most $B$. In either case $\varphi(t)/t\ge1/48$, since $B^2<2^{47}$ and the $i$th distinct prime is at least $i+1$. By multiplying local sums of totients over prime powers,
$$\sum_{t\mid d\mid k}\varphi(d)\ge k\varphi(t)/t.$$
Indeed at $r^b\parallel k$ with $r^j\parallel t$, $j>0$, the local sum is $r^b-r^{j-1}$, and otherwise $r^b$. This proves $z\ge p^{k/96}$ and completes the argument.

## 5. Consequences for overlap and perfection

Write $I(m)=\sigma(m)/m=U/D$ in lowest terms, $H(m)=m/\operatorname{rad}(m)$. Suppose $m$ is odd, $I(m)\le2$, $4\nmid\sigma(m)$. Then no length is divisible by four. Factor $m=sPL$ into full components with

* $s$ on bases through $B$ with no output above $B$,
* $P$ on bases through $B$ with some output above $B$,
* $L$ on larger bases.

Let $Z$ be the part of $\sigma(P)$ above $B$. Multiplication of the local result gives $P\le Z^{100}$. Let $G_L=\gcd(L,\sigma(m))$, $Y=\gcd(P,\sigma(s))$, and $E$ be the odd part of $U(s)$ divided by $Y$. Here $U(s)$ is the reduced numerator of $I(s)$. By comparing valuations, $E$ is a smooth odd divisor of $U$ and $Z/\gcd(Z,L)$ is a divisor of $U$ supported above $B$. Thus $EZ\le U G_L$.

For clarity, the separate computer-assisted dependency from [Boundary mass, sections 3 and 6](Boundary-mass-2026-12-21.md) is
$$H(s)\le10^{99}(EY)^7,\qquad s\le10^{204}(EY)^{14}.$$
Its weight certificates were not rerun here. Since $Y\le P$ and $L/G_L\mid D$, we obtain
$$H(m)\le10^{99} E^7 P^8 H(L)\le10^{99}(U G_L)^{800} L/\operatorname{rad}(L).$$

**Deficient case.** Set $X=D G_L$. For $m>1$ deficient, $D\ge2$ because $1<I(m)<2$. If $P>1$ then $2X\ge EZ>B$ and $10^{83}2^{800}<(B/2)^{49}$. If $P=1$ use the first bound directly with $E\le2X$ and $10^{83}2^7<2^{842}$. Since $L\le X$ this gives in both cases, and trivially for 1,
$$m\le10^{16}\operatorname{rad}(m)(D G_L)^{850}.$$
Thus when no shared prime exceeds $B$ this gives exponent 850 on $D$ with the requested constant. This is still much weaker than exponent three. More generally $D G_L$ is the full large-base part times only the small-base part of the denominator.

**Odd perfect case.** If $m=N$ is perfect, $E=1$ and $Z\mid L$. Consequently
$$N\le10^{204}P^{15}L\le10^{204} Z^{1500}L\le10^{204}L^{1501}.$$
The prior exponent of $L$ was 150,000,001. The gain is in a necessary inequality, not a count of eliminated candidates. In particular this does not preclude a small number of very large components.

## 6. Independent response on simultaneous 3 and 5 supply

The [09:47 Gemini note](../11-Results/0947.md) asks about combining supply conditions and interruptions. I treated its Pomerance-related Lean files as reported staged work and did not check the builds. The following separate result uses the earlier hash-matched smooth table from [Boundary mass](Boundary-mass-2026-12-21.md) and the new [supply checker](combined_supply_20261221.py).

Suppose $N$ is odd perfect with $3\mid N$ and $5^6\mid N$. For a nonspecial component $p^a$ the length is odd. Sending to 3 requires $p\equiv1\bmod3$ and $3\mid a+1$, since the order modulo 3 must divide the odd length, and then the sum equals the length modulo 3. The identical test works at 5 since 4 is a power of two. Thus a nonspecial simultaneous supplier has $p\equiv1\bmod15$ and $15\mid a+1$. Among small bases with smooth output the only candidate is $1321^{14}$, with output
$$3\cdot5\cdot31\cdot37\cdot211\cdot1021\cdot4651\cdot6091\cdot6691\cdot15733\cdot474241\cdot1087741\cdot8648551.$$

The exponent of 3 is positive even by the parity of $\sigma(N)$ and $3\equiv3\bmod4$. Exponent 4 forces 11, giving $I(3^4)I(5^6)I(11)>2$. Exponent 2 forces 13. In the latter case include 13 and in the remaining case use at least $3^6$. Multiplying the corresponding bounds at 3 and 5 and $1+1/r$ for the other distinct forced primes including 1321 gives respectively more than 2.075 and 2.0009 by exact fractions. This eliminates the only candidate. **Every nonspecial simultaneous supplier is therefore in $P$ or $L$.** Counting with multiplicity, at most $\Omega(L)+\omega(L)$ such bases occur because each base of $P$ contributes at least one factor to $Z\mid L$.

For the interruption question take nonspecial $p\le B$ with smooth output sending to 5 and receiving at least one arrow $x\to p$ from a distinct odd prime $x\le B$ in $N$ with $3\mid v_x(N)+1$ and $p\mid x^2+x+1$. Then $p\ne3$ since 3 cannot send to 5 at odd length. Hence $p\equiv1\bmod3$. By the preceding result it cannot send to 3, so it interrupts such chains. The table permits only exponent four, with 871 possible bases before abundance restrictions.

For each such $p$ enumerate both nontrivial cube-root classes modulo $p$ and all odd prime sources through $B$ in those classes. The 108,052 candidate arrows are an overestimate. Each source forces itself and all prime factors of its quadratic sum. Retain the factors below 100 in addition to the full support of $\sigma(p^4)$, the sink and the required bases already identified. Count each forced base just once. Test individual sources and pairs by rational abundancy lower bounds and by adding their valuations at $p$ against its capacity four. A lower bound equal to 2 is also impossible because the contribution $1+1/p$ is strict at this fourth power. A sink with no feasible pair gets at most one arrow. Otherwise cap the number at the smaller of four and the number of individually feasible sources.

| Exponent at 3 | Possible sink bases after initial filter | At most this many can receive two or more distinct sources | Total incoming arrows at most |
|---|---:|---:|---:|
| 2 | 324 | 103 | 416 |
| at least 6 | 460 | 141 | 570 |

These are upper bounds for this class, with no claim of attainability. Without the smooth-output restriction, still requiring a nonspecial supplier of 5 through $B$, the number receiving multiple sources increases by at most $\Omega(L)$. No bound on the number of paths arriving through one predecessor follows. Sinks that do not supply 5 remain an important gap.

## 7. Reproduction and checks

Use GNU C++17 with GMP, OpenMP and assertions enabled on a 64-bit system. The local theorem is independent of all previous data. The optional supply script uses Python 3 with SymPy and the earlier generated factors file. For that file follow [Boundary mass, section 7](Boundary-mass-2026-12-21.md). See the [log](index_checks_20261221.log) and [bundle](ChatGPT-Large-output-2026-12-21.json).

~~~sh
export OMP_NUM_THREADS=8
for name in order_cost lift_orders select independent_index
do
  g++ -O3 -std=c++17 -ftrapv -fopenmp "${name}_20261221.cpp" -lgmpxx -lgmp -o "$name"
done
seq 3 6000 | awk '$1%4' | ./order_cost >allcost
./select 100 <allcost >m100
./lift_orders <m100 >finalreport
./select 100 finalreport <allcost
./independent_index
sha256sum allcost m100 finalreport
python3 combined_supply_20261221.py
~~~

The direct search ran in two batches split after 150 and concatenated in ascending order. All 4,498 direct orders and 242,280 selected orders were used. The lifted search checked 464,394,708,996 nonidentity powers including those rejected for lower order. Among the selected orders exactly two primitive cube hits occurred, both of valuation three. In $(d,r,p)$ order these are $(30323,60647,6392117)$ and $(63310,63311,5949049)$. Both were rechecked using Python modular powers and SymPy primality and order. Rebuilding both searches with -DBACKWARD reproduced 38 direct rows (every 127th row plus orders 3, 5 and 210) and 483 lifted rows (every 503rd plus both cube rows). These are samples. The full search was not independently replicated. The second coverage check found 1,919 lengths above 101 where the assigned credits alone do not suffice for 99. This does not establish that 100 is optimal.

The next target is to replace the separate worst losses at different orders by simultaneous losses at a common base. It is also necessary to constrain the amount sent back into the small bases by $L$. Neither the general cubic estimate, a converse to Ore's implication nor odd perfect nonexistence follows.

