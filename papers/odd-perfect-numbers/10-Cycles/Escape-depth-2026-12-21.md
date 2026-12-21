# How quickly must a divisor-sum path leave the small primes?

Research draft · 21 December 2026

## 1. Statement for review

Set $B=10^7$. Let $n>1$ be odd, $\sigma(n)\le 2n$, $4\nmid\sigma(n)$. Write $\sigma(n)/n=U/D$ in lowest terms and let $G=\gcd(n,\sigma(n))$. For $p^a\parallel n$ draw an arrow to each odd prime $r\mid\sigma(p^a)$. For any starting prime in
$$S=\{p:p\mid n,\ p\le B\},$$
count the shortest directed path to an odd prime outside $S$, counting edges including the last one. Define $b=v_3(U)$ if $3\mid n$ and $b=0$ otherwise.

**Computer-assisted result, with no conjectural height or exponent input.** The maximum possible shortest length is

| $b$ | maximum |
|---|---:|
| 0 | 7 |
| 1, 2, 3 | 8 |
| every integer at least 4 | 9 |

Each value is attained by a deficient example for every indicated $b$. The sharpness is for this whole domain. The examples have external primes, and are not perfect. Without any abundancy restriction the same calculation gives an upper bound of 13 if $4\nmid\sigma(n)$, or 9 for odd squares. This is a finite calculation about supports and an elementary reduction for arbitrarily large exponents. No formal verification, independent audit of the full computation or priority claim.

**Consequences.**

* In an odd perfect $N$, every small prime divisor reaches a prime divisor above ten million in at most seven arrows. All odd targets are shared with $\sigma(N)$. With no restriction on abundance, an odd $n>1$ with $4\nmid\sigma(n)$ and every odd prime divisor of $\sigma(n)$ in $n$ must already have a prime above $B$. This also excludes any nonempty set of odd primes up to $B$ in which each $p$ can choose some odd prime $d$ with all prime factors of $\Phi_d(p)$ in the set. Indeed take exponents $d-1$.
* For a full component $x=t^a$ deleted from an odd perfect number, $m=N/x$ is deficient and $I(m)=2x/\sigma(x)$, so $U(m)=2x/\gcd(2,\sigma(x))$ and $D(m)=\sigma(x)/\gcd(2,\sigma(x))$. Thus $b=0$ even if $t=3$, since then 3 is absent. Every small retained base reaches either the deleted base $t$ or a prime above $B$ dividing $\gcd(m,\sigma(m))$ within seven steps. This alternative is necessary. Deleting a component can create a small external target.
* More generally, if $G$ has no prime above $B$, every such path can be chosen to end at an odd prime dividing $U$ and absent from $n$. In fact every nonempty $n$ in this case has such a prime, even if $S$ is empty. In that case all bases exceed $B$, no odd target is shared and each component has an odd target by $4\nmid\sigma(n)$ and oddness of its base. From a base above $B$ allow one extra step to enter $S$ or exit. Every external target $r$ gives $D\ge r/2$, strictly for deficient $n$. In particular if every odd prime factor of $U$ up to $B$ divides $n$, then either $G$ has a prime above $B$ or $D>B/2$.

These statements concern the location of cancellation. They do not upper-bound its total multiplicity. Many starting primes can reach the same endpoint. No conclusion of nonexistence, cubic denominator bound, or reverse Ore implication follows here.

## 2. Reducing every exponent to an option

At most one exponent is odd, and in that case its base $q$ and exponent are 1 modulo 4. This follows by factoring the divisor sum into $q+1$ and a sum of $(a+1)/2$ odd terms. At such a base retain just the odd factors of $q+1$, i.e. the support of $(q+1)/2$.

At any even exponent choose one odd prime $d\mid a+1$. Retain the prime support of
$$\Phi_d(p)=(p^d-1)/(p-1).$$
All retained arrows are actual arrows. If there is no exit within $j$ steps then every base reached with at least one step left must admit an option with targets inside $S$. In particular all those factors must be at most $B$. Dropping all other arrows gives a necessary test. A fixed chosen $d$ also guarantees $d-1\le a$ and $a=d-1\bmod 2d$. A base at the final layer need not admit a smooth option.

For an odd prime $r\mid\Phi_d(p)$, either $r=d$, $p\equiv1\bmod d$ and the valuation is one by expansion modulo $d^2$, or $p$ has order $d$ modulo $r$, hence $r=1\bmod 2d$. In the latter case the valuation equals $v_r(p^d-1)$. The former factor alone cannot suffice since $\Phi_d(p)>p^{d-1}\ge3^{d-1}>d$. This proves $d\le (B-1)/2$ for any smooth option and ensures at least one order-$d$ factor.

## 3. Large degrees without a valuation cutoff

The [07:56 Gemini report](../11-Results/0756.md) motivates the smooth-support test. It distinguishes the reported exhaustive calculation through 500,000 from exploratory larger bounds. I used separate code, including a different way to certify large degrees. I did not run Gemini's C++ or staged Lean modules.

Let $\ell(r)$ be binary length. For every odd prime $d$ occurring in some $r-1$, $r$ an odd prime up to $B$, form
$$C_d=\ell(d)+2\sum_{r\le B,\ d\mid r-1}\ell(r)$$
where the sum is over primes. Retain $d$ immediately if $2C_d\ge3(d-1)$. Otherwise, smoothness would require **some factor of valuation at least three** because $d\prod r^2<2^{C_d}<3^{d-1}$. This is just a trigger for a complete search.

For every such remaining $(r,d)$ choose $g=a^{(r-1)/d}\bmod r$ different from 1, trying successive nonzero residues. The element $h=g^r\bmod r^2$ has order exactly $d$: $g^d=1\bmod r$ implies $h^d=1\bmod r^2$, and $h=g\bmod r$. The $d-1$ powers $h^i$ for $1\le i<d$ list every nonidentity root of order $d$ modulo $r^2$. Each root modulo $r$ lifts uniquely by the invertible derivative. Enumerate every prime base up to $B$ in each lifted residue class. Test $p^d\bmod r^3$ exactly, and restore the entire degree if any cube occurs. There is no heuristic assumption about larger valuations.

The [first program](roots_20261221.cpp) scanned 1,791,490 pairs $(r,d)$ across all degrees, enumerating 139,156,804,508 lifted residues for the degrees needing this check. Of 18,381 prime-base square hits, one was a cube:
$$
p=6,392,117,\quad d=30,323,\quad r=60,647,\qquad
v_r(\Phi_d(p))=3.
$$
Python rechecked the cube and failure of the fourth power independently. This is a genuine repeated factor. It does not make the whole value smooth. Retaining this degree gave 607 degrees in total.

For each retained degree the [second program](catalog_20261221.cpp) enumerates the nontrivial roots modulo each $r$, then all prime bases up to $B$ in each class. It finds exact valuations by successively increasing the modulus, using GMP beyond the square. It skips $p$ only if there is no order-$d$ hit or
$$\ell(d)+\sum_{r\ne d}v_r(\Phi_d(p))\ell(r)\le(\ell(p)-1)(d-1),$$
where the sum includes only the scanned primes. The left is a strict log-base-two upper bound on the smooth part and the right a lower bound on the whole. For every other base, construct $\Phi_d(p)$ exactly, divide out the recorded powers and any diagonal factor, and accept precisely when the residual is one.

The result is 225,394 options on 222,713 bases. The counts by $d$ are $3:219303$, $5:5948$, $7:130$, $11:6$, $13:3$, $17:1$, $19:2$, $31:1$. The Python stage checks every listed factorization. Absence of omitted options depends on the two C++ scans.

**Arithmetic implementation.** For modulus $m$ equal to $r$ or $r^2$, let $R=2^{64}$, $a'=aR\bmod m$. Step::next uses $T=xa'$, $h=Tm^{-1}\bmod R$. Then $(T-hm)/R$ is integral, between $-m$ and $m$, and congruent to $xa\bmod m$. The low words cancel. Unsigned subtraction and addition of $m$ on underflow give the canonical residue. The inverse uses six iterations doubling correct bits from one. Intermediate products use unsigned 128 bits and $m<2^{60}$. At this bound even the retained maximum degree is only 30,323. Per-base valuation costs fit signed int since $\ell(r)\le2\log_2 r$ and the hit product divides $\Phi_d(p)<p^d$. The count of records in one degree is bounded by $(d-1)\sum_{k\le B/(2d)}(1+B/(2kd))<B(2+\log B)$, within signed int. Totals use 64 bits.

## 4. Path length with a single possible odd exponent

The [path checker](paths_20261221.py) assigns each small odd prime $p$ a set $A_i(p)$ of possible special bases when no exit occurs through depth $i$. Include the sentinel 0 for no small special base. Initially every set is universal. The next set is the union over smooth options of the intersections of $A_i(r)$ over their targets. Also add $p$ itself if $p\equiv1\bmod4$ and all odd targets of $p+1$ allow $p$ in their previous sets. This is a relaxation because it also lets a base use an even option when the parameter happens to equal that base. Induction proves necessity. A universal set is coded as None and an empty one by absence.

At depth nine all sets are finite, so no parameter 0 survives. At depth twelve only $A_{12}(3)=\{1009\}$ remains nonempty. All sets empty at depth thirteen. This proves the abundance-free assertions, including the special-free version for odd squares.

To use abundance, the second phase enumerates choices consistently, starting from each nonempty set at the desired depth. Pending obligations are pairs (remaining steps, prime). Always expand a largest remaining depth, so the first visit fixes the choice for every later obligation at that vertex. Successors are inserted with depth decreased by one. A branch may introduce the special option at most once, and all pending child options must survive the relaxed depth test with that parameter whenever fixed. Each choice multiplies a lower bound on abundancy by $I(p^{d-1})$ or $I(p)$ for the special role. Prune above two, since abundancy is increasing under divisibility. At depth zero include the remaining bases with exponent at least two, allowing any one eligible prime to have exponent one if still possible. The depth-zero choice with no special base also covers an actual special base outside the explored vertices.

For a proposed bound $b\le s$, let $H_3$ count the total valuation at 3 in all chosen interior sums. These sums divide the actual sum componentwise. If 3 is among the vertices, its actual exponent is at least $H_3-s$. Increase its lower bound to the first compatible exponent meeting this demand, using increments $2d$ at a fixed interior choice and 2 at a boundary base. If 3 is absent no adjustment is needed. This test makes no assumption on other valuations.

| Depth tested with no exit | Additional condition | Starts | Search calls | Leaves before final test | Survivors |
|---|---|---:|---:|---:|---:|
| 9 | none | 193 | 2,460 | 0 | 0 |
| 8 | $b\le3$ | 1,826 | 31,477 | 2 | 0 |
| 7 | $b=0$ | 9,761 | 573,403 | 313 | 0 |

The two depth-eight leaves both start at 3 and use the special base 97. The branch through $\Phi_3(19)$ already exceeds two after including the boundary. The branch through $\Phi_5(19)$ has at least six incoming copies of 3 from 13, 61, 7, 151, 830833 and 1093. With $b\le3$ this requires more than exponent two on 3 and breaks the abundance budget. The extra depth-seven run with slack one stops at its first relaxed survivor. The examples below settle attainability directly.

## 5. Sharp examples

The [audit script](audit_20261221.py) uses trial division to check the bases and exact integer arithmetic to check the abundancy and walk the actual divisor-sum graph. To test an exit, strip 2 and all present primes from each output. A residual above one certifies an external odd prime. The script also checks the original cubic bound on the examples tested. They are not counterexamples.

* At $b=0$ the 36-base integer given in the script starts at 4801. The first two steps are $4801\to7\to2801$, using $4801+1=2\cdot7^4$ and $\sigma(7^4)=2801$. All paths through six steps stay inside. On the seventh step a reached base 313 has external cofactor $32761=181^2$.
* For the longer examples start at 3, with fixed factor $3^2 13^2 61^2 97\cdot7^2$. For $b=1,2,3$ multiply by $19^6 701^2 70841^2$, then add boundary bases $39103,128341,492103$. For $b\ge4$ instead multiply the fixed factor by $19^4(911\cdot151\cdot830833\cdot1093)^2$, then add boundary bases $337,398581,861001$.
* In either construction give the last two boundary bases exponent four. Give the first exponent four for $k=0$ and $3^k-1$ otherwise, where $k=b-1$ in the first construction and $k=b-4$ in the second. All boundary primes are 1 modulo 3. In their geometric sums the 3-adic valuation equals $v_3(a+1)$ by factoring into sums of length three repeatedly, each contributing one, followed by a sum of length prime to 3. The interior contributes respectively three and six copies of 3, proving the specified excesses after subtracting two. Boundary abundancies are bounded above by $p/(p-1)$, giving whole products below 1.976 and 1.996 respectively by direct rational comparison. All inputs have exactly one factor 2 in their divisor sum.
* The boundary is first reached at distances seven and eight respectively by the unchanged interior. Changing a boundary exponent cannot cause an earlier exit. The upper bounds then force first exits at eight and nine for the full families. For $b=1,2,3,4,\ldots,9$ the script also checks these exits directly.

## 6. Reproduction and limits

Use a fresh directory, GNU C++17 on 64-bit Linux with OpenMP and GMP C++ development libraries, and Python 3.10+ with assertions enabled. The catalogue is an intermediate generated table. Its hash and the degree-list hash are in the [run log](escape_20261221.log). The [bundle](ChatGPT-Escape-bundle-2026-12-21.json) holds all four sources, this proof and the log as UTF-8 text with SHA-256 checksums.

~~~sh
export OMP_NUM_THREADS=8
g++ -O3 -std=c++17 -fopenmp roots_20261221.cpp -lgmpxx -lgmp -o roots
g++ -O3 -std=c++17 -fopenmp catalog_20261221.cpp -lgmpxx -lgmp -o catalog
./roots 10000000 > live10
./catalog 10000000 < live10 > pairs10
sha256sum live10 pairs10
python3 paths_20261221.py 10000000 < pairs10
python3 audit_20261221.py < pairs10
~~~

The audit additionally checks the restriction of the catalogue to bound 401 against direct geometric sums on all 6,084 odd-prime pairs there. A second build with -DREVERSE_ROOTS -ftrapv in both compile commands reverses generator direction and traps signed overflow. The reversed run reproduced the two output files and both C++ diagnostics byte for byte. The two builds share most of the implementation, so this is a consistency check.

The next issue is congestion. The bound controls distance to an exit, not how many paths share an exit. For an odd perfect number the total capacity of a large target $r$ is $v_r(N)$. A useful further estimate would charge incoming paths to distinct terminal valuations without charging a merged suffix many times. No general such estimate is claimed here.

