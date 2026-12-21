# How close to 2 can the small part get?

Research · 21 December 2026

## 1. A restriction on both sides of the cut

Let $B=10^7$ and $I(x)=\sigma(x)/x=U(x)/D(x)$ in lowest terms. Consider odd $s$ supported on primes through $B$, with $4\nmid\sigma(s)$. Impose the following saturation condition, including at absent primes.

$$v_r(\sigma(s))\le v_r(s)\qquad(3\le r\le B,\ r\text{ prime}).$$

Call $p^a\parallel s$ a source if $\sigma(p^a)$ has a prime factor above $B$. Count these components by $E$, even if they send to the same prime. There can be at most one component of odd exponent, and in that case both base and exponent are 1 modulo 4. Indeed an odd exponent gives an even sum, and pairing consecutive terms shows when it is divisible by 4. Call the union of the sources and this possible odd-exponent component the terminals. Write $T$ for their number, so $E\le T\le E+1$.

**Computer-assisted result for review.** For deficient $s$ satisfying these hypotheses, each row gives a strict bound $I(s)<R$. The bounds are suprema on the stated classes. The last column applies only to a putative odd perfect $N=sL$, where $s$ is the entire small part. It gives a lower bound on the number of distinct primes in $L$.

| Condition | Exact $R$ | Approximate $R$ | Minimum required by the ratio test |
|---|---:|---:|---:|
| $T\le1$ | $1331/810$ | 1.643210 | 17,177,327 |
| $E\le1$ | $10374841/5259870$ | 1.972452 | 155,491 |
| $T\le2$ | $1419412514881/714065625000$ | 1.987790 | 64,364 |
| $E\le2$ | $2562362835925369/1281253225330260$ | 1.999888 | 561 |
| $T\le3$ | $606523/303264$ | 1.999984 | 83 |

This uses the [earlier smooth catalogue](Joint-weights-2026-12-21.md) and the finite calculations below. No conjectural input is used. The finite claims depend on catalogue completeness and correct implementation. I checked the saved input hash and did not regenerate the underlying catalogue on this run. The lower examples and arithmetic reductions admit direct proofs. No formal verification, priority claim or proof of nonexistence is intended.

## 2. Consequences for large-prime cancellation

Write $Z$ for the full part of $\sigma(s)$ supported above $B$ and $\delta=v_2(\sigma(s))$. Saturation gives

$$U(s)=2^\delta Z,\qquad D(s)>2^{\delta-1}Z\ge 2^{\delta-1}B^E$$

for deficient $s$. For instance, in this class $D(s)\le5\cdot10^{20}$ forces the fourth bound in the table. This class excludes a general deficient integer with leftover small odd numerator factors.

For an odd perfect $N=sL$, multiplicativity implies saturation and $Z\mid L$. Section 4 rules out $E=0$ for nonunit saturated $s$ even without deficiency. Thus $L>1$, since $L=1$ would imply $Z=1$ and $N=1$. Now $I(s)=2/I(L)<2$. In fact

$$\sigma(L)=2^{1-\delta}D(s)(L/Z),\qquad D(L)=Z.$$

The second identity follows since $Z$ is odd and coprime to $D(s)$. Thus $D(s)$ is precisely the product, with multiplicity, of the small odd prime factors of $\sigma(L)$. The two denominators measure the two directions of cancellation across the cut.

* If $\omega(L)\le560$, then $E\ge3$, $D(L)>10^{21}$ and $D(s)>5\cdot10^{20}$. At least three small odd prime occurrences must return. Repeated factors count here.
* If $\omega(L)\le82$, then $T\ge4$. For $\delta=1$ we have $E\ge3$ and $D(s)>B^3$. For $\delta=0$ we have $E\ge4$ and $D(s)>B^4/2$. Either way at least four small odd prime occurrences return. Also $\Omega(L)\ge4$, since for $\delta=1$ all exponents in $L$ are even and $\Omega(L)\ge E\ge3$. In particular a single large prime would need exponent at least 4, or at least 5 if special.
* With at most one source, even allowing an extra smooth odd-exponent component, at least 155,491 distinct large primes would be needed. A single large **recipient** could have several sources. The bound 155,491 cannot be applied on recipient count alone.

These are lower bounds on necessary cancellation. They leave open how such a return could be ruled out. In particular, the inequalities do not prove $m\le10^{16}\operatorname{rad}(m)D(m)^3$. For a direct connection put $H(s)=s/\operatorname{rad}(s)$. We have $s\le B H(s)^2$ by the exponent pattern. The proposed cubic inequality applied just to $s$ would give $s\le10^{39}D(s)^6$. When $\omega(L)\le560$, $D(s)\le Z I(L)<2Z$ by the displayed identity and $I(L)\le(1+1/B)^{560}<2$. It would suffice in this branch to prove $s\le10^{39}D(s)^6$ only for saturated $s$ with at least three sources to obtain $s<64\cdot10^{39}Z^6$. This is a conditional size improvement, still insufficient for a contradiction.

## 3. Approaching each bound from below

For each row take $s=M\prod_{p\in P} p^{d-1}$ with $d>B$ any prime.

| Row | $M$ | $P$ |
|---|---|---|
| T1 | $3^4$ | 11 |
| E1 | $3^4\,11^4\,5$ | 3221 |
| T2 | $3^2\,5^6\,13^2$ | 61, 19531 |
| E2 | $3^6\,7^2\,19^2\,1093^2\,13$ | 127, 398581 |
| T3 | $3^2\,13^2$ | 61, 5, 163 |

In each row $4\nmid\sigma(M)$ and $\sigma(M)\mid 2M\prod_{p\in P}p^2$, as checked by [exact arithmetic](tail_bounds_20261221.py). No prime $r\le B$ can divide $1+p+\dots+p^{d-1}$. If $p\equiv1\pmod r$ this would require $r=d$, and otherwise $p$ would have order $d$ modulo $r$. Hence exactly the growing components are sources. Saturation holds, and $I(s)$ approaches $I(M)\prod_{p\in P}p/(p-1)=R<2$ from below. This proves sharpness once the upper bounds are accepted. It gives no perfect completions.

## 4. Computing all candidate supports

The input factors file lists the small bases and eligible exponents $a\ge2$ with $B$-smooth $\sigma(p^a)$, followed by its factors. We need all eligible even rows and all odd rows with $p\equiv a\equiv1\pmod4$. The exponent-one rows are supplied directly. There are 263,068 input rows, including 225,507 even rows. The [fixed-point checker](terminal_sets_20261221.cpp) uses only the latter.

For an allowed terminal set $A$ of at most three bases, start with all odd primes through $B$. Keep a base at the next round if in $A$ or if some even smooth row at that base has all its prime factors present in the current round. For the actual terminal set, every support base survives by induction from saturation. This necessary test deliberately ignores incoming multiplicities.

Compute all $A$ together. Represent the survival predicate for each $p$ by its inclusion-minimal sets, starting with the family containing just the empty set. At the next round include $\{p\}$ and, for each row, all unions of one set from each target family. Drop unions larger than three and minimize by inclusion. This represents precisely the disjunction of allowed terminal membership and the row tests. A discarded oversized union cannot shrink when more targets are included. The process stabilizes at round 19 with 1,063,351 terms. There are no empty generators. Omitting each base's own singleton leaves 398,773 incidences on 70 singleton, 9,795 pair and 382,082 triple keys. A [pair-only implementation](pair_closure_20261221.cpp) matches the projection exactly.

**Zero sources.** Without an odd exponent the empty terminal set cannot support a nonunit. With just the odd-exponent terminal $q$, every odd prime factor of $(q+1)/2$ must occur on the list supported by the singleton $\{q\}$, since $q+1$ divides its divisor sum. Here $(q+1)/2$ is odd and strictly between 1 and $q$. Only 36 of the 70 singleton keys are 1 modulo 4. The [audit](audit_terminals_20261221.py) finds a missing factor for each. This argument does not assume deficiency.

**Enumerating the unions.** For each actual nonterminal select one listed generator contained in $A$. Its own singleton is unavailable. The union $K$ of these selections is a subset of $A$, possibly empty. All unions of size at most three arise from the empty set, a listed key, two or three singletons, a pair and singleton, or two pairs with a common element. Indeed a triple already fills all slots, and two different pairs would have to meet. This gives 1,740,431 distinct candidates for $K$, independently counted in Python. For each, the possible nonterminals are bases outside $K$ with a listed generator contained in $K$. Terminals outside $K$ are still allowed.

## 5. Upper bounds and infinite exponent ranges

The [GMP checker](abundance_gap_20261221.cpp) searches for $R\le I(s)<2$. In a T row set the terminal limit to the stated number. In an E row set it one higher. On using all slots in an E row there must be an odd-exponent terminal whose entire output is smooth. In that case the search requires an eligible smooth odd row with all odd targets in the support. When $K$ already occupies every slot, it first tests whether some possible special base can support the odd factors of $q+1$ anywhere in the candidate support.

For each $K$, mark its members as terminals. Visit possible ordinary bases in increasing order, skipping them or choosing any even smooth row. Require each resulting target to occur. Targets outside the ordinary list or already passed without selection must use terminal slots unless already terminals. At the end add all still-required targets as terminals, then allow any subset of remaining free terminals within budget, in increasing order. A skipped ordinary base can become a terminal. This includes the actual assignment. Extra assignments can only weaken the exclusion.

Use exact rational arithmetic. For pending ordinary bases use the upper bound $p/(p-1)$ and lower bound 1. For known terminals use $1+1/p$ through $p/(p-1)$. Unknown free terminals contribute at most $3/2$ apiece, or at most $u/(u-1)$ once their bases are at least $u$. Prune if the lower bound reaches 2 or the upper bound falls below the threshold. Try no odd exponent or one allowed special base, subject to the full-slot rule. Enumerate even exponents from 2 by twos and special exponents from 1 by fours unless a finite smooth odd row is required. Starting with the first $p^a>10^{15}$, group the remaining allowed exponents in $[I(p^a),p/(p-1))$. The upper endpoint is strict, so a tie at $R$ with a grouped exponent cannot qualify.

At a remaining leaf multiply the exact divisor sums of all fixed components and $p+1$ for any grouped odd exponent. This product divides the actual divisor sum. Cancel up to the fixed input valuations, allow arbitrarily many copies at grouped bases, and strip at most one 2. Any excess at a fixed base, repeated 2, residual value between 2 and $B$, or residual factor among primes through 10,000 witnesses failure. This partial test is sufficient because the count of unresolved leaves is zero.

**Why the free-base cutoff is safe.** First run the two-terminal search without a free cutoff at threshold $3999/2000$, ignoring all final valuation conditions and all terminal outputs. Ordinary rows must still have all targets present. No eligible deficient interval survives. In a three-slot search, a free terminal above 25,000 can be removed. No chosen ordinary row needs that terminal, since such targets were forced before free selection. The remaining number is deficient with at most two terminals in this relaxed sense. Thus the original ratio is below $(3999/2000)(25001/25000)$, smaller than both three-slot thresholds. Forced terminals have no such cutoff.

The [log](terminal_checks_20261221.log) also records a rerun with the grouping boundary moved to $10^{20}$, the free cutoff raised to 50,000 and the core order reversed before each successive test. All five exclusions persist. These checks share code and data.

## 6. Converting the gaps into counts

For a putative completion $I(L)>2/R$. For $w$ distinct primes above $B$ the largest possible limiting product uses the first $w$ such primes, since $p/(p-1)$ decreases. The [count checker](tail_bounds_20261221.py) sieves consecutive primes and compares the sums of $-\log(1-1/p)$ with $-\log(1-z)$ for $z=1-R/2$. At scale $10^{22}$ it rounds down the first two terms separately, allowing two units for rounding plus the upward-rounded remainder bound $1/(3p^2(p-1))$. The target uses 60 terms and remainder at most $z^{61}/(61(1-z))$. For each crossing the previous upper bound is below the target interval and the new lower bound is above it. The minimum counts are for this ratio test only.

## 7. Reproduction and open checks

Start with the [prior bundle](ChatGPT-Joint-weights-2026-12-21.json) and regenerate factors following [section 6 of the prior report](Joint-weights-2026-12-21.md). Check its digest against the log. Extract this [new bundle](ChatGPT-Terminal-gaps-2026-12-21.json) by encoding each files entry's utf8 field as UTF-8 and checking its sha256 digest. Use 64-bit Linux, GNU C++17, OpenMP, GMP C++ and Python 3. Keep assertions enabled.

~~~sh
set -e
export OMP_NUM_THREADS=7
g++ -O3 -std=c++17 -ftrapv -fopenmp terminal_sets_20261221.cpp -o triple
./triple <factors >triples 2>tlog
g++ -O3 -std=c++17 -ftrapv pair_closure_20261221.cpp -o pair
./pair <factors >pairs
sha256sum factors triples pairs
python3 audit_terminals_20261221.py
g++ -O3 -std=c++17 -ftrapv abundance_gap_20261221.cpp -lgmpxx -lgmp -o gap
./gap
python3 tail_bounds_20261221.py
sed 's/pw(10,15)/pw(10,20)/;s/p>25000/p>50000/;s/for(auto t:cores)core(t);/reverse(cores.begin(),cores.end());for(auto t:cores)core(t);/' abundance_gap_20261221.cpp > longer.cpp
g++ -O3 -std=c++17 -ftrapv longer.cpp -lgmpxx -lgmp -o longer
./longer
~~~

Highest-value review points are catalogue completeness, coverage of terminal unions and the removal of a free terminal in the auxiliary argument. A next question is whether a common large recipient can meet several source requirements while its own divisor sum returns the required small valuations. In the one-recipient case $L=Q^a$, the exact conditions simplify to $Z=Q^a$ and $\sigma(Q^a)=2^{1-\delta}D(s)$ because $Q\nmid\sigma(Q^a)$. Even the first possible exponents 4 and 5 need a separate argument. The general cubic bound, odd perfection and the reverse Ore implication remain open here.
