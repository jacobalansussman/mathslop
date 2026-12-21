# Six higher even exponents away from 3

Research • 21 December 2026 UTC

**Status.** Proposed unconditional computer-assisted proof. Both exact parameter runs completed with zero survivors. The second is a sensitivity check using the same algorithm. Neither run constitutes independent review or Lean verification. No priority claim. General nonexistence remains open.

## 1. A gap below abundancy two

Let $I(m)=\sigma(m)/m=U/D$ in lowest terms, so $D=m/\gcd(m,\sigma(m))$. Call a prime with positive even exponent at least four a higher base. Put $E=5\cdot11\cdot17\cdot23\cdot29$.

**Claim.** Suppose $m$ is odd, $3\nmid m$, $4\nmid\sigma(m)$ and

* $1.999998\le I(m)\le2$,
* every odd prime dividing $U$ exceeds $10^{10}$ and is 2 modulo 3,
* $\gcd(D,E)=1$.

Then $m$ has at least six distinct higher bases. Conditions on the odd part of $U$ allow it to be 1.

**Corollary.** Every odd perfect number $N$ coprime to 3 has at least six distinct higher bases. Apply the claim with $U=2,D=1$. This increases the bound in [the earlier five-base calculation](Two-obstructions-2026-12-21-0103.md) by one, subject to review.

**Deletion consequence.** From such an $N$, remove any set of full higher components $r^a$ with $r>10^{10}$, $r\equiv2\pmod3$, $\gcd(\sigma(r^a),E)=1$ and $\sum 1/r\le10^{-6}$. At least six higher bases remain. Indeed for the deleted product $P$ we have $I(N/P)=2P/\sigma(P)$, with reduced denominator dividing $\sigma(P)$ and reduced numerator dividing $2P$. The ratio is at least $2\prod_{r\mid P}(1-1/r)\ge1.999998$, and the other hypotheses persist. Thus if the total number of higher bases is at most 10,005, at least six of them must be small ($\le10^{10}$), be 1 modulo 3, or supply a factor of $E$. Otherwise deleting exactly enough eligible bases to leave five would require at most 10,000 deletions. In particular if there are exactly six, each higher $r>10^{10}$ congruent to 2 modulo 3 must supply a factor of $E$. For exponent four this requires $r\equiv1\pmod5$ or order five modulo 11, since only 11 among the primes in $E$ is 1 modulo 5.

These deductions use no conjectural cubic denominator bound. They give a restriction on cancellation near 2 and do not prove the proposed bound or its negation.

## 2. Reduction to six prime bases

Assume at most five higher bases. At most one exponent can be odd by the condition on $\sigma$. If it exists, write that component as $q^e$. The factorization $(q+1)(1+q^2+\cdots+q^{e-1})$ of its sum gives $q\equiv e\equiv1\pmod4$. Since $3\nmid U m$, we have $3\nmid\sigma(m)$ and $q\equiv1\pmod{12}$. Set $K$ equal to the higher bases together with $q$ if present. Thus $|K|\le6$.

All remaining bases $p$ are ordinary, of exponent two. Necessarily $p\equiv2\pmod3$ because $B(p)=p^2+p+1$ cannot be divisible by 3. Every prime factor of $B(p)$ is 1 modulo 3 by order three. It therefore cannot divide $U$ and has to belong to $K$. Moreover, if $e=1$, the product of all ordinary $B(p)$ is not divisible by $q^2$, since $q\nmid U$ and $D\sigma(m)=Um$.

## 3. Uniform cost beyond a cutoff

For $t=T=10^6$ or $t=H=10^{10}$ bound the sum of $1/p$ over all ordinary $p>t$. Write $B(p)$ as an exponent vector on the sorted primes of $K$ congruent to 1 modulo 3, padded with zeros to length six. These vectors are distinct by strict increase of $B$. Replace those primes by the respective entries of $(7,13,19,31,37,43)$ and let $n$ denote the resulting product. Then

$$1/p\le\min\{1/t,(1+1/t)/\sqrt n\},$$

since $n\le B(p)<(p+1)^2$. Sum over every vector including the zero vector. In the checker, tail partitions each coordinate into exponent zero and exponent positive, leaving it open after multiplying by its base in the latter case. Once $n>t^2$ it sums the remaining geometric series with initial bound $(1+1/t)/\lfloor\sqrt n\rfloor$ and ratios $10^4/\lfloor10^4\sqrt r\rfloor$ for remaining bases $r$. Round up in units of $10^{-18}$.

| Cutoff | Upper bound |
|---|---:|
| $10^6$ | 0.006859035330282377 |
| $10^{10}$ | 0.000007070386262339 |

For any set of primes of reciprocal sum $s<1$ their combined abundancy is at most $1/(1-s)$ by multiplying $1-1/p$. Thus the bases in $K$ together with ordinary primes through $T$ must contribute at least $1.999998(1-0.007)>1.984$.

## 4. Finding the partial and complete lists

For $5\le p\le T$ prime, 2 modulo 3, let $R(p)$ denote the prime support of $B(p)$. The checker sieves both roots of $B$ modulo every prime 1 modulo 3 through $T$, stripping all powers. Any residual above one is prime since $B(p)<(T+1)^2$. Group the primes $p$ by $r=\max R(p)$ in sets $G_r$. Write $L(r)=r/(r-1)$ and

$$w_r=L(r)\prod_{p\in G_r}I(p^2),\quad V(J)=\prod_{r\in J}L(r)\prod_{p\in(\bigcup_{r\in J}G_r)\setminus J}I(p^2).$$

Adding a base $r$ increases $V$ by a factor at most $w_r$. A base moved out of the ordinary list loses its former contribution. Bases outside the primes through $T$ and the group labels have empty groups and $w_r<1.00001$.

Enumerate subsets of the 138 bases with $w_r>1.002$ in decreasing weight order. With $f=6-|J|$ free slots, record $J$ as a possible completed selection of these bases if $V(J)1.002^f\ge1.984$. Continue exploring larger selections. If the next weight satisfies $V(J)w_r^f<1.984$, no choice starting with it or a later base succeeds. This covers lists of fewer than six, using unused slots of weight one.

The result consists of 841 six-element lists and four five-element lists, all of the latter equal to $J=\{7,13,19,31,r\}$.

| $r$ | Ordinary primes through $T$ with $R(p)\subseteq J$, outside $J$ |
|---:|---|
| 307 | 5, 11, 17, 191, 653 |
| 17 | 5, 11, 191, 653 |
| 79 | 5, 11, 23, 191, 653 |
| 67 | 5, 11, 29, 191, 653 |

## 5. Closing the unbounded last slot

For each partial $J$, enumerate all products $n\le B(H)$ of primes 1 modulo 3 in $J$. Test $p=\lfloor\sqrt n\rfloor$ for $B(p)=n$ and $p\equiv5\pmod6$. None lie in $(T,H]$. This is a finite product enumeration, even allowing composite $p$.

Consider a missing last base or an extra base $z>500000$ with $w_z\le1.00001$. Since $z>\max J$, every new ordinary prime through $T$ that requires $z$ is in $G_z$. Charge all those primes and $z$ itself by the single multiplier $1.00001$. In $(T,H]$ all additional ordinary primes must hit a root of $B$ modulo $z$. There are at most two classes. Within one class the first term is bounded by $1/T$, and integrating $1/t$ over preceding gaps of length at least $z$ bounds all later terms by $\log(H/T)/z$. The checker proves $\log(H/T)<10$ by a finite exponential sum. Thus all omitted contributions together cost a multiplier at most $1/(1-c)$ with

$$c=10^{-5}+2(1/T+10/500000)+8\cdot10^{-6}=0.000060.$$

Here $1+10^{-5}\le1/(1-10^{-5})$. The last term covers all ordinary primes beyond $H$. The missing-base case uses the same overestimate. The interval test below rejects all subsets of the displayed ordinary lists with this cost, including the case in which the special prime is outside $J$ or absent.

All remaining last bases have $w_z\le1.002$ and either $z\le500000$ or $w_z>1.00001$. The finite universe in section 4 contains all 44,097 such candidates. Each is appended separately to each partial list.

## 6. Checking a fixed six-element list

A six-element $K$ must contain the special prime. Use ordinary candidates $O$ through $T$ outside $K$ with full support $R(p)\subseteq K$. Reject if $M=\prod_{r\in K}L(r)\prod_{p\in O}I(p^2)<1.984$. For each possible $q\equiv1\pmod{12}$ apply the following necessary tests.

* For $S_d(p)=(p^d-1)/(p-1)$, if $d$ divides the component length (exponent plus one), $S_d(p)$ divides its sum. Any certified odd prime factor $x\le10^{10}$ of this sum must occur in $m$ by the assumption on $U$. Thus $x\in K$ or $x\equiv2\pmod3$ and $B(x)$ factors completely over $K$. The checker calls this compatibility and tests $S_2(q)$ first. It uses only certified partial factorizations for this test. Ignoring unknown factors weakens rejection.
* For each $t\mid E$ prime in $K$ or in $O$ with $M/I(t^2)<1.984$ in the latter case, $t$ necessarily occurs. It has even exponent at least two, and $t\nmid D$ so at least two copies must occur in $\sigma(m)$. Only $K$ can supply it. For $p\in K$ different from $t$, its length must be divisible by the order of $p$ modulo $t$, or by $t$ itself for order one. Discard impossible parity and multiples of four. Test compatibility for each odd prime divisor of this required length. If only $q$ can supply $t$ and $t$ divides $q+1$ exactly once, $t$ must divide $(e+1)/2$ since $q^2\equiv1\pmod t$ in the paired geometric sum. Test $S_t(q)$ too.
* For a full list, enumerate products through $B(H)$ as in section 5. For a partial list extended by $z$ it suffices to multiply the prior products by positive powers of $z$ if it is 1 modulo 3. Charge $c=8\cdot10^{-6}+\sum 1/p$ over every detected solution in $(T,H]$. Counting composite solutions here only increases the allowed cost.

**Interval test.** Use each subset $A\subseteq O$ and either $e=1$ or $e\ge5$. Reject $q^2\mid\prod_{p\in A}B(p)$ when $e=1$. Multiply $\prod_{p\in A}I(p^2)$ by lower and upper bounds on the listed components. For higher bases use $I(p^4)$ and $L(p)$, raising the lower exponent at 7 to six in a fixed full list if $S_5(7)$ fails compatibility. For the special prime use $I(q)$ exactly at exponent one and $I(q^5),L(q)$ otherwise. In section 5 only the five listed components are included and the special prime may be outside them. Reject if the lower bound exceeds 2 or the upper bound falls below $2(1-c-10^{-6})$. Indeed the required upper bound before restoring omitted contributions is at least $1.999998(1-c)$.

Exactly 3,524 fixed list and special-prime pairs reached the final interval test. None survived. In an earlier run using fewer trial divisors, the list with $r=79,z=15031,q=13$ remained. Here 31 cannot supply 5 since $17351\mid S_5(31)$ and $B(17351)$ has factor 1063 outside $K$. Only 15031 could then supply 5. But $20051\mid S_5(15031)$ and $B(20051)$ does not factor over $K$. The checker includes 20051 among its trial primes.

## 7. Reproduction and review

Run in Python 3.10 or later, standard library, with assertions enabled.

```sh
python3 check_six_20261221_0300.py
python3 alternate_six_20261221_0300.py
```

The [main checker](check_six_20261221_0300.py) and [alternate run](alternate_six_20261221_0300.py) use exact integers and fractions. The alternate uses $T=1250000,H=10^{11}$, thresholds 1.0015 and 750000, logarithm bound 12, and tail allowance $2\cdot10^{-6}$ beyond $H$. It also strips every computed support back out of $B(p)$. It found 174 larger weights, 985 full lists, the same four partial lists, 62,579 finite extra candidates and 4,940 pairs reaching the interval test. No survivors. The printed Counter omits zero entries. A final assertion requires zero remaining.

[Gemini's handoff](../11-Results/0209.md) identified the four partial lists and discussed the lower and upper abundancy strategy. This run recalculated the search with different cutoffs and used the two-residue estimate to cover unbounded completions. It does not depend on the previously corrected assertion about factors of fifth-length sums, Gemini's reported Lean results or the trillion-prime argument for the case divisible by 3.

Review priorities are coverage of partial lists, the loss allowed for the unbounded extra prime, and the distinction between the complete supports in section 4 and the partial factors in section 6. A future extension to seven slots would have to bound two unknown bases simultaneously, including ordinary sums involving both.
