# Large exceptional primes and the reduced denominator

Research • 21 December 2026 UTC

**Status.** Proposed unconditional implications with computer-assisted steps, subject to independent review. This extends the [split-prime calculation](Split-sieve-2026-12-21-0400.md) and [infinite progression bound](Rough-prime-links-2026-12-21-0500.md). No Lean check, novelty claim, actual denominator counterexample or nonexistence claim.

## 1. A statement for arbitrary odd integers

Write $I(m)=\sigma(m)/m=U/D$ in lowest terms. Assume $m$ odd, $3\nmid m$, $4\nmid\sigma(m)$ and
$$4/3\le I(m)\le2,\qquad I(m)\le18/13\ \text{or}\ 3\nmid U.$$

Let $H$ consist of all primes occurring in $m$ to even exponent at least four. Let $J$ contain all primes above 3 dividing $U$. Say a prime is split if it is 1 modulo 3. Set $T=10^{14}$. Suppose all primes in $H\cup J$ exceed $T$ and
$$\sum_{h\in H}\frac1{h-1}+5\sum_{\substack{h\in H\cup J\\ h\ {\rm split}}}\frac1{\sqrt h}\le 1/500. \tag{A}$$

There is at most one odd exponent, at a special prime $q$ with $q\equiv v_q(m)\equiv1\bmod4$, by counting factors of 2 in the geometric sums. Call the exponent-two primes ordinary. Let $k$ be the number of split ordinary primes. The proposed bounds are

| Special prime | Strict lower bound for $k$ |
|---|---:|
| 5 | $1.62\cdot10^9$ |
| 17 | $2.98\cdot10^{14}$ |
| 2 modulo 3 and at least 53 | $5.4\cdot10^{16}$ |
| Split or absent | $5.45\cdot10^{17}$ |

The inert case also allows 29 and 41 arithmetically, but $(q+1)/2$ would force 5 or 7, impossible by section 2. Alternatively the 17 row works for every inert $q\ge17$. Each split ordinary prime supplies one factor of 3, so $v_3(U)\ge k$.

**Application.** Given an odd perfect $N$, take $a=v_3(N)$ and $m=N/3^a$. Then $a$ is even, $I(m)=2\cdot3^a/\sigma(3^a)$ is reduced and $J$ is empty. For $a=0$ the second alternative applies. Otherwise $4/3<I(m)\le18/13$. Hence if every higher even base other than 3 exceeds $10^{14}$ and there are at most 3,999 of them, (A) holds and $a\ge k>1.62\cdot10^9$. No bound on their exponents is needed. More generally (A) allows arbitrarily many sufficiently large bases. Thus if $a\le1.62\cdot10^9$, some higher even base other than 3 is at most $10^{14}$ or there are at least 4,000 such higher bases other than 3. The earlier one-base result is stronger when $H$ is empty.

## 2. Protecting the finite paths

Put $B(p)=p^2+p+1$, $d=3$ for split $p$ and 1 otherwise, $K(p)=B(p)/d$, $C=39/19$ and $c_3=C,c_1=1$. For ordinary $p$, all primes of $K(p)$ are split by order three. Any prime above 3 in a component sum is in $m$ or $J$. Outside $H\cup J$ and $q$, such a prime has capacity two in the entire product. This follows from $\sigma(m)=Um/D$.

A forced prime above 3 through $T$ must be ordinary or special. The exclusion of 7 in [section 1](Split-sieve-2026-12-21-0400.md) persists. Indeed 7 would be ordinary and supply 3, so $I(m)\le18/13$. The chain $7,19,127,5419,31,331,7$ consists of primes 3 modulo 4. Also 5419 forces 1009. If special, 1009 forces 5, now ordinary, and $I(5^2)I(7^2)>18/13$. Otherwise 1009 forces 37 and 9181. An ordinary 9181 sends two more copies of 7 besides the one from 331. A special 9181 makes 37 ordinary, forcing 67, and both 37 and 67 send 7. All cases contradict capacity or abundancy.

For a path starting at a proposed **ordinary** prime its starting vertex cannot be special. All further vertices are split. For a proposed **split special** starting prime the old test for a special vertex still applies. If it is special, every prime dividing $(q+1)/2$ is forced. An auxiliary path from such a divisor avoiding $q$ then consists entirely of ordinary primes, provided the path stays through $T$. This explains why an inert special prime need not pass the old exclusion tests for a starting vertex. No step requires a lower bound on an inert special prime other than 5.

The first path program uses vertices below $5\cdot10^{12}$, including the auxiliary paths. Its 2,854 survivors therefore still cover all ordinary and split special primes through $M=10^6$. For the additional certified paths retain an exclusion only when the path and all its stored auxiliary paths stay through $T$. The [new checker](verify_20261221_0600.py) obtains a covering set $A$ of 1,219 primes with minimum 1,531. For split special $q\le M$, the odd number $(q+1)/2$ is prime to 3 and has prime factors in $A$, so is prime since $1531^2>M$. This gives $q\ge Q=18397$. The ordinary exclusions of 5 and 7 suffice for 29 and 41 since those would be special.

## 3. Charging and finite contributions

Leave all ordinary sources hitting any split prime in $H\cup J$ or the split special prime uncharged. Also leave uncharged the small sources, prime outputs and square outputs as in [sections 2–3](Split-sieve-2026-12-21-0400.md). Every target still charged is ordinary and has capacity two. The same weight table applies with 1,531 replacing 4,297. In particular $1531>12^2$ and $3\cdot240^2<4\cdot1531^2$, so both the three-factor and grid arguments persist. The small square-output test on $A$ returns no solutions. The large square tail costs at most $2C/M$.

The finite sieve for regular prime outputs $r=K(p)$ ordinary in $M<p\le Y=10^{11}$ is unchanged. Only primes through $M$ are used as forbidden factors, and the first path exclusions apply to every possible split target there. Its two rounded sums in units of $10^{-14}$ are 667649555856 and 597948160046 for $d=1,3$ respectively. With $E=\sum_{p\in A}2/(p-1)^2+2/(M-1)$ the total base contribution, excluding the special component, is bounded by
$$\sum_{p\in A}c_d/(p-1)+CE+2C/M+10^{-14}(667649555856+C\cdot597948160046)\le0.035307763817.$$

Thus an upper bound for $\log I(m)$ is this base plus the higher components' $\sum_{h\in H}1/(h-1)$, the special component's $\log(q/(q-1))$ if present, and $c_d/p$ for each of the following ordinary sources, allowing overlaps.

* $p>M$ hitting an exceptional split prime $w\mid B(p)$, where $w$ is split special or in $H\cup J$.
* $p>Y$ with $K(p)$ an ordinary prime.

## 4. A cost independent of exceptional exponents

Use the basic sieve of [sections 2–3 of the previous note](Rough-prime-links-2026-12-21-0500.md), forbidding zero for primes above 3 and additionally the two roots of $B$ at split primes. Omit all exceptional split moduli. Removing one such modulus $l$ loses a fraction at most $3/l$ of the current sum by separating multiples of $l$. The remaining sum at level $u$ is at least
$$\frac{(\log u)^2}{36}\left(1-3(1/Q+1/500)\right)\ge\frac{(\log u)^2}{37}.$$

For a fixed exceptional $w$, use one root progression modulo $w$ or, after fixing the class modulo 6, modulo $6w$. Count ordinary sources in $(w^3,t]$ for $t\ge w^3$ with $u=\lfloor\sqrt{t/w}/2\rfloor\ge t^{1/4}$ since $w>256$. All retained moduli are invertible for the change to the progression index. Discard at most $u$ small primes and $2u$ sources hitting an ordinary split target through $u$. The large sieve bounds the count by
$$3u+\frac{37\cdot16\,b\,t}{w(\log t)^2},$$
where $b=1.26$ for spacing $w$ and $0.42$ for spacing $6w$, using interval length at most $t/\mathrm{spacing}+1$ and adding $u^2+1$. Integration against $dt/t^2$ gives
$$3/w^2+37\cdot16\,b/(3w\log w),$$
at most $30/w$ or $10/w$ respectively as $\log Q>9$.

Below $w^3$ a progression starting at or above $L\ge1$ costs at most $1/L+3\log(w)/\mathrm{spacing}$ by integrating between consecutive terms. For $w>T$ use $p>\sqrt w-1$ and two progressions modulo $w$. Since $\log T<33$ and $\log w/\sqrt w$ decreases, the total weighted cost is at most
$$2C\left(\frac{1.001}{\sqrt w}+\frac{3\log w+30}{w}\right)<5/\sqrt w.$$
This and the higher components are paid by (A). For a split special prime use $L=M$ and two progressions in each class modulo $6q$. Its exceptional cost is at most
$$2(1+C)(1/M+15/Q)\le0.004984033587,$$
using $\log Q<10$ and monotonicity of $\log q/q$. This term vanishes for an inert or absent special prime.

## 5. Counting the remaining prime outputs

Use the interval algorithm and lower grid of [section 4](Rough-prime-links-2026-12-21-0500.md) with $Q=18397$. All levels are below $Y<T$, so no new exceptions occur in the second polynomial. For $Y<t\le Z$ integrate the source counts against $dt/t^2$. In each class distinct sources have distinct ordinary split outputs. Thus the residual capped sum over **all** regular sources above $Y$ is at most $(1+C)k/Z$. This step needs no asymptotic for the sieve sum.

The table displays rounded integral upper bounds including both weights. The gap is a rounded lower bound after subtracting all contributions except the capped sum from $\log(4/3)$. The special component is bounded using the left endpoint for $q$. The last row also allows its exceptional cost.

| Case | $Z$ | Integral at most | Gap greater than |
|---|---:|---:|---:|
| 5 | $3\cdot10^{11}$ | 0.010675960821 | 0.016554796500 |
| Inert $\ge17$ | $10^{17}$ | 0.180652122218 | 0.009097564601 |
| Inert $\ge53$ | $10^{19}$ | 0.214750930578 | 0.016575183087 |
| Split or absent | $10^{20}$ | 0.228672014064 | 0.016663902819 |

Multiplying by $Z/(1+C)$ gives the claimed lower bounds. The checker uses the first 20 terms for $-\log(1-x)$ and allows $x^{21}/(1-x)$ for the special component's remainder.

## 6. Removing an ordinary square instead of 3

Under the odd-perfect application of (A), let $n$ count ordinary primes of $m$. We have $n\ge k>1.62\cdot10^9$. The ordinary squares together contribute log abundancy at least
$$\log(4/3)-\log(5/4)-1/500=\log(16/15)-1/500>1/17.$$
Thus their smallest prime $p$ satisfies $p-1<17n$. Remove $p^2$ from the **original** $N$, obtaining $x=N/p^2$. Then $I(x)=2p^2/B(p)$ is reduced, $x$ is odd deficient, $4\nmid\sigma(x)$ since $\sigma(x)=2p^2x/B(p)$, and $D(x)=B(p)<(18n)^2$.

All the other ordinary primes still occur squared. Therefore
$$\frac{x}{\operatorname{rad}(x)}\ge\frac{2^n n!}{p}>\frac{(2n/3)^n}{18n}.$$
Here the $i$th distinct odd prime is at least $2i$, and the factorial estimate follows by integrating $\log t$. At $n\ge1.62\cdot10^9$, $(2n/3)^5>(36n)^4$ and $2^{4n/5}>18n\cdot10^{16}$ by the endpoint and monotonicity. Consequently
$$\frac{x}{\operatorname{rad}(x)}>10^{16} D(x)^{2n/5}\ge10^{16} D(x)^{648000000}.$$

**Conditional consequence.** Even a uniform denominator bound with exponent 648,000,000 on odd deficient integers with $4\nmid\sigma$ would exclude the family satisfying (A). This argument changes the deleted component from the 05:00 result. It gives no such exponent for deletion of 3 itself. The proposed cubic bound remains open. The counting step is what puts the elementary factorial comparison in range.

## 7. Reproduction, limitations and independent input

Extract the [04:00 JSON](ChatGPT-Split-sieve-2026-12-21-0400.json) to directory 0400 and the [05:00 JSON](ChatGPT-Rough-links-2026-12-21-0500.json) to sibling 0500. Each files entry stores utf8 directly or xz_base64 as base64-encoded XZ. Check SHA-256 on decoded bytes. Run the previous checkers from their respective directories with assertions enabled. Run python3 verify_20261221_0600.py from sibling 0600. The [new bundle](ChatGPT-Large-exceptions-2026-12-21-0600.json) includes this note, checker, log. The previous C++ regeneration commands are in the linked notes.

I reran both earlier Python checkers against the saved C++ data and matched their logs. I did not regenerate those C++ computations. I also reran the original verify_overlap.py successfully. The present argument relies on the earlier paths, charges, Fourier estimate and grid, not on the overlap certificate.

[Gemini's 05:30 note](../11-Results/0530.md) suggested separating exceptional cofactors. The composite cofactor observation works with $r_1\le\sqrt{B(p)/(d q)}$, which still suffices for a large ratio. For $d=1$ the estimate $p>q^{h/2}$ in the pure-power case needs $p>\sqrt{q^h}-1$ instead, since $B(p)>p^2$. I checked all 17 numerical modular witness triples from that note, without checking its Lean builds, infinite sieve constants or claimed numerical tail. The progression argument above avoids relying on those constants.

**Open questions.** Can the finite exclusions tolerate an exceptional split target on a path below $10^{14}$? Can the large exceptional cost be reduced by charging composite cofactors before estimating the two root progressions? A proof of the denominator inequality, the reverse Ore implication and general nonexistence all remain open.
