# Two obstructions from prime divisors of component sums

Research note • 21 December 2026 UTC

These are proposed unconditional results with finite certificates. They depend on the mathematical reductions and the accompanying exact Python calculations. They have not been independently reviewed or checked in Lean. No claim of priority or of general nonexistence is intended.

## Statements

Write $I(m)=\sigma(m)/m=U/D$ in lowest terms, $B(p)=p^2+p+1$, and $L(p)=p/(p-1)$. Call a prime with positive even exponent at least four a higher base. The prime with odd exponent in an odd perfect number is called special.

**A.** If $N$ is odd perfect and $3\nmid N$, at least **five distinct higher bases** occur. Their exponents and the special exponent are unrestricted.

**B.** Suppose $m=q^e s^b r^2$ is odd, $q,s$ distinct primes, $r$ squarefree and coprime to $qs$, $q\equiv e\equiv1\pmod4$ and $b\ge2$ even. Suppose $X=3^j$ for even $j\ge2$, $3\nmid m$, $U=2X$ and $4/3<I(m)<2$. Then some full prime-power component of $m$ is at most $X$. This covers all $s$ in the previously studied mixed case with deleted power of 3.

**Consequences for an odd perfect number.** If its smallest full component is a power of 3, then at least two higher bases remain after deletion. If there is at most one higher base in the entire number, it must be 3. The earlier direct CUTS certificate then implies that every prime divisor of $v_3(N)+1$ is at least 157. That last implication uses the earlier certificate separately.

## Elementary facts

In $\sigma(N)=2N$, precisely one odd prime power has an odd exponent, because each odd exponent contributes a factor of 2. Its prime $q$ and exponent $e$ are both 1 modulo 4 by factoring $\sigma(q^e)=(q+1)(1+q^2+\cdots+q^{e-1})$. Every odd prime in any component sum occurs in $N$. For any prime $p$, a prime divisor of $B(p)$ other than 3 is 1 modulo 3 by multiplicative order. Also $v_3(B(p))$ is 1 if $p\equiv1\pmod3$ and 0 otherwise. We use $I(p^a)<L(p)$ and
$$
\prod_{p\in S} I(p^2)\le (1-\textstyle\sum_{p\in S}1/p)^{-1}
$$
when the sum is below one, by multiplying $1-1/p$.

## A. When 3 is absent

Let $K$ consist of the special prime and all higher bases. Suppose $|K|\le5$. Every remaining prime $p$ is ordinary, with exponent two. It is 2 modulo 3, since otherwise $3\mid B(p)$. All primes dividing $B(p)$ must belong to $K$ and be 1 modulo 3. Also $q\equiv1\pmod{12}$ since $3\nmid q+1$.

### Bounding all large ordinary bases

Put $T=50000$. The product of contributions from ordinary $p>T$ is at most $1/(1-0.026)$. Here is the calculation. Sort the primes in $K$ that are 1 modulo 3. Each is at least the corresponding entry of $(7,13,19,31,37)$. Assign to $p$ the exponent vector of $B(p)$ on the sorted primes, padded by zeros. The vectors are distinct because $B$ increases. For the corresponding product $n$ on the five minimum primes,
$$
1/p\le\min(1/T,(1+1/T)/\sqrt n)
$$
since $\sqrt{B(p)}<p+1$. The checker sums an upper bound over all nonzero vectors.

The function box fixes earlier coordinates and has current product $n$. If $n\le T^2$, it partitions by whether the next coordinate is zero or positive, in the latter case multiplying by its base and leaving that coordinate open. If all coordinates have been processed it charges $1/T$. Once $n>T^2$, the remaining exponents are summed geometrically using $(1+1/T)/\lfloor\sqrt n\rfloor$ and ratios $1000/\lfloor1000\sqrt l\rfloor$ for the remaining bases $l$. Subtract $1/T$ for the zero vector. The exact rational answer is below $0.026$ (approximately $0.02594708$).

### Reducing the unrestricted exceptional bases to eight lists

For each prime $5\le p\le T$ with $p\equiv2\pmod3$, calculate the full prime support $R(p)$ of $B(p)$. Group such primes by $l=\max R(p)$ in sets $S_l$. For any partial list $J\subseteq K$ put
$$
V(J)=\prod_{l\in J}L(l)\prod_{p\in(\bigcup_{l\in J}S_l)\setminus J} I(p^2),
\qquad w_l=V(\{l\}).
$$
Then $V(K)\ge2(1-0.026)=1.948$ is necessary. Each extension by $l$ multiplies $V$ by at most $w_l$, since any prime newly assigned to $K$ loses its ordinary contribution. This avoids counting 5 or 11 twice.

Consider all primes from 5 through $T$ and all group labels. Any other allowed prime has empty group and weight below 1.01. Only 35 weights exceed 1.01. Enumerate subsets of these 35 in decreasing weight order, allowing up to five positions. With $f=5-|J|>0$ slots left the checker verifies $V(J)1.01^f<1.948$ at every visited node. Thus no completion solely by light primes, including the empty completion, can work. If the next candidate has $V(J)w_l^f<1.948$, it and all subsequent candidates can be skipped as the next heavy choice. This also proves coverage for unbounded primes.

At five positions require a possible special prime and retain an ordinary $p$ only if **all** of $R(p)$ lies in $K$. Exactly the following lists survive the upper bound:
$$
\{7,13,19,31,z\},\quad z\in\{17,23,29,67,79,307\},
\qquad
\{5,7,13,19,z\},\quad z\in\{17,307\}.
$$
In each, 13 is the only possible special prime, and omitting the ordinary contribution of 11 takes the upper bound strictly below the target. Hence $11^2\parallel N$.

### The missing supply of 11

No ordinary sum $B(p)$ supplies 11. For $p\in K$, if $11\mid\sigma(p^a)$, then either $p\equiv1\pmod{11}$ and $11\mid a+1$, or the order modulo 11 divides $a+1$. Even orders cannot occur for an even exponent. The remaining possibilities force $d\mid a+1$ as follows. Each row gives primes $u\mid\sigma(p^{d-1})$ and $v\mid B(u)$.

| $p$ | $d$ | $u$ | $v$ |
|---:|---:|---:|---:|
| 5 | 5 | 71 | 5113 |
| 13 | 5 | 30941 | 157 |
| 31 | 5 | 17351 | 1063 |
| 23 | 11 | 3937230404603 | 463 |
| 67 | 11 | 89 | 8011 |

For the special prime 13 the order is 10, so 5 suffices. In every applicable row $u\notin K$, forcing it to be ordinary. But $v\equiv1\pmod3$ and $v\notin K$, impossible. This eliminates all eight lists.

## B. Deleting a power of 3

Suppose every full component exceeds $X$. Put $M=3^{j/2}$. Then every ordinary prime $p\mid r$ exceeds $M$. The equation $D\sigma(m)=2Xm$ gives
$$
X<D<3X/2,\qquad v_3(\sigma(m))=j,\qquad
v_p(D)+v_p(\sigma(m))=v_p(m)\quad(p\mid m).
$$
Here $D$ is odd, prime to 3 and divides $m$. Every odd prime in a component sum other than 3 divides $m$.

### Tail with two unknown primes

At most $j$ ordinary primes are 1 modulo 3. Their aggregate incoming capacity is at most $2j$. Hence outside at most $3j$ ordinary primes, $B(p)=q^a s^c$ with $a+c\ge1$. Indeed discard the ordinary primes 1 modulo 3 and every ordinary source sending at least one factor into them. Outside this union 3 cannot divide $B(p)$ and all remaining factors must go to $q,s$. If either distinguished base is 5 then only the other can occur.

For $T\ge M$ the sum of $1/p$ over ordinary $p>T$ is at most the following, with $y=2/5$:
$$
E_2(j,T)=\frac{3j+54}T+\frac{T+2}T\frac{y^{10}(11-10y)}{(1-y)^2},
\qquad
E_1(j,T)=\frac{3j+9}T+\frac{T+2}T\frac{y^{10}}{1-y}.
$$
Use $E_1$ if either base is 5, otherwise $E_2$. There are at most $n+1$ distinct pairs of total degree $n$ and at most one in the single-base case. Count degrees 1 through 9 directly. For larger degrees $1/p\le(1+2/T)y^n$ since active bases are at least 7. No cap on the incoming valuation at $s$ or $q$ is needed.

### Conditions at 5 and the large lengths

If a distinguished base 5 gets no incoming valuation then its whole power divides $D$, and equals $D$ since that power exceeds $X$. For even $2\le j\le16$, no $5^a$ with $a$ even or $1\bmod4$ is in the denominator interval, as checked exactly. No ordinary sum supplies 5. Thus in this finite range:

* If $q=5$ then $s\equiv1\pmod5$, since $b+1$ is odd.
* If $s=5$ then $q\equiv\pm1\pmod5$, since $4\nmid e+1$.
* For $q=5,s=11$ this forces $5\mid b+1$, so $5\cdot3221=\sigma(11^4)\mid\sigma(11^b)$.

For $j\ge16$, consider $q=5$ with $s=7,11,13,17$. If 5 is supplied then $s=11$, forcing the ordinary prime $3221<M$, impossible. Otherwise $D=5^e$. Put $u=(e+1)/2$, odd and greater than 1. Then
$$
1<G=(5^u-1)/4\mid\sigma(5^e),\qquad G<\sqrt{5D}/4<M.
$$
This odd number is prime to 3 and 5. Every prime factor must be $s$ because ordinary bases exceed $M$. But 5 has even order modulo 7, 13 and 17. For $s=11$ the order is 5, so $5\mid u$ and $11\cdot71\mid G$, again impossible. If $s=5$ then $q=13$ is impossible since $7\mid(q+1)/2$ and $7<M$. At $j=16$ the option $s=5,q=17$ is also excluded by the finite condition at 5.

Use $T=M$ and the upper bound $L(q)L(s)/(1-E_i)$. With neither prime 5 take $L(7)L(13)$ and $E_2(16,3^8)$. With 5 at $j=16$ take $L(5)L(19)$ and $E_1(16,3^8)$. With 5 at $j\ge18$ take $L(5)L(17)$ and $E_1(18,3^9)$. All three bounds are strictly below $4/3$. The tails decrease as $j$ increases by two because $M$ triples.

### Covering every pair of primes at smaller lengths

For $j=2,4,6,8,10,12,14$ take $T=5000$. The checker uses a branching test with two roles, $q$ and $s$, either of which can stay unseen. Zero marks an unseen role. The following details explain why finitely many prime pairs suffice.

1. Start with certified factors of $D$ if known. A trial ordinary prime (seed) is marked ordinary and contributes factors of $B(p)$. An already specified $q$ contributes factors of $(q+1)/2$. For the preassigned pair $(5,11)$ include the forced $5\cdot3221$ above. The code uses $D=1$ to omit denominator data.
2. Discard counts above $j$ at 3 or above two at an assigned ordinary prime. When both roles and the denominator are known, discard a lower abundancy above $2X/D$. Use $I(s^2)$, all assigned ordinary contributions and $I(q)$ or $I(q^5)$ according as $q>X$ or $q\le X$.
3. Take the smallest unassigned prime in the counts other than 3. It may be ordinary if $p^2>X$ and its count is at most two, adding factors of $B(p)$. It may be the unused $q$ if $p\equiv1\pmod4$, adding factors of $(p+1)/2$. It may be the unused $s$ without further tests. Recurse, recording both roles when no pending prime remains. Each base contributes at most once. Partial factorization only drops constraints here.
4. Test every ordinary seed $M<p\le5000$ without denominator information. Group surviving seeds in $G[a,b]$ by their possible final role pairs. Separately, for $j\le6$ run from every admissible $D$ without a seed. For larger lengths use one row with both roles unseen and no denominator.
5. For an unseen role in a denominator row, enumerate every prime occurring in that coordinate of $G$, all eligible primes below 100, and a residual class marked $-1$ for every other prime, necessarily at least 101. Positions already specified by the denominator stay exact. Two residual labels allow distinct actual primes. Enforce distinct known primes, the conditions at 5 when decidable, and for small known $q$ and known $s$ reject a forced factor of $(q+1)/2$ other than 3 or $s$ at most $M$.
6. The union $G[0,0]\cup G[q,0]\cup G[0,s]\cup G[q,s]$, excluding the two assigned bases, contains every actual small ordinary base. A real seed can follow the true roles and finish with one or both unseen. A residual role could never have been named by the seed, by construction. Removing a residual label removes no actual prime. This argument allows extraneous seeds in the union.
7. Multiply the ordinary contributions of the union by $L(q)L(s)/(1-E_i)$, replacing each residual base by 101. Compare with $2X/D$ if available, otherwise $4/3$. For every inconclusive comparison both roles are exact, checked by assertion. Retest the row and the individual seeds with the roles fixed and denominator data where available, then repeat the bound. No remaining ratio reaches one.

| $j$ | Initial rows | Pair cases | Refined | Largest retained ratio, rounded |
|---:|---:|---:|---:|---:|
| 2 | 12 | 281 | 5 | 0.997022 |
| 4 | 35 | 784 | 1 | 0.952615 |
| 6 | 139 | 13472 | 0 | 0.961880 |
| 8 | 1 | 8809 | 1 | 0.993720 |
| 10 | 1 | 7597 | 1 | 0.987912 |
| 12 | 1 | 6116 | 1 | 0.989109 |
| 14 | 1 | 1860 | 1 | 0.985977 |

## Consequences and remaining work

If $3^j$ is the smallest full component of an odd perfect number, delete it to obtain $I(m)=2\cdot3^j/\sigma(3^j)$ in lowest terms. This lies strictly between $4/3$ and 2. If at most one retained even exponent exceeds two, choose its base as $s$ or choose any retained even base when all are squares. There is such a base because $I(q^e)<5/4$. This contradicts B.

Now suppose there is at most one higher base in the entire number. By A, 3 occurs. If $3^2\parallel N$, the only way to avoid the preceding paragraph is $5\parallel N$ special. A factor 5 must come from a higher base $s$ with $s\equiv1\pmod5$ and $5\mid v_s(N)+1$, since no ordinary square supplies 5. But $3^2$ forces 13, which cannot be $s$, and $13^2$ forces 61. The component sums of 5 and 13 already supply both copies of 3, so 61 must be $s$. Then $131\mid\sigma(61^4)$ forces $131^2$, which forces $17293\equiv1\pmod3$ and thus another contribution to 3. This is impossible. Therefore the unique higher base must be 3.

For that remaining family the previous direct CUTS argument in Odd-perfect-three-lengths.md (original handoff, 08-Components) concerns the actual perfect number. The 35 rows imply that every prime divisor of $v_3(N)+1$ must be at least 157. The separate verify_three_lengths.py checker was rerun with 35 direct roots and 126 terminal branches. The new script does not include that dependency. The deficient-number lower bound on the length alone would not imply the factorwise conclusion.

The general cubic denominator bound, the branch with sole higher base 3, and the general odd-perfect problem remain open here. A next question is whether the weighted grouping in A works with six exceptional bases after accounting for the possible suppliers of 5, 11 and 17 together. The mixed-exponent exchange is still a barrier when many bases are allowed.

## Reproduction and provenance

Run `python3 -B verify_two_obstructions_20261221_0103.py` with Python 3.9+ and assertions enabled. The checker uses trial division, integer operations and exact rational comparisons. Floating point only displays approximations. Part A completes all required factorizations of $B(p)$, while Part B uses certified divisors and may omit large residuals. The analytic arguments and coverage reasoning need independent scrutiny.

This extends [the preceding deletion note](../08-Components/Odd-perfect-Gemini-followup.md). Gemini's [00:11](../11-Results/0011.md) and [00:39](../11-Results/0039.md) notes motivated the two questions. Their Lean results are reported by Gemini. Neither proof above uses those builds. No abc hypothesis is used.
