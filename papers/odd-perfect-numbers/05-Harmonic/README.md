# Odd harmonic numbers and multiplier transfer

[Odd perfect numbers](../README.md) · [Lean projects](../lean/README.md)

Odd perfect numbers satisfy the harmonic condition with divisor count congruent to 2 modulo 4. The square reformulation explains the additional equation needed for perfection. See [the formal transfer results](../lean/transfer/SCOPE-V79.md).

## Papers

- [A growing exponent with a common exterior factor](One.md) · Markdown · Under the logarithmic frame inequality, a bounded group with a common exterior factor can have only one large component of growing exponent. It receives negligible weight internally and has only one main recipient. Includes a polynomial rigidity lemma.
- [Logarithmic derivatives and the prime divisor graph with unrestricted exponents](Jets.md) · Markdown · Assuming the rational logarithmic frame inequality, arbitrary exponents are allowed. Bounded component size and bounded depth after deletions force positive deleted weight for odd perfect and restricted harmonic numbers. Includes a bound on exterior radicals and a differential rank argument.
- [Divisor sums in the shtuka model and a bound on equivariant rank](Fibre.md) · Markdown · A construction using Positive.Motive, the exact maximum rank of an equivariant map, and a conditional lower bound for the loss from retaining just the largest contribution to each prime. [Orbit checks](source/Fibre-source/verify.mjs)
- [Small polynomial relations among earlier prime divisors](Wedges.md) · Markdown · Under truncated Vojta, a positive fraction of prime divisors must satisfy small relations with earlier primes for bounded ordinary exponents and ω(N) at most a constant times log log N. Includes a logarithmic determinant estimate.
- [A branching bound with unbounded exponents and a repunit obstruction](Mergers.md) · Markdown · Unconditionally forces positive weight outside bounded multiples of primes after one exception, with no exponent cap. With several fixed exceptions, relates the remaining case to unbounded repunit multiplicities and gives a lower bound on an exceptional prime.
- [The weight outside the largest prime powers in divisor sums](Secondary.md) · Markdown · Unconditional finiteness for bounded ordinary exponents and bounded cofactors of prime powers outside fixed exceptions, including restricted harmonic numbers. Under moving binary forms, the part left after removing the largest prime power must carry positive logarithmic weight.
- [A denominator bound for chains with variable cofactors](Variable.md) · Markdown · For a fixed number of disjoint lists, bounds log N by a constant times one plus the log denominator and total log cofactor, without an exponent or cofactor cap.
- [An upper bound below the base three under integer abc](Triple.md) · Markdown · Under integer abc, log N ≪ 2.9999^ω(N) for every odd perfect or odd harmonic number. No exponent or branching restriction. Includes a bound for all odd integers in terms of the reduced denominator.
- [Branching when an odd perfect number has few prime divisors](Bands.md) · Markdown · If ω(N) is at most a constant times log log N and ordinary exponents are bounded, a positive fraction of the ordinary primes must branch in large odd perfect or restricted odd harmonic numbers. Gives a denominator estimate for any odd integer.
- [Odd perfect numbers with a bounded number of branching primes](Ends.md) · Markdown · Finiteness with boundedly many ordinary primes that branch or exceed a fixed exponent. No bound on the Euler exponent or exponents at exceptions. With integer abc only the branching count needs to be bounded.
- [Transcendence of products along chains of geometric sums](Chains.md) · Markdown · A finite nonempty product of infinite abundancy chains is transcendental, including variable exponents and bounded integer cofactors. The proof uses a return of an algebraic component and a norm estimate.
- [How much of an odd number can lie in small groups of primes?](Cuts.md) · Markdown · For bounded ordinary exponents, any partition into groups of bounded size must cut a positive share of the logarithmic weight in large odd perfect numbers or restricted odd harmonic numbers. Includes a version for directed reachability and a denominator bound.
- [Powers of a common integer in simultaneous divisor sums](Exit.md) · Markdown · A height bound for bounded sets in which every prime receives an internal factor. Allows variable powers of the Euler prime. For ordinary exponents 2 or 6, the largest ordinary strongly connected component grows without bound as the Euler prime grows.
- [Ordinary cycles force more than one sixth-power base](Basin.md) · Markdown · For ordinary exponents 2 or 6 and Euler exponent 1 or 5, every ordinary cycle reaches at least two sixth-power bases. Integer series calculations cover 51 patterns. [Checks](source/Basin-source/verify.mjs)
- [Ordinary primes that cannot reach a cycle](Reach.md) · Markdown · With ordinary exponents 2 or 6 and Euler exponent 1 or 5, all but at most two ordinary primes can reach an ordinary cycle. For Euler primes outside 1 modulo 7 the bound is one with arbitrary Euler exponent. Includes a theorem for smooth lengths.
- [The primes supplying and receiving divisor sums near the least-prime bound](Orders.md) · Markdown · With Ω(N) at most a constant times Y², a largest prime below Y² (log Y)^(2−δ) forces at least exp(c (log log Y)²) distinct primes in ordinary lengths. Overlaps among the outgoing orders give a separate lower bound for the number of prime divisors.
- [Simultaneous orders and the radicals of exponent lengths](Radicals.md) · Markdown · Simultaneous divisors of each length force disjoint order conditions. Either many prime lengths occur or the bound for log N gains a factor of (log Y / log log Y)². Includes a lower bound for the radical of the divisor count under a size restriction.
- [Prime factors of the exponent lengths in an odd perfect number](Blocks.md) · Markdown · For unrestricted exponents, primes whose exponent plus one has a prime divisor at most (log Y)^(1−δ) contribute a vanishing share of the reciprocal sum as the least prime Y grows. Allows any fixed number of initial primes to be set aside.
- [Size of the Euler component and separation of its integer weights](Grid.md) · Markdown · For ordinary exponents 2 and 6 the Euler component exceeds 10^128800. It supplies at least 7532 primes with at least 2093 different weights. Uses finite zero estimates and a grid of 192000 intervals. [Checks](source/Grid-source/verify.mjs)
- [Common paths and finiteness for a bounded number of graph weights](Paths.md) · Markdown · In the family with least prime above 1000 and ordinary lengths supported on 3 and 7, boundedly many intervals of fixed multiplicative width for the ordinary weights give finiteness. Section 6 gives an effective variant.
- [Small prime divisors and a forced factor of the sum at 7](Seven.md) · Markdown · A finite branching calculation forces a prime above six quintillion when 7 occurs under the stated length assumptions. In the family with ordinary lengths supported on 3 and 7 this gives finiteness for weight ratios up to 21.87, with any least prime. [Checks](source/Seven-source/verify.mjs)
- [Finiteness at bounded weight ratio for lengths supported on 3 and 7](Powers.md) · Markdown · When the least prime exceeds 1000 and ordinary lengths have only prime factors 3 and 7, the logarithm of the largest prime is less than 7501 times the weight ratio. No exponent cap or unverified zero hypothesis. [Checks](source/Powers-source/verify.mjs)
- [A sieve with delayed reciprocal sums for odd perfect numbers](Delayed.md) · Markdown · Under Dirichlet GRH with least prime above 1000 and ordinary lengths supported on 3 and 7, more than 120 million Euler targets are required with arbitrary exponents. Includes an estimate for exceptional lengths. [Checks](source/Delayed-source/verify.mjs)
- [A finite zero calculation and the weight ratio in an odd perfect number](Finite.md) · Markdown · A finite verification of zeros suffices for the weight ratio bound of two and for finiteness at bounded ratio with square and sixth-power bases. Includes a growth estimate for other lengths. [Checks](source/Finite-source/verify.mjs)
- [How many primes must the Euler component supply?](Supply.md) · Markdown · Under Dirichlet GRH, in the square and sixth-power case, more than 2 billion primes above 12 billion receive every copy from the Euler component. They occupy more than 500 million distinct graph weights. [Checks](source/Supply-source/verify.mjs)
- [A spacing bound for prime divisibilities in an odd perfect number](Spacing.md) · Markdown · Integrating the cut identity bounds the third moment of exponents when few weights occur. Under integer abc the logarithm of the number is at most the largest prime to the power 1 + o(1) when the number of weights grows subpolynomially.
- [A weight ratio obstruction and the primes supplied entirely by the Euler row](Span.md) · Markdown · Under Dirichlet GRH the weight ratio is at least two in the square and sixth-power case. Any fixed upper bound on that ratio permits only finitely many solutions under the same hypothesis. [Checks](source/Span-source/verify.mjs)
- [Integer weights for square and sixth-power components](Four.md) · Markdown · In the case of square and sixth-power bases, some integer weight is at least five. When the ratio of largest to smallest is below two, the Euler prime receives no copies from sixth powers.
- [Integer weights in the prime divisor graph](Weights.md) · Markdown · The two extremal rows give restrictions for arbitrary exponents. A lifting argument controls the excess contribution to one prime, with stronger counts for squares and sixth powers.
- [Square and sixth-power components of an odd perfect number](Lengths37.md) · Markdown · 29 December 2026. When the ordinary exponents are 2 and 6, a finite search excludes all least primes through 1,000 with arbitrary Euler exponent. Also gives a lower bound on the maximum row error for the approximation graph. [Verifier](source/Lengths37-source/verify.mjs)
- [Relations between branches of the prime divisor graph](Cones.md) · Markdown · 29 December 2026. Conditional on truncated Vojta. For bounded exponents and specified sets of lengths, a positive fraction of the logarithmic weight must have a polynomial relation between different incoming branches. The result allows relations within each branch.
- [Simultaneous approximation of the odd perfect number equations](Near.md) · Markdown · 29 December 2026. Proof draft. For every fixed modulus and girth requirement, the assigned factor counts, congruences and approximate real equations admit imperfect examples with distinct prime labels. The assigned edges need not be divisibilities.
- [The largest prime factor of an odd perfect number](Crown.pdf) · PDF · 29 December 2026. Proof draft. Theorem 1 gives an unconditional bound for the largest prime with no restriction on the smallest. Theorem 2 gives a stronger exponent using integer abc. [Source](source/Crown-source/)
- [Exponents and the extremes of the prime support of an odd perfect number](Horizon.pdf) · PDF · 29 December 2026. Unconditional proof draft. For large least prime Y the logarithm of N is at least a constant times Y² log Y. Includes a version after setting aside any fixed number of initial primes. [Source](source/Horizon-source/)
- [An exponent obstruction for odd perfect numbers](Sixth.pdf) · PDF · 29 December 2026. Proof draft under Dirichlet GRH. A pair of prime sieves would exclude the mixed 3 and 5 family with unrestricted exponents. This leaves the general question open. [Source and finite checks](source/Sixth-source/)
- [Prime counts for odd perfect numbers with restricted exponents](Census.pdf) · PDF · 29 December 2026. A finite sieve and an explicit large sieve give necessary conditions for the mixed 3 and 5 family, with additional bounds when no sixth power of a prime divides the number. The proof uses no GRH assumption. [Source and finite checks](source/Census-source/)
- [Returning divisors of square and fourth powers](Angles.pdf) · PDF · 29 December 2026. A congruence modulo the square of a prime limits simultaneous returns. A quadratic form and the Eisenstein integers control cycles of square divisor sums. The results are unconditional and partial. [Source and finite checks](source/Angles-source/)
- [Concentration in divisor sums of odd integers](Transfers.pdf) · PDF · 29 December 2026. Assuming truncated Vojta, the combined log contribution of all Fermat primes vanishes as a fraction of log size along any sequence of odd perfect numbers tending to infinity. See also the joint prime-power bound and the separation of two divisibility paths. [Source and finite checks](source/Transfers-source/)
- [A denominator bound with arbitrary exponents](Denominator.pdf) · PDF · 29 December 2026. Assuming truncated Vojta, a positive fraction of log size must remain on branching prime powers after any fixed number are omitted, in any unbounded sequence of odd perfect numbers or odd harmonic numbers with divisor count twice an odd number. [Source and finite checks](source/Denominator-source/)
- [Branching and the size of prime components](Branching.pdf) · PDF · 29 December 2026. Under truncated Vojta, pages 2–12 bound the size of sets with few branching vertices using output to other primes. Pages 13–20 treat ordinary cycles of arbitrary length. [Source and finite checks](source/Branching-source/)
- [Prime divisibilities on arithmetic surfaces](Surfaces.pdf) · PDF · 29 December 2026. Under truncated Vojta, pages 3–7 study the next supplier to a prime. Pages 8–18 apply the result to simple cycles and branching components. [Source and finite checks](source/Surfaces-source/)
- [Directed cycles among the ordinary primes of an odd perfect number](Cycles.pdf) · PDF · 29 December 2026. Pages 1–11 treat the acyclic case under truncated Vojta. Pages 12–17 treat strongly connected blocks sending output to a single chain. Page 18 gives an unconditional consequence for bounded chain lengths. [Source and finite checks](source/Cycles-source/)
- [Cyclotomic orders and simultaneous cancellation](Escape.pdf) · PDF · 29 December 2026. Pages 10–16 give unconditional height and cycle restrictions. Pages 2–9 assume truncated Vojta for the concentration bounds. Page 17 treats missing internal orders, with conditional and unconditional versions. [Source and finite checks](source/Escape-source/)
- [Prime powers and the return of divisor sums](Scales.pdf) · PDF · 29 December 2026. Conditional on truncated Vojta. Pages 8–11 treat the primes outside 1 modulo 3. Pages 12–16 explain the spread of prime factors near the one-third bound. Pages 18–20 allow a growing selection. The congruence on page 15 and the test on page 17 are elementary. [Source and finite checks](source/Scales-source/)
- [Prime reuse across two generations of divisor sums](Reuse.pdf) · PDF · 29 December 2026. Conditional on truncated Vojta. The draft estimates overlap within and across two generations. Page 11 explains the missing control on small primes. Pages 12–16 treat arbitrary growing exponents for a fixed number of sources. [Source and finite checks](source/Reuse-source/)
- [Joint ramification of divisor-sum Frey curves](Joint.pdf) · PDF · 29 December 2026. The draft tests a level-lowering strategy for odd perfect numbers. Pages 9–10 give unconditional constraints on the divisor count. Theorem 5 depends on the repunit inputs on page 7. [Source and finite checks](source/Joint-source/)
- [Ramification and shared primes in divisor sums](Conductors.pdf) · PDF · 29 December 2026. Quadratic reciprocity excludes a family of patterns that survive lifting modulo 2. The proposed improvement from two fifths to one third assumes truncated Vojta and uses a theorem on logarithmic surfaces. [Source and finite checks](source/Conductors-source/)
- [Finite incidence schemes for odd perfect and harmonic numbers](Incidence.pdf) · PDF · 29 December 2026. The draft constructs the exact arithmetic correspondence and a finite algebra for fixed exponents. A test modulo 2 excludes an unbounded family of patterns. Only the auxiliary Frobenius bound on page 9 assumes ERH. [Source and finite checks](source/Incidence-source/)
- [Prime pairs and the restricted Ore conjecture](Prime-pairs.pdf) · PDF · 29 December 2026. Theorems A and B address simultaneous cancellation of paired prime factors. Corollary C treats a family with divisor count twice a power of 3. Theorem E assumes three height estimates. The restricted conjecture remains open. [Source and finite checks](source/Prime-pairs-source/)
- [Shared factors in harmonic and odd perfect numbers](Ore-and-odd-perfect.pdf) · PDF · 29 December 2026. The proposed bounds assume the truncated Vojta inequality on page 3. They have not been independently audited or formalized. [Source and finite checks](source/Ore-and-odd-perfect-source/)
- [Forced primes in harmonic squares](Odd-perfect-harmonic-squares.pdf) · PDF
- [Largest prime factors of odd harmonic numbers and a square criterion](Odd-harmonic-prime-factors.pdf) · PDF
- [Prior art for the odd harmonic numbers manuscript](Odd-harmonic-prior-art.pdf) · PDF
- [Largest prime factors of odd harmonic numbers with twice an odd number of divisors](Harmonic-prime-bounds.pdf) · PDF

## Why the bounds leave Ore’s conjecture open

Write $\sigma(n)/n=U/D$ in lowest terms. Harmonicity requires $U\mid\tau(n)$, where $\tau$ counts the positive divisors. The draft controls the combined size of a fixed number of prime powers whose exponents tend to infinity. It also restricts the average exponent when the number of primes grows. Many small exponents can still contribute shared factors.

For example, take $n=3^2\cdot13^2\cdot61^2\cdot97$. The four divisor sums are $13$, $3\cdot61$, $3\cdot13\cdot97$ and $2\cdot7^2$. After cancellation, $\sigma(n)/n=98/61$. Although $\tau(n)=54$ is twice an odd number, $7^2$ is missing from $54$, so this $n$ fails the harmonic test. A general exclusion would have to show some prime power always falls short, even as the set of primes changes.

## Research notes

- [A gap around 2 for prime sets closed under the third cyclotomic polynomial](Odd-perfect-closure-gap.md)
- [A deficient harmonic divisor in every odd harmonic square with squarefree base](Odd-perfect-deficient-divisor.md)
- [Forced components and the cost of cancellation at small primes](Odd-perfect-forced-components.md)
- [Every odd harmonic square with squarefree base would be deficient](Odd-perfect-joint-sieve.md)
- [Largest primes in the square criterion and repeated cancellation](Odd-perfect-multiplier-transfer.md)
- [A divisor congruence on odd squares and the parity question for Ore numbers](Odd-perfect-square-residues.md)

## Source and check packages

Each ZIP keeps the original working layout, including the data and logs used by its scripts. The source links open browsable copies of the programs and manuscript sources.

- [Harmonic-prime-bounds-source.zip](Harmonic-prime-bounds-source.zip) · [Browse source](source/Harmonic-prime-bounds-source/)
- [Odd-harmonic-source.zip](Odd-harmonic-source.zip) · [Browse source](source/Odd-harmonic-source/)
- [Odd-perfect-component-checks.zip](Odd-perfect-component-checks.zip) · [Browse source](source/Odd-perfect-component-checks/)
- [Odd-perfect-deficiency-checks.zip](Odd-perfect-deficiency-checks.zip) · [Browse source](source/Odd-perfect-deficiency-checks/)
- [Odd-perfect-gap-checks.zip](Odd-perfect-gap-checks.zip) · [Browse source](source/Odd-perfect-gap-checks/)
- [Odd-perfect-joint-checks.zip](Odd-perfect-joint-checks.zip) · [Browse source](source/Odd-perfect-joint-checks/)
- [Odd-perfect-square-checks-residues.zip](Odd-perfect-square-checks-residues.zip) · [Browse source](source/Odd-perfect-square-checks-residues/)
- [Odd-perfect-square-checks.zip](Odd-perfect-square-checks.zip) · [Browse source](source/Odd-perfect-square-checks/)
- [Odd-perfect-transfer-checks.zip](Odd-perfect-transfer-checks.zip) · [Browse source](source/Odd-perfect-transfer-checks/)
- [Ore-and-odd-perfect-source.zip](Ore-and-odd-perfect-source.zip) · [Browse source](source/Ore-and-odd-perfect-source/)
- [Prime-pairs-source.zip](Prime-pairs-source.zip) · [Browse source](source/Prime-pairs-source/)
- [Incidence-source.zip](Incidence-source.zip) · [Browse source](source/Incidence-source/)
- [Conductors-source.zip](Conductors-source.zip) · [Browse source](source/Conductors-source/)
- [Joint-source.zip](Joint-source.zip) · [Browse source](source/Joint-source/)
- [Reuse-source.zip](Reuse-source.zip) · [Browse source](source/Reuse-source/)
- [Scales-source.zip](Scales-source.zip) · [Browse source](source/Scales-source/)
- [Escape-source.zip](Escape-source.zip) · [Browse source](source/Escape-source/)
- [Cycles-source.zip](Cycles-source.zip) · [Browse source](source/Cycles-source/)
- [Surfaces-source.zip](Surfaces-source.zip) · [Browse source](source/Surfaces-source/)
- [Branching-source.zip](Branching-source.zip) · [Browse source](source/Branching-source/)
- [Denominator-source.zip](Denominator-source.zip) · [Browse source](source/Denominator-source/)
- [Transfers-source.zip](Transfers-source.zip) · [Browse source](source/Transfers-source/)
- [Angles-source.zip](Angles-source.zip) · [Browse source](source/Angles-source/)
- [Census-source.zip](Census-source.zip) · [Browse source](source/Census-source/)
- [Sixth-source.zip](Sixth-source.zip) · [Browse source](source/Sixth-source/)
- [Horizon-source.zip](Horizon-source.zip) · [Browse source](source/Horizon-source/)
- [Crown-source.zip](Crown-source.zip) · [Browse source](source/Crown-source/)
