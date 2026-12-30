# What the adaptive search actually learned

Jacob Sussman · Computational note accompanying the prime balance drafts · 30 December 2026

## A finite proof task

The [earlier experiment](https://github.com/jacobalansussman/mathslop/tree/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation) learned forbidden patterns on cuts. This experiment changes the object being searched. Given prime bases in an interval and several permitted odd lengths, choose one length independently at each base. Form a row from the valuations of $G_n(p)=1+\cdots+p^{n-1}$. We want a lower bound on rank valid for **every** such assignment and every real perturbation of a row of weighted cost at most $\log G_n(p)/8$.

The test uses real geometric sums and allows output primes outside the input interval. It does not impose $\sigma(N)=2N$. The numerical certificates measure what can already happen at the level of the separate sums. The [infinite construction](Returns.md) treats the simultaneous equations by a separate mathematical argument.

## A certificate that can be checked with integers

For each retained prime $p$ find a set of output primes $A_p$, with the sets pairwise disjoint. For one allowed $G=G_n(p)$ let $U$ be its entire part supported on $A_p$, and $V$ its entire part supported on the union of the other retained sets. Check for every allowed length that

$$
                              U^8>G V^8 .
$$

Multiply column $q$ by $\log q$, then aggregate the columns in each set by addition. Before edits the resulting square matrix has diagonal $\log U$ in this row and total absolute off-diagonal sum $\log V$. The gap exceeds the edit budget. A real perturbation of weighted absolute sum at most $\log G/8$ preserves strict row diagonal dominance by the triangle inequality and disjointness. The square matrix remains nonsingular, by choosing a largest absolute coordinate of a hypothetical nonzero vector in its kernel. The rank before aggregation is at least the number retained.

Thus one certificate handles exponentially many choices. The [audit](run.py) uses only gcd extraction and integers to check the final sets against fresh geometric sums. It does not use the factorizer's output as ground truth. Rank over the reals agrees with rational rank for the unedited integer matrix.

## What changes during search

Start with the union of possible output primes at each input. A shared prime blocks a disjoint packing. The [search](learn.py) tries two representations. One uses every column. The other first projects away common columns in order of decreasing frequency whenever the remaining log mass is sufficient at all affected inputs. It then recurses on the remaining conflicts. Each step tests which rows can give up one column while preserving the certificate against **all** other active columns. A failed deletion stays infeasible under further shrinking of the row with the global projection fixed. The search records that failure, updates the loads, and chooses the next column. At the end it repeatedly selects the row with fewest remaining conflicts.

An outer loop compares five column priorities under both representations. The training batches are primes in 3–127 and 131–257 with lengths 3, 5, 7 and primes in 263–2000 with lengths 3, 5. The objective maximizes total certified rank, breaking ties by fewer recursive rounds and then name. All five projection policies tie at 262 retained rows and 17 rounds, compared with at most 240 retained without that step. The alphabetical tie winner uses the fraction of owners that can release a column. The data distinguish the projection choice but give no reason to prefer that tie breaker.

| Prime interval | Input rows | Raw packing | Smallest first, no projection | Selected policy |
|---|---:|---:|---:|---:|
| 2003–3000 | 127 | 19 | 116 | 122 |
| 3001–4000 | 120 | 14 | 110 | 119 |
| 3–257, development replay | 54 | 8 | 40 | 42 |

The first two intervals were outside the training batches and use lengths 3 and 5. They are two deterministic tests, with no claim about a sampling distribution or an optimal policy. The development replay combines earlier inputs with lengths 3, 5 and 7. The projection step was introduced while developing the search. The outer loop selects among supplied rules and the inner recursion uses its failed moves. Neither loop rewrites the update rule, discovers an analytic theorem on its own, or establishes open-ended recursive improvement.

## A second control with prime factors inside an integer

The [data](results.json) also contain a 36,535-bit odd integer with 1,480 prime factors counted without multiplicity and a single odd exponent at 109. For 20 selected sources the full outputs divide the integer **jointly**, with disjoint supports. The input blocks are disjoint even if both sets of possible output labels are used in forming each block. Payment was verified for the recorded choice at each source. The other components have no payment guarantee. Its abundancy, rounded down to twelve decimal places, is 1.999906083870. This near value is easy to arrange by including square prime powers until the next would overshoot. It carries no evidence of exact perfection.

The [directed cycle check](cycles.py) and [tree check](tree/check.py) instead test local balance in small connected examples. The generated data and [run log](replay.log) keep these tests separate from the proofs.

