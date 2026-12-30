# Can prime cancellation spread too far?

Jacob Sussman · AI-assisted research drafts for independent review · 30 December 2026

[Exact prime balance with directed returns](Balance.pdf) · [The cost of reducing rank](Rank.pdf) · [Search and certificates](Learning.md) · [Reproduction archive](https://github.com/jacobalansussman/mathslop/blob/main/papers/odd-perfect-numbers/16-Distribution/Distribution-Lab.zip)

**The odd perfect number problem remains open here.** We looked for an upper bound contradicting the [previous lower bound on the number of surviving recipients](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation/WIDTH.md). We found no such upper bound. The main draft gives a reason the most direct arguments could fail.

## An infinite system passes the prime equations

Suppose $p^a$ is one component of an odd perfect number. Factor its divisor sum $1+p+\dots+p^a$. Regard a factor $q$ as a delivery from $p$ to $q$. Every odd prime must receive exactly as many copies as its exponent. There must be one copy of 2 overall.

The [directed construction](Returns.md) proposes a countable system of **actual primes and finite exponents** satisfying four conditions simultaneously.

1. Every odd prime receives exactly the right number of copies, including zero for primes outside the system.
2. Exactly one copy of 2 is produced.
3. The convergent product of the individual abundancies equals 2.
4. Every prime can reach every other prime along directed deliveries.

The construction runs two queues. It chooses a prime still needing an exponent and a second prime still missing a copy. A new prime closes a directed path between them. The main analytic issue is keeping the other factors of those geometric sums from using up the remaining abundancy. Section 3 handles that issue by averaging over primes in a fixed progression. The [simpler tree](tree/README.md) develops the product argument without the directed return requirement.

An infinite list of prime powers cannot be multiplied to obtain a positive integer. The construction also gives nested **finite** integers with strongly connected graphs whose ratios approach two from below. For every fixed prime its balance equation eventually holds forever. At each finite stage some equations still fail. Swapping those two quantifiers would invalidate the argument.

## What a finite proof can use

Follow an individual prime copy back to a uniformly chosen supplier copy. In the strongly connected setting above, the draft proves that this walk has a stationary probability distribution **if and only if the support is finite**. The finite graph always has one. In the infinite construction the probability assigned to any fixed prime in the finite approximations tends to zero, when unfilled copies are given self-loops.

This singles out a direction for a proof. Derive an arithmetic constraint on the stationary probabilities that is incompatible with simultaneous exact balance in a finite graph. Simply forcing directed cycles is insufficient for the countable system. A uniform bound on rank for actual finite odd perfect numbers would yield finiteness by the second paper. Excluding isolated examples would require further work.

## How much independence is necessary?

Two primes may receive many factors in exactly the same proportions. Counting independent valuation rows tests this possibility. A row records how many times each prime occurs in a geometric sum.

| Draft | Proposed conclusion |
|---|---|
| [Cost of changing factors](Cost.md) | On any unbounded family, rank must grow even after adding or deleting factors costing up to $(1-\epsilon)\log p$ at each ordinary source. This survives bounded deletions and arbitrary choices of a nontrivial length dividing the exponent plus one. |
| [Quantitative rank](ceiling/README.md) | For full ordinary rows of rational rank $r$, $\log^*N\le2r+\log^*(r+2)+O(1)$. The rate is extremely slow. Section 7 permits signed integer errors. |
| [Reciprocal tail](tail/README.md) | Sources whose outputs have a large low-rank part and a small cofactor satisfy a uniform sparsity estimate across lengths. |
| [Directed paths](bounded/README.md) | If a bounded prime length can be chosen at every remaining ordinary vertex, arbitrarily many disjoint paths of any fixed length must occur in a fixed finite range of primes, for sufficiently large hypothetical examples. |

When the smallest prime $Y$ grows, [Theorem B](Cost.md) also proposes that after deleting as many as $c\log Y/\log\log Y$ complete prime powers for sufficiently small $c>0$, the remaining product $Z$ must satisfy
$$
                    \log\gcd(Z,\sigma(Z))\gg Y^2\log Y .
$$
This addresses cancellation inside the remainder. The earlier [Horizon draft](https://github.com/jacobalansussman/mathslop/blob/3a2ae83fe5d165414055a608acf708ad36a51416/papers/odd-perfect-numbers/05-Harmonic/Horizon.pdf) already bounds the total size of $N$ on that scale.

## What was tested

The [adaptive search](learn.py) selects a column projection and a conflict-removal policy, then recursively refines sets of output primes. In one test the [independent certificate audit](run.py) verifies rank at least 119 for 120 inputs under all $2^{120}$ choices of length 3 or 5, even allowing edits of one eighth of each row's log weight. Those individual sums need not balance each other. The training scores, tie, limitations and controls are in [the experiment note](Learning.md).

The [cycle test](cycles.py) checks actual geometric sums in three finite strongly connected examples and computes stationary probabilities exactly with self-loops. The [tree test](tree/check.py) verifies all demands through distance two from 13 in an 87-vertex example. The [run log](replay.log) also records signed edits, congruences, minors and graph checks. These calculations do not certify the proofs involving primes of unbounded size. No formal verification or priority claim is made.

## Reproduce

Run from this directory or the extracted archive with Python 3.12 and the standard library.

~~~sh
python3 -B run.py
~~~

This compares regenerated [data](results.json) byte for byte, verifies the rank certificates using gcds, and runs the companion checks. Adding the optional --write flag rewrites the data. The optional tree search uses SymPy 1.14 and can be replayed with the command below.

~~~sh
python3 -B tree/generate.py | cmp - tree/witness.json
~~~

Run pdfLaTeX twice on [Balance.tex](Balance.tex) and [Rank.tex](Rank.tex) for the two papers. The archive contains every file here except itself.

