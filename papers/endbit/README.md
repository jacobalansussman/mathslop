# EndBit and classical decoding

This series asks whether an ordinary decision problem with a quantum algorithm and short classical witnesses can be proved to require superpolynomial deterministic time. These are AI-assisted research drafts for review. **The separation of P from NP ∩ BQP is open.** A finite check tests the cases in the program. It cannot verify a general asymptotic statement.

| Order | Research note | Main result and scope | Reproduce |
| --- | --- | --- | --- |
| 1 | [Recursive algebraic access and quantum decision problems](Recursive-oracles.pdf) | A separation relative to a specially chosen oracle and bounds on decoding fixed observations | [Source and checks](Recursive-oracles-checks.zip) |
| 2 | [The geometry of decoding with explicit inputs](Decoding-geometry.pdf) | An explicit lower bound for a restricted circuit model and a polynomial-time bypass for the same function | [Source and checks](Decoding-geometry-checks.zip) |
| 3 | [Shared information and certified quantum paths](Shared-reuse.pdf) | A tradeoff for unrestricted reuse, the definition of EndBit and examples that remain classically easy | [Source and checks](Shared-reuse-checks.zip) |
| 4 | [Transport between tensor trees in EndBit](EndBit-transport.pdf) | Recursive Pauli symmetry reduction, changing-tree simulation and lower bounds for following the states | [Source and checks](EndBit-transport-checks.zip) |
| 5 | [Erasing intermediate states in EndBit](EndBit-erasure.pdf) | A linear-weight lower bound for local equations without bounds on cross-time values, a constant-weight shortcut with bounds and a recursive sign test | [Source and checks](EndBit-erasure-checks.zip) |
| 6 | [Compression and lower bounds from the same cuts](EndBit-duality.pdf) | Matching rates for repeated tables with adaptive branches, a parity tradeoff and a width test for EndBit | [Source and checks](EndBit-duality-checks.zip) |
| 7 | [When cancellation beats entropy width](EndBit-cancellation.pdf) | An exponential advantage for overlapping trees, matching rates in a symmetric pairing model and a spectral test for general layouts | [Source and checks](EndBit-cancellation-checks.zip) |
| 8 | [The small eigenvalues that carry the answer](EndBit-spectrum.pdf) | A sharp cost versus cancellation curve for symmetric pairings, the spectrum carrying the target and a stronger bound for unrestricted tree sums | [Source and checks](EndBit-spectrum-checks.zip) |
| 9 | [Breaking symmetry across spectral layers](EndBit-layers.pdf) | A joint lower bound, an exact split beating the symmetric pairing optimum and a convex reduction for uncorrelated corrections | [Source and checks](EndBit-layers-checks.zip) |
| 10 | [Coordinating corrections across spectral layers](EndBit-groups.pdf) | Grouped sampling beats the wordwise floor inside the original pairing span. Includes a stronger lower bound and a convex dual for all three trees | [Source and checks](EndBit-groups-checks.zip) |
| 11 | [The geometry of compatible corrections](EndBit-membership.pdf) | Exact reachability and zero-height thresholds for three trees, a recursive word bound and the five-round pairing diamond | [Source and checks](EndBit-membership-checks.zip) |
| 12 | [How close to free can a correction get?](EndBit-near.pdf) | Matching rates on sublinear central bands, a dimension bound, a five-round lower certificate and an unrestricted cancellation exponent floor of 0.09942 | [Source and checks](EndBit-near-checks.zip) |
| 13 | [Coordinating the layers outside the central band](EndBit-escape.pdf) | Exact minimum energy on one layout, a formula for the cost of assembling fixed row spaces, and a new upper bound of 0.12270 at the reference rank rate | [Source and checks](EndBit-escape-checks.zip) |

**Correction to Note 10.** [Note 13, p. 15](EndBit-escape.pdf) restores the missing factor $49^i$ in the second variance sum on p. 8 of Note 10. Use its corrected finite estimates and the included `corrected10.py`. The final asymptotic estimate on p. 14 of Note 10 already allowed the larger term. The current interval for the unrestricted cancellation exponent is $[0.09942,0.12270]$. The lower bound above 0.14564 in Note 13 concerns a restricted family of prescribed averages.

Start with pages 6–8 of note 3 for the precise input checks and quantum upper bound. Each archive includes its own instructions. The [recursive arithmetic tensor geometry series](../recursive-atg/) gives related work on proof representation and tensor rank.

[The Geometry of Mathematical Representations](../geometry-of-representations/) takes up the distinction in note 6 between representing a table and computing one answer. Its first note measures how much information to save when the later query is unknown.
