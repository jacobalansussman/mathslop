# Recursive arithmetic tensor geometry

These notes explore when many local parity checks can be replaced by a short, deterministic proof. Start with the latest note for the current results or follow the development in order. Each archive contains the finite checks for its PDF and a README with instructions.

**Status** — AI-assisted mathematical drafts, 21 December 2026. Please treat the general arguments as open for review. The examples do not establish an unrestricted complexity class collapse.
See also [The Geometry of Mathematical Representations](../geometry-of-representations/), a separate series on which distinctions must survive compression and how to compare the costs of different representations.

| # | Research note | Focus | Reproduce |
| --- | --- | --- | --- |
| 1 | [Static sum-check and arithmetic tensor geometry](ATG-and-static-sum-check.pdf) | A structured family of exact Boolean sums | [Checks ZIP](ATG-certificate-checks.zip) |
| 2 | [Recursive tensor certificates and the cost of proof](Recursive-ATG-certificates.pdf) | Accounting for the complete proof | [Checks ZIP](Recursive-ATG-checks.zip) |
| 3 | [When recursive tensor proofs stay polynomial](Recursive-tensor-proof-bounds.pdf) | A sufficient condition and its numerical limit | [Checks ZIP](Recursive-tensor-checks.zip) |
| 4 | [Finding simpler representations of transformations](Observable-transformations.pdf) | Finite Boolean dynamics and representation size | [Checks ZIP](Observable-transformation-checks.zip) |
| 5 | [Recursive rank and one-sided proofs](Recursive-rank-and-safety.pdf) | Rank growth with depth and safety predicates | [Checks ZIP](Recursive-rank-checks.zip) |
| 6 | [Local-to-global bounds for one-sided proofs](Local-to-global-compatibility.pdf) | Compatibility of witnesses across cuts | [Checks ZIP](Local-to-global-checks.zip) |
| 7 | [Intrinsic symmetry and algebraic closure](Intrinsic-symmetry-and-closure.pdf) | Joint errors, fixed error spaces and closure | [Checks ZIP](Intrinsic-symmetry-checks.zip) |
| 8 | [When parity identities recur](When-parity-identities-recur.pdf) | Exchange symmetry, finite return rules and two-layout repairs | [Checks ZIP](Parity-recurrence-checks.zip) |
| 9 | [Opposite contractions and two cuts](Opposite-contractions.pdf) | Testing split cost without separate symmetry | [Checks ZIP](Opposite-contractions-checks.zip) |
| 10 | [Recovering symmetry in tensor splits](Recovering-symmetry.pdf) | From opposite contractions to separately invariant decompositions | [Checks ZIP](Symmetry-transfer-checks.zip) |
| 11 | [Four values and two cuts](Four-values-and-two-cuts.pdf) | Local parity tests and a polynomial or exponential cost dichotomy for fixed linear representations | [Checks ZIP](Four-values-checks.zip) |
| 12 | [Exchange operators under composition](Exchange-operators.pdf) | A path criterion for preserving nilpotence at arbitrary recursion depth | [Checks ZIP](Exchange-composition-checks.zip) |
| 13 | [When tensor crossings cancel](Crossing-cancellation.pdf) | Shared gates, hidden symmetries and a constructive test for surviving crossings | [Checker and tests](Crossing-cancellation-checks.zip) |
| 14 | [Tensor obstructions and proof systems](Proof-obstructions.pdf) | Matching certificates, proof simulation and the cost of intermediate tensors | [Checks ZIP](Proof-obstructions-checks.zip) |
| 15 | [Changing proof trees](Changing-proof-trees.pdf) | Sharp bounds on local tree changes and the tradeoff between proof width and weakening | [Checks ZIP](Changing-proof-trees-checks.zip) |
| 16 | [What a proof can forget](What-a-proof-can-forget.pdf) | Weakening operators, proof search and parity conditions for discarding information | [Checks ZIP](What-a-proof-can-forget-checks.zip) |
| 17 | [Ordering weakening operators](Ordering-weakening-operators.pdf) | Optimal affine ordering, recursive rank bounds for whole proofs and exponential limits of sparse messages | [Checks ZIP](Ordering-weakening-operators-checks.zip) |
| 18 | [Choosing a proof space](Choosing-a-proof-space.pdf) | Selecting equations by round count, bounding intermediate tensor widths and using symmetry | [Source and checks](Choosing-a-proof-space-checks.zip) |
| 19 | [Enlarging a proof language](Enlarging-a-proof-language.pdf) | Collective obstructions, quadratic graph proofs and a seven-batch certificate on 32-bit origins | [Certificate, source and checks](Enlarging-a-proof-language-checks.zip) |
| 20 | [Eliminating witnesses](Eliminating-witnesses.pdf) | Sharp bounds on witness counts, a quadratic width bound for one orbit and the bit pigeonhole principle | [Source and checks](Eliminating-witnesses-checks.zip) |
| 21 | [Two witness orbits](Two-witness-orbits.pdf) | A polynomial width bound via intersection boxes and signed counts, with a three-profile counterexample to the test | [Compiler, source and checks](Two-witness-orbits-checks.zip) |
| 22 | [Selecting orbit representatives](Selecting-orbit-representatives.pdf) | Projection for every fixed number of witness orbits, automatic symmetry discovery and a lower bound for all output trees | [Compiler, source and checks](Selecting-orbit-representatives-checks.zip) |
| 23 | [Counting witness orbits](Counting-witness-orbits.pdf) | Sharp fixed-orbit width exponent via Witt vectors and a compiler for nested histogram symmetries | [Compiler, source and checks](Counting-witness-orbits-checks.zip) |
| 24 | [A quadratic barrier for vtree rotations](Vtree-rotation-barrier.pdf) | A proposed negative answer to the constant-factor question in [Factor Rank, §8](https://arxiv.org/abs/2611.10842v2), with exact minimum peak and a proof for individual bits | [Source and checks](Vtree-rotation-barrier-checks.zip) |
| 25 | [A counterexample to the vtree product bound](Vtree-product-bound.pdf) | A proposed cubic lower bound for the rotation question in [Factor Rank, Proposition 6.3 and §8](https://arxiv.org/abs/2611.10842v2), with two finite enumerations | [Proof checks and source](Vtree-product-bound-checks.zip) |
| 26 | [Transitive witness groups](Transitive-witness-groups.pdf) | Depth-independent width for nested witness symmetries via fractional covers, with a correction to draft 23’s comparison code | [Compilers, source and checks](Transitive-witness-groups-checks.zip) |
| 27 | [Balanced contractions](Balanced-contractions.pdf) | Sharp fixed-orbit width for independent transitive blocks via balanced cut ranks and weighted Smith factors, with a fractional sumset corollary | [Compilers, source and checks](Balanced-contractions-checks.zip) |
| 28 | [A fractional Plünnecke inequality for different summands](Fractional-Plunnecke.pdf) | Two proposed proofs of Madiman, Marcus and Tetali’s Conjecture 3.8, by entropy and by finite-set growth | [Source, audit and checks](Fractional-Plunnecke-source.zip) |
| 29 | [One coupling for fractional Plünnecke inequalities](One-coupling.pdf) | Entropy proof of Conjecture 3.8 with a [Lean 4 formalization](One-coupling/) and a [separate statement](One-coupling/Statement.lean) | [Verification bundle](One-coupling-verification.zip) |
| 30 | [Pair cuts and fractional covers of tensor ranks](Pair-cuts.pdf) | Proposed criterion over any field for a pair of sites versus the rest, with an exact seven-site separation certificate | [Source and checks](Pair-cuts-checks.zip) |
| 31 | [Three against three in the Schmidt-rank cone](Three-by-three.pdf) | Two projection inequalities and a reduction of the six-site graph description to one unresolved seven-term bound | [Source and checks](Three-by-three-checks.zip) |
| 32 | [Overlapping projections and the six-party Schmidt-rank cone](Overlap.pdf) | Using Euclidean prices to obtain a coefficient of 3.442269, with a barrier for the vector tests and a criterion for linear dependence on signs | [Source and checks](Overlap-checks.zip) |
| 33 | [The cubic Fourier coefficient in the six-party Schmidt-rank problem](Cubic.pdf) | Exact scalar optimization, a paired inequality for tensors and a limitation of a common seminorm on placements | [Source and checks](Cubic-checks.zip) |
| 34 | [Invertible witnesses for tensor rank inequalities](Invertible.pdf) | Reduction to invertible maps, recursive splitting and a quantitative lifting criterion for the cubic obstruction | [Source and checks](Invertible-checks.zip) |
| 35 | [Compatible projections in the six-party rank problem](Compatible.pdf) | Optimal separate compression, a joint bound via filtrations and two obstructions on tensor powers | [Source and checks](Compatible-checks.zip) |
| 36 | [A seven-term flattening inequality at small target rank](Layers.pdf) | Sharp fourth power through target rank eight in arbitrary dimensions, and at any target rank if BC or EF has rank at most two | [Source and checks](Layers-checks.zip) |
| 37 | [Two filtrations of one invertible tensor](Flags.pdf) | Two-layer criteria, recursion on triangular blocks and all flag lengths for sn at most eleven in the invertible format | [Source and checks](Flags-checks.zip) |
| 38 | [Lifting two filtrations through a shared tensor factor](Bridge.pdf) | Compatible input restrictions, a commuting projection criterion and an exponential loss for canonical output prefixes | [Source and checks](Bridge-checks.zip) |
| 39 | [A six-party rank inequality with two distinguished qubits](TwoCuts.pdf) | Exponent four for invertible targets with A and D of dimension two, arbitrary remaining dimensions, and a recursion for triangular blocks | [Source and checks](TwoCuts-checks.zip) |
| 40 | [Shared subspaces and a six-party rank inequality](SharedPlanes.pdf) | Exponent four for invertible targets with equal distinguished dimensions through three, and in dimension four with full AD support | [Source and checks](SharedPlanes-checks.zip) |
