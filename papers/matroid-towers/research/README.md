# Matroid tensor compatibility

These AI-generated research drafts concern [Section 8, Question 5(c) of Bérczi et al.](https://arxiv.org/pdf/2507.10709). Does a finite connected matroid whose rank survives every polymatroid tensor depth with the three-point line admit arbitrarily accurate normalized subspace representations over varying division rings?

**Status on 27 December 2026.** The unrestricted implication remains open in this project. The material includes exploratory reductions, candidate proofs for special cases and failed approaches. The earlier notes are preserved so dependencies can be audited. They have not received independent verification.

## One group word for all primes

[Paper, LaTeX and checks](all-primes/) · [Recursive SAC method note](../../recursive-sac/matroid-tensors/All-Primes.md)

The draft gives a single candidate in UTens excluding approximations in every fixed positive characteristic, even over varying division rings. Exact finite folded representations are excluded in all characteristics. Equation (2) isolates two remaining possibilities for approximations of this candidate, namely characteristic zero and positive characteristics tending to infinity. The prime-specific estimates do not settle Question 5(c).

## Expansion in every direction

[Paper, LaTeX and checks](expansion/) · [Recursive SAC method note](../../recursive-sac/matroid-tensors/Expansion.md)

In the draft a matroid approximable over the binary field forces uniform expansion in every direction through the marked point in every exact length representation. This rules out necessity of a small common transition cost. The same expansion can be imposed while retaining the full problem. Section 5 gives the remaining two-variable residual-rank test.

## Eighteen repeated incidences suffice

[LaTeX and checks](eighteen/) · [Recursive SAC method note](../../recursive-sac/matroid-tensors/Cyclic-program.md)

The five-line reduction can be restricted further. One extra point has the common transversal and exactly eighteen additional long lines missing the marked point. Its seventeen comparison operators after normalization must still be handled simultaneously. The second extra point can have arbitrarily many incidences.

## Rounding a skew polynomial action

[LaTeX and checks](ore-steps/) · [Recursive SAC method note](../../recursive-sac/matroid-tensors/Ore-steps.md)

The draft gives a sufficient condition at all widths for the five-line family. Each of the two extra points in a counterexample in the reduced family would have to lie on at least four long lines missing the marked point. Section 6 quantifies how far the associated maps would have to stay from actions of bounded transition cost. The general existence of suitable approximations remains open.

## Four and five lines through a point

[Paper, LaTeX and checks](five-lines/) · [Recursive SAC method note](../../recursive-sac/matroid-tensors/Point-lifting.md)

The draft proves field descent when at most four lines pass through a point in simple connected rank three. It reduces the unrestricted question to five lines through one point, with all but two points on three concurrent lines. Proposition 2.5 gives the remaining test in two matrices. Can the relative intersection of each projected basis kernel with the sum of the forced relations be made simultaneously arbitrarily small? The non-Pappus calculation identifies a commutator in one of these intersections. The general five-line question remains open.

## Two papers on the word problem

- [What a filtration loses in matroid tensor powers](section-curvature/) gives a single average test across division rings, a signed formula for the loss under a cut, and a sharp information cost on the three-point line. [Recursive SAC method note](../../recursive-sac/matroid-tensors/).
- [The cost of permuting positions in matroid word completions](permutation/) gives a lower bound on invariant completions and a strict gap for the non-Pappus matroid, whose unrestricted completions attain the optimum.

Each folder contains an AMS-LaTeX manuscript, a PDF, Python checks and a reproduction guide. The archive below preserves the preceding 80 papers.

## Start with the word problem

- [Scalar minrank growth and matroid tensor compatibility](papers/Matroid-Powers.pdf) compares the cost of two optimizations on the same words. Section 4 gives the direct tower construction. Section 5 states the missing subexponential bound.
- [Uniform approximation of matrix ranks](papers/Critical.pdf) gives a separate marked-pencil criterion and a uniformization result conditional on pointwise approximation.
- [The original tower project](../) includes the first paper and its review package.
- [Half-integral towers](Half-integral-towers.md) is an addendum to the coordinate approach.
- [All source and check files](Sources-and-checks.zip) are grouped by original review package. Each PDF appears once in the repository for each distinct typeset version. The archive maps the original PDF paths to the corresponding files.
- [Companion editions](editions/) include standalone AMS retypesettings in the Matroid-Powers-review source directory.

## Research sequence

| No. | Paper | Source directory |
| --- | --- | --- |
| 1 | [Matroid-Towers](../Matroid-Towers.pdf) | Matroid-Towers-review |
| 2 | [Tower-Coordinates](papers/Tower-Coordinates.pdf) | Tower-Coordinates-review |
| 3 | [Tower-Widths](papers/Tower-Widths.pdf) | Tower-Widths-review |
| 4 | [Regular-Towers](papers/Regular-Towers.pdf) | Regular-Towers-review |
| 5 | [Chains](papers/Chains.pdf) | Rank-certificates-review |
| 6 | [Free-Ranks](papers/Free-Ranks.pdf) | Rank-certificates-review |
| 7 | [Every-Multiple](papers/Every-Multiple.pdf) | Rank-certificates-review |
| 8 | [Growth](papers/Growth.pdf) | Growth-review |
| 9 | [Packing-Ranks](papers/Packing-Ranks.pdf) | Joining-review |
| 10 | [Joining](papers/Joining.pdf) | Joining-review |
| 11 | [Threshold](papers/Threshold.pdf) | Threshold-review |
| 12 | [Encoding](papers/Encoding.pdf) | Threshold-review |
| 13 | [Repair](papers/Repair.pdf) | Threshold-review |
| 14 | [Amalgamation](papers/Amalgamation.pdf) | Threshold-review |
| 15 | [Five-Operators](papers/Five-Operators.pdf) | Five-Operators-review |
| 16 | [Two-Copies](papers/Two-Copies.pdf) | Five-Operators-review |
| 17 | [Subspace-Cuts](papers/Subspace-Cuts.pdf) | Five-Operators-review |
| 18 | [Rotating-Kernels](papers/Rotating-Kernels.pdf) | Rotating-Kernels-review |
| 19 | [Affine-Rows](papers/Affine-Rows.pdf) | Rotating-Kernels-review |
| 20 | [Relation-Cuts](papers/Relation-Cuts.pdf) | Rotating-Kernels-review |
| 21 | [Shared-Relations](papers/Shared-Relations.pdf) | Rotating-Kernels-review |
| 22 | [Product-Spaces](papers/Product-Spaces.pdf) | Product-Spaces-review |
| 23 | [Two-Slices](papers/Two-Slices.pdf) | Product-Spaces-review |
| 24 | [Differential-Ranks](papers/Differential-Ranks.pdf) | Product-Spaces-review |
| 25 | [Four-Prefixes](papers/Four-Prefixes.pdf) | Four-Prefixes-review |
| 26 | [Graphs](papers/Graphs.pdf) | Four-Prefixes-review |
| 27 | [One-Relation](papers/One-Relation.pdf) | Four-Prefixes-review |
| 28 | [Cubic-Overlaps](papers/Cubic-Overlaps.pdf) | Cubic-Overlaps-review |
| 29 | [Cubic-Pencils](papers/Cubic-Pencils.pdf) | Two-Tails-review |
| 30 | [Coefficient-Spaces](papers/Coefficient-Spaces.pdf) | Two-Tails-review |
| 31 | [Two-Tails](papers/Two-Tails.pdf) | Two-Tails-review |
| 32 | [Inverse-Pair](papers/Inverse-Pair.pdf) | Two-Tails-review |
| 33 | [First-Tail](papers/First-Tail.pdf) | First-Tail-review |
| 34 | [Eight-Children](papers/Eight-Children.pdf) | Eight-Children-review |
| 35 | [Two-Marks](papers/Two-Marks.pdf) | Two-Marks-review |
| 36 | [Multiplier-Spaces](papers/Multiplier-Spaces.pdf) | Multiplier-Spaces-review |
| 37 | [Rank-Growth](papers/Rank-Growth.pdf) | Rank-Growth-review |
| 38 | [Flag-Costs](papers/Flag-Costs.pdf) | Flag-Costs-review |
| 39 | [Invariant-Flags](papers/Invariant-Flags.pdf) | Invariant-Flags-review |
| 40 | [Cyclic-Rows](papers/Cyclic-Rows.pdf) | Cyclic-Rows-review |
| 41 | [Reciprocal](papers/Reciprocal.pdf) | Reciprocal-review |
| 42 | [One-Third](papers/One-Third.pdf) | One-Third-review |
| 43 | [Plane-Curves](papers/Plane-Curves.pdf) | Plane-Curves-review |
| 44 | [Polynomial-Pencils](papers/Polynomial-Pencils.pdf) | Polynomial-Pencils-review |
| 45 | [Three-Columns](papers/Three-Columns.pdf) | Three-Columns-review |
| 46 | [Projected-Curves](papers/Projected-Curves.pdf) | Projected-Curves-review |
| 47 | [Seven-Directions](papers/Seven-Directions.pdf) | Seven-Directions-review |
| 48 | [Nine-Labels](papers/Nine-Labels.pdf) | Nine-Labels-review |
| 49 | [Uniform-Samples](papers/Uniform-Samples.pdf) | Uniform-Samples-review |
| 50 | [Three-Axes](papers/Three-Axes.pdf) | Three-Axes-review |
| 51 | [Binary-Budgets](papers/Binary-Budgets.pdf) | Binary-Budgets-review |
| 52 | [Fixed-Budgets](papers/Fixed-Budgets.pdf) | Fixed-Budgets-review |
| 53 | [Swap-Width](papers/Swap-Width.pdf) | Swap-Width-review |
| 54 | [Rank-Spectrum](papers/Rank-Spectrum.pdf) | Rank-Spectrum-review |
| 55 | [Dilation](papers/Dilation.pdf) | Dilation-review |
| 56 | [Relative-Cuts](papers/Relative-Cuts.pdf) | Relative-Cuts-review |
| 57 | [Swap-Orbits](papers/Swap-Orbits.pdf) | Swap-Orbits-review |
| 58 | [Rank-Envelope](papers/Rank-Envelope.pdf) | Rank-Envelope-review |
| 59 | [Swap-Tails](papers/Swap-Tails.pdf) | Swap-Tails-review |
| 60 | [Site-Expansion](papers/Site-Expansion.pdf) | Site-Expansion-review |
| 61 | [Stationary-Moments](papers/Stationary-Moments.pdf) | Stationary-Moments-review |
| 62 | [Periodic-Moments](papers/Periodic-Moments.pdf) | Periodic-Moments-review |
| 63 | [Graded-Actions](papers/Graded-Actions.pdf) | Graded-Actions-review |
| 64 | [Primitive-Growth](papers/Primitive-Growth.pdf) | Primitive-Growth-review |
| 65 | [Determinantal-Trees](papers/Determinantal-Trees.pdf) | Determinantal-Trees-review |
| 66 | [Trace-Rounding](papers/Trace-Rounding.pdf) | Trace-Rounding-review |
| 67 | [Sampled-Widths](papers/Sampled-Widths.pdf) | Sampled-Widths-review |
| 68 | [Truncated-Pencils](papers/Truncated-Pencils.pdf) | Truncated-Pencils-review |
| 69 | [Grid-Equality](papers/Grid-Equality.pdf) | Grid-Equality-review |
| 70 | [Three-Blocks](papers/Three-Blocks.pdf) | Three-Blocks-review |
| 71 | [Edge-Ranks](papers/Edge-Ranks.pdf) | Edge-Ranks-review |
| 72 | [Rational-Descent](papers/Rational-Descent.pdf) | Rational-Descent-review |
| 73 | [Socle-Two](papers/Socle-Two.pdf) | Socle-Two-review |
| 74 | [Global-Flags](papers/Global-Flags.pdf) | Global-Flags-review |
| 75 | [Refinement](papers/Refinement.pdf) | Refinement-review |
| 76 | [Shared-Error](papers/Shared-Error.pdf) | Shared-Error-review |
| 77 | [Incidence](papers/Incidence.pdf) | Incidence-review |
| 78 | [Hyperplanes](papers/Hyperplanes.pdf) | Hyperplanes-review |
| 79 | [Matroid-Powers](papers/Matroid-Powers.pdf) | Matroid-Powers-review |
| 80 | [Critical](papers/Critical.pdf) | Matroid-Powers-review |
