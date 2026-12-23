# Source guide for What survives reduction

The questions here concern the logical dependencies visible in the public development. A structure field states a condition. An existence proof must construct an instance satisfying that condition. Reading those two layers separately avoids treating an assumption at one stage as a conclusion of an unrelated symmetry argument.

## Lean dependency trace

The links point to project 13 of [Andrew Sutherland’s readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields) of the Alpöge–Anonymous–Claude release, revision `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`. Names in this edition are editorial. The [independent verification report](https://math.mit.edu/~drew/alpoge-anon-claude/) concerns upstream Lean targets. We read the following sources and did not rebuild that project.

| Paper key | File and lines | What to inspect |
| --- | --- | --- |
| L1 | [ArithmeticGaussianGeometry.lean · 26–63](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L26-L63) | Local realization, product inequality at 44–51, then the rank-preserving reductions and the bound on image loss at 60–63. |
| L2 | [PartitionPathsAndColumnAxioms.lean · 138–181](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/PartitionPaths/PartitionPathsAndColumnAxioms.lean#L138-L181) | Allocation constraints, weighted entropy and shift subgradients. The finite-prime comparison is the field called `star` at 179–181. |
| L3 | [HpurePure.lean · 107–174](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/HpurePure.lean#L107-L174) | The truncation estimate at 107–126, the invocation of `star` at 149, and the subgradient and local-error comparisons. |
| L4 | [MatrixLeENNReal.lean · 17–37](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/MatrixLeENNReal.lean#L17-L37) | The sum over all primes comes from the compact allocation argument and the limit over the truncation parameter. |
| L5 | [SurjectiveIffValuation.lean · 36–68](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/SurjectiveIffValuation.lean#L36-L68) | Construction of the arithmetic structure. Line 55 fills `primeDefectBound` using the preceding result. The reduction and its estimate are installed separately. |
| Context | [GaussianGeometry.lean · 23–42](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/GaussianModels/GaussianGeometry.lean#L23-L42) | Gaussian chain, bivariate step, scaling, disjoint addition, lift and replication requirements. Sections 12–13 of our paper isolate only specific tests. |
| Compactness | [Matrix.lean · 17–82](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/Matrix.lean#L17-L82) | Compactness and attainment argument used at the step where the finite-prime estimates are combined. |

The proof trace in the note begins at the shifted comparison as an input. It does not establish how the original authors discovered their argument. Our finite rank test is a consequence of the realization, product and reduction requirements. We have not established that the test implies those requirements.

## Other references

- [Ulam.AI, Shtukas over Spec Z](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), especially Definitions 5.2 and 5.3, Proposition 5.4, and the distinction between reduction and integral image in Section 15.
- [Inclusion Matrices and Chains](https://arxiv.org/abs/0709.3144) and [Resilience of ranks of higher inclusion matrices](https://doi.org/10.1007/s10801-017-0791-1), Theorem 8, for inclusion ranks and integral bases. Section 5 proves the special formula used here.
- [Lucas’ theorem and its generalizations](https://arxiv.org/abs/1409.3820) for binomial coefficients in characteristic p. Section 5 derives the digit identity directly.
- [Four spaces break the bound](https://github.com/jacobalansussman/mathslop/tree/b9ac3fc703550a4468c6297a094ff9543ff4ff42/papers/abc-reconstruction/kernel-obstruction), Sections 3–8, for the integral determinant, telescoping and limiting constant.
- [One height across all primes](https://github.com/jacobalansussman/mathslop/tree/dde6d4e7074f1ac17060b59b119c9bc6e9248dce/papers/abc-reconstruction/adelic-geometry), Sections 9–11, for the recursive height and entropy estimate.

## Limits of the comparison

The four measured filtrations pass the stated tests for bivariate Gaussian tails and Frobenius invariance. Interpreting their labels as disjoint would contradict the higher independence requirement. The example has no asserted realization as an arithmetic Gaussian geometry or an absolute shtuka.

The independent permutations of the three tensor lines in Theorem 7 are a symmetry of our majority family. We do not assume that they are required by the upstream coordinate action. All results in the note remain research drafts for review.
