# Where to check the reconstruction

Each row points to a pinned file and line inspected for this note. The accompanying [manifest](source/locations.json) gives the Git blob identifiers. The [source verifier](source/verify_sources.py) works with local checkouts at these revisions. It checks bytes and line anchors only. For proof checking see the [AAC report](https://math.mit.edu/~drew/alpoge-anon-claude/), [Sernau report](https://math.mit.edu/~drew/abc-lean/) and [OpenAI report](https://math.mit.edu/~drew/abc/).

The numbers below are used throughout the paper. In the first edition, modules M32461 (arithmetic object), M69616 (matrix test), M70586 (height transfer) and M30189 (application) correspond to entries 5, 7, 8 and 9. Compare the [module map](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/names/final-modules.tsv) with [Ulam.AI §18](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=53). Names in the readable edition are editorial. The structure fields and their mathematical uses carry the evidence.

## AndrewVSutherland/alpoge-anon-claude

[Revision 91ea0fd91b5f](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14)

| No. | Source | Use |
| --- | --- | --- |
| 1 | [SystemsOfSubmodules.lean L13](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/SubmoduleSystems/MeasuredSystems/SystemsOfSubmodules.lean#L13) | Admissible subspaces, matrix images and preimages |
| 2 | [MeasuredSubmoduleSystem.lean L18](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/SubmoduleSystems/MeasuredSystems/MeasuredSubmoduleSystem.lean#L18) | Relative dimension under a matrix |
| 3 | [FiniteMassSubmoduleSystemSub.lean L22](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/SubmoduleSystems/MeasuredSystems/FiniteMassSubmoduleSystemSub.lean#L22) | Modular rank, strict monotonicity and the rank metric |
| 4 | [GaussianGeometry.lean L23](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/GaussianModels/GaussianGeometry.lean#L23) | Gaussian filtration data and rank one normalization |
| 5 | [ArithmeticGaussianGeometry.lean L26](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L26) | Global model, places, prime defect and reduction |
| 6 | [ArithmeticGaussianGeometry.lean L58](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L58) | Reduction commutes with direct sums |
| 7 | [ScalarColumnImage.lean L22](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/AbcPolynomialMethod/AllDegreesAbc/ScalarColumnImage.lean#L22) | Frobenius acts on every entry of the testing matrix |
| 8 | [SchemeBranchSmoothCurveIntegralData.lean L57](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/GaussianGeometryMethod/AllDegreesFormSteps/SchemeBranchSmoothCurveIntegralData.lean#L57) | A height transfer consumes existence of a model with the symmetry |
| 9 | [LinLtOrGe.lean L22](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/NumberFieldAbc/NumberFieldGaussianGeometry/LinLtOrGe.lean#L22) | Application to the bounded-degree calculation |
| 10 | [AbcInequalityRationalsProved.lean L16](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/AbcInequalityRationalsProved.lean#L16) | Separate rational endpoint of project 11 |
| 11 | [RationalAbcTheorem.lean L35](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean#L35) | Assembly for the rational inequality |

## lsernau/abc-lean

[Revision 6b1a33c1a329](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16)

| No. | Source | Use |
| --- | --- | --- |
| 12 | [Main.lean L116](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Main.lean#L116) | Non-tree wire metric |
| 13 | [Main.lean L133](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L133) | Geodesic functional and Liouville bound |
| 14 | [Main.lean L134](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Main.lean#L134) | Local log volumes |
| 15 | [Defs.lean L52](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Defs.lean#L52) | Lattices and the three height laws |
| 16 | [Main.lean L83](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Main.lean#L83) | Existence over number fields |
| 17 | [Main.lean L105](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Main.lean#L105) | A spectral measure for digit weights |
| 18 | [Main.lean L476](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Main.lean#L476) | Reduction of the lifted point at full norm |
| 19 | [Main.lean L166](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean#L166) | Passage to characteristic p |
| 20 | [Chart.lean L54](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/Chart.lean#L54) | Permitted centres and integer exponents |
| 21 | [Chart.lean L98](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/Chart.lean#L98) | Denominator in a chart |
| 22 | [WittVanishingOnLine.lean L88](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/WittVanishingOnLine.lean#L88) | Valuation test in the two-coordinate obstruction |
| 23 | [WittVanishingOnLine.lean L637](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/WittVanishingOnLine.lean#L637) | Conversion of differential cost to a radical bound |
| 24 | [SlopeTwo.lean L160](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/SlopeTwo.lean#L160) | Two-centre support restrictions |
| 25 | [AuxiliaryPolynomial.lean L92](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/AuxiliaryPolynomial.lean#L92) | Growing depth with a bounded weight surplus |
| 26 | [SlopeOne.lean L174](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/SlopeOne.lean#L174) | Explicit slope-one theorem |
| 27 | [Abc.lean L38](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Abc.lean#L38) | Classical finiteness statement |
| 28 | [CastelnuovoSeveri.lean L111](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/CastelnuovoSeveri.lean#L111) | Prime correlation inequality |
| 29 | [Main.lean L291](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/TangentVectors/Main.lean#L291) | Short tangent alternative |
| 30 | [Main.lean L146](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Derivations/Main.lean#L146) | Bounded relations and tangent vectors |

## openai/math

[Revision d8a83e95f278](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676)

| No. | Source | Use |
| --- | --- | --- |
| 31 | [Main.lean L63](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Main.lean#L63) | Classical abc endpoint |
| 32 | [main.tex L703](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L703) | Integral probes, Witt coordinates and jets |
| 33 | [main.tex L3412](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L3412) | Arithmetic tensor geometry in the direct route |

## MathSlop reading

- [Research goal](https://github.com/jacobalansussman/mathslop/blob/c8e3352aee8b6999008ac13a9f3bda29a0c5b1b8/RESEARCH-GOAL.md) and [optimal representations](https://github.com/jacobalansussman/mathslop/tree/c8e3352aee8b6999008ac13a9f3bda29a0c5b1b8/papers/geometry-of-representations/) motivate the equivalence relation defined by future operations.
- [Recursive ATG](https://github.com/jacobalansussman/mathslop/tree/c8e3352aee8b6999008ac13a9f3bda29a0c5b1b8/papers/recursive-atg/) motivates retaining the joint rank information through composition.
- [The analytic geometry of proofs](https://github.com/jacobalansussman/mathslop/tree/c8e3352aee8b6999008ac13a9f3bda29a0c5b1b8/papers/analytic-geometry-of-proofs/) motivates asking what changes of a proof can be detected.
- [The geometry of learning](https://github.com/jacobalansussman/mathslop/tree/e725cef03c2c8482eda46d7b4e9d99f9687d03ac/papers/geometry-of-learning/) motivates restricted probes and lower bounds on identifiability.

