# Sources for What the height can see

[Paper](Height-tests.pdf) · [Project summary](README.md) · [Checks](source/)

## The height in the readable Lean rewrite

We use [Luke Sernau’s abc-lean at 6b1a33c1a329](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). [Andrew Sutherland’s verification report](https://math.mit.edu/~drew/abc-lean/) covers the upstream statements. The new arguments here have not been formalized.

| Pinned source | Role in this draft |
| --- | --- |
| [Defs.lean L79–93](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Defs.lean#L79-L93) | Height of a definable subspace and the kernel inequality used in Theorem 1. The ambient coordinate type stays fixed. |
| [Main.lean L43–51](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Main.lean#L43-L51) | The row mass and the logarithmic size including the extra one. |
| [BuiltFrom.lean L34–65](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Lattices/BuiltFrom.lean#L34-L65) | Definable objects and their intersection with kernels of integral equations. |
| [Defs.lean L32–49](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Lattices/Defs.lean#L32-L49) | Local lattices. The annihilator condition is used only at precision equal to a positive valuation. |
| [Defs.lean L70–77](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Lattices/Defs.lean#L70-L77) | The global index sums normalized log norms times truncated indices. |
| [Basic.lean L120–134](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/Basic.lean#L120-L134) | Normalization of the volume of a ball. |
| [IntegralStructure.lean L48–84](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L48-L84) | Volume, integral map compatibility, the zero lattice and the truncated image index. |
| [IntegralStructure.lean L154–165](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L154-L165) | Monotonicity allows a single depth for the finitely many primes in the lower bound. |
| [Lipschitz.lean L95–116](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L95-L116) | The later filtration height is a Lipschitz envelope. Nonnegativity here refers to the unmoved height. |
| [Lipschitz.lean L476–482](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L476-L482) | The product formula with a local sum. Section 14 uses the three-term gain with the sign shown here. |
| [Lipschitz.lean L614–626](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L614-L626) | Zero height of information points and of opposite information points. |
| [Main.lean L55–69](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean#L55-L69) | Role of order, degree, annihilators and digit heights. |
| [Main.lean L116–126](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean#L116-L126) | Coordinate weights and their normalization in the chosen Witt model. |
| [Main.lean L274–293](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/FractionHeight/Main.lean#L274-L293) | The fraction estimate uses small interpolants, uniform digit tuples and a divisor pairing. Its terms differ from the determinant ideals in this draft. |

## The row bound in project 13

The finite calculation on page 14 uses the rational specialization in [One height across all primes, Section 9](../adelic-geometry/One-height.pdf). The following are the corresponding inputs in the [readable edition of Alpöge, Anonymous and Claude](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields).

| Pinned source | Role in this draft |
| --- | --- |
| [ArithmeticGaussianGeometry.lean L44–51](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L44-L51) | The bound compares accumulated prime defects to a common row allocation. |
| [PartitionPathsAndColumnAxioms.lean L138–147](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/PartitionPaths/PartitionPathsAndColumnAxioms.lean#L138-L147) | Row and column marginals, support and the entropy term. All positive weights in the diagonal example are one. |

## Analytic inputs

[Bringmann, Jennings-Shaffer and Mahlburg, *On a Tauberian theorem of Ingham and Euler–Maclaurin summation*](https://arxiv.org/pdf/1910.03036v3). Theorem 1.2 gives the constant term for each shifted progression. Equation (1.3) of Theorem 1.1 gives the cumulative count. Section 10 checks the required complex-sector estimate. Real-axis growth alone would leave a gap.

## What we supply

The coordinate family and binomial basis are described in [When do digits force derivatives?](../digit-jets/). We supply the integer maps, exterior pairings, graph comparison, rank thresholds and inverse formula. The graphs are new tests inserted into the finite height law. A comparison between their costs and the height gains of the published digit points remains an additional hypothesis.
