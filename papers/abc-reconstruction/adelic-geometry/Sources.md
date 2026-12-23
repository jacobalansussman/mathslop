# Sources and verification boundaries

The links below point to the versions used for [One height across all primes](One-height.pdf). Page numbers refer to the MathSlop draft.

## OpenAI's comparison theorem

[Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026), 14 December 2026 edition. The links use commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.

| Upstream lines | Use |
| --- | --- |
| [121–185](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L121-L185) | Placed tensors, restriction, direct sum, the width parameter and tensor functionals |
| [187–245](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L187-L245) | The simultaneous comparison assumed on pages 4–5 |
| [256–274](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L256-L274) | Two-site Smith formula from which page 6 computes the scale derivative and exterior powers |
| [294–311](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L294-L311) | Entry estimates used to pass from rational to local frames |

The forward implication of Theorem 2 assumes this comparison. The determinant criterion, row inequality and tensor symmetry argument have separate proofs. We did not independently verify the upstream comparison theorem.

## Alpöge, Anonymous and Claude

Project 13 in [Andrew Sutherland’s readable Lean edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields), revision `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`. Names are editorial. The [verification report](https://math.mit.edu/~drew/alpoge-anon-claude/) concerns those upstream developments.

| Upstream lines | Use |
| --- | --- |
| [ArithmeticGaussianGeometry, 26–43](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L26-L43) | Realization at each prime, direct sums, pullbacks and comparison with integer images |
| [ArithmeticGaussianGeometry, 44–51](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L44-L51) | The prime defect bound tested on pages 10–16 |
| [PartitionPathsAndColumnAxioms, 138–147](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/PartitionPaths/PartitionPathsAndColumnAxioms.lean#L138-L147) | Nonnegative supported row allocations with fixed column totals, weighted logarithm and entropy |
| [GaussianGeometry, 23–42](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/GaussianModels/GaussianGeometry.lean#L23-L42) | Gaussian chains, scaling, lifts and powers still to be matched in a full comparison |

For the finite model, the initial diagonal columns carry the fractions of dimension already occupied in their respective rows. Each additional column carries the dimension gained at that step divided by the internal dimension. The local relative size is the prime valuation of the resaturation index divided by that same dimension. These substitutions give equation (4). Theorem 6 proves (4) under an additional height hypothesis in this model. The upstream Lean statement applies to the step subspaces in its own arithmetic geometry.

## Context and related work

- [Ulam.AI, Shtukas over Spec Z](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) gives the prior interpretation, especially Sections 5 and 15–18.
- [Frobenius at every depth](https://github.com/jacobalansussman/mathslop/tree/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/abc-reconstruction/absolute-shtuka) is the preceding MathSlop draft. The determinant criterion does not rely on its abstract module-realization theorem.
- [Recursive arithmetic tensor geometry](../../recursive-atg/) and [the geometry of mathematical representations](../../geometry-of-representations/) motivate the questions about reuse, hidden directions and common choices.
- [On Geodesically Convex Formulations for the Brascamp–Lieb Constant](https://arxiv.org/abs/1804.04051) and [Simultaneous rational approximation to successive powers of a real number](https://arxiv.org/abs/2109.14141) provide background on methods. We claim no novelty for general convexity, height or exterior algebra tools.
