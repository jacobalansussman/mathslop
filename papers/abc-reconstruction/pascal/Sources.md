# Public inputs and limits of the comparison

[Paper](Pascal.pdf) · [Summary](README.md) · [Reproducibility files](source/)

## Interpolation in the Lean proof

We use [Luke Sernau’s rewrite of the Alpöge–Anonymous–Claude proofs](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) at the revision in [Andrew Sutherland’s verification report](https://math.mit.edu/~drew/abc-lean/). The verification concerns the upstream Lean statements. The arguments in this paper are separate.

| Pinned Lean source | Role |
| --- | --- |
| [Interpolant/Defs.lean L35–41](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Defs.lean#L35-L41) | Order, total degree, size and agreement with one value. |
| [Interpolant/Subrings.lean L80–89](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Subrings.lean#L80-L89) | Over the rationals the base interpolation theorem uses constants. |
| [Interpolant/Fractions.lean L34–51](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Fractions.lean#L34-L51) | The inverse congruence underlying Sections 1 and 2. The truncated representative in our paper is unique. |
| [Interpolant/Fractions.lean L59–80](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Fractions.lean#L59-L80) | The quantified existence statement for division and its bounds. |
| [Interpolant/Fractions.lean L82–105](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Fractions.lean#L82-L105) | Choice of the linear factor, reduction and the output in Section 3. We specialize the input polynomial to one. |
| [Interpolant/Fractions.lean L106–139](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Fractions.lean#L106-L139) | Verification of the value jet, total degree and size. |
| [Interpolant/Fractions.lean L465–476](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Fractions.lean#L465-L476) | The later mixed-radix interpolant under specific height scales. The small elementary calls used here do not assert these scales for the assembled basis. |
| [FractionHeight/Main.lean L274–293](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/FractionHeight/Main.lean#L274-L293) | The bound for fraction heights after subtracting a divisor pairing, including digit uniformity. |
| [Main.lean L55–69](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean#L55-L69) | The use of digit filtrations, distributions and height estimates. |
| [Main.lean L116–124](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean#L116-L124) | Weights in the Witt model selected for the public proof. |
| [JetDuality/Interpolation.lean L41–55](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Interpolation.lean#L41-L55) | A separate interpolation argument about annihilators and order. |
| [JetDuality/WittAction/Translation.lean L285–304](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L285-L304) | The chosen translation family controls order and level through operator ratios. The rank hypotheses of Sections 15 and 16 require a further comparison. |

## Classical inputs

* [Borger and Wieland, Plethystic algebra](https://maths-people.anu.edu.au/~borger/papers/03/lambda.pdf), §2.11. We use the symmetric functions, Adams operations, and the big Witt generators of equation (2.11.1).
* [Rabinoff, The Theory of Witt Vectors](https://arxiv.org/abs/1409.7445), §§2, 5, 7. The characteristic-p formula for multiplication by p and the classical relationship of p-typical and big Witt vectors motivate the construction. Section 6 of the paper proves integrality of the particular repeated-ghost choice directly.
* [Moore determinant](https://encyclopediaofmath.org/index.php?title=Moore_determinant). The Jacobian in Section 10 can be checked directly by a triangular row operation and a monomial expansion.

## MathSlop inputs

* [When do digits force derivatives?](../digit-jets/) gives the family of digit towers, its arithmetic derivative criterion and the local degree filtration.
* [What the height can see](../height-tests/) identifies the determinant cost of the simultaneous value lattice and gives rank thresholds. Section 13 of the new paper computes which of those tests can be represented by the symmetric construction.

## What would have to be shown next

The public interpolation lemma provides a rule at integer orders. The polynomial p-fold repetition law of Section 5 is a stronger hypothesis. A proof relating the public translation operators to that law could instead use the quantitative rank or subspace hypotheses of Sections 15–16. Order errors in the Lean statement have not been identified with normalized rank errors. Equations (15)–(18) are finite-dimensional results over rational function fields.
