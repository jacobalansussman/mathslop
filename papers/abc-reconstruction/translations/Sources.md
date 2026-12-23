# Public inputs for One block recovers the Witt digits

[Paper](Transitions.pdf) · [Summary](README.md) · [Reproducibility files](source/)

## Where the public construction ends

We use [Luke Sernau’s rewrite of the Alpöge–Anonymous–Claude Lean proofs](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) at the commit identified by [Andrew Sutherland’s verification report](https://math.mit.edu/~drew/abc-lean/). That verification covers the upstream statements. The numbered results and examples in our paper are separate mathematical arguments.

The proof of an existence statement supplies explicit factors and an order in which to multiply them. We fix that product, vary the weight origin as permitted by the model, and keep the full endomorphism together with its integer translates. The separating cut, scalar readout, inversion by carries, normalized series and lower bound on approximation error are deductions in our paper. They are additional to the source statements.

| Pinned public source | Use in the paper |
| --- | --- |
| [DistributionModel.lean L62–93](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/DistributionModel.lean#L62-L93) | §2. The common upper filtration, slope periodicity and the orbit formula at the specified power of the parameter. |
| [DigitExtension.lean L151–167](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean#L151-L167) | §2. Jointly uniform residues, the scaled weight and its allowed profiles. The positive one-digit norm is our explicit nondegeneracy hypothesis. |
| [DigitExtension.lean L177–236](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean#L177-L236) | §2. Sheared splittings, Frobenius reindexing of the slopes and the orbit calculation. The reindexing fixes integers. |
| [Basic.lean L103–139](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Basic.lean#L103-L139) | §2. Equality at a uniform evaluation identifies the two families obtained by balanced pullback. |
| [Order.lean L40–46](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Order.lean#L40-L46) | §2. Absorption along multiplication by a prime power. |
| [Lattice.lean L272–302](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Lattice.lean#L272-L302) | §2. Restriction is the join with zero. The distance comparison used here is LeAlong.dist_joinAlong_le. |
| [Laws.lean L123–140](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Laws.lean#L123-L140) | §2. Restriction along multiplication by the last power of p leaves one low digit. |
| [Laws.lean L220–227](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Laws.lean#L220-L227) | §2. The norm of that family is the one-digit norm. |
| [Margins.lean L44–67](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Margins.lean#L44-L67) | §§2–3. Scale and large-prime hypotheses. In particular the upstream parameters do not supply arbitrary depths at each fixed prime. |
| [DistributionModel.lean L102–116](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/DistributionModel.lean#L102-L116) | §3. The shift at a real corner is allowed. Only the chosen weight origin is varied in this paper. |
| [Levels.lean L45–85](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Levels.lean#L45-L85) | §3. Projections on the carrier and the two unbounded endpoint levels. |
| [Levels.lean L107–145](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Levels.lean#L107-L145) | §3. The triangular vanishing and the level idempotents. |
| [Levels.lean L148–186](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Levels.lean#L148-L186) | §3. The torus quotient, transition polynomial and inverse at zero. |
| [Translation.lean L128–156](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L128-L156) | §3. Ordinary coordinate and torus parameter of a single factor. The order allowance is twice the scale. |
| [Translation.lean L172–200](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L172-L200) | §3. Coordinate powers, level projections and the raising property. |
| [Translation.lean L202–242](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L202-L242) | §3. Unroll the inductive existence proof with the displayed choices to obtain the product in equation (5). |
| [Translation.lean L245–284](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L245-L284) | §5. Operator ratios and polynomial estimates after simultaneous translation by a Witt variable. |
| [Translation.lean L285–312](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L285-L312) | §§3, 11, 15. The exported translation selects an existence witness. The properties stated here are order and level controls. |
| [Split.lean L96–123](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/Split.lean#L96-L123) | §4. The strict lower cut is a join of lower filtration steps. |
| [Basic.lean L109–125](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/Basic.lean#L109-L125) | §4. Left continuity and the finite second moment. |
| [Defs.lean L78–124](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Defs.lean#L78-L124) | §9. Strict modular dimension, normalization, and the completed lattice. |
| [Operations.lean L40–84](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Operations.lean#L40-L84) | §9. Finite meets, sums, products and their interpretation on the carrier. |
| [Operations.lean L199–209](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Operations.lean#L199-L209) | §9. Images and inverse images by scalar matrices on finite powers. |
| [Dimension.lean L60–85](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Dimension.lean#L60-L85) | §9. Product dimension and rank–nullity. |

## Mathematical background

* [Joseph Rabinoff, The Theory of Witt Vectors](https://arxiv.org/abs/1409.7445) gives the ghost coordinates, the map from strict p-rings, Frobenius and Verschiebung. We use the Witt ring of the prime field, additive Verschiebung, and the shift by one place with Frobenius under multiplication by p.
* [When do digits force derivatives?](../digit-jets/) defines the polynomial digit towers, the extra Frobenius exponents and the criterion for the arithmetic derivative to be polynomial.
* [Pascal interpolation and Witt digits](../pascal/) gives the earlier repetition test, an alternative series satisfying full addition, and finite-dimensional rank comparisons. Section 10 of this paper works directly on finite powers of a rank module by interpolation on distinct field elements.

## Verification boundary

The code builds small algebraic examples and symbolic Witt polynomials. It does not instantiate the full upstream Gaussian model or evaluate the rank of its separating block. The existence of a block of positive rank uses Lemmas 2 and 3 on paper. To extend this conclusion to the downstream estimates one must address both the allowed choice of translation and the information retained after restriction.
