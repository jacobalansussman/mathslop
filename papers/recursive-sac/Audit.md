# Review guide for the triangle argument

The edition used is OpenAI, *Synthetic arithmetic cohomology I. Construction and Riemann–Roch*, [LaTeX source](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex) at commit 0364b3e06d1c3b91010358658966a9ae79491f15, Git blob baa17b301af694e34f6e3032f66b90453b97f398. The new claims are in [Triangle.tex](Triangle.tex). The labels below refer to the source paper.

## Inputs to the triangle argument

| Source location | Use |
| --- | --- |
| [Problem statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L859-L866) and [cycle deletion](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486) | With seams fixed, the difference from the matching sum is independent of the unary data. |
| [Packets, measures, and orientation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1893-L1956) | The Fourier convention uses the inverse representation. The ordered product on a path runs in reverse matrix order. |
| [Positive interpolation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2283-L2310) | A prescribed packet has an effective representative supported on an arbitrarily distant half-line. Truncation leaves balanced tails small in a weaker norm. |
| [Local costs](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2491-L2544) | The last pin guard is controlled by archimedean and nonarchimedean tests. |
| [Cuts and width allowances](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5623-L5686) | Only packets matter in deciding whether sufficiently large adjusted widths are wide. |
| [Slot convention, inertia and frame rules](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5695-L5821) | Signs, quotient presentations and propagation. In particular Rule 4 is a relation on three distinct vertices and is crucial. |
| [Finite comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L5845-L5887) and [forest bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6424-L6451) | Work in a common length category. A path with one mark has no negative cohomology at any twist even if the base contains other seams. |
| [Polarized explicit formula](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8476-L8549) | Identifies the local integral with the mass terms minus the spectral pairing. |
| [One-piece estimate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8607-L8659) | The same small-support estimate is used on the final composed guard. |
| [Allowance from a small representative](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8674-L8705) | Controls the two widths in the missing-side estimate without controlling the original masses. |
| [Individual zero](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8887-L8956) | Gives the calibrated family after a translation of the balanced function. |

## New steps to challenge

1. **Common top twist.** At a finite subdivision increase unary widths until all required corners are wide. The projection from cohomology of the base to slot cohomology is natural at every twist. The quotient property is needed only at the common top. [Guard.lean](lean/Guard.lean) uses the projection there twice to prove the epimorphism.
2. **Two different path constructions.** A majorant covers the sum of two local thicknesses after unit conversion. It has height and time diameter $O(\delta)$ at a fixed path length. Convolution appears only after integrating the final pin cost against the original pieces. Substituting the convolution as a pointwise majorant would invalidate the proof.
3. **Excess intersection.** Closing a path can introduce negative degree. At wide corners the path sits in degree zero, so one more cone gives degrees $-1,0$. Its Euler characteristic is bounded above by the zeroth length. The quotient for the pin surjects onto the quotient for the closing edge. Equality of those objects is never assumed.
4. **Taking limits.** For each subdivision the Euler mixed difference is unchanged by the particular width increases. Uniform error is integrated against the product of masses, not summed as an unweighted error per cell. Local separation is required only for increments.
5. **Fixed half-lines.** Restrict the path increments to times at least one and the closing increment to times at most minus one. Hold every path corner fixed. Cancel the closing packet above and below using separate effective sequences. This squeezes the path difference to zero. Delete one remaining difference at a time by a single sequence. No joint continuity or moving-support bound is needed.

## Additional inputs for the finite graph extension

- [Marked forest induction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9255-L9416). The proof uses only its case with unary marks on inactive vertices and no paired inactive sets. Inactive seams remain fixed. A mark scales the normalization by its mass.
- [One-sided propagation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6268-L6279) and [the rooted forest variant](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6552-L6570). The missing-edge squeeze uses effective auxiliary seams supported on the negative half-line. Inactive unary marks lie on separate components. This step is unnecessary for the three-axis proof.
- [Arithmetic section systems on finite sets](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L22892-L22949). A normalized four-axis system is used for the fourth-moment bound with Galois labels. The uncolored bound is independent of this argument.

For graphs with chords, check the two induction parameters separately. Unary differences remove one active vertex. The squeeze drops an allowed edge without changing the count of active vertices. In the subdivision argument only cycle vertices and previously marked vertices need adjustable widths. The other vertices contribute a fixed nonnegative multiplier at sufficiently large widths.

## Red-team verdict for v2

No counterexample to the proposed formula was found. The earlier text compressed the passage between guard maps, quotients and lengths. Version 2 spells out the natural map and exact-subcategory argument. The first proof used simultaneous approximations at a moving list of supports. The new pointwise argument uses weaker hypotheses. Neither revision changes the proposed sign or normalization.

| Attempted failure | Result |
| --- | --- |
| Reverse the quotient map | In the complete enumeration over subspaces of the binary three-space, 22,037 valid cases give a strict inequality. The reverse direction fails. |
| Omit the first or second guard | Respectively 49,988 and 32,019 configurations violate the numerical bound while satisfying the other guard. |
| Substitute the convolution for the guard | Two height-$h$, width-$h$ pulses have convolution bounded by $h^3$, while a common positive pair of height $h$ at time zero needs $2h$. Smooth bumps with the same peaks and support widths give the same obstruction. |
| Ignore base translation during a split | The unshifted calculation failed 30,225 of 30,375 exact polynomial tests. The translated calculation passed every one. |
| Use the sign only at the zero base | The polynomial $-(xyz)^2$ passes there and fails at $(0,0,-1)$ with unit steps. |
| Replace packet cancellation by mere positivity | The function $-xyz$ has the required mixed sign for every positive scalar increment, but a positive scalar step cannot erase a positive base. |
| Allow arbitrary negative degrees in the closed slot | A nonzero degree $-2$ term can reverse the bound. The path concentration at both twists prevents this. |

These are tests of specific invalid shortcuts. The finite models are independent of the arithmetic realization. See [redteam.py](redteam.py) and its [output](redteam.txt).

## Version 3 verification

[Arithmetic.lean](lean/Arithmetic.lean) closes the arithmetic inputs for three axes. In particular, the statement `normalizedTriangle` quantifies over the original normalized system and divisor. It does not require any of the intermediate comparison or analytic estimates as hypotheses. [The output](lean/replay.txt) includes both the declarations and their axiom dependencies.

| Review question | Where to check |
| --- | --- |
| Does the equation use the original Euler length? | The goal contains `Synthetic.euler`. The first rewrite is OpenAI’s `Stat.euler_eq`. |
| Is a triangle excluded by the hypotheses? | Inspect `Stat` in the transcript and `normalizedTriangle` in the theorem file. The graph is unrestricted. [Divisor.lean](lean/Divisor.lean) proves the coordinate chart covers every divisor. |
| Does a different level alter the answer? | `commonExists` supplies a finite level. `orderedSumIndependent` proves that all such choices agree. |
| Is the product in the right order? | [FourierProduct.lean](lean/FourierProduct.lean) derives the reversed product from the transform convention. [Spectrum.lean](lean/Spectrum.lean) applies matrix polarization to that product. |
| Is the cost integrated against the correct object? | [Tent.lean](lean/Tent.lean) proves support inclusion. [Costs.lean](lean/Costs.lean) evaluates the guard on that support and integrates against the convolution. |
| Could an unbounded number of pieces spoil the bound? | [UniformMesh.lean](lean/UniformMesh.lean) fixes a finite set of places and prices each leaf with product mass. [Assemble.lean](lean/Assemble.lean) sums over translated bases by additive closure. |
| Are the sequences merely assumed to exist? | [Cancellation.lean](lean/Cancellation.lean) constructs both sequences. The theorem `padding` in [Arithmetic.lean](lean/Arithmetic.lean) supplies the analytic estimates from the source. |

### Equal energies at zero widths

[Examples.lean](lean/Examples.lean) proves that at any positive scale and any fixed $E>0$, three smooth compact seams of energy $E$ can give each of the three signs. The first two seams agree. Their convolution has positive mass and pairs positively with itself. A truncated representative of its negative packet pairs negatively for sufficiently large cutoff. A positive combination gives zero pairing. The latter could not be scaled to energy $E$ if it were null, so the proof checks its mass is positive and invokes the compact-support energy lower bound. The theorem `opposite` handles negating all signed data.

## Evidence limits

Lean verification here covers the arithmetic triangle and its equal-energy sign examples. It uses OpenAI’s definitions and prior theorems, including the marked-forest identities, for systems of the stated type. The code proves a formula for every such system. Existence is a separate upstream theorem. The general finite-graph expansion, sharp interval and appendix are outside this check. Exact tests exercise the combinatorics and matrix conventions. The numerical test exercises a polarized explicit formula after convolution.

A referee should compare the [Lean statement](lean/replay.txt) with the original question, especially the signed-seam convention, the adjusted widths, and the normalization. The [reproduction guide](lean/README.md) describes the pinned sources and replay scope.
