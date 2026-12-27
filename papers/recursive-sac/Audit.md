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

## Formal verification boundary

The [Lean guide](lean/) lists the precise remaining premises and how to reproduce the checks. [The transcript](lean/replay.txt) starts with the elaborated statement of the result. The most exposed paper-level step is turning the arithmetic local cost bound into a witness for **every** leaf after an arbitrary signed translation. The two guard rules, support separation, uniform error, quotient presentations and admissible widths must all hold at once. The theorem proves the summation and limiting argument once such arbitrarily accurate trees are supplied.

## Evidence limits

The signed formula and sharp interval are proposed conclusions of the manuscript. No cited source is being represented as proving them. Exact tests exercise the combinatorics and matrix conventions. The numerical test exercises the known polarized explicit formula after path convolution. Neither is a computation of the defining arithmetic section complexes.
