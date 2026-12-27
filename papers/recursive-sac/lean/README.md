# The arithmetic triangle in Lean 4

[Theorem file](Arithmetic.lean) · [Axiom report and kernel replay](replay.txt) · [Paper](../Triangle.pdf) · [Review bundle](../Triangle-review.zip)

The main declaration is **`SACPlus.normalizedTriangle`**. Give it any of OpenAI’s normalized synthetic systems on `Fin 3` and any divisor. It computes the Euler characteristic with all three seams present. The input type is the same `Synthetic.System W 1 I` used in [OpenAI’s main theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Synthetic/Main.lean), with $I=\mathrm{Fin}\,3$. The separate construction of systems is upstream. This project proves a universal formula for the systems.

## What the statements mean

Let $x,y,z$ denote the signed seams on $01,12,02$ respectively, let $w_i$ be the adjusted width at $i$, and write $E$ for the source energy. Define

$$
T(x,y,z)=E(x*y+z)-E(x*y)-E(z).
$$

The convolution $x*y$ is a profile. This definition uses no smoothness claim for that convolution. The formula at normalization $l$ is

$$
\chi(D)=l\big(w_0w_1w_2-E(x)w_2-E(y)w_0-E(z)w_1-T(x,y,z)\big).
$$

At any common finite level, $T$ is the real part of the ordered trace, summed over each representation and ordinate with its Artin multiplicity. The order in each term is $A_z^*A_y A_x$. The matrices do not generally commute.

| Declaration | Inputs beyond the ambient category | Conclusion |
| --- | --- | --- |
| `arithmeticTriangle` | A complex satisfying [`Synthetic.Stat R l`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Synthetic/Defs.lean) and any divisor | The formula with $T$ expressed as a polarization |
| `arithmeticTriangleTrace` | The same inputs and any common level | The formula with the ordered trace sum |
| `commonExists`, `orderedSumIndependent` | A divisor and, for independence, two common levels | A level always exists and gives the same answer as any other |
| `normalizedTriangle` | A normalized system and any divisor | The trace formula at $l=1$, choosing a level internally |

The [equal-energy test](Examples.lean) fixes any $E>0$ and any positive scale. With all three widths zero and all three energies equal to $E$, the Euler characteristic can be negative, zero or positive as the seams vary. The examples use smooth compact nonnegative seams. Negating the entire divisor reverses the sign, covering the opposite convention as well.

The original [forest theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Synthetic/Stats.lean) requires an acyclic graph. The new theorem allows arbitrary signed seams. The final types have no assumptions about a subdivision, guard price, padding sequence, boundary limit, positivity of the seams, or acyclicity. The three groups of intermediate facts named `PacketLaws`, `PadLaws` and `CostLaws` have concrete proofs in [Arithmetic.lean](Arithmetic.lean).

## Follow the proof

| Files | Key point |
| --- | --- |
| [Signal](Signal.lean), [FourierProduct](FourierProduct.lean), [Spectrum](Spectrum.lean) | Product Haar measure gives a finite color average. Fourier transformation reverses the matrix order. Polarization recovers the trace and the norm estimate gives $E(x*y)\le 2E(x)E(y)$. |
| [MassConv](MassConv.lean), [PathTrace](PathTrace.lean) | The two path masses multiply. The convolution pairing is additive in each argument and continuous at a missing edge in the energy bound. |
| [Chop](Chop.lean), [Tent](Tent.lean), [Window](Window.lean) | Localize each increment in color and time. The smooth plateau covers the product labels and dominates the required thickness. One compact time interval works for all the small guards. |
| [Costs](Costs.lean), [UniformMesh](UniformMesh.lean) | Integrate the least-pin cost against the convolution. A fixed majorant limits the places that can contribute. The error per piece is proportional to its product mass. |
| [QuotientAtTop](QuotientAtTop.lean), [Widen](Widen.lean), [Cells](Cells.lean) | A common unary move handles all the corners. Degree-zero quotient presentations and both path concentration statements follow from the frame. |
| [Guard](Guard.lean), [SlotComparison](SlotComparison.lean) | The two guards give a surjection from the pinned quotient to the closed one. Root and leaf operations compute the pinned value. |
| [Reduction](Reduction.lean), [Tiles](Tiles.lean) | Verify unary invariance, the eight-corner identity and the local comparison. |
| [Recenter](Recenter.lean), [Boundary](Boundary.lean), [Cancellation](Cancellation.lean) | Bound the residual on both sides using allowances and inertia. Cut the positive representatives in each required orientation. |
| [Completion](Completion.lean), [Triangle](Triangle.lean), [Assemble](Assemble.lean), [Divisor](Divisor.lean) | Sum the translated differences by additive closure and complete at every signed base. Any three-axis divisor admits the chart used by the calculation. |

[BumpSquare.lean](BumpSquare.lean) constructs a smooth self-convolution for a time bump and compensates the widths. [SignWitness.lean](SignWitness.lean) uses positive interpolation and truncation to build a closing seam with negative pairing. A positive linear combination then gives zero pairing while retaining positive mass. OpenAI’s compact-support detection result in [Profile.Lower](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Profile/Lower.lean) makes the final normalization legitimate.

Version 2’s conditional `SACPlus.triangle` remains in the tree. Version 3 uses its boundary argument and the local part of the tiling proof. It proves the subdivision estimate directly with additive submonoids, so it never has to assume the existence of a family of tiling trees.

## Reproduce the check

Use Lean 4.34.1 with the [OpenAI checkout](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) at commit `0364b3e06d1c3b91010358658966a9ae79491f15`. Its manifest pins mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. Start in this directory, with the OpenAI checkout available separately. Bash and Python 3 are required.

~~~bash
PROJECT="$(pwd)"
cd /path/to/openai-math/lean
test "$(git rev-parse HEAD)" = 0364b3e06d1c3b91010358658966a9ae79491f15
sha256sum -c "$PROJECT/upstream.sha256"
targets=()
while read -r mod; do targets+=("+$mod"); done < "$PROJECT/imports.txt"
lake build "${targets[@]}"
lake env bash "$PROJECT/verify.sh"
~~~

The recorded run compiled the pinned upstream source in dependency order with Lean, using the BSD settings `-DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false`, cached mathlib and an absolute `LEAN_PATH`. The commands above give the Lake route. The [hash list](upstream.sha256) covers the 1,082 imported OpenAI files. Their Git blob hashes and those of the upstream Lean toolchain file, Lake manifest, Lake configuration and license were compared to the pinned GitHub tree.

[verify.sh](verify.sh) builds the project in a fresh directory, treats warnings as errors and runs `leanchecker -v` on each of the 28 proof modules against its imports. [Axioms.lean](Axioms.lean) prints the public statements, definitions and dependencies of 100 declarations. The dependency check accepts only `propext`, `Classical.choice` and `Quot.sound`. Replay covers our modules against compiled imports. It does not replay all of mathlib or reconstruct the separate upstream existence theorem.

## Scope and attribution

The targets are Theorem 1.1 and Corollary 1.2 of the accompanying paper. The general finite-graph extension, the sharp interval and the numerical appendix are outside this verification. Formal checking also leaves room for human review of the correspondence between the original question and the definitions.

Portions of the localization, scalar Fourier and integration proofs adapt the pinned OpenAI sources `Seam/Rigidity.lean` and `Amplification/Smooth.lean`. See the file headers and [upstream license](LICENSE-OpenAI).
