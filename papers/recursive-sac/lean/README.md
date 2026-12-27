# Arithmetic triangle in Lean 4

**Result.** [SACPlus.triangle](Triangle.lean) is a conditional theorem on the three-axis twist type from [OpenAI's math repository](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD). The [recorded run](replay.txt) contains the elaborated statement, the axioms of 22 theorems and the replay of six local modules against their imports.

The term `T₃` is a curried additive map on three signed seams. The intended map is the real sum of ordered spectral traces. The code does **not** define it using the analytic Artin packets. The final theorem quantifies over it, with the same map used in the boundary data, per-cell prices and conclusion.

## Read the theorem from the outside in

| File | Deduction checked |
| --- | --- |
| [Triangle.lean](Triangle.lean) | The two inertia signs and unary moves force the residual to vanish along one small side. Combining this with the subdivision inequality proves the formula. |
| [Tiles.lean](Tiles.lean) | Three successive cuts give the eight-corner mixed difference at the correct top. The second child of every split starts at the translated base. A common error tolerance survives with the product of the two path masses. |
| [Reduction.lean](Reduction.lean) | Evaluate the model on the actual twist. Delete each of the three possible marked vertices, prove unary invariance and expand the price. |
| [SlotComparison.lean](SlotComparison.lean) | OpenAI's root and two leaf operations compute the pinned slot. A long exact sequence bounds the closed Euler length. |
| [Guard.lean](Guard.lean) | Two instances of OpenAI's `IsGuard` plus four quotient presentations yield an epimorphism from the pinned to the closed quotient. |
| [Completion.lean](Completion.lean) | From a mixed sign at every signed base, two-sided cancellation on the closing side and one-sided cancellation on the others force equality. This lemma is independent of SAC. |

## What a concrete application must provide

1. Instantiate OpenAI's pole and seam types, the statistic `b`, diagram `R`, normalization and `b.Agrees Finset.univ [] l`. The imported [Agrees formulas](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/SlotStat/Agrees/Formulas.lean) are used as consequences of this premise. In particular `Agrees` is a marked-forest interface. It does not give the value on a general cycle.
2. Construct the trilinear form, its additivity, the three support predicates, the notion of a small packet sequence, stability under negation and the three `Raises` witnesses. The proposed choices use compact effective increments in the right, right and left half-lines, respectively.
3. Prove `BoundaryData`. It contains unary moves, width tests and convergence of two explicit model values. It has no Euler-characteristic argument. This needs the allowance and trace estimates.
4. Construct `Tiles` at every signed base for every positive tolerance. This is a binary tree of genuine edge splits. Each leaf must give the cuts and a pin, the actual two guard proofs, parent-edge eligibility, admissible unary moves to one common top, four quotient presentations, path concentration at two twists, monotonicity of the measured lengths for the comparison epi and the mass-weighted price inequality. The witness links the abstract statistic and diagram locally. No global identification of the statistic with arithmetic cohomology has been proved here.
5. Supply these instances to `triangle`. In particular, the per-cell estimate must come from the local cost theorem and polarized formula. An existence argument for a tree containing already assumed final answers would be circular.

The graph extension, sharp range, compact sign examples and numerical approximations are outside this Lean theorem. There is no independent audit of the whole upstream library in this package.

## Reproduction

Use Linux, Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and the [pinned upstream workspace](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean). Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. Set `PROJECT` to the absolute path of this directory before entering the upstream lean directory.

~~~bash
PROJECT="$(pwd)"
cd /path/to/openai-math/lean
test "$(git rev-parse HEAD)" = 0364b3e06d1c3b91010358658966a9ae79491f15
sha256sum -c "$PROJECT/upstream.sha256"
lake build +OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas \
           +OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs \
           +OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs \
           +Mathlib.Analysis.SpecificLimits.Basic +Mathlib.Tactic.Linarith \
           +Mathlib.Tactic.Ring +Mathlib.Tactic.Abel
lake env bash "$PROJECT/verify.sh"
~~~

The Lake sequence is a reproduction route. For the recorded run, we compiled the 30 needed upstream source files in dependency order directly with Lean, using `-DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false` as specified by the upstream BSD library. We used the pinned mathlib cache and a prepared absolute `LEAN_PATH`. With those imports ready we ran `bash verify.sh`. It creates a fresh temporary output directory, treats warnings as errors in our files, prints the final type and axiom dependencies and replays each local module. The [hash list](upstream.sha256) covers the OpenAI sources only. The [transcript](replay.txt) reports the precise axioms. Every set is a subset of `propext`, `Classical.choice` and `Quot.sound`. The premises in the theorem's type remain premises after replay.
