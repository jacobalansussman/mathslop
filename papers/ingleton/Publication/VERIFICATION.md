# Local verification record

27 December 2026. No venue review or external submission has occurred.

## Scalar project

A new build directory contained only the release inputs. The clean Lean 4.37.1 build and `leanchecker --fresh Solution` passed. All eight selected declarations and the two arithmetic helpers passed the axiom audit. Only propext, Classical.choice and Quot.sound appeared. The integer comparison required no axioms. The eight intentional placeholders live in the separate Challenge source. Solution imports only Std.

The bundled con-ron reader rejected the binary .olean format version on the first attempt. Using the bundled Lean exporter on each module with exactly the theorem names in comparator.json produced portable declaration files. Verified-mode con-ron accepted 2,696 solution declarations and matched all eight challenge theorems. NanoDa, lean4lean and leanchecker-paranoid accepted the solution export. The direct Lean4Lean binary-module reader also needed the export format. Reproduce with `python3 lean/check-exports.py` on a trusted clean checkout. See the [build and export log](checks/scalar.log). Temporary directory names were removed from the transcript.

The official `lake comparator` sandbox requires Linux namespaces. Both direct and export-input invocations reported this requirement on macOS. Neither a sandboxed Comparator verdict nor a Palomar registration has been obtained. The independent exported comparison is a separate check. On a suitable Linux machine the release script uses `sh lean/check.sh --comparator` to create a fresh project directory for the sandboxed step.

## Finite probability project

The original draft used the reserved Lean keyword mutual as an identifier. The revised code uses mutualInfo. I compiled Solution, FiniteEntropy and Bridge in that order, then Audit and Goal, using Lean 4.37.0 with locally available Mathlib modules at the revision in [the Lake configuration](prove2me/lakefile.toml). I also ran leanchecker on Bridge. The proof modules compiled without any placeholders. All seventeen finite-law or bridge lemmas passed the axiom audit. [Compiler output](checks/finite.log) gives their names and file hashes. The supplied Lake configuration is for reconstructing the local pin. A fresh network-based dependency installation and the live Prove2Me environment have not been tested.

The only intentional proof hole in this project is the unrestricted target in Goal.lean. No verified theorem imports that file. The independent scalar project uses a different patch release of Lean. Its Solution source is byte-identical to the copy in this project.

## Exactly what remains

1. Give the random binning limit, symmetrization, marked path construction and posterior resampling proofs in Lean.
2. Prove the analytical observation, retirement and interval inequalities and link them to the scalar rows.
3. Verify the full weighted entropy expansions as Lean implications, including the two-stage bound and the dependence correction. The integer replays check the coefficients separately.
4. Construct a bounded chain with the transfer relations and show that its joint entries have the claimed original-law interpretation. This would discharge the hypotheses of the real-valued bridge.
5. Even a complete upper-bound proof would need a matching lower construction or further progress on both bounds to determine the supremum.

## Paper and computational checks

The source compiles in pdfLaTeX under TeX Live 2026. The final pass has no unresolved references or overfull lines. Node 24.13.0 executed the integer replay, and the Python history and dependent-input scripts passed on the archived inputs. The history witnesses describe a scalar relaxation. Their feasibility makes no claim about entropy realizability. Five separate single-entry corruptions of the source data were each rejected. These changed a positive coefficient, the dependence coefficient, a history multiplier, a sign and the transfer parameter, respectively.
