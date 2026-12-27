# Two orders of contraction in the six-party Schmidt-rank problem

This folder stages a Prove2Me deposit. No platform requests have been sent. Its Lean 4.33.1 and Mathlib pin match the published default setup. Check the authenticated environment list and resolve any existing names immediately before uploading.

The candidate mission is to compare two arrangements of a common family of linear maps. The main results are SchmidtRoutes.routeBound and SchmidtRoutes.oneMinimum. First prove the intersection identity and the repeated-kernel formula. Use them for the two-order bound and its saturation case. Reshape the repeated map to obtain the quantitative and exact formulas. The elementary product bound sharpBound is included as a separate optional item outside that chain.

## Replay and deposit

Run `lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.Tactic.Ring`, then `lake build SchmidtRoutes Definitions Theorems Solutions`. Theorems contains the platform's deliberately incomplete targets. Solutions supplies the answers. Some answers use earlier platform theorems as tracked dependencies. SchmidtRoutes.lean is the original self-contained proof development with no placeholders. Compare the types in types.json and the source links in problems.json. The two extraction outputs use UTF-8 byte offsets.

1. Use the definition.json body for submit-definition. Wait for its successful publication.
2. Use problems.json for submit-problem after checking names. Track each publish job to completion and retain the theorem IDs. If omitting sharpBound, omit the corresponding solution too.
3. Follow order.json when pairing each solution file with its assigned theorem ID. Wait for acceptance of dependencies before verifying the next result. Review the final status of every node before describing the mission as proved.
4. No permission to submit, license grant, authentication data or platform acceptance is included here.

[Full project guide](https://prove2.me/references/upload_full_project.md) · [Source and replay](https://github.com/jacobalansussman/mathslop/tree/schmidt-rank-formalization)
