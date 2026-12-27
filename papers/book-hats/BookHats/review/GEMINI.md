# Independent referee request

Review **Proper hat guessing on book graphs** as a skeptical combinatorics referee and Lean reviewer. Work on an extracted copy. Return a report to Jacob. Do not post, submit, contact anyone or change the original files. Public literature searches and fetching standard dependencies are fine. Keep the draft private.

## First read

Read the paper and write down the game and the claimed theorems independently before consulting the formal statements or recorded logs. Try to break each claim. Give separate judgments on the mathematics, correspondence with Lean, reproducibility, novelty and readiness for release. Distinguish a counterexample, a missing justification, an untested step and a stylistic suggestion.

## Reproduction

Inspect the scripts, then run these commands from the extracted `BookHats` directory. Preserve exit codes and the first failure. Continue independent checks when a dependency fails.

```sh
sh verify.sh integrity
sh paper/build.sh
sh verify.sh full
```

The last command runs the Python and C++ suite, fetches Mathlib, builds the 38 project modules, executes `Audit.lean` and `Replay.lean` and checks `CompareGame.lean` separately. If network or toolchain access fails, run `sh verify.sh` and, where possible, `sh verify.sh views`. State exactly which commands ran. Record Lean and Lake versions, Mathlib revision, replay counts, excluded entries, axiom lists and the status of `VisibleGame.main_result`. Examine any discrepancy with [the original record](../logs/README.md). Never count an archived pass as your own run.

## Questions for the referee

1. Does `Book.PaletteWins` express simultaneous deterministic guesses at precisely the neighbors' hats? Check the masked zero, the index of each spine, distinct spine colors, repeated page colors, legal outputs, quantifier order and the page threshold. Compare `VisibleGame.Wins` independently. Read the theorem statements and inspect all project-specific hypotheses, including the construction of `complete_inputs`.
2. Check both directions of Proposition 2.1. Distinguish the number of views `Book.cost` from the minimized sum of family size and support. Verify criticality, the second deletion when slices intersect, and the step forcing disjoint coordinate palettes. Check the example in Figure 1.
3. For k ≥ 7 derive the chord slopes and scalar bounds again. Check the first endpoint k = 7, the last face of the cube, all interval endpoints and both cases of the second deletion. For k = 3 through 6 independently reproduce the partition and deficit tables. Account for the looser sufficient bounds used in Lean.
4. Stress-test strict transfer in Section 6, especially a full face, the planar base case and the last move. Check that ordinary rigidity really yields every proper optimum and its converse. Does the proof exclude every Cartesian box for k ≥ 3?
5. Review Section 7 independently of the formal library. Recount ordered quadruples in both directions, the diagonal, repeated guesses and internal forest edges. Check all four substitutions in Lemma 7.1 and the restriction to smaller palettes. Verify that matching endpoints give valid simultaneous strategies. Try an independent small example or computation. Only the six-page value is claimed exact here.
6. Verify attribution against Zhai [v3](https://arxiv.org/abs/2607.25274v3), especially Theorems 3.8, 5.6 and 6.2, Conjecture 9.1 and Section 9.2. Check the journal versions of [He, Ido and Przybocki](https://doi.org/10.37236/10098) and [Lev and Rudnev](https://doi.org/10.1007/s00454-018-9975-2). Look for subsequent work on proper book graphs, projection minima or the same counterexamples. Cite primary sources with dates and theorem numbers. Separate the contribution here from Zhai's eight-color construction.

## Report format

Lead with a recommendation of **ready**, **minor revision**, **major revision** or **hold**. Give a claim-by-claim table for Theorems 1.1, 1.2, Corollary 1.3 and each part of Theorem 1.4. For every material problem, cite the precise section, equation, file or declaration, explain why it matters and give a minimal proposed correction. Include exact commands and results, literature findings and residual uncertainties. If the original library replays but the extra comparison fails, report the two outcomes separately.
