# Learning a backup Lean tactic

After `grind` fails, restore the original goal and allow one more attempt. Can a rule trained on BookHats choose a useful second tactic on odd perfect number (OPN) proofs? This is a separate offline experiment. It reuses the earlier Lean 4.24.0 measurements. No new proof or new compilation is claimed.

## Try it

Run these commands here with Python 3.12 and its standard library.

```sh
python3 fallback.py suggest '2 ≤ ↑d_max'
python3 fallback.py report
python3 memory.py report
python3 -m unittest -v
```

The first command prints a tactic, its learned decision path and the training count in that branch. Suggestions use only the printed proposition. Lean must still verify each proof in the actual local context. To learn a new tree, use `python3 fallback.py fit training.jsonl > my-model.json`, then pass `--model my-model.json` to `suggest`. Include only training examples in that file.

For persistent feedback, use a private notebook outside the repository. Record the result only after checking it. The example assumes the backup failed.

```sh
python3 memory.py suggest ~/retry.jsonl 'x = y'
python3 memory.py record ~/retry.jsonl 'x = y' rfl miss
python3 memory.py suggest ~/retry.jsonl 'a = b'
```

Use `checked` for a verified success. The notebook stores plain text goals, actions and outcomes. It never executes tactics. The notebook uses the bundled BookHats model. Modes are `shapes` (default), `exact` and `guarded`.

## Frozen transfer

The 502 BookHats sites include 426 failures of `grind`. On these failures, tokenize each target and enumerate windows of one to five tokens, retaining patterns present on at least four sites. Replace each numeral with N and each ordinary identifier with a local index in its window. This distinguishes repeated names from two different names. The resulting dictionary contains 1,123 recurring patterns. A decision tree greedily maximizes additional checked goals, with at least four sites per branch, at least two more hits per split and depth at most three. Ties favor shorter patterns then lexical order. Tactic ties favor shorter Lean snippets then tactic ID. The learned rule is short.

1. If the target contains an equals sign, try `rfl`.
2. Otherwise, if the adjacent tokens `≤ ↑` occur, try `simp_all`.
3. Otherwise, try `nlinarith`.

The second branch came from 2 successes in 13 matching training failures. The other eleven misses matter. This lexical method sees no hypotheses and can confuse unrelated propositions.

Remove evaluation targets equal to a fitting target up to whitespace, including nine OPN sites and one triangle site. Every backup method gets exactly one action on each failure of `grind`, so OPN transfer costs 213 initial plus 121 backup trials. Costs count attempts, not time. The fixed backup is fitted on the same failures. It is `rfl` in frozen transfer. The one-token tree and a hand rule chosen after inspecting BookHats (use `rfl` on equality and `nlinarith` elsewhere) each get 109 OPN sites. Even choosing the best fixed pair with full knowledge of these OPN results yields 105, from `grind` and `nlinarith`.

| Evaluation | Sites | Grind only | Fixed backup | One-token tree | Learned tree | Any of 14 |
|---|---:|---:|---:|---:|---:|---:|
| BookHats to OPN | 213 | 92 | 96 | 109 | **110** | 128 |
| OPN theorem entries within that transfer | 58 | 14 | 18 | 18 | 18 | 26 |
| OPN local steps within that transfer | 155 | 78 | 78 | 91 | 92 | 102 |
| BookHats to Noisy W and SAC Completion | 17 | 8 | 8 | 8 | 8 | 8 |
| Leave one BookHats module out | 459 | 69 | 72 | 114 | 113 | 118 |
| Leave one OPN module out | 222 | 94 | 107 | 117 | 117 | 130 |

All 14 improvements over the fitted fixed backup on OPN transfer are local steps, where earlier source proofs may supply essential facts. Compared with the simpler one-token tree, the only additional success is `2 ≤ ↑d_max` in Wall3R2AndSubpolyBridge. The last two rows refit on the remaining modules of the same project, dropping overlapping test targets in each fold. The module folds share training data. Further repeated targets within a test module can remain. Full counts, rules and site references are in [results.json](results.json).

## Memory and its failure mode

The second experiment starts with the frozen model and reveals only the chosen backup outcome after each failure. Match normalized three-token windows by Jaccard similarity of at least one half. Prefer previously successful actions on similar goals, otherwise skip unsuccessful actions and try an unused one in descending BookHats success order, with the frozen choice first. Once exhausted, revert to the frozen choice. Each run starts empty, traverses sites in source order within a module and makes 121 backup attempts.

| Memory rule | OPN totals over all 120 module orders | Theorems out of 58 |
|---|---|---:|
| Exact targets only | 110 in all orders | 18 |
| Similar token windows | 108 in 60 orders, 111 in 60 orders | 19 |
| Similar windows with an extra guard | 111 in all orders | 19 |

Two failures on related finite checks in CycleRank73c caused the learner to try `decide` on `pure_recip_40c_max_len_6`. This recovers an existing proof. By contrast, the failure of `nlinarith` on `625 ≤ y ^ 4` discouraged its use on `29 * 29 ≤ g ^ 2` and other short goals where it would have worked. The guard requires at least nine shared windows. **I added this guard after inspecting those failures.** The result is exploratory. The orders permute the same five modules, so they provide no additional independent test cases. [online.json](online.json) gives the exact distributions.

## Data and checks

[attempts.jsonl](attempts.jsonl) holds 742 pre-action targets in 42 modules with 10,388 recorded attempts. Each row is an array of module path, adapted line number, theorem or local kind, target and outcome vector. In order the actions are `assumption constructor_simp decide grind intro_omega linarith nlinarith norm_num omega positivity rfl ring simp simp_all`. The composite actions are `constructor <;> simp_all` and `intros; omega`. Codes are `+` for checked, `-` for failed, `?` for open goals and `!` for budget exhaustion. Each trial starts from the same saved goal with a nominal 22,000 heartbeat allowance. The [probe](Probe.lean) rejects unclosed goals, placeholders and unresolved metavariables, checks the term with the Lean kernel and verifies its type against the goal. There are 752 checked attempts across 263 distinct sites.

The Python reports replay these observations exactly. A probe covers eligible theorem and local `have` entries beginning with `:= by`. Sites can share dependencies. Coverage describes this sample of known proofs. It establishes no new theorem about odd perfect numbers.

## Optional recollection with Lean

The source is [MathSlop revision 6a828dfe](https://github.com/jacobalansussman/mathslop/tree/6a828dfe2e2e74ac70c5ae5bb6412553767d1599). The collector checks a digest of all 48 adapted inputs, including the BookHats Lake manifest, before creating a new directory. It expands the OPN imports for the common Lean stack, adding 17 lines to CycleRank73c and 15 to each other OPN file. It also adjusts module syntax and qualifies names in Noisy W, removing one line. BookHats and Completion retain their original lines. These adaptations reproduce the previous source inputs byte for byte. Recollecting requires the pinned checkout at the path supplied to the first command, Lean with Lake, the Mathlib cache and several GB of space.

```sh
python3 collect.py prepare /path/to/pinned/mathslop proof-lab
cd proof-lab
lake exe cache get
lake build Book
lake env lean -o .lake/build/lib/lean/Probe.olean Probe.lean
HH_JOBS=2 lake env python3 collect.py
cd ..
python3 fallback.py pack proof-lab/measured > replay.jsonl
cmp attempts.jsonl replay.jsonl
```
