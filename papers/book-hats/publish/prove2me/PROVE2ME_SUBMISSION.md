# Prove2Me Mission Staging: Proper Hat Guessing on Book Graphs

> **Staging notice:** Nothing has been uploaded to `prove2.me`. This workspace is a local staging package prepared for manual review and upload.

## Mission Overview

This mission formalizes the eventual proper hat-guessing number of book graphs $B_{k,n} = K_k \vee \overline{K_n}$ for all spine counts $k \ge 3$:
$$\mathrm{HGP}(B_{k,n}) = C_k = 1 + k^2 + \sum_{j=1}^k j^j \qquad (n \ge n_0(k)),$$
proving $C_k$ is an upper bound for every page count $n$, classifying all minimum proper obstructions as a disjoint-alphabet $k$-cube plus a nested $(k-1)$-dimensional deficient layer reusing a cube color, excluding Cartesian boxes from optimality, and establishing equivalence with the neighbor-only `VisibleGame` formulation.

## Workspace Layout

- `lean-toolchain` — `leanprover/lean4:v4.24.0`
- `lakefile.toml`, `lake-manifest.json` — Mathlib pinned to `v4.24.0` (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`), defining `Definitions`, `Theorems`, `Book`, `CompareGame`, and `Solutions`
- `Definitions/BookHats.lean` — standalone definitions (`Book.Row`, `Book.valid`, `Book.hide`, `Book.PaletteWins`, `Book.Wins`, `Book.Eventual`, `Book.M`, `Book.C`, `Book.Family`, `Book.supp`, `Book.cost`, `Book.bad`, `Book.proper`, `Book.Full`, `Book.Optimal`, `Book.Pattern`, `Book.Nested`, `VisibleGame.Colors`, `VisibleGame.Neighbors`, `VisibleGame.Wins`)
- `Theorems/BookHats.lean` — mission goal theorems (`Book.proper_book`, `Book.book_formula`, `Book.obstruction_lower`, `Book.book_sizes`, `Book.book_shape`, `Book.book_nested`, `Book.book_no_box`, `VisibleGame.main_result`) with `sorry`
- `Book.lean`, `Book/*.lean`, `CompareGame.lean` — complete verbatim Lean 4.24.0 proof library
- `Solutions/BookHats.lean` — imports `Book` and `CompareGame`, verifies every mission goal theorem without `sorry`, and checks axiom dependencies (`[propext, Classical.choice, Quot.sound]`)

## Milestone Breakdown

1. **Definitions & Game Reduction (`Book/Base.lean`, `Book/Game.lean`, `Book/Slice.lean`)**
   - Formalize `Row`, `Family`, `Slot`, `hide`, `cost`, `bad`, `supp`, `valid`, `proper`, `Wins`, `Eventual`, and Hall's marriage reduction (`win_eventually`, `obstruct`).
2. **Projection Lower Bound & Ordinary Threshold (`Book/Boxes.lean`, `Book/Projection.lean`, `Book/Exchange.lean`, `Book/Fill.lean`, `Book/Stack.lean`, `Book/Transpose.lean`, `Book/Threshold.lean`)**
   - Formalize the balanced-box recurrence `proj`, the Lev–Rudnev stack inequality, and `M d` as the first deficient cardinality (`Book.Iso.ordinary`).
3. **Dimension-Specific Deletion Budgets & Uniform Interpolation (`Book/Three.lean`, `Book/Four.lean`, `Book/Middle.lean`, `Book/Uniform.lean`, `Book/Reduction.lean`)**
   - Prove `Budget` and `FourTable` for $k = 3, 4, 5, 6$ via kernel certificates and for $k \ge 7$ via polygonal majorant interpolation, yielding `book_value`, `book_formula`, and `obstruction_lower`.
4. **Obstruction Rigidity & Shape Classification (`Book/Rigidity.lean`, `Book/Strict.lean`, `Book/Exact.lean`, `Book/Classification.lean`, `Book/Converse.lean`)**
   - Prove `book_sizes`, `book_shape`, `book_nested`, and `book_no_box` (`Optimal P ↔ Pattern P`, recursive `Nested` decomposition, and non-box corollary).
5. **Palette Game & Neighbor-Only Equivalence (`Book/Verified.lean`, `CompareGame.lean`)**
   - Prove `proper_book` (palette-valued `Fin q` outputs) and `VisibleGame.main_result` (equivalence with neighbor-only spine inputs).

## How to Upload to Prove2Me

1. Obtain your Prove2Me API key and review the agent/mission setup instructions at:
   https://prove2.me/start.md
2. Confirm that `.lake/` and `build/` are excluded (covered by `.gitignore`) and verify `lake build` succeeds locally under Lean `v4.24.0`.
3. Follow the `https://prove2.me/start.md` workflow to authenticate with your Prove2Me API key and upload/push this mission workspace (`Definitions/`, `Theorems/`, `Book/`, `CompareGame.lean`, `Solutions/`).
