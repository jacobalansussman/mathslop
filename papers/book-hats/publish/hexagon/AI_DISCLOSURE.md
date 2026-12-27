# AI Provenance & Verification Disclosure

**Manuscript:** *Proper hat guessing on book graphs*  
**Author:** Jacob Sussman  
**Date:** December 26, 2026

## 1. Roles and Authorship Provenance

Jacob Sussman initiated, scoped, and directed this research project, selected the problems and definitions, and oversaw review and verification of all results. OpenAI's ChatGPT generated the proof arguments, the Lean 4 formalization, the auxiliary Python and C++17 verification programs, and the manuscript text under the author's direction.

## 2. Scope of Formal Verification (Lean 4)

All asymptotic and structural results for $k \ge 3$ spines are formalized and machine-checked in **Lean 4.24.0** against **Mathlib v4.24.0** (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`):

| Manuscript Claim | Lean Declaration(s) | Status |
| --- | --- | --- |
| Eventual palette size $C_k = 1 + k^2 + \sum_{j=1}^k j^j$ ($k \ge 3$) and uniform upper bound for all $n$ (Theorem 1.1) | `Book.proper_book`, `Book.book_formula`, `Book.book_value` | Kernel-verified (`0` `sorry`s) |
| Minimum obstruction lower bound, cardinality $M_k$, and support size $k^2$ (Theorem 1.2) | `Book.obstruction_lower`, `Book.book_sizes` | Kernel-verified (`0` `sorry`s) |
| Cube-and-layer rigidity characterization and recursion (Theorem 1.2) | `Book.book_shape`, `Book.book_nested`, `Book.Iso.nested` | Kernel-verified (`0` `sorry`s) |
| Exclusion of Cartesian boxes from optimality (Corollary 1.3) | `Book.book_no_box` | Kernel-verified (`0` `sorry`s) |
| Equivalence with neighbor-only visible-colors game | `VisibleGame.main_result` (`CompareGame.lean`) | Kernel-verified (`0` `sorry`s) |

- **Axioms:** Every headline declaration above depends solely on Lean's three standard foundational axioms: `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, or project axioms are used.
- **Finite cases ($3 \le k \le 6$):** Handled inside the Lean kernel (`Three.lean`, `SharpThree.lean`, `FourLines.lean`, `Four.lean`, `Peaks.lean`, `Middle.lean`) without external oracles or native compilation.
- **Environment replay:** Independently verified with `Lean.Environment.replay` (`Replay.lean`) across all 38 project modules (1,634 safe declarations).

## 3. Scope Outside Lean ($k = 2$, Finite Page Counts)

The two-spine results in Theorem 1.4 and Section 7 ($n \in \{6, 7, 8, 9\}$ upper bounds disproving Zhai's finite conjecture, and verification of Zhai's 8-color construction for $n = 6$) are **not** formalized in Lean. They are established by a conventional averaging proof in the manuscript and cross-checked independently by standalone Python (`checks/finite.py`) and C++17 (`checks/components.cpp`) programs using standard libraries only.

## 4. Reproducibility

From the extracted `BookHats` archive:
- `sh verify.sh integrity` — checks SHA-256 manifests.
- `sh verify.sh` — runs all offline Python and C++17 checks.
- `sh verify.sh full` — builds the pinned Lean 4.24.0 / Mathlib v4.24.0 project, prints theorem axioms, replays the environment, and checks `CompareGame.lean`.
- `sh paper/build.sh` — compiles `paper/BookHats.tex` using `pdflatex`.
