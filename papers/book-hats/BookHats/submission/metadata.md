# Submission details for review

| Field | Proposed entry |
| --- | --- |
| Title | Proper hat guessing on book graphs |
| Author | Jacob Sussman |
| Primary subject | Combinatorics (math.CO) |
| Keywords | Hat guessing, book graph, coordinate projection, discrete isoperimetry, Hall's theorem |
| Format | 12 pages, one figure, two appendices |
| Typesetting | pdfLaTeX, one self-contained source file |
| Abstract | See [abstract.txt](abstract.txt) |
| Supplement | Lean 4.24.0 project for k ≥ 3 (verified with `CompareGame.lean`), Python and C++ verification programs, archived logs and reproduction instructions |

## Scope

The main result determines the eventual proper hat-guessing number for each fixed k ≥ 3 and classifies the minimum obstructions. An independent argument also gives four counterexamples to a proposed two-spine formula. It settles the six-page case using Zhai's eight-color lower bound. The least stabilization threshold is left open.

## Verification and release status

- The pinned Lean 4.24.0 / Mathlib v4.24.0 verification (`Audit.lean`, `Replay.lean`, and `CompareGame.lean`, including `VisibleGame.main_result`) is verified with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Literature attribution and offline Python/C++ cross-checks are verified; the PDF (`paper/BookHats.pdf`), source archive (`submission/BookHats-source.zip`), and `SHA256SUMS` are rebuilt from the final `paper/BookHats.tex` dated December 26, 2026.
- Before public posting, confirm any desired author contact or affiliation information, license, and public repository URL.
