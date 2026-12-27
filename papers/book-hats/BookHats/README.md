# Proper hat guessing on book graphs

Jacob Sussman · December 26, 2026 · Preprint for independent review

Open [the 12-page paper](paper/BookHats.pdf). For an independent referee report, start with [the review instructions](review/GEMINI.md). The [verification record](logs/README.md) distinguishes earlier evidence from the checks made for this draft.

For fixed k ≥ 3 the eventual palette size is **1 + k² + ∑ⱼ₌₁ᵏ jʲ**. A larger palette fails at every page count. The proof bounds the number of spine configurations that can share a view. At equality the configurations form a cube with one extra layer that reuses an existing color. The smallest page count giving stabilization remains undetermined.

With two spines, a separate averaging argument rules out a proposed formula at four page counts. Six pages give the simplest example. Some choice of nine-color hats leaves at least fifteen ordered pairs to rescue, but the spines have at most fourteen available guesses. Eight colors work by Zhai's strategy.

## What to check

| Claim | Manuscript | Formal or numerical evidence |
| --- | --- | --- |
| Eventual value and uniform upper bound | Theorem 1.1, Sections 2–5 | `Book.proper_book`, `Book.book_formula` |
| Equality and recursive structure | Theorem 1.2, Section 6 | `Book.book_sizes`, `Book.book_shape`, `Book.book_nested`, `Book.Iso.nested` |
| No optimal Cartesian box | Corollary 1.3 | `Book.book_no_box` |
| Two-spine upper bounds for n = 6, 7, 8, 9 | Theorem 1.4, Lemma 7.1 | Counting proof and `checks/finite.py`, outside Lean |
| Eight colors work on six pages | Section 7, Zhai's Theorem 6.2 | `checks/finite.py` and `checks/components.cpp`, outside Lean |

The bounds at n = 7, 8, 9 are **upper bounds only**. The Lean project covers the main results for k ≥ 3. The formalization and the written arguments sometimes use different estimates. Appendix B and [the Lean guide](lean/REVIEW.md) explain the differences.

## Reproduce the work

Run from the extracted `BookHats` directory. Inspect the scripts first. Use a fresh copy if you intend to edit. Each verification mode checks the distribution manifest and the preserved files from the original proof project.

```sh
sh verify.sh integrity
sh verify.sh
sh paper/build.sh
```

The first command requires Python 3.10 or newer. The second runs the offline Python and C++17 checks using the standard libraries. Enable Python assertions and set `CXX` if needed. The third needs pdfLaTeX with AMS classes, Latin Modern, geometry, booktabs, hyperref and xcolor. The output goes to `paper/build/BookHats.pdf`. The original PDF stays intact.

For the full formal check, use a machine with Elan, Lake, Git and access to the Lean toolchain, Mathlib and its cache. The following command also runs the offline suite.

```sh
sh verify.sh full
```

This uses Lean 4.24.0 and Mathlib v4.24.0. It builds `Book`, prints the statements and their axiom dependencies, replays the main project and separately checks `lean/CompareGame.lean`. Inspect the axiom reports and the resolved Mathlib revision even if the command succeeds. The original driver is `lean/check.sh`. A dependency failure and a mathematical error require different diagnoses.

For the optional isolated comparison, set `LEAN` to a Lean binary with Std, tested on 4.37.1, or leave it unset to use `lean` on PATH.

```sh
sh verify.sh views
```

This last mode compares two encodings of the players' observations. It does not import the full book theorem. The full run checks the connection to the theorem.

## Files for submission

The [single LaTeX source](paper/BookHats.tex) includes the bibliography, figure and tables. [The source archive](submission/BookHats-source.zip) contains that one file at its root. [Submission notes](submission/metadata.md) and [the abstract](submission/abstract.txt) are separate from the manuscript. Keep the complete review archive for code and verification. Select public release terms and confirm the author details before posting.
