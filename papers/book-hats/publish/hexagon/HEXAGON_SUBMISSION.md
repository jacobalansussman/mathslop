# Hexagon Preprint Submission Staging (`hexagonmath.org`)

> **Staging notice:** Nothing has been submitted or uploaded to `hexagonmath.org`. The newly rebuilt `BookHats-source.zip`, `BookHats.pdf`, and `abstract.txt` have been synced into this staging directory.

## Synced Submission Artifacts & Checksums

| File | Size (bytes) | Notes | SHA-256 |
| --- | ---: | --- | --- |
| `BookHats-source.zip` | 17,188 | pdfLaTeX source-only archive (`BookHats.tex` at root) | `ef2b95a758258cece81b70c7f1c24ba467df2278901f423a6f17e97ef2301a6d` |
| `BookHats.pdf` | 411,969 | 12 pages (`612 x 792 pts` letter), `pdfTeX-1.40.29`, PDF 1.7 | `2da1a1d66d8493a3ace8976d1a5defc22ce6f0342a21acb550763393a0270101` |
| `abstract.txt` | 804 | Plain-text abstract with inline TeX math | `0883a548e2b0347e859836f3e908817fc0fa1b0f0f641fe72e2f520e11eeb4b2` |
| `AI_DISCLOSURE.md` | 3,174 | Optional standalone AI provenance & Lean verification supplement | — |

## Submission Metadata

| Field | Entry |
| --- | --- |
| **Title** | Proper hat guessing on book graphs |
| **Author** | Jacob Sussman |
| **Author ORCID** | `[ORCID_TO_FILL — e.g., 0000-0000-0000-0000]` |
| **Primary Category** | `math.CO` (Combinatorics) |
| **Keywords** | Hat guessing, book graph, coordinate projection, discrete isoperimetry, Hall's theorem |
| **Format** | 12 pages, one figure, two appendices |
| **Compiler / Source Requirement** | **pdfLaTeX source-only** (`BookHats-source.zip` containing a single self-contained `BookHats.tex` at root; no LuaTeX or XeTeX) |

## Abstract

In the proper hat game, adjacent players wear different colors and one correct guess wins. For the book graph with $k$ mutually adjacent spines and $n$ independent pages, we prove that the largest winning palette has size $1+k^2+\sum_{j=1}^k j^j$ for every fixed $k\ge3$ and all sufficiently large $n$. We also classify the minimum obstructions: each consists of a cube with disjoint coordinate palettes together with an extra layer reusing a color from the cube. In particular, no Cartesian box is optimal. The proof controls the change in projection sizes under two successive slice deletions. In addition, we disprove Zhai's finite two-spine conjecture for six through nine pages; for six pages, the exact answer is eight. The eventual formula and classification for $k\ge3$ are formalized in Lean 4.

## AI Disclosure & Provenance Text

For the Hexagon submission questionnaire (and matching Appendix B / Provenance in `BookHats.tex`; see also `AI_DISCLOSURE.md` for an optional standalone supplement):

> Jacob Sussman initiated and directed this project. OpenAI's ChatGPT generated the proof arguments, Lean formalization, computational checks, and manuscript. All main results for $k \ge 3$ (Theorems 1.1 and 1.2 and Corollary 1.3) are machine-checked in Lean 4.24.0 with Mathlib v4.24.0, with zero `sorry` placeholders and only standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). The independent two-spine finite bounds for $n = 6, 7, 8, 9$ (Theorem 1.4 and Section 7) lie outside Lean and are verified by a counting argument together with standalone Python and C++17 programs.

## Compiler & Source Archive Requirements (`pdfLaTeX` only)

Hexagon accepts **pdfLaTeX sources only**:
- Upload `BookHats-source.zip` containing the single self-contained LaTeX source file `BookHats.tex` at the archive root (uses `amsart`, `geometry`, `lmodern`, `amssymb`, `amsmath`, `booktabs`, `hyperref`, `xcolor`; compatible with `pdflatex`).
- Do **not** include `.aux`, `.log`, `.out`, `.pdf`, or private review correspondence inside `BookHats-source.zip`.
- Optionally upload `AI_DISCLOSURE.md` (and/or link the Palomar/GitHub Lean repository once public) as supplementary provenance material.

## License & AI Training Options (Select Before Submitting)

Hexagon asks the submitting author to choose a distribution license and (optionally) an AI/ML training preference:
- **Recommended open-access licenses:**
  - `CC BY 4.0` (Creative Commons Attribution 4.0 International — maximizes reuse with attribution; aligns well with open mathematical repositories)
  - `CC BY-SA 4.0` or `CC BY-NC-SA 4.0` (if ShareAlike / NonCommercial restrictions are desired)
  - Non-exclusive perpetual distribution license (minimal arXiv-style license)
- **Code / Lean formalization license:** `Apache-2.0` (as staged in `publish/palomar/LICENSE`) or `MIT` (confirm alignment between paper and code repositories).
- **Third-party AI training preference:** Select at submission time whether to allow or opt out of third-party AI/ML model training on the deposited preprint.

## Pre-Submission Checklist

- [x] Synced final `BookHats-source.zip` (17,188 bytes), 12-page `BookHats.pdf` (411,969 bytes), and `abstract.txt` (804 bytes) into `publish/hexagon/`.
- [ ] Replace `[ORCID_TO_FILL]` with Jacob Sussman's verified ORCID iD (and confirm affiliation/contact email if desired).
- [x] Manuscript `\date{December 26, 2026}` is already clean (no longer `"Preprint for independent review."`); update only if submitting on a later date.
- [ ] Confirm distribution license and AI-training preference on `hexagonmath.org`.
- [ ] Optionally attach `AI_DISCLOSURE.md` and reference the public Lean repository / Palomar registration URL once published.
- [ ] Submit at https://hexagonmath.org (nothing has been uploaded or published yet).
