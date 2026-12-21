# Masked rectangles for recursive integer multiplication

Research draft dated 21 December 2026. Read note.tex or its separately supplied PDF for the hypotheses, derivations and references. The proof proposes an asymptotic improvement conditional on the implementation assumptions on page 2. The exact square-root endpoint remains open. The lower bounds require the stated implementation model. No priority claim, independent audit or formal verification of the new results is implied.

## Replay the finite checks

Use Python 3.10 or later. No packages, network connection or external data are needed to run check.py. From the directory containing this README, run

```sh
python3 -I -B check.py > replay.json
cmp replay.json results.json
python3 -I -B -O check.py > optimized.json
cmp optimized.json results.json
```

A successful comparison produces no output. On platforms without cmp, compare the parsed JSON objects. The checks raise explicit exceptions on failure. The recorded nonzero count of wrong entries for the unmasked control is intentional. The test disables first-success ownership and detects double counting.

The program checks joint linear cuts, unique ownership, a small spatial two-pass identity, logical address transport on toy permutations, exact rational Walsh coefficients and a split kernel, support and projection counts, the predictor polynomial and tensor ranks. It does not run the complete multiplier, implement the physical tape schedule or certify a floating-point approximation. See page 15 for the sizes and page 16 for a map to the cited constructions.

## Manuscript and provenance

- note.tex contains the full derivation.
- sources.json records the CrocSwap commit, Git blob IDs for eight implementation notes and links to the background sources. The background links need not point to immutable revisions.
- results.json records the deterministic check output.
- SHA256SUMS covers the six other package files. Run `sha256sum -c SHA256SUMS` to check them.

To rebuild the PDF, optionally install Tectonic, PyMuPDF (imported as fitz) and ReportLab. The first Tectonic compilation may download TeX support files. From the same directory, run

```sh
tectonic -X compile note.tex
python3 finish.py
```

The TeX output note.pdf is readable on its own. The optional final step adds page numbers and running heads to the 16-page layout, checks the link count and writes Masked-rectangles.pdf. Page breaks or PDF metadata may differ with other TeX installations.
