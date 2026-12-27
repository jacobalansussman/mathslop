# Ingleton publication review

**Working materials, 27 December 2026.** The [manuscript](hexagon/main.tex) proposes a stronger universal upper bound. The exact normalized supremum remains open. No submission has been made.

| Destination | Included here | Outstanding |
| --- | --- | --- |
| [Hexagon](hexagon/main.tex) | Single-file AMS article for pdfLaTeX with corrected history proof, integer coefficients, finite-depth argument and sources | Typeset, inspect, independently review the analytic dependencies, confirm contributor details, ORCID and licence |
| [Palomar](lean/) | Standalone candidate project, paired challenge and solution sources, audit, manifest, comparator and draft metadata | Actual Lean compilation, kernel replay, sandboxed comparator, human licence decision, dedicated root and registration review |
| [Prove2Me](prove2me/) | ResearchPaper proposal, full finite-law target and eight milestones | Compile the target in the live environment, audit, match existing nodes, select fields and obtain human sign-off |

Read the [novelty review](NOVELTY.md) and [venue notes](VENUES.md). The baseline is the strengthened 5/34 comparison, including the deductions in the independent review of the earlier certificate. The manuscript and the formal project have different scopes.

## What has been checked

The JavaScript checks were evaluated with exact integers using the [pinned public data](https://github.com/jacobalansussman/mathslop/tree/1ba177d61bde6b2b4751eed09ef8e0cfe66b70db/papers/ingleton). The arithmetic functions were executed in V8 against the retrieved files. The command-line wrappers below are provided for reproduction. The second check is a source consistency test. It cannot check Lean syntax, proof elaboration, accepted axioms or kernel validity.

```text
PASS 6 39 positive rows 1700,-34,62,-248
PASS 7 49 positive rows 28014,-462,690,-3990
PASS 9 69 positive rows 8116320,-101910,120330,-1010730
PASS 115 witnesses 42665 inequalities
PASS local identity 22 terms
PASS stage 0 511 positive rows 232 equations plus two dependence entries 1327211677723442975249099086301473620
PASS stage 1 457 positive rows 202 equations plus two dependence entries 16310588495856992288731609612833960
PASS dependence correction, rational comparison and all 12 potential coordinates
PASS 8 matching statement texts and shared definitions. Solution has no literal proof holes.
PASS 6 39 serialized scalar rows reproduce the stated sum.
PASS 7 49 serialized scalar rows reproduce the stated sum.
PASS 9 69 serialized scalar rows reproduce the stated sum.
```

Both integer-stage computations treat the sampled identities and the validity of the nonnegative rows as input. No collection of coefficient checks proves those analytic assumptions. The proposed Palomar results concern scalar inequalities, and the separate Prove2Me target still has an intentional open proof.

## Reproduction from a clean checkout

Use the full branch checkout to retain the relative paths to the JSON data and earlier archived proofs. Run from the repository root with Node 22 or later and Python 3.10 or later.

```sh
python3 -I papers/ingleton/verify.py
cd papers/ingleton/Publication
node replay.mjs
node check-source.mjs
sh lean/check.sh
# On a suitable Linux host with bubblewrap
sh lean/check.sh --comparator
cd hexagon
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The public review branch includes a read-only CI configuration. The presence of that file is not a build receipt. This review records no successful Lean, Comparator or pdfLaTeX run. No platform account was used. The proposed standalone software licence is a template awaiting approval.

## Packages

- [Ingleton-Hexagon-source.zip](Ingleton-Hexagon-source.zip) contains only main.tex at the archive root.
- [Ingleton-Palomar-candidate.zip](Ingleton-Palomar-candidate.zip) contains the standalone project. The proposed licence is held separately pending approval.
- [Ingleton-Prove2Me-draft.zip](Ingleton-Prove2Me-draft.zip) contains the goal, mission plan and proposal metadata.
