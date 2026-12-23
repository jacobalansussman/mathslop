# What the abc proofs remember

**Frobenius, Witt coordinates and the geometry of learning**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[Read the paper](What-abc-remembers.pdf) · [Source concordance](Sources.md) · [Paper source](source/Paper.md) · [Exact checks](source/checks.py) · [Results](source/results.json)

What can we infer about a proposed geometry of the integers from the operations that the public Lean proofs actually use? We identify an arithmetic Gaussian geometry with a Frobenius symmetry of ranks as a candidate. Earlier work by [Ulam.AI](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) already makes the connection with absolute shtukas. We ask what the symmetry logically determines and how a learner could detect it.

The central evidence is in [the reduction law](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L58) and [the matrix test](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/AbcPolynomialMethod/AllDegreesAbc/ScalarColumnImage.lean#L22). If we take several reduced subspaces together, Frobenius has to preserve every matrix image rank on their direct sum. Testing each input alone can miss a failure.

## Results in the note

| Pages | Question | Result |
| --- | --- | --- |
| 2–3 | What object is used? | A source-level comparison of the original development, Sernau’s rewrite and the height argument. |
| 4–5 | What does Frobenius determine? | A continuous Galois action on the rank completion of the generated subspaces. Fixed finite expressions admit prime-field presentations. |
| 6–7 | When does this give a common basis? | Finite-dimensional descent using an existing matrix-pencil theorem and Lang’s theorem. Two copies can detect a failure that every one-copy test misses. |
| 8–10 | How much does the first carry cost? | An exact dimension formula for the two-centre support problem and an asymptotic lower bound of 7/5 for the weight ratio in the specified two-coordinate chart tests. |
| 11–13 | Can we learn the carry law? | A conditional rigidity argument and an optimal exact query count for adding one, when the lower law and grading are known. |
| 14–15 | How do the methods overlap? | Tensor geometry and Witt jets in both approaches, limits and references. |

The proof on paper gives an action on a system of subspaces. Constructing a semilinear map on the general underlying module remains open here. The interpretation of the announcement is tentative. We claim no new proof of abc or priority for these techniques.

## Reproduce

From this directory run the following commands with Python 3.10 or newer. The finite checks require only the standard library.

```sh
python3 source/checks.py > /tmp/mathslop-abc-checks.json
diff -u source/results.json /tmp/mathslop-abc-checks.json
```

The checks enumerate the row spaces over the field with four elements, build the two-copy witness, expand translated polynomials over prime fields, and compute ranks of shift evaluations over finite extension fields. Extension elements in the JSON use base-p digits in the polynomial basis, lowest degree first. The shift experiment tries a seeded list of points, then searches the grid if necessary. The selected independent rows are recorded as input points.

The [pinned source manifest](source/locations.json) records 33 line anchors in 29 files. With the three upstream repositories cloned locally and the pinned commits available, run the optional check below. It compares Git blob identifiers and the cited line text. It never executes upstream code.

```sh
python3 source/verify_sources.py /path/to/alpoge-anon-claude /path/to/abc-lean /path/to/math
```

To typeset the paper, run `python3 source/build.py` with ReportLab, PyMuPDF, DejaVu fonts and Tectonic available. Set `DEJAVU` to the font directory if it differs from the Debian default. The build uses cached TeX packages. On a fresh installation allow Tectonic to fetch its bundle by removing `--only-cached` from the invocation or prepopulate its cache.

**Verification boundary.** The upstream Lean checks are reported by [Andrew Sutherland](https://math.mit.edu/~drew/abc-lean/). The new arguments are mathematical drafts. The finite computations are separate sanity checks. No Lean verification of these new arguments is claimed.

[Research goal](../../RESEARCH-GOAL.md) · [Project index](../../README.md)
