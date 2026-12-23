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

## Frobenius at every depth

[Absolute shtuka reconstruction](absolute-shtuka/) · [PDF](absolute-shtuka/Frobenius.pdf) · [Lean source guide](absolute-shtuka/Sources.md) · [Exact checks](absolute-shtuka/source/checks.py)

The follow-up gives a proof of fixed-point descent after completion, answering the question on page 5 above. It extends the interval construction through all finite Witt depths and builds a semilinear operator on a new realizing module. It also identifies an additional Galois coordinate in the repeated scalar extension that marked matrix tests can fail to detect. The result on the new module leaves the original carrier question open.

## One height across all primes

[Global construction](adelic-geometry/) · [PDF](adelic-geometry/One-height.pdf) · [Upstream sources](adelic-geometry/Sources.md) · [Exact checks](adelic-geometry/source/checks.py)

The next draft characterizes when local direct summands come from one rational plane. It extends the construction to measurable families, relates tensor comparison losses to the depth filtration, and proves the row-and-entropy bound in specified models, including the three-line majority family through 327 factors at odd lengths. The general Gaussian comparison remains open.

## Four spaces break the bound

[Kernel representations](kernel-obstruction/) · [PDF](kernel-obstruction/Four-spaces.pdf) · [Integer certificate](kernel-obstruction/source/certificate.py) · [Bounds](kernel-obstruction/source/certificate.json)

The unrestricted extension beyond 327 factors fails in the finite majority model. At most three distinct majority spaces work at every odd length. Four suffice for failure at 55,001 factors. The minimum number of positions using all three letters needed for failure grows on the order of the square root of the length. The first failing odd length remains open.

## What survives reduction

[Residue ranks and integral compatibility](residue-ranks/) · [PDF](residue-ranks/Reduction.pdf) · [Lean source guide](residue-ranks/Sources.md) · [Integer certificates](residue-ranks/source/certificate.py)

The first reductions at 77 primes already exclude the 65,535-factor example. Exact independent Gaussian pair laws and Frobenius invariance can coexist with failure of the joint arithmetic estimate. Adapting the integral lattice restores the inequality on the four chosen inputs. A separate rigidity theorem explains which factor symmetries prevent that repair in the tensor model.

## Symmetry and the choice of lattice

[Integral representations](integral-symmetry/) · [PDF](integral-symmetry/Symmetry.pdf) · [Integer certificate](integral-symmetry/source/certificate.py) · [Checks](integral-symmetry/source/)

The ordinary lattice minimizes the average over 24 relabelings at every prime, even if symmetries mix the copies. At 53,567 factors no single lattice works for all 24. The draft also gives a criterion for reconstructing the exact tensor arrangement from higher intersections. A modified family has full symmetry and satisfies the arithmetic inequality at every odd length, with all normalized pair intersection ranks within 0.014027 of the original values. An exact component can be recovered inside this family, though the bound can fail on that component.

## When pair ranks force majority

[Exact pair geometry](pair-geometry/) · [PDF](pair-geometry/Pairs.pdf) · [Cube checks](pair-geometry/source/checks.py) · [Five-site examples](pair-geometry/source/layers.py)

Under exact pair ranks and full symmetry, one fourfold intersection determines whether the rational arrangement is ordinary tensor majority up to copies. At the witness length this rules out the usual tensor action even with redesigned higher intersections. A binary parity construction realizes the exact pair ranks, but the third letter prevents it from extending. The draft also proves a one-eighth distance bound for signed parities. General actions remain open.

## How much symmetry must act?

[Dimension bounds and a uniform gap](action-geometry/) · [PDF](action-geometry/Actions.pdf) · [Dimension certificate](action-geometry/source/rigidity.py) · [All checks](action-geometry/source/)

At 53,567 sites, Theorem 10 in this draft forces the ordinary rational tensor arrangement up to copies under full symmetry and exact pair ranks through 10,000 times its dimension. The earlier arithmetic obstruction rules out every common lattice in that range. Without a dimension cap, Theorem 8 gives a uniform positive lower bound on the checkerboard fraction required of any exact symmetric arithmetic solution. General existence remains open.

## When do digits force derivatives?

[Polynomial digit towers and arithmetic information](digit-jets/) · [PDF](digit-jets/Digit-jets.pdf) · [Source and checks](digit-jets/source/)

This draft classifies polynomial towers with one affine coordinate per digit. Models indistinguishable on ordinary residues can differ on infinitesimal inputs. A sublinear loss in a common degree test on integer-valued polynomials forces ordinary Witt differentiation in this class. Repeated tensor ranks detect the difference even with the factor labels removed. The comparison with the height space of the published proof remains open.

## What the height can see

[Integral digit tests](height-tests/) · [PDF](height-tests/Height-tests.pdf) · [Lean source guide](height-tests/Sources.md) · [Reproducible checks](height-tests/source/)

The finite adelic height measures the digit index through graphs of integral pairings. Its inequality allows a positive limiting loss. The follow-up proves exactly what ranks of low-cost tests would force ordinary arithmetic differentiation, and recovers every bounded sequence of extra Frobenius powers from two asymptotic terms of the permutation-invariant ranks. The comparison with the actual digit points remains open.

## Pascal interpolation and Witt digits

[Integral interpolation](pascal/) · [PDF](pascal/Pascal.pdf) · [Lean source guide](pascal/Sources.md) · [Reproducible checks](pascal/source/)

The elementary division argument yields a full integral basis as interpolation order varies. Every delayed digit tower can obey Pascal’s rule for adding one. Compatibility with repeating a variable input at its prime determines the delay at each depth. The draft also gives a simultaneous lifting theorem for symmetric functions and rank thresholds for approximate operators and subspaces. The exact comparison with the published filtration operators remains open.

## One block recovers the Witt digits

[Translation operators](translations/) · [PDF](translations/Transitions.pdf) · [Lean source guide](translations/Sources.md) · [Exact checks](translations/source/)

At an admissible depth with positive one-digit norm, one scalar from the explicit product of digit translations at a suitable weight shift recovers all ordinary Witt coordinates using integer translates. The draft derives the repeated-input identity, gives a lower bound on the rank cost of hiding a digit, and shows how taking a smaller quotient can lose the derivative. Detection from the downstream estimates alone remains open.

## Application to odd perfect numbers and learning

[Where the prime factors go](cancellation/) · [PDF](cancellation/Prime-mergers.pdf) · [Exact checks](cancellation/source/checks.py)

The follow-up applies three-term abc to the shared-prime count and four-term abc over the real quadratic field generated by √3 to the Pell terminal in FM39. Page 8 gives a three-rank test for the distance between two linear outputs. The new arguments are drafts for review.

[How much must split?](cancellation/paths/) · [PDF](cancellation/paths/Split-mass.pdf) · [Checks](cancellation/paths/source/checks.py)

The second application extends the path analysis to every regular row with one active output. The draft gives a lower limit of 4/19 for the share of log N contributed by the regular split components along any unbounded sequence of odd perfect numbers. It also determines the additional linear measurements needed to recover directed flows from cuts.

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
