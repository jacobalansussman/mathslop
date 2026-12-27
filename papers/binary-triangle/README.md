# Classical binary triangle network

Three independent pairwise sources feed three observers. Each observer reports one bit without a measurement input. Which permutation-symmetric output laws admit such a classical realization? The observable law is symmetric. The sources and response tables need not be.

## Unrestricted noisy W bound

[Revised manuscript and submission files](noisy-w/release/) · [Lean and Comparator report](noisy-w/release/palomar/) · [Novelty check](noisy-w/release/NOVELTY.md)

Original computation and archived draft follow.

[Noisy-W.pdf](noisy-w/Noisy-W.pdf) · [LaTeX](noisy-w/Noisy-W.tex) · [Certificate and two verifiers](noisy-w/) · [Conditional squares](../recursive-sac/binary-triangle/Conditional-squares.pdf)

The new computer-assisted argument bounds the classical visibility between the known quintic construction at 0.60632429357911… and a strict upper limit of 0.6164934. No agreement assumptions or source alphabet bounds are imposed. The exact threshold and 0.61 remain open. Section 6 proves which square terms must disappear at the construction.

## Earlier papers on rankings and noisy W

* [Eight-positions.pdf](Eight-positions.pdf) · [LaTeX](Eight-positions.tex) · [Exact decision code](profiles.py). A proposed sharp eight-position theorem for three independent rankings and a test of degree at most four in one variable. It decides the full classical face with 000 and 111 absent. For the symmetric mixture of W and flipped W, the coefficient of either must be at most 0.76300774383214 to the precision shown.
* [Path-comparison.pdf](../recursive-sac/binary-triangle/Path-comparison.pdf) · [LaTeX](../recursive-sac/binary-triangle/Path-comparison.tex) · [Recursive SAC application](../recursive-sac/binary-triangle/). A second-order test, an unrestricted stability bound near the ranking face and a noisy W exclusion under explicit conditions on two observers. The third observer may be arbitrary.
* [Triangle-ranking-review.zip](Triangle-ranking-review.zip) · [Review guide](Review.md) · [Check output](checks.txt). The bundle includes both manuscripts and their sources, the exact rational decision program, symbolic identities, bounds and regression tests.

The W–flipped-W line and the uniform-noise W line have different endpoints. The unrestricted uniform-noise problem is still open in this collection, including at visibility 0.61.

## First six papers

[Collected AMS manuscript](Triangle-Papers.pdf) · [LaTeX sources, individual papers, certificates and reproducibility files](Triangle-Papers-LaTeX.zip)

| Part | Manuscript | Scope |
| --- | --- | --- |
| I | [Positive covariance](Triangle-Positive-Covariance.pdf) | Explicit membership criterion on the nonnegative covariance side, including the noisy GHZ threshold |
| II | [The face with no exactly-two events](Triangle.pdf) | A boundary face, realizations and comparisons with inflation |
| III | [Finite reduction](Binary-triangle.pdf) | Implicit sign decision and 51,479 canonical table families |
| IV | [Straight sections](Straight-sections.pdf) | Convergent bounds and structure under a strict interaction hypothesis |
| V | [Binary links](Binary-links.pdf) | Sharp noisy W threshold when some link has at most two values |
| VI | [Integral and block bounds](Triangle-integral.pdf) | Integral representation, large isolated blocks, local stability and a finite ternary calculation |

These AI-assisted working papers are open for independent review. The finite descriptions decide membership in principle. The goal of an explicit practical boundary for every symmetric law remains open here. In particular the noisy W construction around 0.60632429 is a lower bound in the unrestricted model. Do not read an alphabet restriction or a local certificate as a global upper bound.

The noisy W line mixes the uniform law on the eight strings with the uniform law on the three one-hot strings, with weight v on the latter. It is distinct from an arithmetic triangle problem.
