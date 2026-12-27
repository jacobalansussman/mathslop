# Pinned conditional squares and equality constraints for triangle inflation

This Lean 4.37.1 project uses Std only. Compare it to Sections 2, 3 and 6 of the [noisy W paper](https://github.com/jacobalansussman/mathslop/tree/main/papers/binary-triangle/noisy-w/release).

## Statement of record

The application studies three observers with one bit each and three independent pairwise sources. On redrawing one source, two observers produce an entire column of responses. Given the remaining hidden data, three redraws are independent with one common law. A first column can therefore choose a function to evaluate on each of the other two. The resulting mean product is a nonnegative square. This matters in the classical triangle because treating the three columns as merely exchangeable loses constraints.

* `NoisyW.pinned_square` is the one-row conditional inequality with the pin retained.
* `NoisyW.array_exclusion` combines any finite lists of disjoint tests and pinned products. It quantifies over arbitrary expectation functionals with the displayed properties. Substituting each relabeling of a centered table and each row of a Gram factor gives the rule used for the noisy W certificate.
* `NoisyW.ones_plane` and `NoisyW.zeros_plane` are the interpolation step in the equality obstruction. Every pair of bit strings may be used. In the first family the conditional law has two atoms with masses 1−d and d. In the second it has masses a,b,c,e on two constant atoms, a free pair, and a pair sharing the same first string. When the listed coefficients are units, zero conditional mean throughout a family forces the row to be identically zero. The same proof works for repeated positive pins.

The exact statement of each hypothesis is in [Challenge.lean](Challenge.lean). The placeholders there are the questions posed to Comparator. [Solution.lean](Solution.lean) proves the same statements without importing the questions. There is no Mathlib dependency.

## Boundaries

This is a formalization of the separation rule and algebraic consequences of equality. The physical sampling argument, the uniform pointwise inequality for the specific integers, the source-label substitutions, the lower construction and the visibility descent are outside these four statements. Consequently the decimal upper bound is not the statement offered for registration. A separate compiled Lean executable and two other programs check the numerical inequality. None of them is trusted as an axiom of this project.

## Reproduce

From a clean Linux checkout with the pinned toolchain and bubblewrap, before creating any .lake directory, run

```sh
lake comparator --paranoid --json
lake build
lake env lean Audit.lean
lake env leanchecker Solution
```

The [clean comparison](https://github.com/jacobalansussman/mathslop/actions/runs/52142495318) used a new directory with the sources, configuration, toolchain and empty-dependency Lake manifest. See [comparator-report.json](comparator-report.json). The six kernel reports concern one four-theorem proof development. They do not represent six independent assessments of the paper.
