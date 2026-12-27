# Recursive SAC · The triangle term in synthetic arithmetic Riemann–Roch

**AI-assisted proof draft for independent review · 27 December 2026 · v2**

[Paper](Triangle.pdf) · [SAC+](SAC-plus.md) · [Lean](lean/) · [Replay](lean/replay.txt) · [LaTeX](Triangle.tex) · [Proof audit and source map](Audit.md) · [Exact checks](check.py) · [Numerical diagnostic](spectral.py)

OpenAI's [question](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486) concerns the Euler characteristic of a three-axis complex after the width terms have been removed. It asks about an existing cohomology construction. The note uses that construction throughout.

The proposed answer in the unit normalization is

$$
\chi=w_1w_2w_3-E_{12}w_3-E_{23}w_1-E_{13}w_2
-\sum_\xi\operatorname{Re}\operatorname{tr}(A_{13}(\xi)^*A_{23}(\xi)A_{12}(\xi)).
$$

The matrices are the Fourier packets of the **signed** seams at a common Artin zero, counted with the source multiplicities. An effective vanishing condition enters the divisor with a minus sign. The three energies only record squared norms. The trace records how the three maps compose.

## The equal-energy test

For three equal energies $E$ at zero adjusted widths, the draft predicts the full interval $[-2E^{3/2},2E^{3/2}]$. Translating one balanced seam in a single conjugate frequency pair yields $-2E^{3/2}\cos(\gamma u)$. Even smooth compact effective examples allow both signs and zero. The exact endpoint construction allows noncompact support.

## Reading order

1. **Theorem 1.1 and Sections 1–4** address the three-axis question directly. Lemma 3.1 composes guards along a path. Lemma 3.2 bounds the possible contribution in degree minus one. Lemma 4.3 turns the inequality into equality using positive interpolation.
2. **Section 5** gives a proposed extension to all finite graphs. The recursion keeps ordered matrices at open ends. Closing a path takes a trace, and the remaining vertices carry their original adjusted widths.
3. **Section 6** gives the sharp bound using a square, and a generating formula in commuting square-zero variables. The independent algebra tests and Appendix A address conventions and numerical consistency.

The [recursive ATG series](../recursive-atg/) motivated tracking information through compositions. The arithmetic inputs are the cited results of OpenAI. This draft introduces a recursive calculation inside that theory. The manuscript awaits independent review. The finite tests do not compute the original cohomology groups.

## Version 2 and Lean

**The arithmetic theorem remains open in this formal development.** [SACPlus.triangle](lean/Triangle.lean) proves a conditional reduction using OpenAI's twist, slot, guard, quotient and marked-forest interfaces. All six project modules passed kernel replay against their imports. The [22-theorem axiom audit](lean/replay.txt) lists only standard Lean axioms. The [remaining inputs](lean/README.md) include the spectral realization, interpolation and boundary estimates, and arbitrarily fine subdivisions with actual local guard and cost witnesses.

The revision proves the quotient direction explicitly, accounts for the error in each cell and replaces simultaneous limits with a one-side-at-a-time argument. The [SAC+ note](SAC-plus.md) isolates the transferable ideas. The [red-team tests](redteam.py) include all 1,048,576 ordered choices of five subspaces in binary three-space and checks for mistakes in the signed translations. See [results](redteam.txt) and the [review ZIP](Triangle-review.zip).

## Reproduction

Use Python 3.10 or newer. The first command uses only the standard library. The second needs NumPy and mpmath, tested with 2.3.5 and 1.3.0. It computes 160 zeta ordinates locally. Build the paper with a current TeX Live installation including the AMS classes and Latin Modern.

~~~sh
python3 check.py
python3 redteam.py
python3 spectral.py
pdflatex -halt-on-error -no-shell-escape Triangle.tex
pdflatex -halt-on-error -no-shell-escape Triangle.tex
~~~

The outputs are [checks.txt](checks.txt) and [spectral.txt](spectral.txt). The last digits in the numerical check may vary.

## Conditional resampling and information inequalities

[Closing a path of probability kernels](ingleton/) applies the open-path calculation to the information lost in a conditional redraw. The signed triangle trace distinguishes two binary laws with equal pairwise mutual informations. The [Ingleton application](../ingleton/HistoryProfiles/) gives a corrected universal upper bound and identifies two intervals where adding more columns cannot improve the stated scalar relaxation.

## Conditional squares in the binary triangle

[Conditional squares on independent paths](binary-triangle/Conditional-squares.pdf) retains the same conditional column distribution through a pin and two redraws. This gives a nonnegative expected square. The [unrestricted noisy W application](../binary-triangle/noisy-w/) proves an upper bound below 0.6164934 by exact enumeration. Its equality test rules out three families of factors at the quintic construction.

## Independent rankings and the binary triangle

[What survives closing a path in the binary triangle](binary-triangle/) keeps the four joint response probabilities of a common path, tracks the change in the closing marginal, and tests singular variations at the next order. The [ranking paper](../binary-triangle/Eight-positions.pdf) gives a sharp eight-position result and the symmetric W–flipped-W edge. The uniform-noise W threshold remains open here.

## Six-party Schmidt ranks

[Ordered products and moving quotients](schmidt/) develops the finite-dimensional trace and first-derivative tests. [Note 55](../recursive-atg/schmidt/Returns.pdf) proves a symmetry reduction and exhibits positive overlap growing exponentially on recomputed tensor powers. The unrestricted exponent-four inequality remains open.

## Six-variable linear rank inequalities

[Ordered quotient maps and branching](six-variable-linear-rank/) applies the path calculation to cohomology of subspace arrangements. It separates two finite tests on 2,880 labeled facets and proves a realization theorem for individual diagrams with at most three free labels. A four-label example shows why branch compatibility has to be checked separately.
