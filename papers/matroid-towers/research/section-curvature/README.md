# What a filtration loses in matroid tensor powers

[Paper](Section-Curvature.pdf) · [AMS-LaTeX source](Section-Curvature.tex) · [Tests](section_check.py) · [Recorded results](section-checks.txt) · [Method note](../../../recursive-sac/matroid-tensors/)

AI-generated draft for independent review, 27 December 2026. The target is [Bérczi et al., Section 8, Question 5(c)](https://arxiv.org/pdf/2507.10709). The reverse implication from all-depth polymatroid tensors to approximation by normalized subspace ranks remains open.

## Main claims

- **One law works over all division rings.** At each step choose a uniform basis and then a uniform element of it. The requested dimension is the dimension of the demanded column left after taking the quotient by its forbidden columns. At total cost $d^n$, a mean of $\exp(-o(n))$ at unbounded depths implies approximation on every subset. Theorem 1.1 extracts one arrangement, even from a mixture of arrangements over different division rings.
- **The loss has a sign.** Theorem 3.1 computes the change under recursive cuts by an exact sequence for two column sums. Both a kernel and a cokernel contribute.
- **Small pieces are insufficient.** Theorem 4.2 proves that at rank $d>1$ any successful mixture of weighted integral polymatroids must include an unscaled piece of rank at least $d^n\exp(-o(n))$. The power in the proof comes from a moment greater than one. This holds even for representable matroids.
- **Selection has an information cost.** Theorems 5.1 and 6.2 allow the cut to depend on the requested word. On the three-point line with pieces of rank at most $2^k$ and total cost at most $2^n$, the best fixed mean is $(2/3)^{n-k}$. Full adaptive recovery costs exactly $(n-k)\log(3/2)$ nats.

## What remains to prove

The missing construction would turn an arbitrary all-depth tensor model into realizable pieces retaining a subexponential fraction of the score with sublinear information. The signed identity is conditional on a diagram admitting actual cuts. The distribution, extraction and dimension theorems are independent of the earlier regular-ring reduction. A loss for a particular family of flags does not establish a separation.

## Reproduction

Run in this directory with Python 3.9 or later and TeX Live with AMS classes and Latin Modern.

~~~sh
python3 -I section_check.py > replay.txt
diff -u section-checks.txt replay.txt
pdflatex -halt-on-error -no-shell-escape Section-Curvature.tex
pdflatex -halt-on-error -no-shell-escape Section-Curvature.tex
~~~

The checks enumerate the signed comparison on all 65,536 choices of a cut and three subspaces in the binary three-space, test the one-letter inequalities on all 4,095 positive-cost labelled triples there, verify the cube vertices by rational arithmetic, compare 400 ordered quotient paths with direct ranks, and check the graded examples. Every anchor is tested through depth three. At depth four the tests use all words and the constant anchors. They do not verify the asymptotic argument or settle the original question.
