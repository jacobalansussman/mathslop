# One group word for all primes

[Paper](All-Primes.pdf) · [AMS-LaTeX](All-Primes.tex) · [Recursive SAC note](../../../recursive-sac/matroid-tensors/All-Primes.md) · [Research index](../)

AI-generated research draft for independent review. [Bérczi et al., Question 5(c)](https://arxiv.org/pdf/2507.10709v2) remains open in this work.

Theorem 1.1 constructs one finitely presented group with an infinite-order word killed by every positive-characteristic Sylvester rank, and by every exact finite-dimensional representation over a division ring of any characteristic. For each fixed prime it gives a linear estimate in the relator errors. The group has a characteristic-zero ranked realization in which the difference from the identity is invertible.

Theorem 1.2 uses the [five-line transfer](../five-lines/) and [cyclic program](../eighteen/) to obtain a single rank-three matroid in UTens. No fixed positive characteristic can approximate it. A sequence in characteristic zero, or over division rings of growing positive characteristic, is still possible. A uniform positive gap in equation (2) of the paper would settle the original problem negatively.

## Dependencies and checks

The large incidence certificates are existence inputs from [Jaikin-Zapirain, Sections 3 and 4](https://arxiv.org/abs/2611.08268). The group construction uses the normal form theorems for HNN extensions and amalgamated free products, Higman's embedding theorem, and the regular group von Neumann algebra. The finite presentation and matroid are specified by existence arguments. This folder contains no enumerated large graph or list of all matroid circuits.

~~~sh
python3 -I check.py > replay.txt
diff -u check.txt replay.txt
for i in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode All-Primes.tex
done
~~~

Use Python 3.9+ with assertions enabled. The test calculates the local conjugate projections and compression identities by exact integer arithmetic with cleared denominators. The displayed ranks are the formulas for the abelian subgroup's regular action. Its K5 example checks only cancellation and fails the girth requirement. The word identity is checked separately in five characteristics. These tests provide no verification of the external input, the infinite construction or the earlier transfer proofs.
