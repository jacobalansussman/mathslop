# The cost of permuting positions in matroid word completions

[Paper](Permutation.pdf) · [AMS-LaTeX source](Permutation.tex) · [Non-Pappus checks](pappus_check.py) · [Alternation and group checks](alternation_check.py) · [Results](permutation-checks.txt)

AI-generated draft for independent review, 27 December 2026.

The [word formulation](../papers/Matroid-Powers.pdf) allows an arbitrary completion. Here the extra requirement is equality of the filled arrays after simultaneously permuting their row and column positions. The original partial pattern itself can change under such a permutation.

Theorem 1.1 predicts that the invariant exponential rank base equals the matroid rank $d$ precisely for matroids representable over a commutative field. Otherwise every sequence of rank $d^n\exp(o(n))$ has position stabilizers of order $\exp(o(n\log n))$. The proof converts integer products of minors to rank bounds over arbitrary division rings by alternating rows and retaining triangular pivots.

For the non-Pappus matroid, unrestricted minima are $3^n$ by a quaternion representation. The invariant minima have lower exponential base at least $(4^4 2^2 3^6)^{1/12}=3.086163688\ldots$. This example belongs to both matroid classes in Question 5(c). The gap concerns the imposed symmetry.

## Reproduction

Run with Python 3.9 or later and TeX Live with AMS classes and Latin Modern.

~~~sh
(python3 -I pappus_check.py && python3 -I alternation_check.py) > replay.txt
diff -u permutation-checks.txt replay.txt
pdflatex -halt-on-error -no-shell-escape Permutation.tex
pdflatex -halt-on-error -no-shell-escape Permutation.tex
~~~

The first script computes the ranks of all 36 pairs and 84 triples using Gaussian integers, and checks each signed bracket replacement. The last decimal is a floating-point evaluation of the exact expression. The second checks the Laplace argument in 90 integer examples, rectangle pivots and repeated letters in small sizes, and 140 packet commutators with internal twists. These finite checks leave the general algebraic and permutation-group arguments for independent review.
