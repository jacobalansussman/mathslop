# A denominator bound with arbitrary exponents

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

**Status.** The main results are conditional on the rational-point truncated Vojta inequality (V) for the fixed smooth log pairs used in the proof. The cited preprint is not independently verified here. There is no claim of a proof of odd perfect nonexistence, unrestricted finiteness or the restricted Ore conjecture.

## Proposed result

For an odd positive integer n with at most one odd exponent, write D for the reduced denominator of σ(n)/n. A prime p of n branches when the divisor sum of its exact power contains two different prime factors of n. Theorem 1 bounds log n by a constant times 1 + log D when the number of branching primes is bounded. Neither the exponents nor the number of primes is bounded in the hypotheses.

Corollary 2 applies this to odd perfect numbers, and more generally to odd harmonic numbers whose divisor count is twice an odd number. In a family tending to infinity, even after omitting any fixed number of branching prime powers, the others must carry a positive fraction of log n. This fraction is not effective and can depend on the number omitted.

The proof includes the steps adapted from the [earlier bounded-exponent analysis](https://github.com/jacobalansussman/mathslop/blob/3dcbc49aa6ea3aa3b7ba9661f8c4d765aea05754/papers/odd-perfect-numbers/05-Harmonic/Branching.pdf). The count here refers to the full graph. A branch may join two different ordinary components.

## Review priorities

- Pages 3–6 use (V) with moving coefficients and with fixed and diverging exponents. The two conics with four different branch points are important for treating consecutive double edges.
- Pages 7–8 control both signs of the valuation error. The geometric decay in (5) allows the limiting transfers to conserve all the weight even on an infinite set of vertices.
- Pages 9–13 use a logarithmic determinant with a count of negligible size. Check that the direction of motion can be chosen rationally. The positivity argument must also handle a possible odd-exponent vertex with no regular predecessor.
- Pages 14–17 use actual heights of effective divisors. A finite list of models is fixed before choosing the first sufficiently deep level. The final prime contact has to be off the ramification already credited to the change of level. The order of limits is essential.

## Reproduction

Tested with Python 3.12, SymPy 1.14.0 and pdfLaTeX. From the extracted directory run

~~~sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Denominator.tex
pdflatex -halt-on-error Denominator.tex
~~~

The tests cover finite arithmetic identities, the indicated polynomial and exponent ranges, and small transfer matrices. They do not verify (V), the geometric arguments, or the limiting steps. No formal verification, peer review or priority claim is implied.
