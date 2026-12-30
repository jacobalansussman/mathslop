# Prime divisibilities on arithmetic surfaces

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

**Status.** All main results assume the rational-point truncated Vojta inequality on page 2. Its cited preprint has not been independently verified here. This draft depends on the [earlier cycle paper](https://github.com/jacobalansussman/mathslop/blob/d556819aae9f56eec1eca631641ea46b51078b34/papers/odd-perfect-numbers/05-Harmonic/Cycles.pdf). Neither paper resolves the existence of odd perfect numbers or the restricted Ore conjecture.

## Main claims

- **Strong form of Theorem A, page 18.** Draw the prime divisibility graph and remove the Euler prime. If all exponents and the sizes of the remaining strongly connected components stay bounded, then in any sequence of odd perfect numbers tending to infinity the number of components with both listed properties tends to infinity. Each has a vertex with two distinct internal successors and a vertex whose internal predecessor count is at least its exponent minus two. An arbitrary number of simple directed cycles of bounded size cannot suffice.
- **Theorem B, pages 3–7.** Suppose a prime X has arbitrarily deep representations by iterated geometric sums. If z sends a factor X, has the same limiting logarithmic size as X, and is independent of the chain over small coefficients, then an integral w supplying z at a fixed even exponent must give a third independent variable. The proof controls the derivatives of w on an algebraic surface.
- **Pages 8–11.** Several different chain primes are used. The record argument needs reserves of the unspent copies of every earlier prime. The proof does not impose a bound on the number of components.
- **Pages 12–17.** A second-order differential identity rules out a simple cycle without adjacent squares at a record. Page 18 charges the remaining simple cycles to distinct contributions at 3.

## Review priorities

1. Page 5 uses the full divisor height in (V). Check the ramification calculation on the pullback of one fixed surface and persistence of the lower-level count. Page 6 needs the actual components of the determinant divisor. Page 7 uses the Hodge index theorem on a surface.
2. Check that the tower levels and field extensions used for the derivative identities are fixed before letting the height grow. At no stage is uniformity of the exceptional set in the tower depth assumed.
3. Check that repeated upper targets in the component order are handled by the strict comparisons on page 9. The next singleton needs to leave a positive fraction of its cofactor budget unused on page 11.
4. The inequalities on pages 15–17 are strict because the equal-height case on page 13 already contradicts Theorem B. In particular the exponent-four endpoint depends on that prior argument.

## Reproduction

Tested with Python 3.12, SymPy 1.14.0 and pdfLaTeX. Run from the extracted directory with assertions enabled.

~~~sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Surfaces.tex
pdflatex -halt-on-error Surfaces.tex
~~~

The script checks polynomial identities, rational bounds, congruences and small order comparisons. It cannot certify the geometric deductions. No formal proof or peer review is claimed.
