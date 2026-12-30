# Concentration in divisor sums of odd integers

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

The results below assume the rational-point truncated Vojta inequality (V) on page 3. The cited preprint has not been independently verified here. This is a research draft. It proves neither nonexistence nor general finiteness of odd perfect numbers or of the restricted harmonic family.

## Main statements

Write L = log n. Assume n is odd, at most one prime exponent is odd, and the reduced denominator of σ(n)/n has logarithm o(L). This includes any sequence of odd perfect numbers tending to infinity and any such sequence of odd harmonic numbers with τ(n) congruent to 2 modulo 4.

- Theorem 1 on page 1 bounds the part of any **one** prime-power divisor sum supported on any set of primes of combined log size o(L). The result is o(L), uniformly over rows.
- Theorem 2 on page 2 charges simultaneous costs to prime powers with large exponents. A prime congruent to 2 modulo 3 with diverging exponent carries at most one fifth of L in the limit. See (9) on page 14 for the simultaneous bound across all positive limiting weights.
- Lemma 6 on pages 15–17 separates paths beginning at different large powers on a common local scale. Theorem 7 on pages 18–20 bounds the weight at large exponents by the total passing through links small relative to the source. The right side is not known to vanish in general.
- Theorem 8 on pages 20–23 bounds the entire log contribution of primes q for which q minus one is a power of two by o(L). This controls all powers of all Fermat primes together. The proof allows the number of distinct prime factors in an output to be unbounded.

## Review priorities

The main geometric steps are the passage to small coefficient fields on page 3, the discrepancy argument on page 6, the use of affine logarithmic subadditivity on page 7 and the valuation calculation after a finite extension on page 16. The walk proof takes the size limit before the exponent and link cutoffs. On page 23 the slope lower bound keeps the original representation of the odd-exponent prime fixed as the finite domain grows.

## Reproduction

Use Python 3 with assertions enabled and pdfLaTeX. From the extracted directory run

~~~sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Transfers.tex
pdflatex -halt-on-error Transfers.tex
~~~

The deterministic tests cover finite order and lifting claims, product sets, modulus rounding, exact transport marginals, marked walks and Gauss-norm slopes at all breakpoints for a finite list of polynomials. They do not certify the height conjecture, the limiting arguments or the geometric proofs. No formal verification, peer review or priority claim is implied.
