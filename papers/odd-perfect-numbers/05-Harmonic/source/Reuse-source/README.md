# Prime reuse across two generations of divisor sums

Jacob Sussman · 29 December 2026 · AI-assisted research draft for review

**Status.** These are proposed deductions under (V), the rational-point truncated Vojta inequality on page 2 of the paper. The preprint cited for this input has not been independently verified here. This draft does not prove the nonexistence of odd perfect numbers or the restricted Ore conjecture.

## Main claims

1. **Theorem 1, pages 2–8.** For a fixed number of comparable prime powers whose exponents have least prime factor tending to infinity, take large pairwise coprime odd divisors of each power minus one. Combine the original differences with the divisor sums of fixed powers of those divisors. The proposed bound makes the total logarithmic loss from repetition negligible, counting across both generations and within each generation.
2. **Theorem 5 and Corollary 6, pages 9–10.** For odd harmonic numbers with divisor count congruent to 2 modulo 4, select a fixed number of exact prime powers. Assume that the least prime factors of the exponents plus one tend to infinity and each first divisor sum has boundedly many distinct prime factors. The proposed exponent for the product of the selected powers is 1/4, improving to 1/5 if the exponent-one prime is outside the first outputs, and 1/7 if its logarithm is negligible or it is absent. The unbounded-selection version requires additional control on second outputs.
3. **Page 11.** The proof tracks its loss when many small factors carry the output. A construction for standalone composite lengths shows why the least-prime-factor condition alone cannot ensure the presence of a large factor. It does not produce a perfect number.
4. **Theorem 7, pages 12–16.** For a fixed number of exact components with exponents tending to infinity, the second estimate removes all restrictions on the factors of the lengths and on the number of output primes. If their product is A and Q is the prime of exponent one, the proposed bound is $A^3\\sqrt Q \\le n^{1+o(1)}$. Use Q = 1 when there is no such prime. The proof uses a separate calculation for the two conjugate factors that can occur over a quadratic field. The example at 13 realizes a one-third overlap in the polynomial calculation before the parity condition.

## Review priorities

- Check that the height bound on relative logarithmic forms survives the removal of vertical poles on the fixed arithmetic model. Page 3 explains the field of functions whose logarithmic heights are negligible on the chosen subsequence.
- Check the passage from a birational torus map to Laurent polynomials on page 5. The quasi-Albanese theorem alone gives birationality. The separate pole argument is essential.
- Check the specialization and Galois argument on page 6, including the possibility that an automorphism moves both the positive root and the roots of unity.
- Check the three uses of fixed thresholds, including the distinction between a bounded number of sources and a bounded number of factors in their outputs.
- Check the split case on pages 14–16. The character count excludes both 1 and -1. The congruence modulo four applies after the contact calculation has forced the integer denominator to be one.

## Reproduce

Tested with Python 3.12.16, SymPy 1.14.0 and pdfLaTeX. Run from the extracted directory with assertions enabled.

```sh
python3 -m pip install sympy==1.14.0
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Reuse.tex
pdflatex -halt-on-error Reuse.tex
```

The code checks 576 same-source and 2,574 cross-source examples, 19,456 three-recipient accounting cases, the split factor at 13, and character counts for all 43 primes congruent to 5 modulo 8 below 1,000. It also tests the indicated symbolic identities and composite-length examples. The finite calculations do not establish the geometric estimates. There is no Lean verification or independent referee report for this draft.
