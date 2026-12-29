# Joint ramification of divisor-sum Frey curves

Jacob Sussman · 29 December 2026 · AI-assisted research draft for review

We study the Legendre curves with parameters $p^{a_p+1}$ for the exact prime powers of a hypothetical odd perfect number. The question is whether a useful higher-dimensional representation could lose all the primes dividing that number away from the coefficient prime. Odd perfect nonexistence and the restricted Ore conjecture remain open here.

## Main deductions

- Pages 2–3 give the exact characteristic-zero tensor conductor at odd primes away from the coefficient prime. The residual lower bound applies to the actual tensor before global semisimplification.
- Pages 4–5 give a geometric nonisogeny argument and a characteristic-zero criterion for algebraic constituents. These require at most one odd exponent among odd prime bases.
- Page 6 treats normal generation by inertia in a finite joint image. It allows diagonal coincidences between residual representations and distinguishes global from local semisimplification.
- Pages 7–8 apply the explicit numerical hypothesis (D) to row detection and prime counting. For coefficient primes 5, 7, 11 and 13 the row detection theorem also uses the small diagonal input (S). Under these inputs, only one-dimensional irreducible representations of the joint residual image can avoid every prime of the number away from the coefficient prime. The claim does not extend to all other possible Galois constructions.
- Pages 9–10 give arithmetic restrictions independent of (D) and (S). If a prime is absent from the residual tensor conductor, many copies of it must occur in the divisor count. A cyclotomic argument strengthens this when one of the suppliers is 1 modulo that prime but not modulo its square.
- The transfer discussion on page 9 assumes compatible local Weil–Deligne parameters. A positive conductor is allowed by the correspondence. The transfer is not used to prove the arithmetic statements.

## Points for review

1. Hypothesis (D) is a weakened version of an intermediate estimate in the December 14 preprint linked on page 11. Its use here retains the cost of all exceptional primes without assuming a three-full repunit. This generality requires review independently of the stated repunit theorem.
2. The small input (S) includes the coefficient equal to the exponent prime as well as coefficient one. The cited source reports the small diagonal cases in its introduction. We have not independently checked the original computations.
3. The order argument on page 8 counts distinct primes within a single row. Different rows can select the same prime. The finite examples exercise the loss calculation in isolation and do not provide perfect numbers with the specified odd-prime patterns.

## Reproduce

Tested with Python 3.12.16, SymPy 1.14.0 and pdfLaTeX. In the extracted folder, run with assertions enabled.

```sh
python3 -m pip install sympy==1.14.0
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Joint.tex
pdflatex -halt-on-error Joint.tex
```

The numerical comparisons and 144 short rows are finite parts of the proof. The remaining tests check 500 matrix ranks, the three-isogeny parameters, eight even perfect controls, 20 primitive selections, 80 constructed losses and 900 valuation identities. The argument has not been independently refereed or verified in a proof assistant.
