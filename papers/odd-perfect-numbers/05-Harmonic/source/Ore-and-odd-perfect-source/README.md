# Shared factors in harmonic and odd perfect numbers

Research draft for review, 29 December 2026. The main deductions assume the rational-point truncated Vojta inequality stated on page 3. Neither Ore's conjecture nor the odd perfect number problem is settled. The applications have not been independently verified or formalized.

## Guide

- Pages 1–2 give the claims and assess the theorem families screened.
- Pages 3–5 address exceptional curves and repeated primes in divisor sums.
- Pages 6–7 give the bounds for harmonic and odd perfect numbers.
- Pages 8–9 examine Problems 11.8 and 11.11, identify the remaining obstruction and link the sources.

## Build the note

With a standard TeX Live installation including the LaTeX packages listed in the preamble, run both commands from the extracted directory.

```sh
pdflatex -halt-on-error Ore-and-odd-perfect.tex
pdflatex -halt-on-error Ore-and-odd-perfect.tex
```

## Reproduce the finite checks

Use a Python 3 environment with SymPy 1.14.0 and assertions enabled.

```sh
python3 -m pip install sympy==1.14.0
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
```

The tests cover finite instances of the elementary inequalities, polynomial identities, arithmetic searches and a linear optimization. Dictionary key order in the printed optimizer can vary. The tests do not verify the asymptotic deductions or the external theorem.
