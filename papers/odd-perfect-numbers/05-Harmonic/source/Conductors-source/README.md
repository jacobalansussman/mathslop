# Ramification and shared primes in divisor sums

Jacob Sussman · 29 December 2026 · AI-assisted research draft for review

This companion to *Finite incidence schemes for odd perfect and harmonic numbers* studies the restricted Ore problem for odd harmonic numbers with divisor count congruent to 2 modulo 4. Both the restricted Ore conjecture and the odd perfect number problem remain unresolved.

## Results and dependencies

- **Pages 2–3.** Taking roots of labels and row ratios before imposing the row equations gives finite tests via tame inertia and the odd part of the Artin conductor. On a perfect chart the required degree of each ratio cover can be chosen from the exponents and number of labels. Equation (1) includes ramification at odd primes outside the label set. The prime 2 is checked separately.
- **Page 4.** The strong Artin input with compatible local parameters would give the same tests on automorphic conductors. The transfer alone does not exclude a chart. The direct torus embedding yields intersections of the expected dimension and supplies no extra Zilber–Pink constraint.
- **Pages 5–6.** Quadratic reciprocity rules out a family of full, strongly connected charts with all exponents distinct. Parameters can be chosen at every allowed cycle length so that the unique odd 2-adic solution has distinct coordinates. For every fixed precision, increasing odd primes can meet the congruences. The primes may vary with precision. This exclusion uses classical results.
- **Pages 7–11.** Theorem 4 assumes the precise truncated Vojta statement (V). It bounds repeated factors and overlap in a second divisor sum. The argument for two different prime-power sources additionally uses Dethloff and Lu, Proposition 4.3.
- **Pages 12–14.** Under the stated inputs the proposed bound for the product of a fixed number of exact prime powers with growing exponents improves from an exponent of 2/5 to 1/3, up to a vanishing error. The arbitrary-size version has a residual term from small primes of the exceptional row and needs control of unmarked output. Corollary 7 gives a stronger bound for a single source under additional restrictions.

The draft has not been formally verified or independently audited. In particular, a formal verification of an input would leave the deductions in this paper to check.

## Review priorities

1. Check the geometric step on page 11. Both the divisor and its cofactor must be integral. The proof uses finiteness of the normalization map over the torus to control reductions to the removed pole divisors and the logarithmic Iitaka fibration to eliminate dimension one.
2. Check the exceptional curve on pages 8–9. In the half-overlap estimate it matters that the original geometric sum has odd length. The irreducible binomial argument separates the two possible cases over an odd cyclotomic field.
3. In the unbounded selection on page 13, the two small thresholds remain fixed while taking each size limit. A bound for fixed pairs alone cannot justify summing arbitrarily many error terms.

## Reproduce

Tested with Python 3.12.16 and SymPy 1.14.0. Run with assertions enabled in the extracted folder.

```sh
python3 -m pip install sympy==1.14.0
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Conductors.tex
pdflatex -halt-on-error Conductors.tex
```

The script computes orbit dimensions directly, checks the quadratic label criterion, reconstructs valuations by twisting, and compares the full-row criterion with exact integer equations. For each of 21 cycle sizes it constructs the parameters, restarts the lift on the resulting fixed chart, and checks distinctness and a prime tuple modulo 65,536. It also tests 3,590 polynomial cases by exact arithmetic. It neither computes automorphic representations nor verifies the conditional height estimates.
