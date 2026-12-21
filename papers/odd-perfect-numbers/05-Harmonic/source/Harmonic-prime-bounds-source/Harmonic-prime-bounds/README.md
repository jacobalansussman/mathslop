# Largest prime factors of odd harmonic numbers with twice an odd number of divisors

Research draft, 20 December 2026. AI assistance was used. No claim of priority, external review, or Lean verification accompanies this draft.

## Reproduce the manuscript

Use a standard TeX Live installation with Latin Modern, the AMS packages, mathtools, microtype, enumitem, booktabs, fancyhdr, geometry, xcolor and hyperref. Run twice to resolve cross-references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error Harmonic-prime-bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error Harmonic-prime-bounds.tex
```

## Reproduce the checks

The recorded run used Python 3.12.16, SymPy 1.14.0 and g++ 14.2.0 with OpenMP and unsigned 128-bit integers. Only the transfer test needs SymPy. Run these commands inside the extracted folder. The comparison files contain the expected standard output. A successful diff prints nothing.

```sh
g++ -O3 -std=c++17 -fopenmp verify_square_residues.cpp -o residues
OMP_NUM_THREADS=5 ./residues 1000000000 > search.new
diff -u search.log search.new
python3 check_square_identity.py > identity.new
diff -u identity.log identity.new
python3 check_transfers.py > transfer.new
diff -u transfer.log transfer.new
```

For a short test pass 1000000 instead of 1000000000. The final count then differs. The full search parameter is an upper bound on the odd root of the square. The admissible multiplier is derived from the congruence and has no search cutoff. For every hit in this run the multiplier was coprime to the square and below 10^12. The program aborts if those conditions fail, so another run could require a general prime-power check.

- The C++ program enumerates the six candidates on page 8 by a segmented sieve. The Python identity check uses direct divisor enumeration through root 30000 and independently recomputes both actual harmonic means.
- The transfer check constructs examples by factoring divisor sums. It uses a prime P dividing the divisor sum of a specified prime power and chooses auxiliary components that supply the needed valuation. It tests identities and resultant congruences even when P is not largest and the number is not harmonic. It is a finite diagnostic, with deliberately restricted enumeration. The initial run made 1929 tests with 13 repeats. The included version retains 1916 distinct configurations and checks 6562 resultant congruences. It also checks the rational exponent arithmetic.
- None of these calculations tests abc or establishes a universal asymptotic inequality.

## Review priorities and remaining questions

1. Check the transfer of the reduced numerator U and denominator D through equation (5). In particular e includes the factor D. Confirm the radical saving in (6) independently, including the case of positive t.
2. In Lemma 4 check both moduli. Reduction modulo r uses the coefficient m and requires r not to divide e. Reduction modulo the full power uses the coefficient (1-r)m and keeps e. The fourth-power case uses the first version. The square case uses the second.
3. Check the separation of the square suppliers in Section 6. When one base divides M, the argument pays for it using M only once. Otherwise C absorbs the bases in the first subset, while the resultant estimates the other subset. The smallest exponent in that split is 19/28, strictly above 2/3.
4. The prior 20/61 exponent used a single supplier at exponent four. The present 303/952 uses the same fixed abc exponent 1.01 with the collective argument. The 6/19 plus epsilon form permits arbitrarily small positive abc losses. No numerical value of the implied constants is asserted.
5. The open question is whether any divisor passing the square congruence yields the required prime power with the correct exponent. The fixed-support bound depends on the number of distinct primes. The component bounds permit arbitrarily many primes. The converse implications in Section 1 also remain unresolved.
6. Before public use, compare with research on largest components, upper bounds for prime factors of odd perfect numbers, harmonic divisor numbers, deficient-perfect numbers and spoof perfect numbers. The references in the manuscript give context and do not certify novelty.
