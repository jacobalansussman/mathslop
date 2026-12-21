# Largest prime factors of odd harmonic numbers and a square criterion

Research manuscript and literature review, 20 December 2026.

## Contents and status

* Odd-harmonic-prime-factors.tex contains the main article, proofs, computational appendices and linked references.
* Odd-harmonic-prior-art.tex contains the comparison of individual claims with public sources.
* checks/ contains reproducible computations and expected text logs. The mathematical proof of Theorem 1 does not use these experiments.
* reproduce.sh runs all seven checks and compares their output with the saved logs.

The draft deliberately leaves the byline and affiliations open. AI assistance was used in the mathematics, code and writing. This is a manuscript for independent review. There is no assertion of priority or independent validation. No verification files are included. The two instances of the positive-integer abc inequality are explicit hypotheses. The Taylor preprint is a separate input in the comparison only. Nonexistence of odd perfect numbers, the parity restriction of Ore's conjecture and the proposed cubic denominator bound all remain unsettled here.

## Building

The two TeX sources are self-contained. The bibliography is embedded. On a standard installation with pdfLaTeX, Latin Modern, AMS packages, mathtools, booktabs, geometry, xcolor, microtype, fancyhdr, enumitem and hyperref, run each command twice or until references stabilize.

    pdflatex -halt-on-error Odd-harmonic-prime-factors.tex
    pdflatex -halt-on-error Odd-harmonic-prior-art.tex

The accompanying PDF copies are the outputs of the reviewed sources. PDF metadata may differ across builds.

## Reproducing the calculations

The reference run used Python 3.12.16, SymPy 1.14.0, GCC g++ 14.2.0, OpenMP and GNU/Linux with 32-bit unsigned int. Python 3.10 or later is recommended. The C++ implementation uses GNU unsigned 128-bit integers. The two-prime check compiles a small C++17 program in a temporary directory. Run from the extracted directory.

    sha256sum -c SHA256SUMS
    bash reproduce.sh

The reproduction command uses temporary files, checks for differences with the supplied logs and exits on error. It defaults to five threads for the large sieve. To change this, set OMP_NUM_THREADS before running. Textual variations across versions of SymPy can affect the rendering of polynomial coefficients.

To run individual checks in checks/ use the following commands.

    python3 -B check_comparisons.py
    python3 -B check_unconditional.py
    python3 -B check_square_identity.py
    python3 -B check_multiplier.py
    python3 -B check_transfers.py
    python3 -B verify_square_pairs.py
    g++ -std=c++17 -O3 -fopenmp verify_square_residues.cpp -o residues
    OMP_NUM_THREADS=5 ./residues 1000000000

## Meaning of the logs

* comparisons.log checks exact fractions in the comparison with earlier results.
* unconditional.log checks the explicit bound on 1,563,750 ordered pairs of odd roots from 1 to 2501 and odd multipliers from 3 to 2501. Every pair is checked at the largest prime of the square when present. There were 376,899 external prime tests under the shared-prime hypothesis. Only two of those had P greater than U. The closest observed example to the constant 3/2 had root 27, multiplier 1093 and U equal to 1094. The example is a lower bound on any universal constant for the full stated domain.
* identity.log independently enumerates divisors for odd roots through 30000 and checks the two survivors and exponent-doubling identity.
* multiplier.log contains symbolic resultants, congruence tests, 5,155 constructed transfer cases and exponent checks. The constructed inputs may fall outside the hypotheses of the final theorem.
* transfer.log records an auxiliary check of the prime-multiplier identities on 1,916 sets from the earlier proof. The broader multiplier script tests the current argument.
* pairs.log records the finite exclusion of all formal pairs with at most two distinct primes in m, using the proof of coverage in Appendix A. The number of distinct primes of mx is a different parameter.
* search.log records the full odd-square sieve through 10^18, excluding 1. The operand 1000000000 limits the square root. The six rows before the summary are all candidate residues. Two pass the formal test. Both fail the matching criterion. This code stops for separate evaluation of a hit outside its programmed primality range or sharing a factor with m. No such case occurred.

## Independent review priorities

1. Check the sign and primitive reduction of the triple in (T2). Check the full shared-prime hypothesis of Theorem 1, including cases with P at most U.
2. Recompute (T5) through (T9) directly. Verify the second and third congruences and track the positive terms after the leading coefficient is removed.
3. Check the disjoint allocation of the cofactor M and the remaining factor C, especially a square supplier dividing e. Revisit the cases of exponents 8, 10 and 12, where some margins are small.
4. Review the interval coverage and parity separation argument of Appendix A. Audit the C++ integer widths, the recursive prime certificates, and the root range.
5. Check recent bibliographic records and thesis citations separately before considering any public submission. The author and approval decisions remain open.
