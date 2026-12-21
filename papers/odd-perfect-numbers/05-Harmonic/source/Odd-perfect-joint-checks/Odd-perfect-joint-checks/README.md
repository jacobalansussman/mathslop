# Joint sieve for odd harmonic squares

Read Odd-perfect-joint-sieve.md first. The result is a computer-assisted proof draft. It treats squares of odd squarefree bases. It does not settle the existence question, general harmonic numbers or odd perfect numbers.

## Verify

Extract the archive and run these commands from its directory with Python 3.9 or later and assertions enabled.

    python3 -B verify_charges.py
    python3 -B verify_integral.py
    python3 -B low.py

All three are required. Compare the combined output with full.log. No network, solver or nonstandard packages are required. The last step uses blocks of 50 million bytes, plus a temporary slice buffer and other tables. The independent C++17 cross-check for the weight table and low prime counts is optional.

    g++ -std=c++17 -O3 crosscheck.cpp -o crosscheck
    ./crosscheck

Compare its output with check2.log. It checks every pair of cells and tests the second polynomial directly on the surviving candidates. It does not check the tail analysis, the initial paths or the mathematical proof.

## Certificate interpretation

* charges.txt consists of 2880 rows indexed from zero. Entries are integer numerators over 100000 for the two column weights, d=3 then d=1. The optimizer is irrelevant to soundness.
* paths.txt supplies an arrow from each listed prime to another verified prime, or zero for the initial obstruction. check_paths.py checks the arrow divisibility, absence of dead ends, and coverage via a direct prime sieve. For each candidate r above a million, prime-proofs.txt lists r, witness a, and all distinct prime factors of r-1. Earlier rows prove the factors above the sieve cutoff. The checker verifies the full factorization and proves that the order of a modulo r is r-1, forcing r to be prime.
* low.py verifies the two low sums, and bounds for the basic sieve denominator through four million. Its log enclosure uses 2 atanh(z) on a mantissa grid of step 1/4096, with z at most 1/3. The omitted series after degree 29 contributes less than one unit at scale 10^12, so two units above the rounded value cover rounding and truncation. The integral is rounded down by retaining the first two positive terms for log(n/(n-1)).
* verify_integral.py checks the shorter ranges of the basic sieve, the enhanced denominator, ray bounds, and final arithmetic. The low sums enter by rational upper limits also enforced by low.py. The dynamic program runs in descending index order to avoid repeated primes. It discards indices beyond 3000, as needed only for a lower bound.

## Suggested formal proof obligations

1. Show harmonicity implies the prime multiplicity bound and prove the initial obstruction and finite path certificates.
2. Prove the charge lemma for all sources and targets, including the exceptional quadratic equation, nonintegral cell boundaries and the exact coverage of the two cell tests.
3. Formalize the two low interval sieves and the extra residue count. The latter must remove the overlap at zero exactly once.
4. Prove or import the interval large sieve and explicit progression estimates. Verify the basic denominator calculation, then the local weight expansion, monotone rounding, tail integral and final comparison.
5. Formalize the application to a subset of exponent components in a perfect number separately, with its hypotheses explicit.
