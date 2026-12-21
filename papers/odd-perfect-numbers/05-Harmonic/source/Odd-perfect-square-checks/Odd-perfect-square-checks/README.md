# Harmonic squares and forced primes
Research checkpoint, 19 December 2026 (US Eastern).

Read Odd-perfect-harmonic-squares.pdf for the hypotheses, arguments and scope.
The restriction on 32 primes applies to odd harmonic numbers greater than one
whose prime exponents are all exactly two. It cannot be applied directly to
odd perfect numbers. See page 3 for the separate statement that does apply.

## Run both checks

Use Python 3.9 or newer with the standard library and assertions enabled.
No external packages, network requests or optimization solver are needed.
From this directory run

    python3 -B check_count.py
    python3 -B check_weights.py

Compare the outputs to count-results.txt and weight-results.txt. Both commands
should finish with exit code zero. The first command already runs check_paths.py.
Run python3 -B check_paths.py alone for the first bound and the 25-step result.
MANIFEST.sha256 contains checksums for convenience.

## Certificate formats

- paths.txt has one starting prime and its chosen next prime per line.
  Zero indicates a member of the nine-prime obstruction. The verifier checks
  the obstruction, verifies edges, detects loops and checks coverage of all
  39,231 primes in the requested residue class through one million.
- prime-proofs.txt and short-proofs.txt each start from an elementary sieve
  through one million. Each line gives n, a, then the distinct prime factors
  of n-1. Earlier lines prove any needed factors above one million.
  The multiplicative order of a modulo n must equal n-1.
- short-paths.txt has 18,781 rows. The first entry is a candidate minimum s.
  The first forced value q=(s*s+s+1)/3 is implicit. Remaining entries are
  successive divisors of (q*q+q+1)/3. An entry below s that exceeds one
  terminates a path, even if composite. Every other entry used as a successor
  must be a verified prime. A small prime factor can also be detected by gcd.
  The initial q is necessarily prime under the hypothesis being contradicted.
  A failed compositeness test never serves as proof of primality.
- In weights-L.txt, a row q t means w(q)=t/10^11. A row q p t gives
  z(q,p)=t/10^11, with omitted pair weights equal to one. The checker
  reconstructs the two roots for every eligible q and computes all valuations
  itself. The inequalities use exact rational comparisons.

## Suggested Lean order

1. Define U and D by cancelling gcd(n, sigma(n)). Prove the divisibility
   criterion for harmonicity and the order-three lemma for p^2+p+1.
2. Formalize the closed-set equivalence on page 2, including total multiplicity.
   Prove the largest-prime lemma by subtraction. Formalize the nine primes
   around 7 before importing any larger tables.
3. Prove the path induction separately for arbitrary N. Either a successor
   divides U(N), has exponent other than two in N, or supplies the next step.
   Use a verified primality and divisibility checker to establish coverage.
4. Prove the minimum-prime reduction and correctness of each branch of the
   finite sieve. A certificate checker needs both sound rejection rules and
   full enumeration of the interval. Comparisons with precomputed totals
   alone do not establish coverage.
5. For page 6 first prove the abstract rational-weight lemma by summing
   valuations and multiplying inequalities over a finite subset.
   Instantiate it only after verifying the tables. Page 4 is independent
   of these weights and uses the finite size and prime bounds on page 3.

There is no Lean proof in this archive. The programs check the finite claims,
not the unproved uniform bound or the converse to Ore's implication.
The public abstract of Yi Yu, aiXiv 2612.01967, reports the exclusion of 7.
https://aixiv.online/abs/2612.01967
