# Factor count and equality checks

Use this with Odd-perfect-factor-counts.pdf (revision 3) and
Odd-perfect-equality.pdf. The calculations support the draft argument.
They are not a formal proof of its mathematical steps, and they make no
claim of resolving existence of odd perfect numbers.

## Run locally

Run `bash run_checks.sh short` with Python 3. This needs only the standard
library. The short test verifies the small witnesses, the base denominator
inputs and the tail calculations. Do not run Python in optimized mode.

Run `bash run_checks.sh` for the full test with Python 3, SymPy, and
g++ supporting C++17 and OpenMP. It uses four threads by default. The two
complete sieves each visit the range through 360 billion, so the full check
can take several minutes. No network connection is needed once the tools
are installed. The runner creates a reproduced directory.

## What to check

* check_factor_counts.py checks polynomial identities, the extra arithmetic
  for the constants, and local link behavior on primes from 5 to a million.
  The latter test illustrates the argument. It is not used as a general theorem.
* eq_small.py verifies the table on page 3 and the final rational comparisons.
* check_special_prime.py is shared with the earlier prime-square paper.
  Only the base calculation with j equal to 3 is needed for this addendum.
  The earlier paper's least-prime hypothesis is not an input.
* equal_tail.py proves the additional finite comparisons using integer lower
  and upper bounds, with the analytic assumptions on pages 6 to 9. The
  initial decimal guess for a fractional power is corrected by exact inequalities.
* sieve_equal.cpp enumerates the finite segment using a single progression
  modulo 6. audit_equal.cpp splits it into four progressions modulo 30,
  marks composites differently, and checks exceptional prime inputs by
  trial division. Both round every reciprocal upward at scale 10^18.
* The two implementations share the mathematical test. Agreement is a
  check on implementation, not on the derivation of the test.

The reference arithmetic logs in expected can be examined without running
the programs. Page references are to the addendum unless stated otherwise.
