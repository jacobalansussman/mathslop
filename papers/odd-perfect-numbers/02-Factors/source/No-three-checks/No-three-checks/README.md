# Verification materials for Odd-perfect-without-three.pdf

This archive checks finite claims in a research draft. Mathematical arguments still need independent review, including the factor-count identity, the coverage of the search, and the large-sieve estimate. None of these files constitutes a Lean proof.

## Reproducing the calculations

Use Python 3.10 or later with assertions on. The short tests use only its standard library. From this directory run one of the following commands.

- `bash run_checks.sh small` checks the partial divisors, primality certificates, search and final table.
- `bash run_checks.sh short` also checks the sieve denominator and reciprocal tail.
- `bash run_checks.sh` also runs two independent implementations of the direct count through 360 billion. This takes longer and requires g++ with C++17 and OpenMP. Four threads are used by default. To change this use, for example, `OMP_NUM_THREADS=2 bash run_checks.sh`.

The runner compares results against the logs in `expected`. It writes its own results to `reproduced`. The first direct count works modulo 6. The second separates the four classes modulo 30 and restores over-removed exceptions at the end. The sums use 64-bit unsigned integers. Even the total of the rounded numerators over the surviving set is below the total over all integers from 701 through 360 billion in the four reduced classes. An elementary upper bound can also use all integers 5 modulo 6 and integration of the decreasing reciprocal, giving less than 4 times 10^18. Modular products in the sieves have factors under 30 million.

## Files and assumptions

The finite search uses `no_three_data.json`. The checker verifies the listed partial divisibilities and the primality of their factors by multiplicative order. A missing divisor only weakens the search. The charge is evaluated on the actual lower bounds collected along each branch. An unresolved branch cannot exclude the starting prime or pair. The depth guard has the same effect. In the logs, a zero pool when 5 is prescribed closes the branch. The printed total for such a branch is immaterial.

The optional `generate_witnesses.py` uses SymPy to look for divisors and generate the JSON. It can produce different sufficient lists on other versions. It overwrites the JSON in the current directory, so run it only on a working copy. No trust in this discovery step is required by the checker.

The Python files `equal_tail.py` and `check_special_prime.py` reproduce the calculation on pages 6–9 of Odd-perfect-equality.pdf. Only the bound labeled 5 is used here. The stated 0.133 includes the small corrections on page 5 of the new draft. The paper explains the analytic inputs, including the prime progression, large-sieve and triple-factor results.
