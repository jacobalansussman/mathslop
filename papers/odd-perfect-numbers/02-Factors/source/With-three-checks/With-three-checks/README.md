# Finite checks when 3 divides the odd perfect number

This archive accompanies Odd-perfect-with-three.pdf. The proof uses Odd-perfect-factor-counts.pdf and Odd-perfect-equality.pdf. The earlier sieve computations for page 5 have their own scripts in Equal-count-checks.zip.

## Reproduction

Run `python3 check_with_three.py` from this folder using Python 3.10 or later. No external package is required. The expected output is in with_three_run.log. Displayed decimal values are for convenience. The final comparison uses exact rational arithmetic.

The checker verifies the multiplicative-order primality certificates and the partial divisor lists in with_three_data.json. For a prime candidate r, each prime divisor of r − 1 has already been certified. The checker verifies the product, then checks a residue with multiplicative order exactly r − 1. This forces r to be prime because the unit group has at least r − 1 members. The induction begins with 2.

The function possible returns True when the proposed case has been excluded. A node limit or an uncompleted branch leaves the prime in consideration. This check allows more possibilities than the exact divisor sum, since only certified factors are forced. The note explains why the charges are necessary. The checked numeric comparisons do not verify that explanation.

The optional generator generate_three.py needs SymPy. It writes JSON in the current working directory. Use a separate copy if regenerating the data. Different versions can return different partial divisor lists. The checker does not rely on the generator for correctness.
