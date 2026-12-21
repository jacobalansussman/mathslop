# Degree of the exceptional set

This archive accompanies Exceptional-set-degree.pdf. The argument concerns the zero-constant inequality T >= 24H/25 on rational points with distinct prime contacts counted just once. It does not resolve the existence of odd perfect numbers.

## Reproduce the finite checks

Extract the archive and run `python3 verify_exception.py` with Python 3.9 or later. Only the standard library is needed. The script reads primes.txt in the same directory. Compare with results.txt. The verifier uses trial division and exact integers. It stops at the first failed condition.

The constants for the square construction are checked first. For each dimension from 9 through 1000, the program takes a prefix of the prime list or one of three replacement sets in the source. It verifies the pool size, distinctness, primality and the single uniform inequality from page 4. It does not enumerate tuples. The argument covering all choices from one pool and the degree arguments are mathematical proofs in the note. The analytic asymptotic on page 5 is separate from this finite calculation.

The prime list is a witness. Its order is designed to favor small prime divisors of p^3-1. Validity depends only on the verified inequalities, independently of any search method.

## Typeset the note

The LaTeX source is escape.tex and the vector graphic is degree.pdf. Run `pdflatex escape.tex` twice in this directory with a standard TeX Live installation including Latin Modern. The included graphic can also be regenerated with `python3 figure_degree.py` using ReportLab. The linked references are embedded in the note.
