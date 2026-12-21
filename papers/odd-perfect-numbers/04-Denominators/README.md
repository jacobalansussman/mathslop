# Reduced denominators and deletion

[Odd perfect numbers](../README.md) · [Lean projects](../lean/README.md)

For $D(m)=m/\gcd(m,\sigma(m))$, the general cubic upper bound remains a conjecture. The [formal results](../lean/README.md) cover explicit implications, small supports and prime cutoffs.

## Papers

- [A conjecture about deficient numbers](Odd-perfect-denominators.pdf) · PDF
- [Beyond the prime bound of 1,000](Odd-perfect-prime-overlap.pdf) · PDF

## Research notes

- [Counting and searching possible denominator exceptions](Odd-perfect-denominator-forest.md)
- [An eighth-power denominator test for odd perfect numbers](Odd-perfect-eighth-power.md)
- [Removing the smallest component of an odd perfect number](Odd-perfect-minimum-deletion.md)
- [A fifth-power bound would suffice](Odd-perfect-quintic-reduction.md)

## Source and check packages

Each ZIP keeps the original working layout, including the data and logs used by its scripts. The source links open browsable copies of the programs and manuscript sources.

- [Odd-perfect-eighth-checks.zip](Odd-perfect-eighth-checks.zip) · [Browse source](source/Odd-perfect-eighth-checks/)
- [Odd-perfect-quintic-checks.zip](Odd-perfect-quintic-checks.zip) · [Browse source](source/Odd-perfect-quintic-checks/)

## Standalone checks

- [check_deletion.py](check_deletion.py) · [Output](logs/check_deletion.py.log)
- [check_odd_denominator.py](check_odd_denominator.py) · [Output](logs/check_odd_denominator.py.log)
- [verify_denominator_forest.py](verify_denominator_forest.py) · [Output](logs/verify_denominator_forest.py.log)
- [verify_overlap.py](verify_overlap.py) · [Output](logs/verify_overlap.py.log)
- [verify_quintic_reduction.py](verify_quintic_reduction.py) · [Output](logs/verify_quintic_reduction.py.log)
- [verify_radical_obstruction.py](verify_radical_obstruction.py) · [Output](logs/verify_radical_obstruction.py.log)
