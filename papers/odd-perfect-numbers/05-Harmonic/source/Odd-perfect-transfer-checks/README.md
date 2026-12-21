# Reproduction notes

Mathematical diagnostics, 20 December 2026.

Run these commands in the extracted directory. The new script uses Python and SymPy. It was tested with Python 3.12.16 and SymPy 1.14.0. The older certificate script uses the standard library and requires assertions enabled.

```sh
python3 -B check_multiplier.py > run.log
diff -u test.log run.log
python3 -B verify_overlap.py --direct > prior.log
diff -u overlap.log prior.log
```

The first script reproduces the symbolic, finite and rational arithmetic tests of the multiplier note. The second script reproduces only the older certificates in the prime overlap report. Its original contents are included for comparison. The stored outputs are separate. If the symbolic ordering changes across SymPy versions the coefficient printout may differ.

The conditional bounds are deductions on paper. These programs do not prove the abc input or verify the complete argument. No additional automation or external service is required.
