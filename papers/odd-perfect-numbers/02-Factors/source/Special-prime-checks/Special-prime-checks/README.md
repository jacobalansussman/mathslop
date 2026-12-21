# Special prime calculation

The accompanying note Odd-perfect-special-prime.pdf explains what the arithmetic proves and which number-theoretic claims it assumes. In particular, the published lower bound of 100 million on the least prime is an input for this restricted family. The finite checks here cannot establish nonexistence.

Run `bash run_checks.sh` from the unpacked directory. The script uses Python 3, g++ with OpenMP and diff. It writes binaries and new logs to reproduced/. Set OMP_NUM_THREADS to choose a thread count, for example `OMP_NUM_THREADS=2 bash run_checks.sh`. The reference outputs are in expected/. The code needs no network access.

For the shorter check of the analytic constants only, run `python3 check_special_prime.py`. The short C++ sieve covers 90 billion. The long sieve covers 360 billion and repeats the common range using a different storage layout and a different way to compute the starting positions of the residue classes. Both require compilation with a C++17 compiler. They can also run serially if the OpenMP flag is omitted.

To verify the final arithmetic using just the supplied logs, run

```sh
python3 verify_counts.py expected/wide.log expected/squares.log expected/specialrun.log
```

The programs write the integer numerators used for all comparisons. No primality test on a large speculative prime, no factorization of a candidate perfect integer, and no floating-point comparison is needed to establish those bounds. In the Python inverse-power calculation the floating-point value only seeds an exact integer bracket.
