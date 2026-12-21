# Special prime calculation

The accompanying note Odd-perfect-special-prime.pdf explains what the arithmetic proves and which number-theoretic claims it assumes. In particular, the published lower bound of 100 million on the least prime is an input for this restricted family. The finite checks here cannot establish nonexistence.

Run `bash run_checks.sh` from the unpacked directory. The script uses Python 3, g++ with OpenMP and diff. It writes binaries and new logs to reproduced/. Set OMP_NUM_THREADS to choose a thread count, for example `OMP_NUM_THREADS=2 bash run_checks.sh`. The reference outputs are in expected/. The code needs no network access.

For the shorter check of the analytic constants only, run `python3 check_special_prime.py`. The short C++ sieve covers 90 billion. The long sieve covers 360 billion and repeats the common range using a different storage layout and a different way to compute the starting positions of the residue classes. Both require compilation with a C++17 compiler. They can also run serially if the OpenMP flag is omitted.

To verify the final arithmetic using just the supplied logs, run

```sh
python3 verify_counts.py expected/wide.log expected/squares.log expected/specialrun.log
```

The programs write the integer numerators used for all comparisons. No primality test on a large speculative prime, no factorization of a candidate perfect integer, and no floating-point comparison is needed to establish those bounds. In the Python inverse-power calculation the floating-point value only seeds an exact integer bracket.

## Extension to all progressions

The extended paper includes the earlier note as an appendix. The added C++ program count_progressions.cpp sieves the remaining four admissible progressions through 360 billion. Its result is combined with the earlier run by broaden.py. This checks the additional finite inequalities, including the 649-interval estimates. These estimates are distinct from the earlier 311 intervals used for a least-prime bound.

To evaluate the extension from the supplied logs only, run `python3 broaden.py expected`. To regenerate all logs, run `bash run_checks.sh`. The numerical computations use the printed precision in the files. Both Python programs must be kept in the same directory. Exact code outputs are compared using diff. The full computation is CPU intensive and may take several minutes.

The Python checks verify arithmetic and the stated finite denominators. The proofs using those numbers, the published bound on the least prime in cases I and II, the Ramare and Rumely estimates, and the large sieve remain mathematical inputs.

## Total number of prime factors

The final two pages before Appendix A use total_count.py. Run `python3 total_count.py expected` to check the finite truncated estimates from the saved logs. This argument uses the upper denominator and ratio checks in broaden.py. It does not use the 649-interval conclusion from that file. Run the full script to regenerate the three C++ counts locally.

## Optional cross-check

The second implementation uses bit-packed candidate flags and checks its own
roots and offsets. It independently reproduced the four single-label counts
and integer numerators through 360 billion. It does not recheck the other
classes or the proof. From this directory run

```
g++ -std=c++17 -O3 -fopenmp independent_core.cpp -o audit
OMP_NUM_THREADS=2 ./audit > audit_core.log
diff -u expected/audit_core.log audit_core.log
head -n 4 expected/progressions.log | diff -u - audit_core.log
```
