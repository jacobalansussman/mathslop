# Prime counts for odd perfect numbers with restricted exponents

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

Suppose each ordinary prime exponent a has a + 1 divisible by 3 or 5. The first result requires more than 10²⁸ ordinary primes above 1.2 × 10¹². In the sixth-power-free subcase the second result bounds the least prime by exp(47) and gives a lower bound for the number of primes dividing the successor of the special prime. Neither result needs a generalized Riemann hypothesis. The proofs use the lower bound on the least prime from Fletcher, Nielsen and Ochem and published prime estimates listed on page 12.

## Reproduction

Use a GCC-compatible C++17 compiler with 128-bit integers, Python 3 and pdfLaTeX. Leave assertions enabled. The first computation enumerates ten progressions and can take several minutes or longer. It can run serially by dropping the OpenMP option.

~~~sh
g++ -O3 -std=c++17 -fopenmp blocks.cpp -o blocks
./blocks > replay.txt
diff -u blocks.txt replay.txt
g++ -O3 -std=c++17 -ftrapv grid.cpp -o grid
./grid > rerun.txt
diff -u grid.txt rerun.txt
python3 bounds.py
pdflatex -halt-on-error Census.tex
pdflatex -halt-on-error Census.tex
~~~

The finite sieve gives 58,779,526,784,306 in units of 10⁻¹⁵, counting survivors of both assignments twice. The grid comparisons are integer inequalities. The diagnostics that use floating point may vary in their last printed digit. The Python checks read blocks.txt and use rational arithmetic.

These are research arguments and executable numerical checks. They have not undergone peer review or a proof-assistant verification. The unrestricted existence question remains open in this work.
