# An exponent obstruction for odd perfect numbers

Jacob Sussman · 29 December 2026 · AI-assisted proof draft for review

Assume RH for the Riemann zeta function and GRH for primitive Dirichlet L-functions. The proposed theorem forces an ordinary prime p whose exponent a in an odd perfect number has gcd(a+1,15)=1. In particular, p⁶ divides the number. Neither ordinary nor special exponents are capped. The unrestricted problem remains open in this work.

The second assertion, for a least prime above 10⁸, requires more than 500,000 such ordinary primes. It uses the same analytic input. For the first assertion we use the published least-prime lower bound of Fletcher, Nielsen and Ochem under the assumption that gcd(a+1,15)>1 for every ordinary prime. See pages 2 and 16 for the distinction.

## Verification

Run these commands from the extracted directory with assertions enabled. GCC or another C++17 compiler supporting 128-bit integers, Python 3 and pdfLaTeX are required. The first computation may take several minutes or longer. Omitting OpenMP runs the ten progressions serially.

~~~sh
g++ -O3 -std=c++17 -fopenmp blocks.cpp -o blocks
./blocks > fresh-blocks.txt
diff -u blocks.txt fresh-blocks.txt
g++ -O3 -std=c++17 -ftrapv grid.cpp -o grid
./grid > fresh-grid.txt
diff -u grid.txt fresh-grid.txt
python3 proof.py > fresh-proof.txt
diff -u proof.txt fresh-proof.txt
pdflatex -halt-on-error Sixth.tex
pdflatex -halt-on-error Sixth.tex
~~~

- Page 3 and blocks.cpp give the reciprocal upper bound through 1.2 × 10¹². These files match the initial enumeration in Census.
- Pages 4–9 derive the analytic and Selberg estimates, including the finite upper limit for the two smaller reciprocal sums.
- Pages 10–12 and grid.cpp prove the bounds on the two denominator sums. The grid constants are checked in C++ and used in proof.py.
- Pages 13–14 and proof.py use the two estimates on 11,190 successive intervals and bound the entire remaining integral. The final reciprocal upper bound before the special prime and the logarithm correction is 0.68943060482929, rounded upwards.

The argument uses Dirichlet L-functions. See [Andrew Sutherland’s check reports](https://math.mit.edu/~drew/shortgrh/) and [Michael Rubinstein’s account](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) for the external zero hypothesis. The checks here cover the numerical parts of the proposed sieve argument. The proof has not undergone peer review or formal verification. We have not independently replayed the external Lean proofs or the published factor chains.
