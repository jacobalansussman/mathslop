# Cyclotomic orders and simultaneous cancellation

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

This paper asks how often the divisor sums of many different prime powers can use the same primes. It does not prove finiteness or nonexistence of odd perfect numbers. It does not settle the restricted Ore conjecture.

## Results that do not require the height conjecture

- **Theorem 6, pages 10–11.** A bound on an arbitrary odd integer in terms of the numerator of its abundancy and the log size of an exceptional part, when the other lengths have divisors from a fixed pairwise intersecting family and satisfy the local gcd condition. A bounded number of additional components are allowed at no charge.
- **Theorem 8, pages 12–14.** Remove the largest prime of an odd perfect number. If any remaining set of bounded size and bounded exponents is closed under outgoing arrows in the remaining graph and each member receives an internal arrow, only finitely many such numbers are possible. This covers the full set reachable from a cycle, when that set satisfies the bounds. Page 15 deals separately with terminal singletons.
- **Theorem 10, page 16.** A bounded cycle of bounded exponents with a sufficiently large prime must send output to other odd primes from at least two different vertices. With a bound on all exponents, the external valuation matrix must have rank at least two. The proof permits arbitrarily many external primes.
- **Theorem 11, page 17.** The inverse bound is unconditional when no primes are set aside for free, or when every selected length has some bounded prime divisor. The prime divisor used for approximation can differ from the missing factor of the internal least common multiple.

## Results with additional assumptions

- **Lemma 1 and Theorem 2, pages 2–6.** Assume the fixed-product specialization of truncated Vojta stated on page 2. If a list of primes has size at most a fixed constant times $\log K$, at most $K^{o(1)}$ pairs $(p,d)$ have at least three quarters of $\log\Phi_d(p)$ accounted for on that list. Here $p$ is an odd prime and $d>1$ is odd with $\omega(d)\le B\log K$ for fixed $B$. The orders need not be bounded. The paper uses a quantitative Subspace Theorem for the orders with small totient ratio.
- **Corollary 3, page 7.** In an odd perfect number with $k$ distinct prime factors, after any $O(\log k)$ primes are removed, all but $k^{o(1)}$ ordinary components have an output prime outside the removed set with order equal to the full length. The statement counts all divisor orders simultaneously.
- **Theorem 4 and Corollary 5, pages 8–9.** A uniform bound for the weight sent to a short list, allowing a growing number of moving primes. The stronger version with the exponent-one prime on the left also uses the additional hypothesis on page 18 and [the earlier calculation for that prime](https://github.com/jacobalansussman/mathslop/blob/5b2643d9d584c129e8e135fd3d0b3d7d38abb570/papers/odd-perfect-numbers/05-Harmonic/Scales.pdf).
- **Theorem 11, page 17.** The height hypothesis on page 2 removes the restriction on the prime factors of the selected lengths.

## What to check

1. In Lemma 1, the whole Cartesian power of each class lies in a fixed proper closed set at sufficiently large height. The proof uses a fixed dimension chosen before the size limit. The bound is uniform in the target primes.
2. In Theorem 2, verify the count of systems of two-dimensional linear inequalities as both the order and the list of primes vary.
3. In Theorem 8, the internal predecessor hypothesis prevents a real coordinate crossing zero. The argument with a function on the normalization forces every coordinate to have a pole at both ends of the interval. Smoothness gives uniqueness on the normalization.
4. In Theorem 10, rank one alone does not give finitely many directions if the entries are unbounded. The single sending vertex case has a fixed direction even then.

## Reproduce the finite checks and PDF

Use Python 3.12 with assertions enabled and pdfLaTeX. The script uses only the Python standard library.

```sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Escape.tex
pdflatex -halt-on-error Escape.tex
```

The checks cover 1,820 cyclotomic pairs, 601 choices of a missing order factor, 57,707 product divisibilities and all 27,000 three-vertex matrix patterns in the indicated range. They include the local cycle on 3 and 13 with external prime 61, and a singleton family that illustrates why an internal predecessor is required. The tests cannot establish the asymptotic claims. There is no Lean certificate, independent verification of the cited Vojta preprint, or claim of priority.
