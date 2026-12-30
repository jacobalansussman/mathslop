# Directed cycles among the ordinary primes of an odd perfect number

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

Let $N$ be odd perfect and write $S_a(p)=1+p+\cdots+p^a$ for the divisor sum of an exact prime power. Draw $p\to q$ whenever the odd prime $q$ divides this sum. The Euler prime is the unique prime of odd exponent. All other primes are ordinary.

## Claims and qualifications

- **Pages 1–11.** Under the rational-point truncated Vojta inequality on page 5, only finitely many odd perfect numbers have all exponents bounded by a fixed constant and no directed cycle among ordinary primes. There is no a priori bound on how many primes remain after deleting the Euler prime.
- **Proposition 5, pages 12–17.** Under the same hypothesis, take a strongly connected set of at least two ordinary primes with bounded size and bounded exponents. Suppose every exit goes to one chain of primes with each divisor sum exactly the previous prime. If the block hits the top of that chain, the top prime is bounded. This allows arbitrarily many targets along the chain, subject to the exponent bounds in the proposition.
- **Corollary 6, page 18.** Unconditionally, when exponents and prime-output chain length are bounded, the largest strongly connected component after Euler deletion must grow in any family tending to infinity. This conclusion uses only the bounded-length part of the block argument.

The draft gives no general finiteness or nonexistence result and no resolution of the restricted Ore conjecture. The recent preprint used for (V) has not been independently verified here. The draft has no Lean certificate, peer review or claim of priority.

## Review points

1. The reverse order on page 2 is essential. Every row consumes only prime copies already present. Both the second supplier and the later row on page 10 must exist, except for the explicit Euler case on page 9.
2. In Lemma 2, all curves are fixed before taking a height limit. The degrees over each line stabilize, and an irreducible pullback of unchanged degree retains the simple preimages of finite branch values.
3. In Lemma 3, multiplicities in a reduction refer to the characteristic polynomial on the full ring of integers. This avoids a monogenicity assumption. In Lemma 4, the upper bound on the row is essential.
4. For Proposition 5, verify the divisor height on page 14, including the pullback subtracted there. In the derivative estimates on page 15, hold the order of differentiation fixed and let the chain depth grow only after the height limit. The constants multiplying the effective divisor are independent of depth.
5. Page 16 uses the rationality of the values of the successive derivatives and the fixed finite degree of a Taylor truncation. The Taylor coefficients of the analytic inverse need not themselves be rational. The width argument uses the even exponents to exclude a real root at weight zero.

## Reproduction

Python 3.12 with assertions enabled and pdfLaTeX suffice. The script uses the standard library.

~~~sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Cycles.tex
pdflatex -halt-on-error Cycles.tex
~~~

The script checks simple roots of composite polynomials over finite fields, two lifted residues, the numerical inequality cases and Laurent polynomial extrema. These finite checks test identities and edge cases. They cannot certify a theorem about unbounded families.
