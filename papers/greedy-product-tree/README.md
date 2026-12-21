# The greedy product tree contains every positive integer

[Read the PDF](Greedy-product-tree.pdf) · [Browse the source and checks](source/)

[OEIS A372031](https://oeis.org/A372031) (Rémy Sigrist, 2024) is the lexicographically earliest sequence of distinct positive integers with a(2n+2) = a(2n+1)·a(n+1) for all n ≥ 1. Its entry conjectures that every positive integer appears. This note proves it.

**Idea** — If v were missing, the sequence would be closed under multiplication by v. Averaging the exponent of a prime p over the sequence then gives v_p(v) ≤ 2/(p−1), so v divides 12. The first six terms are 1, 2, 3, 6, 4, 12, which are exactly the divisors of 12.

**Status** — AI-generated proof draft, 21 December 2026. Not peer-reviewed or formally verified. A short literature search found no earlier proof. The sibling conjectures for sum, XOR, OR and LCM (A372030, A372032, A372128, A372127) are not settled here.

## Reproduce

From [source/](source/), with Python 3.10 or later and no extra packages:

```sh
python3 check.py 1000000   # about 5 seconds, rewrites results.json
python3 brute.py           # about 1 minute, compare with brute-output.txt
pdflatex note.tex && pdflatex note.tex
```

The proof uses no computation beyond the first six terms. The scripts are a safeguard.
