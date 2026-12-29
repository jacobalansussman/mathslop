# Prime powers and the return of divisor sums

Jacob Sussman · 29 December 2026 · AI-assisted proof draft for review

**Status.** The asymptotic claims assume the rational-point truncated Vojta inequality (V) on page 2. Its statement was checked against the cited source. Its proof has not been independently verified here. This work leaves the odd perfect number problem and the restricted Ore conjecture open.

An odd harmonic number in this draft satisfies $\sigma(n)\mid n\tau(n)$ and $\tau(n)\equiv2\pmod4$. This includes every hypothetical odd perfect number. For $p^a\parallel n$, consider the share $a\log p/\log n$. The return of a set of selected primes from another component is the logarithm of the part of its divisor sum supported on that set.

## What the estimates say

- **Theorem 3, page 6.** For a bounded number of selected components with minimum exponent tending to infinity, the product $B$ satisfies $B^3 Q\le n^{1+o(1)}$, where $Q$ is the prime of exponent one or 1 if absent. This strengthens the exponent of $Q$ in Theorem 7 of the previous [prime reuse draft](https://github.com/jacobalansussman/mathslop/blob/a6d742bcc09710473113ecb88443f2b9922dfe4a/papers/odd-perfect-numbers/05-Harmonic/Reuse.pdf). There are additional terms for higher exponents and for small square bases.
- **Theorems 5 and 7, pages 7–11.** Along any sequence tending to infinity, the upper limit of the share at 3 is strictly smaller than 1/5. For a varying prime congruent to 2 modulo 3 whose exponent tends to infinity the upper limit is at most 3/13. Neither statement provides a numerical threshold for individual candidates.
- **Theorems 8 and 11, pages 11–16.** If a bounded selection approaches the one-third share, no fixed fraction of its output can stay in a single moving interval $[y,y^C]$ for fixed $C>1$. All but negligible log weight must be above any fixed power of $\log n$. In the graph on page 13, arrows retaining any fixed positive fraction of the source log size have negligible total weight. Theorem 11 removes the additional assumption in Theorem 8.
- **Theorem 13, pages 18–20.** A separate one-third bound allows a growing number of selected primes. It covers all prime powers whose bases are at most $C\log\log n$ for fixed $C$, with no minimum exponent and no restriction on their divisor sums. See (9) for the precise budget for the product of the selected bases and page 20 for another regime.

## What can be read without the height hypothesis

Lemma 9 on page 12 gives an elementary obstruction for two successive links with a common prime power. Lemma 10 on page 15 gives an exact congruence for three links with different source and target moduli. Proposition 12 on page 17 is a finite valuation and size test for odd perfect numbers. The weighted example there exhibits the limitation of the balance argument. It represents no claimed arithmetic solution.

## Review priorities

1. In Lemma 4 distinguish a relation between the last two primes from a relation involving all three coordinates. The former still permits an independent first coordinate.
2. In Lemma 6 check the use of the zero divisor, the single growing prime of reduction, and the real maximum. The proof uses both the primality of the target and the lack of real roots in the supplying polynomial.
3. In Theorem 11 verify the choice of three sources with simultaneously close valuation vectors at both ends. In the final step only the selected primes actually dividing each output need to be small.
4. In Theorem 13 take the limit for each finite group before exhausting the positions of positive limiting log share. The proof only invokes the earlier joint radical result for fixed finite selections.

## Reproduce

Tested with Python 3.12.16 using only the standard library, and with pdfLaTeX. Run from the extracted directory with assertions enabled.

```sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Scales.tex
pdflatex -halt-on-error Scales.tex
```

The script checks 278,740 instances of the three-link identity, including 126,818 with a noninvertible determinant, and 209,274 cases of finite weight accounting. It also checks root counts, valuations, the quadratic divisibility and the weighted example. These tests do not verify the height arguments or substitute for peer review. No Lean verification is claimed.
