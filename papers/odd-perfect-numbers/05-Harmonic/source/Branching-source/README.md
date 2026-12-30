# Branching and the size of prime components

Jacob Sussman · 29 December 2026 · AI-assisted draft for review

**Conditional result.** The main claims assume the truncated rational-point Vojta inequality (V) on page 2, including its use on resolved higher-dimensional varieties. The cited preprint has not been independently verified here. The arguments also use the drafts [Cycles](https://github.com/jacobalansussman/mathslop/blob/d556819aae9f56eec1eca631641ea46b51078b34/papers/odd-perfect-numbers/05-Harmonic/Cycles.pdf) and [Surfaces](https://github.com/jacobalansussman/mathslop/blob/79a01693ec328fb6b0156eb4def2c633dd049769/papers/odd-perfect-numbers/05-Harmonic/Surfaces.pdf). No conclusion of unrestricted finiteness or nonexistence is claimed.

## Claims and scope

For a hypothetical odd perfect number, draw an arrow from each prime p to each odd prime dividing the divisor sum of its exact power. A prime branches within a set if it has two different successors in that set. An arrow of high multiplicity still counts as just one successor.

- **Proposition 3, pages 2–12.** For a strongly connected set of at least two primes, assume a bound on exponents and on the number of internally branching vertices. The sum of the logarithms of all its primes is at most a constant times one plus the log of the product of the divisor-sum factors leaving the set. The constant is independent of the number of vertices. The product includes multiplicity and the factor 2 when present.
- **Theorem 1, page 1.** For the whole graph, the external product equals 2. If the exponents stay bounded while the numbers tend to infinity, the number of branching vertices must tend to infinity.
- **Theorem 2, pages 13–20.** Remove the Euler prime. Assume bounded exponents and bounded sizes for those strongly connected components with internal branching. Any sequence tending to infinity then requires arbitrarily many internally branching components meeting the predecessor condition on page 1. Simple cycles are allowed to have arbitrary lengths.

## Points for review

1. Check the summability argument on pages 4–5 and the passage from exact column totals to exact row totals. This uses bounded exponents.
2. Pages 6–9 treat independence over coefficients that can vary with the sequence. The critical level on one chain must be fixed before increasing the other depths. The geometric height estimates use fixed models at each depth.
3. Pages 10–12 use the differential argument from Cycles with several independent parameters. The exceptional prime requires a positivity argument on page 11. Page 12 uses a resolved intersection inside the torus.
4. Pages 14–20 pass from growing directed cycles to fixed windows. In the initial component one exceptional step can remain. In the later arguments the free log budget can include a term negligible at every fixed depth.
5. The two theorems permit families with sufficiently many branching vertices, families with unbounded sizes of branching components, or unbounded exponents. Neither theorem settles the restricted Ore conjecture.

## Reproduction

Tested with Python 3.12, SymPy 1.14.0 and pdfLaTeX. From the extracted source directory run

~~~sh
python3 checks.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -halt-on-error Branching.tex
pdflatex -halt-on-error Branching.tex
~~~

These are finite arithmetic tests and symbolic identities. They cannot establish (V), the geometric arguments, or the limiting claims. No formal verification or peer review is claimed.
