# Where the prime factors go

**A uniform merger bound for the odd perfect number project**  
23 December 2026 · AI-assisted proof draft for independent review

[Paper](Prime-mergers.pdf) · [Text source](source/Paper.md) · [Checker](source/checks.py) · [Expected results](source/results.json) · [Parent paper](../README.md)

A shared prime divides the divisor sums of at least two distinct prime powers in a hypothetical odd perfect number. Write $F$ for the shared Fermat primes, $M$ for the other shared primes, $a_r$ for the exponent of $r$, and $E$ for the number of shared Fermat primes supplied by the unique row with odd input exponent.

The draft derives an absolute computable constant $C$ with

$$
\sum_{r\in M} a_r \ge 4|F|-E-C \ge 3|F|-C.
$$

The result rules out any sequence with arbitrarily many shared Fermat primes and total exponent in $M$ staying a fixed proportion below $3|F|$. The large additive constant may overwhelm the estimate in any practical example. We have neither evaluated it nor bounded the overall cancellation slack.

## Follow-up

[How much must split?](paths/) extends the analysis to all odd prime row lengths. It derives a lower bound on the product of regular split components and shows which measurements recover the directions of the remaining payments. [Paper](paths/Split-mass.pdf)

## What changes in the earlier argument

- **Pages 2–5** count regular rows supplying Fermat primes and rows with Fermat prime bases. Eliminating their common output before applying three-term abc gives a uniform bound on overlaps in this count. This uses the setup of [FR26](../../odd-perfect-numbers/12-Cancellation/Fermat-returns-2026-12-22-FR26.md), [FM29](../../odd-perfect-numbers/12-Cancellation/Canonical-Fermat-suppliers-2026-12-22-FM29.md) and [FM30](../../odd-perfect-numbers/12-Cancellation/Triangular-Fermat-mergers-2026-12-22-FM30.md).
- **Pages 6–7** couple the Pell equation in [FM39](../../odd-perfect-numbers/12-Cancellation/Pell-shift-tensor-2026-12-23-FM39.md) to the entire incoming row. The four-term number-field inequality and three fixed squarefree polynomials give finiteness for mergers of distinct canonical labels and nonempty [FM35](../../odd-perfect-numbers/12-Cancellation/Odd-collision-DAG-2026-12-23-FM35.md) paths ending at even output exponents. This leaves isolated Pell rows and paths exiting the selected family.
- **Page 8** gives a linear representation test with a quantitative error bound. Three joint rank measurements with errors at most $\delta$ determine a specified pair's subspace distance within $4\delta$. It applies to finite linear computations. The matrix sizes can grow.
- **Page 9** identifies the external inputs and explains effectivity. The [Lean verification report](https://math.mit.edu/~drew/abc-lean/) covers the upstream theorems. The deductions in this paper have not been formalized.

## Reproduce

Run with Python 3.10 or newer and assertions enabled. Only the standard library is needed for the checks.

~~~sh
python3 source/checks.py > /tmp/mathslop-mergers.json
diff -u source/results.json /tmp/mathslop-mergers.json
~~~

The counts in the JSON describe finite algebraic tests and synthetic cases. They do not count odd perfect numbers. The paper contains the arguments for uniform bounds. To typeset it, run `python3 source/build.py` with the [parent paper's dependencies](../README.md#reproduce).

[Cancellation project](../../odd-perfect-numbers/12-Cancellation/) · [Geometry of learning](https://github.com/jacobalansussman/mathslop/tree/e725cef03c2c8482eda46d7b4e9d99f9687d03ac/papers/geometry-of-learning/) · [Geometry of representations](../../geometry-of-representations/)
