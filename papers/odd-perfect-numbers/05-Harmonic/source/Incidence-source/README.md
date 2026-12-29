# Finite incidence schemes for odd perfect and harmonic numbers

Jacob Sussman · 29 December 2026 · AI-assisted research draft for review

An odd perfect number would have $\sigma(n)=2n$. The restricted Ore question asks whether an odd harmonic number can have $\tau(n)\equiv2\pmod4$. Both questions remain open in this draft. The proofs have not been independently audited or formalized.

## Results

- **Pages 2–3.** For fixed ordered exponents, a chart has one row per prime and records the exact powers used by every row. A canonical allocation also recovers the numerator of $\sigma(n)/n$ in lowest terms. The correspondence includes the prime 2 and every prime outside the list.
- **Pages 4–6.** For each strongly connected odd-perfect chart the unfiltered coordinate ring has an integral monomial basis of size $\prod_i a_i$. The harmonic case processes components over the rationals and removes components incompatible with positivity. The filtered integral schemes impose the remaining arithmetic requirements by equations.
- **Pages 7–8.** A quotient of the derivative modulo 2 forces coordinate equalities. The algorithm finds the coarsest equitable partition for which this test works. It excludes an unbounded family whose weighted graphs have trivial automorphism group.
- **Page 9.** The finite Galois action remembers joint solutions. Only the bound on auxiliary Frobenius primes assumes the extended Riemann hypothesis for Dedekind zeta functions. No release of Langlands results is needed to prove the other statements.
- **Pages 10–12.** A second search uses bounds from subsets of rows. The two searches agree on every tested chart. Neither search tackles all ordered exponent vectors.

## Reproduce the checks

Run with assertions enabled in the extracted directory. The recorded versions were Python 3.12.16 and SymPy 1.14.0.

```sh
python3 -m pip install sympy==1.14.0
python3 checks.py > checks.local.txt
diff -u checks.txt checks.local.txt
python3 sweep.py > sweep.local.txt
diff -u sweep.txt sweep.local.txt
```

The two solvers in `sweep.py` share the same diagram enumeration. For each diagram, one solver uses rational multiplication matrices and root finding. The other uses explicit integer bounds, trial division and the defining row equations. It checks the allocation rule directly. Among 5,456 charts are 3,240 restricted odd harmonic charts for all orderings of $(1,2,2)$. The positive controls permit the prime 2. No range of prime labels is chosen in advance.

The separate script `checks.py` compares the encoding to a divisor sieve through 50,000. It tests two reduction orders on 154 strongly connected blocks, compares the automatic partition with all partitions of 512 four-variable examples, checks 72 instances of the infinite family, and enumerates all 14,400 possible cell permutations for its smallest member. These finite tests do not verify the general proofs.

## Try a chart

```python
from incidence import forced_cells, from_number, multiplication, solve
x, a, c, M = from_number(28)
assert solve(a, c, M, mode="perfect") == [(2, 7)]
print(multiplication(a, c, M))

a, c = (1, 2, 2), (2, 1, 1)
M = ((0, 1, 1), (1, 0, 1), (0, 1, 0))
print(forced_cells(a, c, M))
assert solve(a, c, M, mode="odd-perfect") == []
```

The four modes are `perfect`, `odd-perfect`, `harmonic` and `restricted`. Entries in a matrix row indicate powers supplied by that row to the corresponding columns. For odd labels, a nonsingleton cell returned by `forced_cells` excludes distinct coordinates. Singletons alone give no decision.

The reference implementation is for small inputs. It resolves cycles over the rationals. Page 5 explains why an integral proof can shorten a cycle first. The solver raises an exception above its default per-block rank limit of 2,048. Running out of resources gives no mathematical conclusion. The primality test uses a slow trial-division fallback for positive candidates at or above $2^{64}$.

## Build

A standard TeX Live installation with the packages listed in the preamble suffices. Run twice for the PDF bookmarks.

```sh
pdflatex -halt-on-error Incidence.tex
pdflatex -halt-on-error Incidence.tex
```
