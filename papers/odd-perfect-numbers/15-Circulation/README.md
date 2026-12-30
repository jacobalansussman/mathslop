# What keeps the prime graph circulating?

Jacob Sussman · AI-assisted research drafts for independent review · 30 December 2026

[Prime factors after deleting divisor sums](Prime-factors.pdf) · [Circulation in the divisor-sum graph](Circulation.pdf) · [Code and data](run.py) · [Run log](replay.log)

A hypothetical odd perfect number supplies exactly as many copies of each odd prime as it contains. Following a copy back to a supplier gives a finite walk that can continue forever. The [preceding experiment](https://github.com/jacobalansussman/mathslop/tree/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/14-Global-Incompatibility) bounded synchronized returns. A path can miss its scheduled return while continuing to circulate. We therefore asked how much supply must remain **after removing the most important primes**.

## The arithmetic result

Consider any hypothetical sequence of odd perfect numbers growing without bound. Delete any fixed number of complete prime powers, even if chosen differently each time. Call the remainder $X$. The first draft proposes
$$
             \omega\big(\gcd(X,\sigma(X))\big)\longrightarrow\infty .
$$
That counts different primes in the remainder that get at least one copy from another remaining component. No fixed number of primes can account for all this supply. The argument survives keeping only one chosen prime-length geometric sum at each ordinary prime. In particular the graph must contain arbitrarily many arrows with disjoint endpoints.

The central deduction uses Yamada's [Theorem 1.6 and Remark 3.4](https://doi.org/10.5802/jtnb.1121). If only a bounded list of primes received all those outputs, nearly all the contribution to $\sigma(N)/N$ would come from a bounded number of inputs. Taking limits would force either an impossible power of two in that ratio or a fixed perfect divisor inside a larger perfect number.

For largest prime $P$ and second largest $b$, the resulting proposed bounds are
$$
 \frac{P^3}{N}\to0,\qquad \frac{b^5}{N}\to0,\qquad
 \frac{(bP)^2}{N}\to0 .
$$
Equivalently, only finitely many odd perfect numbers could keep any one of these fractions above any fixed positive threshold. The separate estimate $P^3<2.00000021N$ applies to individual candidates. For a non-Euler prime the elementary fourth-power bound suffices. The Euler case uses published bounds on perfect powers of geometric sums and a finite check.

| Part | What to inspect |
|---|---|
| [Main argument](WIDTH.md) | Fixed versus growing output primes, the limiting rational identity, the residual product and the largest prime |
| [Rate](RATE.md) | A slow quantitative improvement using logarithmic forms and a superelliptic height estimate |
| [Pairs](pairs/README.md) | Exact bound for any two primes and a consequence for every fixed position from the top |
| [Euler excursions](escape/README.md) | At exponent one, stationary probability at most $1/3$. Equality forces a three-class configuration |
| [Cut widths](CUTS.md) | A subexponential upper bound on worst hitting time divided by $\log N$, with a finite-state proof of the coefficient |
| [Stationary density](arithmetic/README.md) | Sufficient cut inequalities, including a **conditional** bound below 327 on the density ratio, and a family showing the limit of that method |
| [Cyclic classes](cycles/README.md) | A deterministic Euler return would require an adjacent exponent at least 52 and perfect powers outside the classical examples |

The first four parts are collected in [Prime-factors.tex](Prime-factors.tex) and its PDF. The final three are collected in [Circulation.tex](Circulation.tex) and its PDF. No priority or formal-verification claim is made.

## What the learner contributed

The [learner](learn.py) was given arithmetic tests for short windows of cuts. It starts with no memory, finds the most expensive repeating pattern under its current rules, and asks which window fails a test. It adds the failed pattern, rebuilds its states, and searches for a rational credit at each state. Checking the credit inequality on each transition proves an upper bound for **every** length. The arithmetic tests and the analytic proofs were developed separately.

| Model | States | Allowed transitions | Best abstract average |
|---|---:|---:|---:|
| No restrictions | 1 | 4 | 1 |
| Full rule enumeration | 10 | 34 | 11/15 |
| Adaptive search | 8 | 27 | 11/15 |

The smaller model required 18 distinct window probes during fitting. The full audit covered 1,088 candidate windows and 87,381 words up to length eight. The 11/15 changes a coefficient in a theoretical upper bound. It is neither a measured speedup nor the fraction of the proof completed. The adaptive procedure changes its memory and state representation. The update rule itself stays fixed.

[Adaptive trace](data/adaptive.json) · [Full certificates](data/learning.json) · [Arithmetic controls](data/arithmetic.json)

## Reproduce

With Python 3.12 and the standard library, from this directory or the extracted Circulation-Lab archive, run

~~~sh
python3 -B run.py
~~~

This recomputes all three JSON records, compares them byte for byte, independently checks both final state certificates, and runs the four companion checkers. The optional --write flag regenerates the JSON records. The archive contains every file in this directory except the archive itself. Run pdfLaTeX twice on either TeX source to rebuild its paper.

The controls include exact prime-power arithmetic, even perfect numbers, synthetic rational flows, and [Descartes' spoof factorization](https://doi.org/10.1016/j.jnt.2021.07.028). Pretending 22021 is prime makes all 32 formal cut identities work. Using its true factorization $19^2\cdot61$ breaks perfection. This control illustrates why exact bookkeeping alone is insufficient.

## What remains open

These are necessary conditions. The asymptotic results leave room for isolated examples and for hypothetical families with sufficiently many independent suppliers. The cut bounds permit rapid movement between groups indefinitely. There is still no contradiction for arbitrary prime supports, so the global incompatibility theorem and the existence question remain open in this work.
