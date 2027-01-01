# Searching for an odd perfect number by completing a square

Jacob Sussman · 31 December 2026 · AI-assisted drafts and computations for review

[Read the nine-page paper](Constructive.pdf) · [LaTeX source](Constructive.tex) · [Odd perfect numbers project](../README.md)

**No odd perfect number or new positive one-label spoof was found.** These results identify families that fail and give finite searches with explicit coverage. They leave both the existence question and the project's proposed global incompatibility bound open. There is no claim of priority, peer review or formal verification.

## The exact target

Let $Y>1$ be an odd square and reduce $\sigma(Y)/Y=A/D$. If $\gcd(A,Y)=1$, the integer $AY$ is perfect exactly when $\sigma(A)=2D$. An exponent-one formal completion needs $A=2D-1$. A prime label coprime to $Y$ would work. A composite label requires its real divisor sum, and it fails this exponent-one test.

For Descartes' $Y=3003^2$ the formal sum of the label is $22{,}022$. Its actual sum is $23{,}622$ since $22{,}021=19^2\cdot61$. The discrepancy is decisive.

## What the three approaches establish

| Approach | Result | Limitation |
|---|---|---|
| [Parametric spoofs](spoof/README.md) | Appending coprime square factors to an exact exponent-one seed forces every new integral label to be a larger multiple of the original. No perfect multiple of Descartes' square exists. Even a positive composite label fails in the one- and two-new-prime extensions tested with proved bounds. | Replacing components or choosing unrelated squares remains open. |
| [Realizing valuation patterns](realization/Realization.md) | Every finite loopless directed graph of internal deliveries is realizable with free exponents. All 4,096 four-vertex patterns were checked with unit multiplicities and five extra isolated vertices. | The exterior factors and required exponents still prevent exact balance in the examples. The arguments use classical arithmetic. |
| [Inverse search](inverse/README.md) | Across odd $1<Y\le 2^{126}$, only $3003^2$ passed $0<2Y-\sigma(Y)\mid Y$. Both phases and the small controls reproduced the recorded counts. | This covers the positive exponent-one equation. It is a bound on the square, with no general exclusion of higher Euler exponents. |

## The parametric results in the paper

- **Pages 1–2.** A positive one-label seed with any formal exponent can have a perfect coprime completion only if the label was prime and the completion is exactly that power. The [BYU fixed-base finiteness theorem](https://mathdept.byu.edu/~pace/Spoof_web.pdf) explains why a search for an infinite positive family must allow the support to grow.
- **Pages 2–4.** For a nonconstant integer polynomial $P$ eventually positive, the set of positive integers $n$ for which $P(n)$ admits at most $k$ additional formal rows giving exact abundancy 2 has density zero for every fixed $k$. The labels may depend arbitrarily on $n$. A second argument forces arbitrarily many fixed prime divisors into the reduced numerator for almost all inputs. A sparse infinite sequence remains possible.
- **Pages 5–7.** For arbitrary precision, any fixed modulus and any lower bound on support size, there are Euler-form integers $N=13Br^a$ with $\sigma(N)/(2N)=C/r^a$ in lowest terms arbitrarily close to 1 from below, $C\equiv r^a$ modulo the chosen modulus and no small prime factors of $Cr$. Every input prime except $r$ has the correct valuation. The construction also forces exterior factors and cannot be perfect. These are approximate examples. They do not solve the exact spoof equation.
- **Page 8.** A last-prime restriction and a smooth-number estimate give convergence of the sum of $1/\sqrt Y$ over all positive odd deficient-perfect cores $Y>1$. This allows infinitely many cores.
- **Page 9.** A separate test of necessary conditions on the Euler prime power leaves 37,694 of 39,175 exponent-one cases and 254 of 369 higher-power cases undecided. These are surviving labels without constructed squares.

## Reproduction

Use Python 3.10 or later with assertions enabled. The Euler scan and optional prime discovery script use SymPy (tested with 1.14.0). The inverse replay uses GCC with C++17, unsigned 128-bit integers and OpenMP. Run these from this directory.

~~~bash
set -eo pipefail
python3 -B construction/one_exit.py | diff -u construction/one_exit.txt -
python3 -B construction/euler.py | diff -u construction/euler.txt -
python3 -B spoof/verify.py | diff -u spoof/replay.txt -
python3 -B realization/check.py | diff -u realization/replay.txt -
bash inverse/run.sh
~~~

[Small local construction](construction/one_exit.py) · [Output](construction/one_exit.txt) · [Euler test](construction/euler.py) · [Output](construction/euler.txt) · [Extension checker](spoof/verify.py) · [Graph checker](realization/check.py) · [Graph prime discovery](realization/search.py)

The local construction script uses a small single-base illustration for which the congruences are easy to audit. The proof for arbitrary precision is in the paper. The Euler test stops a row before large auxiliary factorizations and records any such stops separately. There were none. The inverse search includes a direct small-range check and a second positive control using a lower denominator split. Compile the paper twice with pdfLaTeX.

## Background on the arithmetic tensor curve

The [earlier note](prior/Curve-Cancellation.pdf) and [source and check bundle](prior/Curve-Cancellation-checks.zip) explain the motivation from valuation matrices, the two-site calculation, the conditional walk estimate and its limitations. That investigation and the graph realization question are logically separate. No result here requires the correctness of the arithmetic tensor curve series.
