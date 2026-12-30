# What forces the supplier walk to spread?

Jacob Sussman · AI-assisted mathematical drafts for review · 30 December 2026

[Short returns and dispersion](Returns.pdf) · [Stationarity and escape](Escape.pdf) · [Computational experiments](Learning.md) · [Full archive](https://github.com/jacobalansussman/mathslop/blob/main/papers/odd-perfect-numbers/18-Short-Returns/Short-Returns-Lab.zip)

**The Global Incompatibility problem remains open.** The main advance proposed here is a restriction on whole families of short returns at **any** prime. It includes mixtures of different return times, allows arbitrarily many choices at the first step and does not require a conjectural height inequality. The proof drafts need independent review.

## What is being tested?

If $N$ is odd perfect, its prime powers collectively produce exactly the odd prime factors of $N$ when their divisor sums are multiplied. Choose one copy of a prime and follow it back to its supplier. Repeat. There are two different ways a prime can be important. It can account for a large share of $\log N$, or a walk in equilibrium can spend much of its time there.

Start at $p^a\parallel N$ and let $s=a\log p$. Fix any time horizon $D$ and any exponent ceiling $K$. As $s$ grows without bound, the chance of returning to $p$ within $D$ steps **using only intermediate exponents at most $K$** stays below one by a positive amount depending only on $D,K$. The size of the starting exponent is unrestricted. For example, allowing returns of lengths two, three and four together cannot evade the restriction. The explicit guaranteed gap is very small.

The [full result](Return.md) also allows large exponents. If returns by time $D$ become almost certain, the walk must use arbitrarily small transition probabilities after the first step, or its first suppliers must use multiplicative orders beyond any bounded list of prime factors. The proof sorts the suppliers into levels, uses congruences to select a few representatives at each level, and shows that too little supply would be left across the boundary of the selected set.

## A direct link between concentration and dispersion

Suppose either the stationary share of a prime or the share of $\log N$ in its power tends to one half along an unbounded sequence. Then the first return must take exactly two steps with probability tending to one. At the same time the chance of two independent trips choosing the **same** first supplier tends to zero.

The [collision estimate](Collision.md) bounds this probability by a constant times the chance of missing the two-step return plus $1/s$. It also shows that the number of distinct odd primes dividing $p-1$ must grow without bound. In the log-size case, the product of all the distinct primes in $N$ must have logarithm $o(\log N)$.

| Argument | What it adds |
|---|---|
| [Mixed return times](Return.md) | A positive gap for a family of paths, with explicit constants. |
| [Two-step collisions](Collision.md) | Quantitative restrictions on individual suppliers, their exponents and common factors of their orders. |
| [Dispersed suppliers](dispersion/README.md) | Even when every share vanishes, there must be intermediate prime powers above a growing size threshold. |
| [Finite groups](cycles/README.md) | An upper bound on expected time spent before exiting any proper group of $k$ vertices, independent of the size of $N$. |
| [Stationarity](flow/README.md) | A resistance estimate comparing the two notions of concentration and an abstract counterexample to inferring one from the other. |
| [Recursive optimization](Learning.md) | An exact search over estimates, a sharper level bound and checks against earlier prime networks. |

## What would still have to be ruled out?

A walk can return through many low-probability choices. It can also make long excursions or distribute its stationary probability across many primes. The new estimates charge these possibilities without excluding all of them. The [earlier infinite example](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/16-Distribution/Returns.md) passes the new test by spreading its second step. The stationary comparison also isolates a separate potential obstruction, an infinite all-even system with a stationary law. Its existence is unresolved here.

Both PDFs have accompanying LaTeX sources. Run `python3 -B run.py` in this directory with Python 3.10 or newer. No additional packages are needed. The [recorded results](replay.log) check finite identities and examples. They do not establish a general contradiction or constitute Lean verification.
