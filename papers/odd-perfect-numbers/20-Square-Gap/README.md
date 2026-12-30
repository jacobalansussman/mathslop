# How far above one is the stationary feedback score?

Jacob Sussman · AI-assisted research drafts for review · 30 December 2026

**[Main paper](Square-Gap.pdf) · [Multiplicity and inverse search](Multiplicity.pdf) · [Complete download](https://github.com/jacobalansussman/mathslop/blob/main/papers/odd-perfect-numbers/20-Square-Gap/Square-Gap-Lab.zip) · [Replay log](replay.log)**

The [stationary argument](https://github.com/jacobalansussman/mathslop/blob/f25d7ba510e1c28393ebfa89872e44666f4b6ae9/papers/odd-perfect-numbers/19-Feedback/Feedback.md) extracts odd squares $Y>1$ with reduced abundancy $1<\sigma(Y)/Y=A/D<2$ and $\gcd(A,Y)=1$. These are our basic conditions. Set $H=\log Y$ and

$$
 R(Y)=\frac{\log D\log A}{H\log(A/D)}.
$$

A fixed gap above one for all large extracted squares would let us control how often the supplier walk visits small sets of primes. **The general gap remains open.** A useful extra condition comes from the rest of the hypothetical perfect number. It must contain $A$, so $\sigma(A)\le2D$. Call this condition (C).

## Results

| Scope | Conclusion | Argument |
| --- | --- | --- |
| Every exponent in $Y$ equals two, with (C) | $R(Y)>\log3/(2\log(4/3))=1.90942\ldots$ at every size | [Theorem 1](Layer.md), elementary argument and [finite check](layer.py) |
| Mixed exponents with (C), each component $p^a$ with $a\ge4$ having $a\log p\le(1/4+o(1))\sqrt H$ | If $R\le1+o(1)$ as $H\to\infty$, those higher powers carry at least $23.8\%$ of $\log Y$ asymptotically | [Theorem 2](Layer.md) |
| Any hypothetical odd perfect number | Stationary visits to a set are bounded in terms of its log size and an explicit weighted excess on higher powers | [Theorem 3](Layer.md) |
| All even exponents, basic conditions alone, $Y\le2^{132}$ | $R>1$. The unique minimum through $2^{50}$ occurs at $2379^2$ | [Exhaustive search and proof](learning/README.md) |

## Three ways to study the same missing prime copies

1. [Height estimates](height/README.md) use an explicit consecutive-integer radical input. In combination with the earlier two-step descent, they limit the share of a bounded-score square carried by a single family of exponent lengths. The estimates depending on external results are conditional as specified there.
2. [Absolute shtuka definitions and diagonal boxes](geometry/README.md) retain each prime copy separately. The squared distance between the two copy vectors is exactly $\log A+\log D$. The box calculation approximates this distance under the stated chart assumptions. It gives a way to measure cancellation, without a general lower bound on the distance.
3. [Heuristic learning](learning/README.md) uses recursion costs to improve the rule for choosing the next prime. It saved 396 visits out of 69,213 against the largest-prime rule on 943 held-out denominators. Training cost more than this saving. The completeness proof is independent of the learned rule.

The mixed-exponent argument connects the first two calculations. Under the height input and the size restriction above, a family approaching one needs repeated output from **different** primes with total overlap at least about 11.9% of $H$. We also check the diagonal calculation against all [38 solutions](learning/leaves.csv) in the finite search with $D<2048$.

## Reproduce

From this directory run `python3 -B run.py` with Python 3.11 or later, the standard library and assertions enabled. Compare with [replay.log](replay.log). The run includes a second enumeration specific to exponent two, checks the general enumeration against the saved triples, repeats training and evaluation, and runs the arithmetic and diagonal tests. The finite checks do not formally verify the proofs. We have not rebuilt the external Lean development. Sources for the PDFs are [Square-Gap.tex](Square-Gap.tex) and [Multiplicity.tex](Multiplicity.tex).

The remaining issue is to control the higher powers when they supply large primes or carry substantial weight. A useful next target is an upper bound on repeated supply from distinct primes strong enough to contradict the overlap requirement, together with a treatment of large individual components. Even a full score gap would still leave the case of dispersed visits in the Global Incompatibility program.
