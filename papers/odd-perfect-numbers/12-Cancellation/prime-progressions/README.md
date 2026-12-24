# Prime progressions forced by a three-tier odd perfect number

23 December 2026 · MathSlop · AI-assisted research draft for independent review

[Series](../README.md) · [Previous sieve](../two-obstructions/Sieve.md) · [Fourier proof](Spectra.md) · [Progression proof](Progressions.md) · [Checks](check.py) · [Run log](checks.log)

## Result

Suppose an infinite family of odd perfect numbers realizes the three tiers below, with a dense first tier and negligible repeated prime factors in the regular divisor sums. **Then the arithmetic Kakeya conjecture is false.** More precisely, for some fixed $\epsilon>0$ and every fixed $k\ge3$, the family produces arbitrarily large finite sets $A$ of primes containing $k$-term arithmetic progressions with $D$ distinct positive common differences and

$$
|A|\le D^{1-\epsilon}.
$$

This is an unconditional *implication*. The exclusion of that family via arithmetic Kakeya is conditional. We do not establish either the conjecture or an unconditional exclusion.

There is a separate unconditional restriction on the two exceptional terms of [Theorem 1](../two-obstructions/Sieve.md). A family cannot survive on isolated peaks of the exponential sums. It must produce large **averages** over explicit sets of frequencies. After discarding a negligible set of targets, every tested frequency at a target occupies its own multiplicative coset, even up to sign. See [Lemma 3](Spectra.md).

## Model

Write $\sigma(N)=2N$ for $N$ odd, $Q^\alpha$ for the special prime power, and $p^{\ell_p-1}$ for the regular prime powers. All regular lengths are prime. Set $L=\log P$, with $P\to\infty$.

| Tier | Length | Base |
| --- | --- | --- |
| 1 | $[P^2/2,P^2]$ | $p\le P^8$ |
| 2 | $[P^{11/10},P^{19/10}]$ | $p\le P^{10}L/\ell_p$ |
| 3 | $[P/2,P]$ | $p\le 2P^9L^2$ |

For regular bases put $S_p=\Phi_{\ell_p}(p)$ and $F(U)=\sum_{p\in U}(\ell_p-1)\log p$. Write $F_i$ for the mass of tier $i$. We assume

$$
F_1\gg P^{10},\qquad
R=\sum_{p\ne Q,\ p\mid N}\log(S_p/\operatorname{rad}S_p)=o(P^{10}).
$$

Squarefree regular rows give $R=0$. No bound on the special prime or exponent, no prescribed routing and no assumption about the Fourier coefficients are needed for the implications. The envelopes alone do not imply the two mass assumptions. In particular $F_1\asymp P^{10}/L$ as an actual *logarithmic* mass would be outside this theorem.

## The common mechanism

Follow $x\to p\to q$, where each arrow denotes divisibility of the source row by the target. The old exceptional masses measure possible breakdowns at $q$ and $p$. Retaining the label $m=\ell_p$ on both sides of the middle vertex gives more information.

1. For many $q$ of size $P^8$, at least a fixed multiple of $P^2$ distinct suppliers $p$ have the same length $m\mid q-1$. For each such $p$, many of its own suppliers share a length $r(p)$, which can vary with $p$. This is where both exceptional mechanisms are isolated.
2. For each selected $q$, the primes $p$ occupy a positive fraction of the available root classes $h\bmod q$. Many of these classes contain a positive relative density of primes of the form $h+tq$ with the **same** assigned length $m$.
3. The identity $q\equiv1\bmod m$ keeps each such progression inside a short interval of residues modulo $m$. Multiplicative subgroup cancellation spreads the root classes over many intervals. Counting the resulting common differences against the one-time cost of each prime gives the exponent gap.

The higher-order argument uses two concrete symmetries. Multiplication by an element of the root subgroup leaves the Fourier coefficient unchanged. Distinct primes on one root line have disjoint regular predecessor lists, making their symmetrized tensor products orthogonal. The [progression proof](Progressions.md) also gives the explicit tensor product that amplifies the difference count. No general principle about tensor geometry is assumed.

## How to use the two results

| Route | Sufficient next result |
| --- | --- |
| Fourier | Bound the two **restricted** spectral averages on the surviving supports, or prove that their large values have insufficient total weight. [Exact thresholds](Spectra.md) |
| Additive | Prove the required arithmetic Kakeya lower bound just for the prime sets and factored differences constructed here. [Reduction](Progressions.md) |

The additive route works without separating the two exceptional cases. The required progression patterns must occur separately across $\gg\log P$ dyadic ranges of middle lengths. Restricting the contributing lengths to $o(\log P)$ such ranges is unconditionally impossible under the model assumptions. Even when a large coefficient really occurs, the suppliers still have to fit into the same sets of primes. In the case where a positive proportion of the useful targets lie outside the first exceptional set, one can take $\epsilon=1/80$ in the conclusion above.

These statements do not imply that all odd perfect numbers fall into the three tiers, that the full masses of both old exceptional sets are small, or that odd perfect numbers are finite.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. The tests cover finite identities and small examples. They are separate from the proofs. The sources for the analytic inputs and the exact form of arithmetic Kakeya are in the two proof files.
