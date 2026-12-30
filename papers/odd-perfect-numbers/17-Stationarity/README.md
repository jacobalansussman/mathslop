# What stationarity would force in an odd perfect number

Jacob Sussman · AI-assisted research drafts for independent review · 30 December 2026

[Quarter bound and four-step returns](Quarter.pdf) · [Other stationary constraints](Stationarity.pdf) · [Learning experiments](Learning.md) · [Replay log](replay.log) · [Complete archive](https://github.com/jacobalansussman/mathslop/blob/main/papers/odd-perfect-numbers/17-Stationarity/Stationarity-Lab.zip)

**The Global Incompatibility target remains open.** These drafts restrict any hypothetical odd perfect number $N$. They do not prove that all such numbers are impossible or finite in number. The proofs need independent mathematical review. Nothing in this folder is a Lean verification.

## The main result to check

Suppose $3^a$ is the exact power of 3 dividing $N$. The proposed elementary bound is
$$
                  3^{4a}\le576\,\tau(N)^4 N ,
$$
where $\tau(N)$ is the number of positive divisors. Since $\log\tau(N)=o(\log N)$, the share $a\log3/\log N$ can be at most $1/4+o(1)$. This improves the asymptotic exponent $1/3$ obtained from the earlier [Scales, Proposition 12](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/05-Harmonic/Scales.pdf) under the same hypotheses. The more ambitious estimate in Theorem 7 there assumes a height conjecture. Here the argument extends to every fixed odd prime $f$ with $f-1$ a power of two, replacing 576 by $64f^2$.

To trace the factors of $N$, choose one copy of the current prime uniformly and move to the prime power whose divisor sum supplied that copy. At every prime the copies balance because $\sigma(N)=2N$. For a finite candidate this walk has a stationary probability distribution. As $a$ grows, the stationary probability of 3 can be at most $a\log3/\log N+o(1)$.

**Approaching the quarter bound forces an unusual pattern.** With probability tending to one the walk from 3 first returns in exactly four steps. It visits the Euler prime $E$, its sole supplier $p$, then a prime $q$ supplied by 3, and returns to 3. The choice of $q$ must satisfy all of the following.

* Every single choice has probability tending uniformly to zero.
* For any fixed exponent ceiling, the chance of choosing a component below that ceiling tends to zero.
* The product of the distinct primes of $N$ **other than $E$** has logarithm $o(\log N)$. The Euler prime itself has logarithm asymptotic to $(\log N)/4$.

The third conclusion would force $\log\operatorname{rad}(3^{a+1}-1)=o(a)$ on that sequence, where the radical counts each prime factor once. This is a precise arithmetic obstacle. The drafts do not eliminate it. Even a strict gap below one quarter would leave candidates with smaller powers of 3, including numbers coprime to 3.

## Reading order

| Draft | What its argument does |
|---|---|
| [Size and returns](Fermat.md) | A congruence restricts a three-step shortcut. The remaining supply gives the quarter bound and a lower bound on the chance of returning in four steps. |
| [Spacing](spacing/README.md) | Two different prime bases with the same fixed exponent cannot both deliver almost all their log size to the same growing prime at comparable scales. |
| [The middle step](Intermediate.md) | Invert a power modulo a geometric sum. The congruence becomes an exact identity if a middle component has a fixed positive share. Parity or coprimality then contradicts it. |
| [The infinite construction](infinite/README.md) | In the [previous directed system](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/16-Distribution/Returns.md) starting with 13, the chance of ever returning to 13 is at most $27/T^3$ for first fresh supplier $T$. This applies to that construction. |
| [Integer stationary weights](integer/README.md) | The least representatives of weight classes $m$ and $2m$ cannot both deliver only into those classes. |
| [Stationary density and hitting times](flow/README.md) | Improve the coefficient from $11/15$ to $5/8$ in a previous exponential bound on density ratios and expected hitting times. |

## What was learned by code

The [experiments](Learning.md) separate the mathematical choices from the automated work. A two-stage procedure learned local coefficient rules, then a rule producing new ones. It regenerated the inverses used in the middle step on 290 unseen parameter pairs. A second experiment obtained exact certificates for 45 linear bounds, including a witness showing why the size inequalities alone stop at one quarter. Neither experiment independently chose the number theory problem or invented the proof.

Run `python3 -B run.py` with Python 3.10 or newer. All checks use the standard library. The complete archive contains these files, both papers and their LaTeX sources. The local examples test parts of the equations and are not odd perfect numbers.
