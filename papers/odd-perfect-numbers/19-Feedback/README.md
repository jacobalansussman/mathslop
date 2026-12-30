# When stationary visits concentrate, which odd squares must appear?

Jacob Sussman · AI-assisted mathematical drafts for review · 30 December 2026

[Main paper](Feedback.pdf) · [Companion paper](Dispersion.pdf) · [Full archive](https://github.com/jacobalansussman/mathslop/blob/main/papers/odd-perfect-numbers/19-Feedback/Feedback-Lab.zip) · [Recorded checks](replay.log)

**The Global Incompatibility problem is open.** The proposed advance is a way to turn a discrepancy between two probability distributions into an arithmetic condition on ordinary odd squares. No conjectural height bound enters the extraction argument.

## The two directions

For an odd perfect number $N$, follow a randomly selected prime copy back to the prime power whose divisor sum supplied it. A group of primes has a share $\nu$ of the size of $N$ measured by logarithms, and a share $\pi$ of visits when this walk is stationary. The [earlier abstract example](https://github.com/jacobalansussman/mathslop/blob/deb539ccd8a17a92c13e15b2dd2e1c24f4fce5b3/papers/odd-perfect-numbers/18-Short-Returns/flow/README.md) separates the two shares.

Write $\sigma(Y)/Y=A/D$ in lowest terms. For odd squares $Y>1$ with $1<A/D<2$ and $\gcd(A,Y)=1$, define

$$
 R(Y)=\frac{\log D\,\log A}{\log(A/D)\log Y}.
$$

The denominator $D$ counts the prime factors of $Y$ that its own divisor sums fail to supply, with multiplicity. The smaller $R$ is, the more nearly the square supplies itself for its size and abundancy.

* **From visits to arithmetic.** If one prime has stationary share bounded below, unbounded prime-power log size $s$, and vanishing share of $\log N$, the [cycle argument](Feedback.md) forces a square $Y\mid N$ containing that component with $\log Y$ comparable to $s$ and $R(Y)<1$. Even an arbitrarily large group retaining positive stationary mass on vanishing size share forces growing squares with $R(Y)\le1+o(1)$. The latter conclusion permits individual stationary shares to vanish.
* **From arithmetic to visits.** If all sufficiently large qualifying odd squares satisfy $R(Y)\ge1+\delta$ for a fixed $\delta>0$, then every group's stationary mass is at most a constant times its size share to the power $\delta/(1+\delta)$. **This lower bound is unproved.** Even on the square left by removing the Euler component it would force the Euler component's log size to grow at least as fast as $\sqrt{\log N}$.
* **For a stationary infinite system of actual primes with all exponents even**, every finite list would have to occur inside arbitrarily large nested squares with $R(Y)<1$. Thus even an eventual lower bound of one would rule out this separate obstruction.

The proof matches incoming and outgoing edges of cycles as a threshold moves. Its integrated inequality is sharp on general flows. The arithmetic of primes becomes essential in deciding which scores can occur. The two shares could still disperse together.

## What else is restricted?

| Draft | Consequence |
|---|---|
| [Inside the extracted square](Inside.md) | A lower bound on the product of distinct primes near an overrepresented prime, plus an inequality on excess visits to fixed primes of growing height. |
| [Two consecutive deliveries](entropy/README.md) | A constraint involving several divisors of the lengths $a_p+1$ at once. If lengths 3 and 5 account for all but $o(s)$ exponent copies among $s$ vertices, stationary probability stays at least $1/20$ from uniform counting measure in limiting total variation. |
| [Rapid two-step returns](powers/README.md) | In the fast approach regime $\alpha>1/4$ defined there, all but vanishing supplier probability must use distinct prime lengths. This refines the possible shapes at the earlier exponent bound. |
| [Infinite systems](infinite/README.md) | An infinite stationary system would have infinitely many rows with each sign of the copy imbalance. A construction with real bases meets the geometric-sum identities and admits stationary probability. Those bases are outside prime arithmetic. |


## Reproduce the experiments

Run `python3 -B run.py` in this directory with Python 3.11 or later. Only the standard library is needed. The archive contains all code, Markdown proofs, LaTeX sources and both PDFs. The tests do not use an example of an odd perfect number. They do not constitute Lean verification.

1. [Rational flow checks](verify.py) solve 351 finite networks including 283 with density ties and check 2,235 level intervals, both tails and the mixture. The directed cycle approaches the proposed sharp bound. The earlier abstract path with parameter 12 has stationary endpoint share about 0.2085 against size share 0.0190. Its minimum analogue of $R$ is about 0.00338, consistent with the need for arithmetic.
2. [Arithmetic checks](search.py) enumerate all one million odd roots from 3 through 2,000,001. Of these, 975,970 give qualifying squares. Each passed $R>1$ by integer comparisons. With $d=\lfloor\log_2 D\rfloor$, it suffices that $D^d\ge Y$ since $\log(A/D)<\log2$. Failing that, the code uses $2d^2D>3(A-D)\lceil\log_2 Y\rceil$ with $\log2>2/3$ and $\log(A/D)<(A-D)/D$. Failure of both sufficient tests would stop the run for closer inspection. Floating point is used to rank scores.
3. The smallest score observed was about **2.607555** at $Y=2379^2=(3\cdot13\cdot61)^2$, with $A/D=97/61$. Indeed the three divisor sums are $13$, $3\cdot61$ and $3\cdot13\cdot97$. One copy of 61 is missing and one copy of 97 leaves. Appending $97^2$ would add another copy of 3 and violate the internal capacity at 3.
4. A second search starts from small examples and adds prime powers that can cancel in either direction. Each round keeps up to 72 of the lowest-scoring admissible extensions for the next round. It visited 381,781 distinct roots across 12 rounds, with overlap with the exhaustive range. It found no smaller score. This is a heuristic search with a restricted prime pool and no completeness guarantee.
5. The [full run](replay.log) includes order and residue tests, logarithmic-form input checks, alternating cuts and finite numerical checks on the real-base model. The proofs of asymptotic statements require mathematical review.

The first practical target is to prove a score lower bound for a specified family of large squares or construct an unbounded counterfamily. The experiments only cover a finite range.

