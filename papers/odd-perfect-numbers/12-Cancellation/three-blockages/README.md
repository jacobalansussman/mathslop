# Prime chains, exceptional loci and a three-tier sieve

23 December 2026 · MathSlop · AI-assisted proof drafts for independent review

[Odd perfect numbers](../../README.md) · [Cancellation series](../README.md) · [Starting point at f1442a0](https://github.com/jacobalansussman/mathslop/commit/f1442a0cb6d5c21dc35d41ede0f2f53d0b8f69d4)

**The general finiteness and nonexistence questions remain open here.** The strongest unconditional exclusion in the chain argument is for a restricted family. The three-tier argument still needs control of specific exponential sums or of the payments they permit.

For an odd perfect number $N=Q^\alpha\prod_{p\ne Q}p^{a_p}$, the Euler prime $Q$ has odd exponent. All other primes are called ordinary or regular. A row is the integer $\sigma(p^{a_p})$. It pays $v_r(\sigma(p^{a_p}))$ copies into the column at $r$. Every odd column sums to $a_r$ by perfection.

## Results

| Question | What the draft establishes | What remains |
|---|---|---|
| [Unbounded lengths in the three tiers](Transfer.md) | Four successive size cuts give $F\ll P^{10}/\log P+R+D$ for the total regular log mass. With rational abc, $R$ can be absorbed. A subgroup bound with fixed exponent below $10/19$ in the listed ranges would now exclude the dense model without a separate total-mass or repeat assumption. | Bound the charged **actual payments** $D$. The ranges include a new test at tier 3 for middle-length sources. Sparse models and arbitrary exponent patterns need separate arguments. |
| [Unbounded range and small side factors](Branching.md) | For ordinary exponents in $\{2,4,6\}$ the prime-only arrows form paths of at most 26 steps or three-vertex mergers. At least $\lceil\omega(N)/27\rceil-1-\sum_{r\in U}a_r$ rows must have two output copies outside any specified set $U$. | Small primes have limited multiplicities, but their combined capacity can grow. Rank alone does not control the proportion of logarithmic height. |
| [Hidden varieties in any dimension](Loci.md) | On the graph of the integral quotients, a target must select a multiplicity-one zero component whose function field contains the incoming roots of unity. On curves these give explicit restrictions on degrees. A further log-general-type test uses truncated Vojta. | Components passing the tests still require analysis. No general elimination of exceptional loci is claimed. |
| [From bounds to zero](Branching.md) | With ordinary exponents in $\{2,4,6\}$ and at most one composite ordinary row, the exact abundancy is either too small or too large. This excludes the family for arbitrary Euler exponent, without a height cutoff. | The argument allows no conclusion of nonexistence once two or more ordinary rows split. |
| [An independent least-prime sieve](Sieve-tail.md) | For $\{2,4,6\}$ the least prime is below $e^{104}$. More generally, if each ordinary length has a divisor among $3,5,7$, a larger least prime forces over $10^{20}$ ordinary suppliers into one ordinary column. The two-label counterpart uses $e^{49}$ and $10^8$. | A bound on the least prime does not bound the entire integer. |

## A correction to the premise about the mixed two-length case

[E. B. Schorvitz, *A GRH-conditional bound on ordinary exponents of odd perfect numbers*, v2](https://doi.org/10.83249/5zg0-kc29) reports an exclusion which does not need a bounded scale ratio. The [author's listing](https://www.alphaxiv.org/@eric-b-schorvitz) and the [discussion in the Alderliefste-coordinated preprint, p. 2 and references](https://hexagonmath.org/pdf/2612.00265v3) describe the result. Its supplier formulation is particularly useful. If each ordinary $a_p+1$ is divisible by 3 or 5, under Dirichlet GRH the reported sieve forces an ordinary column with more contributors than four. In the exact $\{2,4\}$ family that is already impossible by the column sum, regardless of the number of one-way arrows or the Euler exponent.

The [Alpöge–Claude compact Lean project](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) states precisely the Dirichlet GRH input. Accepting both results gives the exclusion. This is an attribution and logical implication. The full Schorvitz computation and GRH build have not been independently replayed here. Neither is used in the proofs or programs in this directory. The earlier [valuation sieve](https://www.alphaxiv.org/abs/2611.odd-perfect-numbers-valuation-sieve) is a different paper.

A length of 7 evades the 3-or-5 hypothesis, so the above implication cannot be used for all of $\{2,4,6\}$. Our elementary branching result and least-prime estimate explicitly allow 7.

## Reproduction

Run from this directory with Python 3.10 or newer and assertions enabled.

```sh
python3 -B check.py
python3 -B denominator.py
```

Compare with [checks.log](checks.log) and [denominator.log](denominator.log). [check.py](check.py) uses exact integer and rational arithmetic for the finite implications, including the last abundancy contradiction and the integrated sieve thresholds. [denominator.py](denominator.py) independently checks the three finite denominator calculations through four million. The classical large sieve, prime progression estimates, the asymptotic proofs and the geometric arguments lie outside these checks. No Lean verification or priority claim is made.

## Suggested next tests

1. In the three-tier model, bound the sum of logarithmic payments on the three lines of the table in [Transfer.md](Transfer.md). A bound $D=o(P^{10})$ suffices for the dense case with abc. [Section 5](Transfer.md) combines the concurrent progression argument with just the third line of the table under arithmetic Kakeya. A count of anomalous subgroups without their payments may be much larger.
2. In the bounded case, use the second-largest output copy per split row. A rank bound is available at every threshold. A height argument must still handle a small number of very large bases.
3. For a proposed exceptional variety, adjoin the actual integer quotients before factoring any zero fiber. Check the component multiplicities, constant fields and missed divisors on that graph. On curves the tests reduce to degrees and explicit polynomial division in the one-pole case.
