# What survives and what still needs proof

[Collection](README.md) · Scope of the 19–20 December papers, updated for the later Lean checkpoints. See the [cycle notes](10-Cycles/README.md) for the 21 December results.

**No proof of nonexistence or example of an odd perfect number is supplied.** These are research drafts and reproducible calculations. The labels below distinguish elementary deductions, reported formal results, computation and unverified proposals. No priority claim is made.

## Established deductions and the gap

Write σ for the divisor sum, τ for the divisor count and rad for the product of distinct primes. Write σ(m)/m = U/D in lowest terms. Then D = m/gcd(m, σ(m)). The denominator notes often use H for m/rad(m). The harmonic paper uses H for mτ(m)/σ(m) and its multiplier theorem uses U for a different reduced numerator. Check definitions locally.

* **Deletion.** If σ(N) = 2N and x is a full prime power in odd N, then m = N/x has σ(m)/m = 2x/σ(x). Since gcd(x, σ(x)) = 1, the odd part X of U is x. Deleting the numerically smallest full component makes X smaller than every retained full component. This is a necessary condition.
* **Open denominator conjecture.** For odd deficient m with 4 ∤ σ(m), is m ≤ 10¹⁶ rad(m) D³? The proposed implication to nonexistence uses explicit results of Nielsen, Luca–Pomerance and Ochem–Rao. See the denominator PDF and the hypotheses in OddPerfectConditional.lean. The fifth-, seventh- and eighth-power drafts use different deletions or constants. They propose lower bounds for hypothetical deletions. None supplies the universal upper bound needed for contradiction.
* **Ore.** An integer is harmonic exactly when U divides τ. Odd perfection forces τ ≡ 2 modulo 4 and harmonic mean τ/2. Thus Ore's conjecture implies the exclusion of odd harmonic integers with τ ≡ 2 modulo 4, which implies no odd perfect numbers. Neither converse nor strict logical weakness is established. The combined paper gives an elementary square reformulation. For H(m) = A/B on an odd square, the relaxed test asks for d > 1 dividing A with B dividing 2d−1. The required match is x = 2d−1 = q^(v_q(m)+1) for an odd prime q. Even a match only gives harmonicity. Perfection requires the additional equality K = τ(m) in the paper's notation.

## Reported Lean results and assumptions

The [Lean directory](lean/README.md) preserves the original build records. Inspect statements, imports, compiler logs and axiom lists. Some finite certificates trust native compilation. The reports apply only to the precise theorem statements.

- The sieve project reports the 311-step induction and restricted least-prime and exceptional-count results under explicit large-sieve and Ramaré–Rumely inputs. Read REVIEW-SCOPE.md alongside its older README. The later count is strictly above 3 × 10¹⁹ exceptional nonspecial primes **if the least prime is at least 10²²**. FixedWindow also uses a Dusart estimate. GrowingCutoffCore covers ingredients only.
- DenCert reports the cubic estimate with all prime divisors ≤ 1000 under the parity restriction. OverlapCert reports the deficient case when every prime dividing gcd(m, σ(m)) is ≤ 450 **or** every prime dividing m is ≤ 1600. OverlapElementary reports the strict constant-one bound for odd m > 1 on at most two bases. No cutoff covers arbitrary shared primes.
- OddPerfectConditional proves implications with hypotheses supplied as arguments. The earlier abc package reports P ≤ C N^(20/61) **assuming** the specified abc inequality. A [subsequent formalization](lean/transfer/SCOPE-V79.md) establishes the conditional 5/16 bound with a different abc hypothesis.

## Draft arguments and checked ranges

- The [harmonic paper](05-Harmonic/Odd-harmonic-prime-factors.pdf) gives an elementary cubic prime-factor estimate with a precise shared-prime hypothesis. Its stronger 16/51 and 5/16 largest-prime exponents for odd perfect N assume positive-integer abc at 1.01 and 1.001 respectively. Review the transfer proof independently. The Vojta, spectral and related height arguments require their stated inputs and treatment of exceptional sets. Numerical checks do not discharge these. Earlier factor-count, asymptotic and radical claims also need independent review.
- The paper's seven checks replayed successfully. The relaxed square search for 1 < m ≤ 10¹⁸ found m = 1001² and 3003² with x = 22021 = 19² × 61. Neither matches. Fixed-support finiteness and the at-most-two-base argument require reviewing the mathematical coverage proof.
- The forest note reports zero cubic violations through 10³⁶ in both full and reduced modes, and zero fifth-power violations through 10⁵⁰ in reduced mode. Reduced mode imposes an extra condition. These are finite searches whose coverage must be audited.
- The smallest-component inequality X ≥ min p^a is **open** under the full hypotheses in 08-Components. The notes give a two-base argument using the square case of Nagell–Ljunggren, then an argument for arbitrarily many bases when every positive even exponent is two. The latter needs the series estimate and the 26 terminal branches. The earlier enumeration through 10⁸ contained only 15 fully eligible multi-base inputs.
- The three-lengths certificate closes 198 square, 1,361 mixed and 126 direct terminal branches. Under the stated exponent restrictions on m, a surviving violation with 3^a exactly dividing m and a ≥ 4 would require a+1 ≥ 157. For an odd perfect N with 3 as the only base of even exponent above two, every prime dividing v₃(N)+1 would have to be ≥ 157. **This is not a general bound on v₃(N).** The direct CUTS lists give separate necessary conditions with other exponents unrestricted. The proof that the search branches cover all roles remains a human review obligation.

## Corrections and priorities

1. Read the [counterexamples](07-Cancellation/Odd-perfect-core-counterexamples.md) before using the core reduction. Its equations (6) and (8) fail. The seven- and 82-prime examples still satisfy the main cubic estimate. Peeling terminates, but its depth is unbounded and the lost factors matter.
2. The proper-divisor subset extension fails at 712742877. The square-residue note rejects the shortcut U > τ. The two constant-one variants in the denominator PDF do not refute the stated conjecture.
3. Review the disjoint allocation of repeated factors in the multiplier proof and the mixed-exponent cases in the denominator program. A bound on individual large components need not control their product. For the component argument, audit the valuation limits for 3 and 11 and the transition from forbidden exponent lengths to forced fourth powers.
