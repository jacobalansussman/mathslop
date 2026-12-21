# Lean verification: conditional odd-perfect-number implications

All three requested implications compile in Lean 4.37.1 against mathlib 4.37.1. The deliverable is the standalone OddPerfectConditional.lean file: it imports only mathlib and includes the reused elementary prime-power lemmas. No abc assumption is used.

## Scope and external inputs

Definitions in namespace OddPerfectDenominators:
- S(n) is mathlib's ArithmeticFunction.sigma 1 n.
- R(n) is the product of n's distinct prime factors.
- D(n) is n / gcd(n,S(n)); denominator_as_rat identifies it with the reduced rational denominator for positive n.
- OPN(n) means n > 0, 2 does not divide n, and S(n)=2n.

1. deficient_implies_no_opn takes exactly these explicit arguments:
   - DeficientProposal 16: every positive odd deficient m with 4 not dividing S(m) satisfies m <= 10^16 R(m) D(m)^3.
   - Nielsen: an OPN has at least 10 distinct prime factors.
   - Luca–Pomerance: R(n) < 2 n^(17/26), with the real exponent and strict inequality.
   - Ochem–Rao: 10^1500 < n.

2. multiple_implies_no_opn takes:
   - MultipleProposal: every positive odd u with D(u)>1 satisfies u <= R(u)^(3/2) D(u)^4.
   - The same Luca–Pomerance and Ochem–Rao inputs.
   Nielsen is not needed for this route.

3. ore_implies_no_opn takes only Ore's conjecture, precisely stated as: a positive odd integer whose divisors have integral harmonic mean must equal 1. The harmonic mean is defined using the sum of reciprocal divisors, and the identity H(n)=n*tau(n)/S(n) is proved. Integrality for an OPN follows from proved evenness of tau(n).

These are conditional proofs. The conjectures and published results are theorem arguments, not axioms declared in the file. Their mathematical truth is not proved here.

## Verified internal steps

- component_denominator proves D(m)=S(p^a)/gcd(2,S(p^a)) for a coprime full prime-power complement of a perfect number.
- component_data proves positivity, oddness, strict deficiency, the restriction 4 not dividing S(m), and the complementary product and radical identities.
- denominator_product proves that the product of the complement denominators equals n.
- log_proposal_product performs the product reduction in logarithmic form.
- strict_exponent verifies the strict exponent (9k-87)/26 algebra.
- deficient_sharp_bound proves n^3 < 2^234 (10^c)^260 for the proposal with constant 10^c and k>=10.
- deficient_log_bounds proves log(n)<1411 log(10) for c=16 and log(n)<1497 log(10) for c=17, equivalently n<10^1411 and n<10^1497.
- exact_bounds checks the integer comparisons 2^234(10^16)^260<10^4233, 2^234(10^17)^260<10^4491, and 2^78*7^234<10^222.
- missing_prime proves that at least one of 3, 5, 7 does not divide an OPN.
  A simpler justified proof suffices: if p divides n and 4 divides p+1, then p^2 divides n; otherwise its full exponent is 1 and S(p)=p+1 forces 4|S(n). Thus 3,5,7 all dividing n would force 2205|n. Lean checks S(2205)=4446>4410 and excludes that divisor using strict deficiency of proper divisors of a perfect number.
- multiple_data proves D(rn)=r and R(rn)=rR(n) for the missing r in {3,5,7}, including positivity and oddness.
- multiple_sharp_bound proves n<2^78*7^234; multiple_size_bound proves n<10^222.

No mathematical gap was found in the three reductions. The missing-prime proof was simplified as described; no stronger hypothesis was substituted.

## Trust and reproduction

Run, inside an existing project pinned to Lean/mathlib 4.37.1:

    lake env lean -o OddPerfectConditional.olean OddPerfectConditional.lean

The recorded final standalone compiler run exited 0. The compiler emitted only style/unused-tactic/deprecation warnings. Every printed axiom audit reports only [propext, Classical.choice, Quot.sound]. There is no sorryAx, custom axiom, native_decide, or external arithmetic oracle in the proof.


## Published inputs

Primary-source links supplied by the coordinating research audit:
- Nielsen: https://mathdept.byu.edu/~pace/BestBound_web.pdf
- Luca–Pomerance, Proposition 1: https://nyjm.albany.edu/j/2010/16-3.html
- Ochem–Rao, Theorem 1: https://www.lirmm.fr/~ochem/opn/opn.pdf

The Lean signatures state precisely the portions used, independently of citation metadata.

## Separate, unfinished items

Both supplied files, Odd-perfect-denominators.pdf and check_odd_denominator.py, were read. The finite 167-weight / primes-at-most-1000 certificate is separate: it is not Lean-formalized or claimed as verified by these implications. The supplied Python checker was not rerun in this task.

The optional earlier hypothetical proper-divisor numerical implication was not formalized. In particular, nothing here reinstates the false subset-of-proper-divisors generalization.

There are no remaining blockers for the three requested conditional implications.

## Build record

{
  "utc": "2026-12-20T02:38:58.596554+00:00",
  "exit_code": 0,
  "source_sha256": "2902639fc38d2883ee00214b9c7d1d3c69f04d6c59cc379724b3c88ee73ac5bb",
  "lean": "Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)",
  "mathlib_commit": "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
}
