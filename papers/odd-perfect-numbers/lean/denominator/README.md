# DenCert: completed page-3 Lean certificate

## Result

The restricted claim is now proved as DenCert.page3_verified in
DenCertFinal.lean, using Lean 4.37.1 and mathlib v4.37.1.

For every positive odd natural number m, if every prime divisor of m is at
most 1000 and 4 does not divide sigma(m), then

    m <= 10^16 * rad(m) * (m / gcd(m, sigma(m)))^3.

There is no deficiency hypothesis and no bound on exponents. The theorem
uses mathlib's ArithmeticFunction.sigma 1 and Nat.primeFactors; the radical
is m.primeFactors.prod id. DenCert.restricted_claim proves the previously
defined DenCert.RestrictedClaim.

All remaining mathematical bridges from the first checkpoint have been
discharged. No unevaluated LTE, checker-soundness, or denominator-composition
hypothesis occurs in the final theorem. The final result DOES trust native
compilation/evaluation for the finite certificates, as detailed below.

This is the restricted page-3 result only. It is not the unrestricted
denominator conjecture and does not prove nonexistence of odd perfect
numbers. The separate conditional-implication task remains independent.

## Completed proof chain

1. DenCertGlobal.lean proves the factorization formula for
   m/gcd(m,s), the radical/repeated-factor identity, and the global weighted
   denominator inequality, for arbitrary nonzero m and s.

2. DenCertComposition.lean connects this inequality to actual divisor-sum
   local factors using sigma multiplicativity, prime factorization, finite
   product rearrangement, and enlargement of the prime support. It gives a
   theorem deriving the desired natural-number inequality from a bound on
   the product of actual local factors.

3. DenCertValuation.lean proves the executable valFuel and val functions
   agree with Nat.factorization at a prime. The log2 fuel bound is proved
   sufficient; no exponent cutoff is used in this semantic theorem.

4. DenCertOrder.lean proves that an accepted orderCheck entry has the true
   multiplicative order in ZMod q. The checked proper-divisor tests are
   sufficient because the true order divides the proposed order.

5. DenCertLTE.lean uses mathlib's lifting-the-exponent theorem to prove the
   valuation formula at every exponent. It includes the order-one
   cancellation, the nondividing-order case, and the reduction of v_q(k/d)
   to v_q(k). The geometric-sum recurrence is connected to sigma.

6. DenCertSemanticChecks.lean supplies a functional checker suited to
   semantic proofs. Its native finite theorem checks every admissible
   below-cutoff exponent: either the cheap integer bound holds, or the
   actual weighted order-model expression is below its proposed maximum.
   The original imperative modelData checker remains an independently
   checked supporting calculation; the final proof does not assume that
   imperative program's loop semantics.

7. DenCertLocal.lean proves that the functional model equals the actual
   local divisor-sum factor. It proves the weighted-product envelope and
   the soundness of the cheap bound.

8. DenCertLocalAll.lean proves the product-of-valuation-powers bound,
   derives the cubic envelope, and combines the finite native check with
   the kernel-proved cutoff propagation. This yields the local maximum
   bound for ALL natural exponents.

9. DenCertFinal.lean derives local admissibility and at most one odd
   exponent from 4 not dividing sigma(m), applies the single-exception
   product theorem, and closes the denominator argument. It also proves
   that every prime divisor of an odd input with prime bound 1000 belongs
   to the exact certified support.

## Numerical evidence

The original independent Python --direct run and the Lean checks establish:
- 167 odd primes at most 1000;
- maximum cutoff 4216;
- 428,813 admissible below-cutoff local cases;
- 4,310 rational comparisons in the original cheap-bound checker;
- ceiling of the original product bound: 8,733,132,667,968,069 < 10^16;
- direct recurrence/divisibility/residual-gcd checks for all admissible
  below-cutoff local cases.

The new semantic product certificate directly checks the required bound
10^16 for the explicit even maxima and exceptional multiplier used by the
final proof. The exact earlier bound remains separately verified in
DenCertFinite.lean.

## Trust and axiom audit

#print axioms DenCert.page3_verified reports exactly:
- propext
- Classical.choice
- Quot.sound
- finite_verified._native.native_decide.ax_1_1
- prime_support_verified._native.native_decide.ax_1_1
- semantic_finite._native.native_decide.ax_1_1
- semantic_product_bound._native.native_decide.ax_1_1
- semantic_table._native.native_decide.ax_1_1

There is no sorryAx, manually declared axiom, or assumed mathematical bridge.
The five generated native-decision axioms certify finite arithmetic and
table properties. Lean's native code generation, compiler/evaluator runtime,
and integer/rational arithmetic are therefore part of the trust boundary.
This is not a kernel-reduction-only arithmetic certificate.

The structural denominator, multiplicativity, valuation, order, LTE, and
generic cutoff arguments are kernel-checked. The final theorem depends
transitively on the explicitly listed finite native certificates.

The direct-recurrence certificate is additional evidence and is not an
extra axiom dependency of the final theorem.

## Reproduction

Use the supplied Lake project, fetch the Mathlib cache, then run `bash DenCertBuildComplete.sh` from this directory. The script writes build logs. Work in a fresh copy to retain the originals.
