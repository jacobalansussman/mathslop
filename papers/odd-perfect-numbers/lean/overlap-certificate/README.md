# OverlapCert: completed pages 4–5 verification

## Result
Lean 4.37.1 with mathlib v4.37.1 now verifies the four sufficient tests and both advertised cutoff extensions end to end. The final module is OverlapCert/OverlapCertFinal.lean.

For a positive odd natural number m, assume
- I(m) = sigma(m)/m < 2, and
- 4 does not divide sigma(m).

The verified conclusion is
    m <= 10^16 * R(m) * D(m)^3,
where sigma is mathlib's ArithmeticFunction.sigma 1, R(m) is the product of m.primeFactors, and D(m)=m/gcd(m,sigma(m)).

Final theorems:
- OverlapCert.four_sufficient_tests
- OverlapCert.shared_prime_cutoff450
- OverlapCert.prime_factor_cutoff1600

The cutoff-450 theorem assumes every prime factor of gcd(m,sigma(m)) is at most 450.
The cutoff-1600 theorem assumes every prime factor of m is at most 1600.
Neither has an exponent bound or any remaining checker-soundness, LTE, global-charging, or transfer assumption.

## Four sufficient tests
For each L, highPart L m is the product of the full prime powers in m whose bases exceed L. Put T=highPart L m and G=gcd(T,sigma(m)).
The actual integer predicates checked by the final theorems are:

| L | Test | C |
|---|---|---|
|100|G^3 <= 2624697*R(T)|3809963119|
|450|G^3 <= 46*R(T)|214638251297560|
|1000|G^6*T <= 32067875*R(T)^2|1765895128194|
|1600|G^6*T <= 92*R(T)^2|1037967656820381|

These are exactly the cross-multiplied forms of the draft's ratio tests; R(T)>0.
The individual theorems are criterion100, criterion450, criterion1000, criterion1600.
Failure of every test still leaves the input undecided.

## Proof chain
1. Exact finite data: independent Lean checks cover every odd prime up to each L, all rational weight constraints, order data, cutoffs, local cases and aggregate constants.
2. LTE: modelVal_eq_sigma transfers each accepted order/valuation model to the actual sigma valuation for every exponent. It reuses the unchanged DenCert valuation/order/LTE source.
3. Tails: fourth_step, fifth_step and cutoff_sound propagate the polynomial/exponential envelope to every larger exponent. modelZ_bound and modelT_envelope connect this envelope to the actual local factor.
4. Functional semantic checks: TableOK and FiniteOK are checked directly for all four finite tables. actual_local_all_exponents bounds the actual sigma-based local factors at every positive admissible exponent.
5. Canonical weights: CanonicalOK checks the correspondence between row entries, prime support, all Z corrections, even/odd maxima and the aggregate bound. local_bound also handles exponent zero.
6. Parity charging: charging_one_prime and global_charging prove page 4's parity-corrected denominator charging inequality for arbitrary finite valuation matrices.
7. Actual arithmetic: sigma multiplicativity, factorization sums, the radical identity, and the exact denominator product identify that matrix with an actual integer. actual_product_bound uses 4 not dividing sigma(m) to permit at most one odd exponent.
8. Small-prime estimate: small_prime_estimate proves
    (m/R(m))^2 <= aggregate * I(m)^h * D(m)^B
for every supported input satisfying the divisor-sum parity hypothesis.
9. Split transfer: denominator_split and sigma_denominator_split prove the exact cross-multiplied identity D(sT)*J*G=D(s)*T, with J=gcd(D(s),sigma(T)). denominator_transfer proves both inequalities needed in the draft. split_test4/5 combine them with the certified small-prime estimate.
10. Automatic partition: lowPart/highPart are proved coprime and multiply to m; test4_m/test5_m instantiate the transfer. shared_cutoff_gcd gives G=1 under the 450 shared-prime assumption. highPart_eq_one proves the 1600 factor-cutoff case.

## Numeric evidence
All four original finite certificates were reproduced successfully in the recorded run.
| L | B | h | Maximum cutoff | Admissible local cases | Explicit rational tests |
|---|---|---|---|---|---|
|100|4|0|286|3719|259|
|450|4|27|1282|66363|1680|
|1000|5|26|3529|359259|5332|
|1600|5|29|5684|868718|8868|

The supplied Python --direct checker passed in the original run, with divisor-sum recurrence/divisibility/residual-gcd checks.  The final Lean proof does not trust the Python program or its generator, and the actual semantic checks were independently rerun on the fallback.

## Trust boundary and axioms
This is an end-to-end proof with explicitly trusted finite native evaluation, NOT a kernel-reduction-only arithmetic certificate.

For each individual criterion and each corresponding cutoff extension, #print axioms reports exactly:
- propext
- Classical.choice
- Quot.sound
- canonicalOKL._native.native_decide.ax_1_1
- finiteL._native.native_decide.ax_1_1
- finiteOKL._native.native_decide.ax_1_1
- supportOKL._native.native_decide.ax_1_1
- tableOKL._native.native_decide.ax_1_1

The combined four_sufficient_tests theorem has the union of these five finite native axioms for each of the four L values (20 finite native axioms total), plus the three standard logical axioms.
No sorryAx or manually asserted mathematical axiom appears.
Lean's native compiler/evaluator/runtime and exact arithmetic implementation are part of the trust boundary.
The general structural proofs are kernel-checked. The earlier imperative numeric checker is independently checked; the semantic bridge uses separately checked functional definitions rather than assuming imperative-loop semantics.

## Scope
This verifies the designated pages 4–5, the four tests and the 450/1600 extensions. It does not prove the unrestricted proposed inequality, nonexistence of odd perfect numbers, the pages 2–3 elementary argument, or the page-6 claims. Those other pages belong to the separate task.

## Reproduction
The archive includes checked Lean sources, the exact witness/reference text, deterministic generator, source hashes, pinned toolchain and mathlib revision, manifest, build script and successful logs. It excludes failed probes, pending drafts and build binaries.
The unchanged DenCert sources are included for reproducibility; the new proof imports only the nine dependencies named in OverlapCertBuild.sh.

With the pinned Lean toolchain available, open this directory and run:
    lake exe cache get
    bash OverlapCertBuild.sh
The script builds 35 required modules in dependency order and prints each axiom audit.
Optional regeneration:
    cd OverlapCert
    python3 OverlapCertGenerate.py
Optional numeric cross-check:
    python3 OverlapCertReference.py --direct

The original saved lakefile and pinned manifest are retained in the archive. The custom build script, rather than the lakefile's earlier default DenCert target, is the reproduction entry point for the new result.

## Inputs
Draft: Odd-perfect-prime-overlap.pdf
Checker: verify_overlap.py
The [earlier DenCert project](../denominator/) supplies the base estimates.
