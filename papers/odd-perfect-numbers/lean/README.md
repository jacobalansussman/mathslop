# Lean projects for odd perfect numbers

[Collection](../README.md) · [Mathematical scope](../SCOPE.md) · [Separate research reports](../11-Results/README.md)

These directories preserve different stages of the proofs, including overlapping definitions. Build each project separately. The records describe the original runs. This public snapshot has not undergone a new Lean build.

## The two abc bounds

| Entry point | Assumption and result | Evidence |
| --- | --- | --- |
| [OddPerfectABC.largest_prime_bound](abc/OddPerfectABC.lean) | Rational abc at $101/100$ gives $P\le C N^{20/61}$ for the largest prime factor. | [Proof map and commands](abc/README.md) · [Log](abc/lean-verification.log) |
| [MultiplierTransferGlobal.conditional_odd_perfect_five_sixteenths](transfer/src/MultiplierTransferOddPerfectV79.lean) | Positive-integer abc at $1001/1000$ gives $P^{16}\le K N^5$ for every prime divisor. | [V79 scope](transfer/SCOPE-V79.md) · [Log](transfer/logs/odd-perfect-v79.log) · [Axioms](transfer/AXIOMS-V79.txt) |
| [V93 corollaries](transfer/src/MultiplierTransferCorollariesV93.lean) | Repeated-factor estimates and restrictions on hypothetical cubic counterexamples, subject to the stated abc hypotheses. | [V93 scope](transfer/SCOPE-V93.md) · [Log](transfer/logs/corollaries-v93.log) · [Axioms](transfer/AXIOMS-V93.txt) |

The hypotheses are arguments of the respective theorems. A short list of foundational axioms does not discharge those arguments. The [early audit](transfer/early-audit.md) describes the prepared draft before the later builds.

For the first row, use `lake exe cache get` and `lake env lean OddPerfectABC.lean` inside `abc`. For V79, run `lake env lean /absolute/path/to/MultiplierTransferOddPerfectV79.lean` from the [pinned Mathlib checkout](transfer/VERSIONS.txt). For V93, set `MATHLIB_DIR` and `LEAN_BIN_DIR` and run [CHECK.sh](transfer/CHECK.sh). That build starts from V85, which incorporates the V79 proof. Earlier milestones in [src](transfer/src/) can repeat declarations.

## Sieve, deletion and denominators

Write $D(m)=m/\gcd(m,\sigma(m))$ and $R(m)=\operatorname{rad}(m)$.

| Project | What the recorded result covers |
| --- | --- |
| [Sieve](sieve/) · [Scope](sieve/REVIEW-SCOPE.md) | A 311-step induction, restricted least-prime results and exceptional counts. Read the explicit analytic assumptions in the [stronger result](sieve/StrongerResult.lean) and [fixed-window alternative](sieve/FixedWindow.lean). The growing-cutoff formalization is partial. |
| [Conditional implications](conditional/OddPerfectConditional.lean) · [Audit](conditional/OddPerfectConditional-Audit.md) · [Log](conditional/OddPerfectConditional-check.log) | Deductions from precisely specified denominator or harmonic hypotheses. See the audit for the other estimates taken as inputs. |
| [DenCert](denominator/DenCertFinal.lean) · [Scope](denominator/README.md) | The cubic bound $m\le10^{16}R(m)D(m)^3$ for positive odd $m$ with $4\nmid\sigma(m)$ and all primes at most 1,000. |
| [OverlapCert](overlap-certificate/OverlapCert/OverlapCertFinal.lean) · [Scope](overlap-certificate/README.md) | For deficient inputs with the same parity conditions, the cubic bound if all shared primes are at most 450 or all prime factors are at most 1,600. |
| [Elementary overlap](overlap-elementary/src/OverlapAudit.lean) · [Scope](overlap-elementary/README.md) | The strict bound $m<R(m)D(m)^3$ for odd $m>1$ on at most two primes, together with block and deletion results. |

Some finite certificates use `native_decide`. Their trust assumptions include Lean’s native compiler and runtime. Inspect each scope file and the printed dependencies for the theorem you need.

Use the project toolchains and manifests where provided. The [DenCert build](denominator/DenCertBuildComplete.sh), [OverlapCert build](overlap-certificate/OverlapCertBuild.sh) and [elementary rebuild](overlap-elementary/REPRODUCE.sh) preserve their dependency orders. The [earlier sources](earlier-sources.zip) retain previous snapshots for comparison.

## Historical build records

The [checkpoint index](checkpoints/README.md) pairs ten earlier sieve builds with exact source versions, saved compiler output and printed axiom dependencies. It also links the earlier DenCert and elementary overlap checks. The [independent research reports](../11-Results/README.md) describe a separate Lean project.
