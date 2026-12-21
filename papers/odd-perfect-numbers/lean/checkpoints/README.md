# Earlier Lean checkpoints

[Lean guide](../README.md) · [Sieve scope](../sieve/REVIEW-SCOPE.md) · [Source archive](../earlier-sources.zip) · [Build logs](build-logs.zip) · [File hashes](sources.tsv)

These are historical records of the `OddPerfectCheck` sieve work. Each row links an exact source version and the axiom reports from that build. For the later 311-step argument, start with [StrongerResult.lean](../sieve/StrongerResult.lean) and its [recorded output](../sieve/stronger-result.log).

The logs record successful builds under Lean 4.37.1. Each stage checks the statements available at that point. A successful intermediate build leaves the hypotheses of its lemmas in force. These records are separate from the [reports on the independent OddPerfect project](../../11-Results/README.md), whose source files were unavailable.

## Sieve builds

Rows follow the development of the argument. The final two columns count printed declarations and the subset whose axiom reports mention `native_decide`. Later runs repeat earlier declarations. The counts are local to each row.

| Checkpoint | Selected source | Axioms | Printed | Native |
| --- | --- | --- | ---: | ---: |
| AllScales | [Weighted inequalities across scales](../sieve/AllScales.lean) | [View](AllScales/axioms.log) | 1 | 0 |
| Verification | [Counting from reciprocals and conditional least-prime estimates](../sieve/Closing.lean) | [View](Verification/axioms.log) | 6 | 0 |
| Checked-Lemmas | [Correction terms in the log-abundancy estimate](../sieve/Correction.lean) | [View](Checked-Lemmas/axioms.log) | 8 | 0 |
| New-Bounds | [Fixed-point recurrences and conditional closures](../sieve/NewCertificate.lean) | [View](New-Bounds/axioms.log) | 10 | 1 |
| Restricted | [Restricted bound from count envelopes](../sieve/Restricted.lean) | [View](Restricted/axioms.log) | 18 | 1 |
| Restricted-Progress | [Integration of the restricted sieve estimates](../sieve/SieveGlue.lean) | [View](Restricted-Progress/axioms.log) | 27 | 1 |
| Root-Exceptions | [Exceptional roots and their capacity bound](../sieve/RootExceptions.lean) | [View](Root-Exceptions/axioms.log) | 30 | 1 |
| Denominator | [Passing from a prime moment to the sieve denominator](../sieve/Denominator.lean) | [View](Denominator/axioms.log) | 35 | 1 |
| Finite-Table | [Rounding inequalities and integral bounds for the finite table](Finite-Table/FiniteSound.lean) | [View](Finite-Table/axioms.log) | 57 | 3 |
| Cutoff-Proof | [Starting cutoff from prefix and integral checks](../sieve/IntegralCheck.lean) | [View](Cutoff-Proof/axioms.log) | 1 (excerpt) | 1 |

The cutoff archive supplies a short success summary. Its dependency list for `OPNTable.proven_start_cutoff` ends mid-list. The [summary](Cutoff-Proof/axioms.log) preserves that limitation. For the finite-table stage, the verified recurrence and rounding lemmas still required a connection to the actual loops.

## Matching source to evidence

Extract [earlier-sources.zip](../earlier-sources.zip) and [build-logs.zip](build-logs.zip) in the same empty directory. Each matching `OddPerfectCheck-…` directory will contain the sources, pinned build files and available logs for that stage. For the first checkpoint use `lake build AllScales`. For the others use `lake build Verification` inside the chosen project after `lake exe cache get`. Several numerical certificates rely on Lean’s native compiler.

The [source table](sources.tsv) lists SHA-256 hashes of the Lean files, toolchains and Lake configuration. Most Lean files also appear byte for byte in the later sieve project. Four historical versions are kept here for direct comparison.

- The [first import list](Verification/Verification.lean) and [expanded import list](Checked-Lemmas/Verification.lean) show when the correction lemmas entered the build.
- [FiniteSound.lean](Finite-Table/FiniteSound.lean) contains the earlier rounding and integral proof.
- [LogLookup.lean](Cutoff-Proof/LogLookup.lean) contains the earlier range-reduction and mantissa bounds.

## Related denominator checks

- [DenCert build report](DenCertBuild.log) records the intermediate certificate checks for `DenCert-source-audit`. The later [completed proof](../denominator/README.md) gives the final scope.
- [Elementary overlap axiom reports](OverlapElementary-excerpt.log) reproduce the declaration lines from the saved transcript for `OverlapElementary-checked-partial`. The [later audit](../overlap-elementary/README.md) covers the completed elementary theorem.
