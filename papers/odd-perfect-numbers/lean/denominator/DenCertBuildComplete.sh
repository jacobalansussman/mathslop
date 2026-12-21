#!/usr/bin/env bash
set -euo pipefail
mkdir -p .lake/build/lib/lean
lake env lean --version
lake build Mathlib.NumberTheory.Multiplicity > DenCertLTEDependency.log 2>&1
for mod in DenCertEngine DenCertData DenCertTail DenCertParity DenCertFinite DenCertDirect DenCertPrimes DenCertBounds DenCertCombined DenCertSigma DenCertProduct DenCertTarget DenCertGlobal DenCertComposition DenCertValuation DenCertOrder DenCertLTE DenCertSemanticChecks DenCertLocal DenCertLocalAll DenCertFinal; do
  printf 'CHECK %s\n' "$mod"
  lake env lean -o ".lake/build/lib/lean/$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  cat "$mod.log"
done
printf 'ALL 21 DENCERT MODULES PASSED\n'

