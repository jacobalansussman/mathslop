#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/OverlapCert:$PWD/.lake/build/lib/lean"
mkdir -p .lake/build/lib/lean
lake env lean --version
for mod in DenCertEngine DenCertParity DenCertSigma DenCertProduct DenCertGlobal DenCertComposition DenCertValuation DenCertOrder DenCertLTE; do
  echo "CHECK $mod"
  lake env lean -o ".lake/build/lib/lean/$mod.olean" "$mod.lean" > "OverlapCert/$mod.rebuild.log" 2>&1
  cat "OverlapCert/$mod.rebuild.log"
done
for mod in OverlapCertEngine OverlapCertBridges OverlapCertSplit OverlapCertTransfer OverlapCertSemantic OverlapCertLocalAll OverlapCertCharging OverlapCertGlobalCharging OverlapCertCanonical OverlapCertProduct OverlapCertComposition OverlapCertEnd OverlapCertPartition; do
  echo "CHECK $mod"
  lake env lean -o "OverlapCert/$mod.olean" "OverlapCert/$mod.lean" > "OverlapCert/$mod.rebuild.log" 2>&1
  cat "OverlapCert/$mod.rebuild.log"
done
for L in 100 450 1000 1600; do
  for mod in "OverlapCert$L" "OverlapCertSemantic$L" "OverlapCertCanonical$L"; do
    echo "CHECK $mod"
    lake env lean -o "OverlapCert/$mod.olean" "OverlapCert/$mod.lean" > "OverlapCert/$mod.rebuild.log" 2>&1
    cat "OverlapCert/$mod.rebuild.log"
  done
done
echo "CHECK OverlapCertFinal"
lake env lean -o OverlapCert/OverlapCertFinal.olean OverlapCert/OverlapCertFinal.lean > OverlapCert/OverlapCertFinal.rebuild.log 2>&1
cat OverlapCert/OverlapCertFinal.rebuild.log
echo "ALL 35 REQUIRED MODULES PASSED"
