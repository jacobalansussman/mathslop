#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build BlindRecoveryV2

echo "=== 2. Zero-cheat token scan ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' BlindRecoveryV2.lean BlindRecoveryV2/; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in \
  BlindRecoveryV2/PigeonholeHyperplanes.lean \
  BlindRecoveryV2/QuarticMoment4D.lean \
  BlindRecoveryV2/SymTensor4.lean \
  BlindRecoveryV2/LinearD3Recovery.lean \
  BlindRecoveryV2/CM2DRecovery.lean \
  BlindRecoveryV2.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. #print axioms audit ==="
TMP_AX="$(mktemp /tmp/check_axioms_brv2_XXXXXX.lean)"
trap 'rm -f "$TMP_AX"' EXIT
cat << 'EOF' > "$TMP_AX"
import BlindRecoveryV2
#print axioms BlindRecoveryV2.PigeonholeHyperplanes.line_hits_five_implies_subset_hyperplane
#print axioms BlindRecoveryV2.PigeonholeHyperplanes.two_points_three_interior_same_hyperplane
#print axioms BlindRecoveryV2.PigeonholeHyperplanes.cm_2d_one_line_recovers_normal
#print axioms BlindRecoveryV2.QuarticMoment4D.quadMoment4D_eq_ell_norm_sq
#print axioms BlindRecoveryV2.QuarticMoment4D.blindQuarticMod_eq_map
#print axioms BlindRecoveryV2.QuarticMoment4D.quarticMoment4D_coeff_bound
#print axioms BlindRecoveryV2.LinearD3Recovery.d3Tensor4D_linear_recovery
#print axioms BlindRecoveryV2.CM2DRecovery.blindCM2D_invariants_exact
#print axioms BlindRecoveryV2.CM2DRecovery.cm2D_blind_O1_recovery
EOF
lake env lean "$TMP_AX"

echo "=== 5. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh BlindRecoveryV2

echo "=== ALL VERIFICATION CHECKS PASSED ==="
