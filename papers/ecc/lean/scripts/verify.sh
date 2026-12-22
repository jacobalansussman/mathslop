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
  BlindRecoveryV2/CMStage1Barriers.lean \
  BlindRecoveryV2/ZeroBitQueryLB.lean \
  BlindRecoveryV2/AnalyticProny.lean \
  BlindRecoveryV2/Sqrt2EscapeBarrier.lean \
  BlindRecoveryV2/HexagonRing.lean \
  BlindRecoveryV2/HexagonKernelIdentity.lean \
  BlindRecoveryV2/HexagonFourierLB.lean \
  BlindRecoveryV2/Genus2RMRecovery.lean \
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
#print axioms BlindRecoveryV2.CMStage1Barriers.secp256k1_deep_hole_lb
#print axioms BlindRecoveryV2.CMStage1Barriers.secp256k1_arbitrary_weight_covering_lb
#print axioms BlindRecoveryV2.CMStage1Barriers.gaussian_arbitrary_weight_covering_lb
#print axioms BlindRecoveryV2.CMStage1Barriers.quadOrder_normBall_card_le
#print axioms BlindRecoveryV2.CMStage1Barriers.rank_r_rate_two_invariance
#print axioms BlindRecoveryV2.CMStage1Barriers.secp256k1_beats_gaussian_covering_constant
#print axioms BlindRecoveryV2.ZeroBitQueryLB.adversary_2d_line_query_lb
#print axioms BlindRecoveryV2.ZeroBitQueryLB.adversary_4d_hyperplane_query_lb
#print axioms BlindRecoveryV2.AnalyticProny.prony_unique_annihilator_from_2d_probes
#print axioms BlindRecoveryV2.AnalyticProny.sin_prod4_eq_exp_sum16
#print axioms BlindRecoveryV2.Sqrt2EscapeBarrier.eisenstein_hex_peel_quad_lb
#print axioms BlindRecoveryV2.Sqrt2EscapeBarrier.lebesgue_1d_log_lb
#print axioms BlindRecoveryV2.Sqrt2EscapeBarrier.lebesgue_cm_2d_digits_lb
#print axioms BlindRecoveryV2.Sqrt2EscapeBarrier.sqrt2_vs_two_branching_dichotomy
#print axioms BlindRecoveryV2.HexagonKernelIdentity.hexKernel_mul_identity
#print axioms BlindRecoveryV2.HexagonKernelIdentity.hexKernel_odd_offdiag
#print axioms BlindRecoveryV2.HexagonKernelIdentity.hexKernel_odd_norm_ge
#print axioms BlindRecoveryV2.HexagonFourierLB.lebesgue_eisenstein_hex_log_sq_lb
#print axioms BlindRecoveryV2.HexagonFourierLB.lebesgue_eisenstein_hex_d_digits_lb
#print axioms BlindRecoveryV2.Genus2RMRecovery.spurious_tolerant_pigeonhole_hyperplane
#print axioms BlindRecoveryV2.Genus2RMRecovery.genus2_all6_odd_chars_exact_union
#print axioms BlindRecoveryV2.Genus2RMRecovery.genus2_rm_rank2_secret_O1_recovery
EOF
lake env lean "$TMP_AX"

echo "=== 5. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh BlindRecoveryV2

echo "=== ALL VERIFICATION CHECKS PASSED ==="
