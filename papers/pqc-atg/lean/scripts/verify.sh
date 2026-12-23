#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build PQCATG

echo "=== 2. Zero-cheat token scan ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' PQCATG.lean PQCATG/; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in \
  PQCATG/BlindKummerIsogeny.lean \
  PQCATG/QuaternionCoveringBarriers.lean \
  PQCATG/UOVCrossCutAttack.lean \
  PQCATG/SemaevSymmetrization.lean \
  PQCATG/ExteriorOperators.lean \
  PQCATG/ExteriorCartanSyzygies.lean \
  PQCATG/OilPluckerSoundness.lean \
  PQCATG/DividedPowerWedge.lean \
  PQCATG/KummerSymplecticDefense.lean \
  PQCATG/QRUOVCompanionSplit.lean \
  PQCATG/MEDSAlteqFiltration.lean \
  PQCATG/EndBitLeakageDuality.lean \
  PQCATG/DualCutWidthDuality.lean \
  PQCATG/LinearScheduleCompression.lean \
  PQCATG/MomentLeakageAmbiguity.lean \
  PQCATG/EllipticCurveStorageBarrier.lean \
  PQCATG/UnionKummerAttack.lean \
  PQCATG/EllipticCurvePhaseDiagram.lean \
  PQCATG/OptimalRepMetatheory.lean \
  PQCATG/SQIsignSp4Masking.lean \
  PQCATG/Secp256k1GLVMask.lean \
  PQCATG/ECCKummerAndGroupLaw.lean \
  PQCATG/SemaevCompatibilityBarrier.lean \
  PQCATG/HigherDimThetaMasking.lean \
  PQCATG/NoisyDLSCACollapse.lean \
  PQCATG/MomentAttackBypass.lean \
  PQCATG/ECDSALatticeNeuralSCA.lean \
  PQCATG/NoSyntheticSideChannel.lean \
  PQCATG/GeometricSQBarrier.lean \
  PQCATG/RelationalBranchLearning.lean \
  PQCATG/LocalIslandObstruction.lean \
  PQCATG/CollinearityWagnerBarrier.lean \
  PQCATG/SoftIslandBSGBarrier.lean \
  PQCATG/RelationalIslandAndLift.lean \
  PQCATG/ZKHashRelationalAudit.lean \
  PQCATG/PostTVLAAndHNPSieve.lean \
  PQCATG/SymbolicSearchAndProofPairing.lean \
  PQCATG/CFTVLACertification.lean \
  PQCATG/SQIsignHD4DMasking.lean \
  PQCATG/LyapunovBranchMetatheory.lean \
  PQCATG/MPCitHTranscriptSchedules.lean \
  PQCATG/P25WindowAndTwists.lean \
  PQCATG.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. #print axioms audit ==="
TMP_AX="$(mktemp /tmp/check_axioms_pqcatg_XXXXXX.lean)"
trap 'rm -f "$TMP_AX"' EXIT
cat << 'EOF' > "$TMP_AX"
import PQCATG
#print axioms PQCATG.BlindKummerIsogeny.kummer_blind_v4_sign_scale_invariant
#print axioms PQCATG.BlindKummerIsogeny.kummer_hadamard_duality_exact
#print axioms PQCATG.BlindKummerIsogeny.blind_kummer_recovers_dual_theta_null_sq
#print axioms PQCATG.BlindKummerIsogeny.gaudry_kummer_E_dual_identity
#print axioms PQCATG.QuaternionCoveringBarriers.lipschitz_deep_hole_lb
#print axioms PQCATG.QuaternionCoveringBarriers.lipschitz_arbitrary_weight_covering_lb
#print axioms PQCATG.QuaternionCoveringBarriers.hurwitz_deep_hole_lb
#print axioms PQCATG.QuaternionCoveringBarriers.hurwitz_arbitrary_weight_covering_lb
#print axioms PQCATG.QuaternionCoveringBarriers.hurwitz_beats_lipschitz_covering_constant
#print axioms PQCATG.UOVCrossCutAttack.uov_crossCut_gl_equivariant
#print axioms PQCATG.UOVCrossCutAttack.uov_every_form_singular_when_o_gt_v
#print axioms PQCATG.UOVCrossCutAttack.uov_crossCut_oil_tensor_kernel_lb
#print axioms PQCATG.SemaevSymmetrization.semaev_f3_char2_sym_factor
#print axioms PQCATG.SemaevSymmetrization.semaev_f3_char2_frob_comm
#print axioms PQCATG.SemaevSymmetrization.semaev_f3_char2_zero_iff_frob
#print axioms PQCATG.ExteriorOperators.interior_anticommute
#print axioms PQCATG.ExteriorOperators.interior_self_zero
#print axioms PQCATG.ExteriorOperators.cartan_magic_identity
#print axioms PQCATG.OilPluckerSoundness.koszul_wedge_square_zero
#print axioms PQCATG.ExteriorCartanSyzygies.alt2_wedge_commutator
#print axioms PQCATG.ExteriorCartanSyzygies.odd_char_quad_in_polar_inc_span
#print axioms PQCATG.ExteriorCartanSyzygies.char2_cartan_exact_syzygy
#print axioms PQCATG.ExteriorCartanSyzygies.char2_polar_incidence_collapse
#print axioms PQCATG.ExteriorCartanSyzygies.char2_inc_implies_polar_on_W0
#print axioms PQCATG.ExteriorCartanSyzygies.char2_inc_second_filtration
#print axioms PQCATG.OilPluckerSoundness.plucker_wedge_zero_of_mem_span
#print axioms PQCATG.OilPluckerSoundness.plucker_interior_zero_of_ortho
#print axioms PQCATG.OilPluckerSoundness.plucker_alt2_zero_of_isotropic
#print axioms PQCATG.OilPluckerSoundness.oil_plucker_vanishing_all_four
#print axioms PQCATG.DividedPowerWedge.char2_alt2_sq_eq_zero
#print axioms PQCATG.DividedPowerWedge.darboux_sum_sq_eq_zero
#print axioms PQCATG.DividedPowerWedge.darboux_elemSym2_recursion
#print axioms PQCATG.DividedPowerWedge.char2_pf4_gram_zero
#print axioms PQCATG.KummerSymplecticDefense.hadamard4_involution_scale
#print axioms PQCATG.KummerSymplecticDefense.hadamard4_kummer_frame_covariance
#print axioms PQCATG.KummerSymplecticDefense.hadamard4_consts_involution
#print axioms PQCATG.KummerSymplecticDefense.per_call_symplectic_breaks_fixed_quartic
#print axioms PQCATG.QRUOVCompanionSplit.qruov_form_companion_intertwiner
#print axioms PQCATG.QRUOVCompanionSplit.qruov_crossCut_companion_intertwiner
#print axioms PQCATG.QRUOVCompanionSplit.qruov_trace_symmetrizer_intertwines
#print axioms PQCATG.QRUOVCompanionSplit.snova_odd_prime_quad_redundancy
#print axioms PQCATG.MEDSAlteqFiltration.meds_equiv_img_eq
#print axioms PQCATG.MEDSAlteqFiltration.meds_equiv_img_finrank
#print axioms PQCATG.MEDSAlteqFiltration.meds_shrunk_kernel_contained
#print axioms PQCATG.MEDSAlteqFiltration.meds_strict_intertwiner_conjugate
#print axioms PQCATG.MEDSAlteqFiltration.alteq_self_kernel
#print axioms PQCATG.MEDSAlteqFiltration.alteq_centroid_conjugate
#print axioms PQCATG.EndBitLeakageDuality.disjoint_support_normSq_sum
#print axioms PQCATG.EndBitLeakageDuality.endbit_overlapping_branch_corr_bound
#print axioms PQCATG.EndBitLeakageDuality.endbit_lemma1_grouped_corr_bound
#print axioms PQCATG.EndBitLeakageDuality.flat_spectrum_branch_cost_lb
#print axioms PQCATG.EndBitLeakageDuality.adaptive_parity_probing_corr_bound
#print axioms PQCATG.EndBitLeakageDuality.parity_mask_indicator_product_expand
#print axioms PQCATG.DualCutWidthDuality.dual_cut_width_symm
#print axioms PQCATG.DualCutWidthDuality.dual_cut_width_grassmann
#print axioms PQCATG.DualCutWidthDuality.dual_span_submodular
#print axioms PQCATG.DualCutWidthDuality.dual_cut_width_submodular
#print axioms PQCATG.DualCutWidthDuality.fourier_unique_solution_exact
#print axioms PQCATG.DualCutWidthDuality.weighted_centroid_lower_certificate
#print axioms PQCATG.LinearScheduleCompression.schedule_disjoint_interval_lb
#print axioms PQCATG.LinearScheduleCompression.dp_schedule_mono
#print axioms PQCATG.LinearScheduleCompression.dp_schedule_meets_demands
#print axioms PQCATG.LinearScheduleCompression.dp_schedule_total_eq
#print axioms PQCATG.LinearScheduleCompression.pgroup_coset_index_tower
#print axioms PQCATG.MomentLeakageAmbiguity.supplementary_storage_pigeonhole_lb
#print axioms PQCATG.MomentLeakageAmbiguity.fiber_card_composition_le
#print axioms PQCATG.MomentLeakageAmbiguity.fiber_card_prod_eq
#print axioms PQCATG.MomentLeakageAmbiguity.moment3_blindness_top2_separation
#print axioms PQCATG.MomentLeakageAmbiguity.moment3_blindness_min_entropy_separation
#print axioms PQCATG.EllipticCurveStorageBarrier.ec_translate_elim_identity
#print axioms PQCATG.EllipticCurveStorageBarrier.ec_translate_quartic_poly_root
#print axioms PQCATG.EllipticCurveStorageBarrier.ec_translate_overlap_le_four_v_ne_zero
#print axioms PQCATG.EllipticCurveStorageBarrier.ec_translate_overlap_le_four_v_eq_zero
#print axioms PQCATG.EllipticCurveStorageBarrier.threshold_pair_direction_bound
#print axioms PQCATG.EllipticCurveStorageBarrier.threshold_t_team_direction_bound
#print axioms PQCATG.UnionKummerAttack.union_kummer_product_vanishes
#print axioms PQCATG.UnionKummerAttack.union_kummer_2frame_v4_scale_invariant
#print axioms PQCATG.UnionKummerAttack.union_kummer_2frame_sign_blind_invariant
#print axioms PQCATG.UnionKummerAttack.union_kummer_2frame_hadamard_break
#print axioms PQCATG.UnionKummerAttack.kframe_monomial_count_threshold
#print axioms PQCATG.EllipticCurvePhaseDiagram.ec_3job_feasible_conflict_regime
#print axioms PQCATG.EllipticCurvePhaseDiagram.ec_3job_feasible_repaired_regime
#print axioms PQCATG.EllipticCurvePhaseDiagram.ec_phase_rate_matches_envelope
#print axioms PQCATG.EllipticCurvePhaseDiagram.ec_compatibility_cost_sharp_transition
#print axioms PQCATG.EllipticCurvePhaseDiagram.ec_bidirectional_uncertainty_le_two_thirds
#print axioms PQCATG.OptimalRepMetatheory.union_variety_annihilates_all_frames
#print axioms PQCATG.OptimalRepMetatheory.sym_monomial_dim_strict_mono
#print axioms PQCATG.OptimalRepMetatheory.universal_orbit_repair_thresholds
#print axioms PQCATG.OptimalRepMetatheory.curve_pool_3gen_union_vanishes
#print axioms PQCATG.OptimalRepMetatheory.bidirectional_critical_threshold
#print axioms PQCATG.OptimalRepMetatheory.bidirectional_sandwich_uncertainty
#print axioms PQCATG.SQIsignSp4Masking.diag_sp4_kummer_action_sign_flips
#print axioms PQCATG.SQIsignSp4Masking.diag_sp4_8frame_molien_symmetry
#print axioms PQCATG.SQIsignSp4Masking.diag_sp4_8frame_union_vanishes
#print axioms PQCATG.SQIsignSp4Masking.universal_p3_kummer_syzygy_S4
#print axioms PQCATG.SQIsignSp4Masking.diag_sp4_double_collapse_69_lt_128
#print axioms PQCATG.SQIsignSp4Masking.hadamard_partial_involution_and_6frame_safe
#print axioms PQCATG.Secp256k1GLVMask.jacobian_weierstrass_scale_invariant
#print axioms PQCATG.Secp256k1GLVMask.secp256k1_glv_c3_invariant
#print axioms PQCATG.Secp256k1GLVMask.secp256k1_kcurve_m2_union_vanishes
#print axioms PQCATG.Secp256k1GLVMask.secp256k1_cyclic_cd_one_point_collapse
#print axioms PQCATG.Secp256k1GLVMask.p256_cyclic_molien_collapse_thresholds
#print axioms PQCATG.ECCKummerAndGroupLaw.weierstrass_vieta_collinearity_exact
#print axioms PQCATG.ECCKummerAndGroupLaw.kummer_biquadratic_sum_identity
#print axioms PQCATG.ECCKummerAndGroupLaw.kummer_biquadratic_prod_identity
#print axioms PQCATG.ECCKummerAndGroupLaw.x_only_addition_fiber_ambiguity_iff
#print axioms PQCATG.SemaevCompatibilityBarrier.semaev_f3_symmetric_form
#print axioms PQCATG.SemaevCompatibilityBarrier.semaev_f3_exact_weierstrass_factorization
#print axioms PQCATG.SemaevCompatibilityBarrier.semaev_f3_fiber_card_le_two
#print axioms PQCATG.SemaevCompatibilityBarrier.semaev_macaulay_degree_explosion
#print axioms PQCATG.HigherDimThetaMasking.diag_sp2g_card_identity
#print axioms PQCATG.HigherDimThetaMasking.diag_sp2g_offdiag_kills_on_squares
#print axioms PQCATG.HigherDimThetaMasking.diag_sp2g_collapse_table_g1_to_g4
#print axioms PQCATG.HigherDimThetaMasking.partial_hadamard_dim_g_involution
#print axioms PQCATG.HigherDimThetaMasking.partial_hadamard_dim_g_linear
#print axioms PQCATG.NoisyDLSCACollapse.boolean_3share_1st_2nd_order_tvla_zero
#print axioms PQCATG.NoisyDLSCACollapse.boolean_3share_single_rail_factorial_leakage
#print axioms PQCATG.NoisyDLSCACollapse.d_share_noisy_product_variance_exact
#print axioms PQCATG.NoisyDLSCACollapse.noisy_product_snr_strict_antitone
#print axioms PQCATG.NoisyDLSCACollapse.d_share_single_rail_multinomial_coeff
#print axioms PQCATG.MomentAttackBypass.tvla5_bypass_exact_moments_match
#print axioms PQCATG.MomentAttackBypass.tvla5_bypass_disjoint_supports_tv_one
#print axioms PQCATG.MomentAttackBypass.tvla5_bypass_relu_piecewise_perfect
#print axioms PQCATG.MomentAttackBypass.additive_noise_preserves_matched_moments
#print axioms PQCATG.MomentAttackBypass.tvla5_bypass_survives_arbitrary_noise
#print axioms PQCATG.ECDSALatticeNeuralSCA.ecdsa_hnp_linear_relation
#print axioms PQCATG.ECDSALatticeNeuralSCA.hnp_target_short_vector_in_lattice
#print axioms PQCATG.ECDSALatticeNeuralSCA.hnp_short_vector_norm_bound
#print axioms PQCATG.ECDSALatticeNeuralSCA.attention_filtering_clean_batch_bound
#print axioms PQCATG.ECDSALatticeNeuralSCA.hnp_secp256k1_leakage_thresholds
#print axioms PQCATG.NoSyntheticSideChannel.poly_bit_synthetic_sidechannel_degree_lb
#print axioms PQCATG.NoSyntheticSideChannel.bivariate_ec_bit_sidechannel_degree_lb
#print axioms PQCATG.NoSyntheticSideChannel.poly_ell_bit_sidechannel_degree_lb
#print axioms PQCATG.NoSyntheticSideChannel.mov_pairing_embedding_degree_lb
#print axioms PQCATG.NoSyntheticSideChannel.spectral_flatness_sparse_energy_lb
#print axioms PQCATG.NoSyntheticSideChannel.no_synthetic_sidechannel_secp256k1_summary
#print axioms PQCATG.GeometricSQBarrier.involution_even_embedding_zero_odd_corr
#print axioms PQCATG.GeometricSQBarrier.sq_flat_gradient_batch_lb
#print axioms PQCATG.GeometricSQBarrier.homomorphism_embedding_positive_corr
#print axioms PQCATG.GeometricSQBarrier.bridge19_three_scale_primes_verified
#print axioms PQCATG.RelationalBranchLearning.pigeonhole_subset_sum_collision_in_fails
#print axioms PQCATG.RelationalBranchLearning.secp256k1_257_fails_pigeonhole_bound
#print axioms PQCATG.RelationalBranchLearning.buchberger_spoly_leading_cancel
#print axioms PQCATG.RelationalBranchLearning.lattice_sieve_angle_norm_drop_iff
#print axioms PQCATG.RelationalBranchLearning.lattice_sieve_equal_norm_cosine_half
#print axioms PQCATG.LocalIslandObstruction.global_approx_hom_real_zero_on_finite_group
#print axioms PQCATG.LocalIslandObstruction.fp_mul_small_core_no_wrap
#print axioms PQCATG.LocalIslandObstruction.interval_island_closed_pair_count
#print axioms PQCATG.LocalIslandObstruction.ec_doubling_rational_numerator_identity
#print axioms PQCATG.LocalIslandObstruction.bridge21_island_enrichment_thresholds
#print axioms PQCATG.CollinearityWagnerBarrier.semaev_f3_rank3_veronese_dot
#print axioms PQCATG.CollinearityWagnerBarrier.ec_collinear_triple_linear_key_recovery
#print axioms PQCATG.CollinearityWagnerBarrier.wagner_zn_centered_window_closure
#print axioms PQCATG.CollinearityWagnerBarrier.three_way_batch_sub_sqrt_threshold
#print axioms PQCATG.CollinearityWagnerBarrier.three_way_naive_pair_cost_exceeds_sqrt
#print axioms PQCATG.SoftIslandBSGBarrier.projective_lift_exponent_collision
#print axioms PQCATG.SoftIslandBSGBarrier.projective_weierstrass_add_matches_affine
#print axioms PQCATG.SoftIslandBSGBarrier.shifted_island_zero_direct_closure_and_spillover
#print axioms PQCATG.SoftIslandBSGBarrier.additive_energy_cauchy_schwarz_lb
#print axioms PQCATG.SoftIslandBSGBarrier.soft_island_convolution_bounds
#print axioms PQCATG.RelationalIslandAndLift.two_point_small_slope_wrap_free_exact
#print axioms PQCATG.RelationalIslandAndLift.dual_intercept_collinearity_iff
#print axioms PQCATG.RelationalIslandAndLift.small_slope_dual_hash_sqrt_lb
#print axioms PQCATG.RelationalIslandAndLift.glv_cm_cube_root_x_orbit
#print axioms PQCATG.RelationalIslandAndLift.simultaneous_xedni_mod_p_rigidity
#print axioms PQCATG.ZKHashRelationalAudit.poseidon_partial_round_linear_subspace_invariant
#print axioms PQCATG.ZKHashRelationalAudit.poseidon_two_partial_rounds_deg_collapse
#print axioms PQCATG.ZKHashRelationalAudit.poseidon_sbox_cubic_differential_quad
#print axioms PQCATG.ZKHashRelationalAudit.mimc_r_round_degree_bound
#print axioms PQCATG.ZKHashRelationalAudit.zk_poseidon_round_security_thresholds
#print axioms PQCATG.PostTVLAAndHNPSieve.whitened_inner_product_scale_invariant
#print axioms PQCATG.PostTVLAAndHNPSieve.bivariate_xor_checkerboard_marginals_tvla_zero
#print axioms PQCATG.PostTVLAAndHNPSieve.calibrated_relu_multi_trace_logodds_monotone
#print axioms PQCATG.PostTVLAAndHNPSieve.hnp_whitened_target_norm_bound
#print axioms PQCATG.PostTVLAAndHNPSieve.bridge26_post_tvla_audit_summary
#print axioms PQCATG.SymbolicSearchAndProofPairing.resolution_pivot_elimination_sound
#print axioms PQCATG.SymbolicSearchAndProofPairing.resolution_width_strict_drop_of_overlap
#print axioms PQCATG.SymbolicSearchAndProofPairing.unit_contradiction_derives_false
#print axioms PQCATG.SymbolicSearchAndProofPairing.evolutionary_elitism_monotone
#print axioms PQCATG.SymbolicSearchAndProofPairing.symbolic_grammar_search_space_bound
#print axioms PQCATG.CFTVLACertification.bayes_optimal_accuracy_le_half_plus_half_tv
#print axioms PQCATG.CFTVLACertification.cf_tvla_comb_pi_exact_separation
#print axioms PQCATG.CFTVLACertification.cf_tvla_2d_xor_exact_separation
#print axioms PQCATG.CFTVLACertification.gaussian_cf_damping_preserves_tv_ordering
#print axioms PQCATG.CFTVLACertification.plancherel_l1_le_sqrt_n_l2
#print axioms PQCATG.SQIsignHD4DMasking.sp8_diag_order_1024_collapses_to_16
#print axioms PQCATG.SQIsignHD4DMasking.partial_hadamard_4d_involutions
#print axioms PQCATG.SQIsignHD4DMasking.partial_hadamard_4d_commute_and_h16
#print axioms PQCATG.SQIsignHD4DMasking.sqisignhd_4d_kframe_union_thresholds
#print axioms PQCATG.SQIsignHD4DMasking.sqisignhd_4d_zero_mult_overhead_bound
#print axioms PQCATG.LyapunovBranchMetatheory.lyapunov_strict_descent_terminates_in_phi0
#print axioms PQCATG.LyapunovBranchMetatheory.decoy_immune_relational_speedup_lb
#print axioms PQCATG.LyapunovBranchMetatheory.anemoi_flystel_implicit_cubic_identity
#print axioms PQCATG.LyapunovBranchMetatheory.poseidon2_internal_diag_linear_subspace
#print axioms PQCATG.LyapunovBranchMetatheory.griffin_horst_quadratic_lane_degree
#print axioms PQCATG.MPCitHTranscriptSchedules.mpcit_store_all_ge_dp_optimal
#print axioms PQCATG.MPCitHTranscriptSchedules.mpcit_vole_linear_check_preserved
#print axioms PQCATG.MPCitHTranscriptSchedules.mpcit_seed_tree_depth_leaf_count
#print axioms PQCATG.MPCitHTranscriptSchedules.mpcit_ram_savings_exact_witness
#print axioms PQCATG.MPCitHTranscriptSchedules.mpcit_bidirectional_sram_phase_gap
#print axioms PQCATG.P25WindowAndTwists.p25_ysort_no_y_wrap_and_closed_x
#print axioms PQCATG.P25WindowAndTwists.p25_full_index_calculus_forces_p23
#print axioms PQCATG.P25WindowAndTwists.secp256k1_mu6_quotient_linearizes_curve
#print axioms PQCATG.P25WindowAndTwists.secp256k1_twist_D2_rational_point_and_iso
#print axioms PQCATG.P25WindowAndTwists.parabola_wrap_free_forces_z_factorization
EOF
lake env lean "$TMP_AX"

echo "=== 5. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh PQCATG

echo "=== ALL VERIFICATION CHECKS PASSED ==="
