module

public import BlindRecoveryV2.HexagonRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact 6-Vertex Brion Identity & Odd-Frequency Collapse for the 2D Eisenstein Hexagon

Phase 2 of the non-separable 2D Eisenstein hexagon Fourier `L¹` lower bound:
1. **`hexKernel_mul_identity`**: Exact 6-vertex Brion rational identity for `hexKernel r z w`.
2. **`hexKernel_odd_offdiag`**: Whenever `z^{r+1} = -1`, `w^{r+1} = -1`, and `z ≠ w`,
   `hexKernel r z w = -((z + 1) * (w + 1)) / ((z - 1) * (w - 1))`.
3. **`hexKernel_diag_mul_identity`**: Exact diagonal (`z = w`) identity.
4. **`hexKernel_odd_norm_ge`**: Unified lower bound `‖(z+1)/(z-1)‖ * ‖(w+1)/(w-1)‖ ≤ ‖hexKernel r z w‖`
   holding for BOTH off-diagonal (`z ≠ w`) AND diagonal (`z = w`) odd frequencies!
-/

namespace BlindRecoveryV2.HexagonKernelIdentity

open scoped BigOperators
open Complex BlindRecoveryV2.HexagonRing

/-- **Exact 6-Vertex Brion Rational Identity for the 2D Eisenstein Hexagon Kernel:**
Valid for ALL `r : ℕ` and ALL `z, w ∈ ℂˣ`! -/
theorem hexKernel_mul_identity (r : ℕ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z - 1) * (w - 1) * (z - w) * hexKernel r z w =
      (z - 1) * (z ^ (r + 1 : ℤ) * w - z ^ (r + 1 : ℤ) * w ^ (-(r : ℤ)) -
        z ^ (-(r : ℤ)) * w ^ (r + 1 : ℤ) + z ^ (-(r : ℤ)) * w) +
      (w - 1) * (z ^ (r + 1 : ℤ) * w ^ (-(r : ℤ)) - z * w ^ (-(r : ℤ)) -
        z * w ^ (r + 1 : ℤ) + z ^ (-(r : ℤ)) * w ^ (r + 1 : ℤ)) := by
  induction r with
  | zero =>
    unfold hexKernel; rw [eisensteinHex_zero]; simp; ring
  | succ r ih =>
    rw [hexKernel_succ, mul_add, ih]
    simp only [Finset.sum_add_distrib]
    set n := r + 1
    have hn_cast : (r : ℤ) + 1 = (n : ℤ) := by simp [n]
    simp_rw [hn_cast]
    have hE1 : (w - 1) * ∑ k ∈ Finset.range n, z ^ (n : ℤ) * w ^ (-(n : ℤ) + k) =
        z ^ (n : ℤ) - z ^ (n : ℤ) * w ^ (-(n : ℤ)) := by
      have h1 : ∑ k ∈ Finset.range n, z ^ (n : ℤ) * w ^ (-(n : ℤ) + k) =
          z ^ (n : ℤ) * w ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, w ^ (k : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [zpow_add₀ hw]; ring
      rw [h1, show (w - 1) * (z ^ (n : ℤ) * w ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, w ^ (k : ℤ)) =
          z ^ (n : ℤ) * w ^ (-(n : ℤ)) * ((w - 1) * ∑ k ∈ Finset.range n, w ^ (k : ℤ)) by ring,
        geom_zpow_mul w n]
      have hww : w ^ (-(n : ℤ)) * w ^ (n : ℤ) = 1 := by rw [← zpow_add₀ hw, neg_add_cancel, zpow_zero]
      linear_combination z ^ (n : ℤ) * hww
    have hE2 := geom_ratio_mul z w hz hw n
    have hE3 : (z - 1) * ∑ k ∈ Finset.range n, z ^ (-(k : ℤ)) * w ^ (n : ℤ) =
        z * w ^ (n : ℤ) - z ^ (1 - (n : ℤ)) * w ^ (n : ℤ) := by
      have h1 : ∑ k ∈ Finset.range n, z ^ (-(k : ℤ)) * w ^ (n : ℤ) =
          w ^ (n : ℤ) * z ^ (1 - (n : ℤ)) * ∑ k ∈ Finset.range n, z ^ (k : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hexp : -(n - 1 - k : ℕ) = (1 - (n : ℤ)) + (k : ℤ) := by omega
        rw [hexp, zpow_add₀ hz]; ring
      rw [h1, show (z - 1) * (w ^ (n : ℤ) * z ^ (1 - (n : ℤ)) * ∑ k ∈ Finset.range n, z ^ (k : ℤ)) =
          w ^ (n : ℤ) * z ^ (1 - (n : ℤ)) * ((z - 1) * ∑ k ∈ Finset.range n, z ^ (k : ℤ)) by ring,
        geom_zpow_mul z n]
      have hzz : z ^ (1 - (n : ℤ)) * z ^ (n : ℤ) = z := by rw [← zpow_add₀ hz]; simp
      linear_combination w ^ (n : ℤ) * hzz
    have hE4 : (w - 1) * ∑ k ∈ Finset.range n, z ^ (-(n : ℤ)) * w ^ ((n : ℤ) - k) =
        z ^ (-(n : ℤ)) * w ^ ((n : ℤ) + 1) - z ^ (-(n : ℤ)) * w := by
      have h1 : ∑ k ∈ Finset.range n, z ^ (-(n : ℤ)) * w ^ ((n : ℤ) - k) =
          z ^ (-(n : ℤ)) * w * ∑ k ∈ Finset.range n, w ^ (k : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hexp : (n : ℤ) - ((n - 1 - k : ℕ) : ℤ) = 1 + (k : ℤ) := by omega
        rw [hexp, zpow_add₀ hw, zpow_one]; ring
      rw [h1, show (w - 1) * (z ^ (-(n : ℤ)) * w * ∑ k ∈ Finset.range n, w ^ (k : ℤ)) =
          z ^ (-(n : ℤ)) * w * ((w - 1) * ∑ k ∈ Finset.range n, w ^ (k : ℤ)) by ring,
        geom_zpow_mul w n]
      have hww : w * w ^ (n : ℤ) = w ^ ((n : ℤ) + 1) := by rw [zpow_add₀ hw, zpow_one]; ring
      linear_combination z ^ (-(n : ℤ)) * hww
    have hE5 := geom_inv_ratio_mul z w hz hw n
    have hE6 : (z - 1) * ∑ k ∈ Finset.range n, z ^ (k : ℤ) * w ^ (-(n : ℤ)) =
        z ^ (n : ℤ) * w ^ (-(n : ℤ)) - w ^ (-(n : ℤ)) := by
      have h1 : ∑ k ∈ Finset.range n, z ^ (k : ℤ) * w ^ (-(n : ℤ)) =
          w ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, z ^ (k : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, show (z - 1) * (w ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, z ^ (k : ℤ)) =
          w ^ (-(n : ℤ)) * ((z - 1) * ∑ k ∈ Finset.range n, z ^ (k : ℤ)) by ring,
        geom_zpow_mul z n]; ring
    have hzr : z ^ (1 - (n : ℤ)) = z ^ (-(r : ℤ)) := by congr 1; simp [n]
    have hwr : w ^ (1 - (n : ℤ)) = w ^ (-(r : ℤ)) := by congr 1; simp [n]
    rw [hzr] at hE3; rw [hwr] at hE5
    have hzn1 : z ^ ((n : ℤ) + 1) = z * z ^ (n : ℤ) := by rw [zpow_add_one₀ hz]; ring
    have hwn1 : w ^ ((n : ℤ) + 1) = w * w ^ (n : ℤ) := by rw [zpow_add_one₀ hw]; ring
    have hzrm : z ^ (-(r : ℤ)) = z * z ^ (-(n : ℤ)) := by
      rw [← zpow_one_add₀ hz]; congr 1; simp [n]
    have hwrm : w ^ (-(r : ℤ)) = w * w ^ (-(n : ℤ)) := by
      rw [← zpow_one_add₀ hw]; congr 1; simp [n]
    simp only [hzn1, hwn1, hzrm, hwrm] at hE2 hE3 hE4 hE5 ⊢
    linear_combination (z - 1) * (z - w) * hE1 + (z - 1) * (w - 1) * hE2 +
      (w - 1) * (z - w) * hE3 + (z - 1) * (z - w) * hE4 +
      (z - 1) * (w - 1) * hE5 + (w - 1) * (z - w) * hE6

/-- **Exact Off-Diagonal Collapse of the 2D Eisenstein Hexagon Kernel:**
For EVERY `z, w ∈ ℂ` with `z^{r+1} = -1`, `w^{r+1} = -1`, `z ≠ 1`, `w ≠ 1`, `z ≠ w`,
`hexKernel r z w = -((z + 1) * (w + 1)) / ((z - 1) * (w - 1))`. -/
theorem hexKernel_odd_offdiag {r : ℕ} {z w : ℂ}
    (hz : z ^ (r + 1 : ℕ) = -1) (hw : w ^ (r + 1 : ℕ) = -1)
    (hz1 : z ≠ 1) (hw1 : w ≠ 1) (hzw : z ≠ w) :
    hexKernel r z w = -((z + 1) * (w + 1)) / ((z - 1) * (w - 1)) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_pow (Nat.succ_ne_zero r)] at hz; norm_num at hz
  have hw0 : w ≠ 0 := by intro h; rw [h, zero_pow (Nat.succ_ne_zero r)] at hw; norm_num at hw
  have hzp : z ^ (r + 1 : ℤ) = -1 := by exact_mod_cast hz
  have hwp : w ^ (r + 1 : ℤ) = -1 := by exact_mod_cast hw
  have hzm : z ^ (-(r : ℤ)) = -z := by
    have h : z ^ (-(r : ℤ)) * z ^ (r + 1 : ℤ) = z := by rw [← zpow_add₀ hz0]; simp
    rw [hzp] at h; linear_combination -h
  have hwm : w ^ (-(r : ℤ)) = -w := by
    have h : w ^ (-(r : ℤ)) * w ^ (r + 1 : ℤ) = w := by rw [← zpow_add₀ hw0]; simp
    rw [hwp] at h; linear_combination -h
  have hid := hexKernel_mul_identity r hz0 hw0
  rw [hzp, hwp, hzm, hwm] at hid
  have hden1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hden2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hden3 : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hmul : (z - 1) * (w - 1) * (z - w) * hexKernel r z w =
      (z - w) * (-((z + 1) * (w + 1))) := by linear_combination hid
  field_simp [hden1, hden2]
  exact mul_left_cancel₀ hden3 (by linear_combination hmul)

/-- **Exact Diagonal Identity (`z = w`) for the 2D Eisenstein Hexagon Kernel.** -/
theorem hexKernel_diag_mul_identity (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z - 1) ^ 2 * hexKernel r z z =
      (r : ℂ) * (z - 1) * (z ^ (r + 1 : ℤ) - z ^ (-(r : ℤ))) +
        z ^ (-(r : ℤ)) * (z ^ (r + 1 : ℤ) - 1) ^ 2 := by
  induction r with
  | zero => unfold hexKernel; rw [eisensteinHex_zero]; simp
  | succ r ih =>
    rw [hexKernel_succ, mul_add, ih]
    simp only [Finset.sum_add_distrib]
    set n := r + 1
    have hn_cast : (r : ℤ) + 1 = (n : ℤ) := by simp [n]
    simp_rw [hn_cast]
    have h1 : ∑ k ∈ Finset.range n, z ^ (n : ℤ) * z ^ (-(n : ℤ) + k) =
        ∑ k ∈ Finset.range n, z ^ (k : ℤ) :=
      Finset.sum_congr rfl fun k _ => by rw [← zpow_add₀ hz]; congr 1; ring
    have h2 : ∑ k ∈ Finset.range n, z ^ ((n : ℤ) - k) * z ^ (k : ℤ) = (n : ℂ) * z ^ (n : ℤ) := by
      rw [Finset.sum_congr rfl fun k _ => by rw [← zpow_add₀ hz, sub_add_cancel]]
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ k ∈ Finset.range n, z ^ (-(k : ℤ)) * z ^ (n : ℤ) =
        z ^ (1 - (n : ℤ)) * z ^ (n : ℤ) * ∑ k ∈ Finset.range n, z ^ (k : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hexp : -(n - 1 - k : ℕ) = (1 - (n : ℤ)) + (k : ℤ) := by omega
      rw [hexp, zpow_add₀ hz]; ring
    have h4 : ∑ k ∈ Finset.range n, z ^ (-(n : ℤ)) * z ^ ((n : ℤ) - k) =
        z ^ (-(n : ℤ)) * z * ∑ k ∈ Finset.range n, z ^ (k : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hexp : (n : ℤ) - ((n - 1 - k : ℕ) : ℤ) = 1 + (k : ℤ) := by omega
      rw [hexp, zpow_add₀ hz, zpow_one]; ring
    have h5 : ∑ k ∈ Finset.range n, z ^ (-(n : ℤ) + k) * z ^ (-(k : ℤ)) =
        (n : ℂ) * z ^ (-(n : ℤ)) := by
      rw [Finset.sum_congr rfl fun k _ => by rw [← zpow_add₀ hz, add_neg_cancel_right]]
      simp [Finset.sum_const, nsmul_eq_mul]
    have h6 : ∑ k ∈ Finset.range n, z ^ (k : ℤ) * z ^ (-(n : ℤ)) =
        z ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, z ^ (k : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, h3, h4, h5, h6]
    have hg := geom_zpow_mul z n
    have hz1n : z ^ (1 - (n : ℤ)) * z ^ (n : ℤ) = z := by rw [← zpow_add₀ hz]; simp
    have hzn_1 : z ^ (-(r : ℤ)) = z * z ^ (-(n : ℤ)) := by
      rw [← zpow_one_add₀ hz]; congr 1; simp [n]
    have hzn_p1 : z ^ ((n : ℤ) + 1) = z * z ^ (n : ℤ) := by
      rw [zpow_add_one₀ hz]; ring
    have hzn_n : z ^ (-(n : ℤ)) * z ^ (n : ℤ) = 1 := by rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
    have hnr : ((r + 1 : ℕ) : ℂ) = (r : ℂ) + 1 := by push_cast; ring
    rw [hz1n, hzn_p1, hzn_1, hnr]
    linear_combination (z - 1) * (1 + z + z * z ^ (-(n : ℤ)) + z ^ (-(n : ℤ))) * hg +
      ((z ^ 2 - 1) - z * (z - 1) * z ^ (n : ℤ)) * hzn_n

/-- **Unified Odd-Frequency Lower Bound on the 2D Eisenstein Hexagon (`off-diag` AND `diag`!):**
For ALL `z, w ∈ ℂ` on the unit circle with `z^{r+1} = -1`, `w^{r+1} = -1`, `z ≠ 1`, `w ≠ 1`,
`‖(z + 1) / (z - 1)‖ * ‖(w + 1) / (w - 1)‖ ≤ ‖hexKernel r z w‖`. -/
theorem hexKernel_odd_norm_ge {r : ℕ} {z w : ℂ}
    (hzn : ‖z‖ = 1) (hz : z ^ (r + 1 : ℕ) = -1) (hw : w ^ (r + 1 : ℕ) = -1)
    (hz1 : z ≠ 1) (hw1 : w ≠ 1) :
    ‖(z + 1) / (z - 1)‖ * ‖(w + 1) / (w - 1)‖ ≤ ‖hexKernel r z w‖ := by
  by_cases hzw : z = w
  · subst hzw
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; norm_num at hzn
    have hzp : z ^ (r + 1 : ℤ) = -1 := by exact_mod_cast hz
    have hzm : z ^ (-(r : ℤ)) = -z := by
      have h : z ^ (-(r : ℤ)) * z ^ (r + 1 : ℤ) = z := by rw [← zpow_add₀ hz0]; simp
      rw [hzp] at h; linear_combination -h
    have hid := hexKernel_diag_mul_identity r hz0
    rw [hzp, hzm] at hid
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hexact : hexKernel r z z = (r : ℂ) + ((4 / ‖z - 1‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ z = z⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hzn]; simp
      have hnsq : ((‖z - 1‖ ^ 2 : ℝ) : ℂ) = -z⁻¹ * (z - 1) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, hconj]
        field_simp [hz0]; ring
      have h1 : (z - 1) ^ 2 * hexKernel r z z = (z - 1) ^ 2 * (r : ℂ) - 4 * z := by
        linear_combination hid
      apply mul_left_cancel₀ (pow_ne_zero 2 hsub)
      rw [h1, mul_add, Complex.ofReal_div, Complex.ofReal_ofNat, hnsq]
      field_simp [hz0, hsub]; ring
    rw [hexact, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hz2 : ‖z + 1‖ ≤ 2 := (norm_add_le z 1).trans (by rw [hzn, norm_one]; norm_num)
    rw [norm_div, ← sq, div_pow]
    have hsq : ‖z + 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z + 1)]
    have hle : ‖z + 1‖ ^ 2 / ‖z - 1‖ ^ 2 ≤ 4 / ‖z - 1‖ ^ 2 :=
      div_le_div_of_nonneg_right hsq (sq_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · rw [hexKernel_odd_offdiag hz hw hz1 hw1 hzw, norm_div, norm_div, norm_div, norm_neg,
      norm_mul, norm_mul, div_mul_div_comm]

end BlindRecoveryV2.HexagonKernelIdentity

end