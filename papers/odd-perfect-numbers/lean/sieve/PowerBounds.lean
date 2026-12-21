import PaperConstants
import NewNumerics

namespace OPNTable
set_option maxRecDepth 4096

/-- Integer bracketing gives a certified real enclosure for the negative
fractional powers used by the numerical script. -/
theorem inverse_power_bracket {x y : ℕ} (hx : 0 < x)
    (hlo : y^200*x^199 ≤ NewBounds.D^200*NewBounds.U^199)
    (hhi : NewBounds.D^200*NewBounds.U^199 < (y+1)^200*x^199) :
    (y:ℝ)/NewBounds.D ≤ ((x:ℝ)/NewBounds.U)^(-(199/200):ℝ) ∧
      ((x:ℝ)/NewBounds.U)^(-(199/200):ℝ) < ((y:ℝ)+1)/NewBounds.D := by
  have hD : (0:ℝ) < NewBounds.D := by norm_num [NewBounds.D]
  have hU : (0:ℝ) < NewBounds.U := by norm_num [NewBounds.U]
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hX : (0:ℝ) < (x:ℝ)/NewBounds.U := div_pos hx' hU
  have hZ := Real.rpow_pos_of_pos hX (-(199/200):ℝ)
  have hpow : (((x:ℝ)/NewBounds.U)^(-(199/200):ℝ))^200 =
      (NewBounds.U:ℝ)^199/(x:ℝ)^199 := by
    rw [← Real.rpow_natCast _ 200, ← Real.rpow_mul hX.le]
    norm_num [Real.rpow_neg_natCast, zpow_neg, div_pow, div_inv_eq_mul]
  constructor
  · apply (pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) hD.le) hZ.le
        (by decide : (200:ℕ) ≠ 0)).mp
    rw [hpow, div_pow]
    apply (div_le_div_iff₀ (pow_pos hD _) (pow_pos hx' _)).mpr
    rw [mul_comm ((NewBounds.U:ℝ)^199)]
    exact_mod_cast hlo
  · apply (pow_lt_pow_iff_left₀ hZ.le (by positivity)
        (by decide : (200:ℕ) ≠ 0)).mp
    rw [hpow, div_pow]
    apply (div_lt_div_iff₀ (pow_pos hx' _) (pow_pos hD _)).mpr
    rw [mul_comm ((NewBounds.U:ℝ)^199)]
    have hcast : ((NewBounds.D^200*NewBounds.U^199:ℕ):ℝ) <
        (((y+1)^200*x^199:ℕ):ℝ) := by exact_mod_cast hhi
    push_cast at hcast
    exact hcast

#print axioms inverse_power_bracket
end OPNTable
