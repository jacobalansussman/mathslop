import Restricted
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set
namespace OPN

theorem exp_first_moment :
    (∫ x : ℝ in Ioi 0, Real.exp (-x) * x) = 1 := by
  have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
  have hg : Real.Gamma 2 = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [hg] at h
  norm_num at h
  exact h.symm

theorem exp_first_integrable :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    Real.GammaIntegral_convergent (s := 2) (by norm_num)

#print axioms exp_first_moment
noncomputable def expLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (Real.exp (-x)))

instance : IsProbabilityMeasure expLaw := by
  constructor
  change ((volume.restrict (Ioi 0)).withDensity _) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

theorem expLaw_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂expLaw) = ∫ x in Ioi 0, Real.exp (-x) * f x := by
  unfold expLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]


theorem expLaw_nonneg : ∀ᵐ x ∂expLaw, (0 : ℝ) ≤ x := by
  unfold expLaw
  rw [ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  exact fun _ => hx.le

theorem expLaw_id_integrable : Integrable (fun x : ℝ => x) expLaw := by
  unfold expLaw
  rw [integrable_withDensity_iff_integrable_smul'
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  exact exp_first_integrable

theorem exponential_subtraction {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    (1+c)^(-d) ≤ ∫ x in Ioi 0, Real.exp (-x) * (x+c)^(-d) := by
  have hpos : ∀ᵐ x ∂expLaw, 0 ≤ x := expLaw_nonneg
  have hi : Integrable (fun x : ℝ => (x+c)^(-d)) expLaw := by
    apply (integrable_const (c ^ (-d))).mono'
    · exact (by fun_prop : Measurable (fun x : ℝ => (x+c)^(-d))).aestronglyMeasurable
    · filter_upwards [hpos] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ x+c), Real.rpow_neg hc.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le (by linarith) hd)
  rw [← expLaw_integral]
  exact inverse_power_jensen hc hd hpos expLaw_id_integrable
    (by rw [expLaw_integral, exp_first_moment]) hi

#print axioms exponential_subtraction

/-- The exact change of variables in Proof A's interval-length subtraction. -/
theorem subtraction_change_variables {Y h d : ℝ} (hy : 0 < Y) :
    (∫ t in Ioi Y, (t^2)⁻¹ * (Real.log t + h)^(-d)) =
      Y⁻¹ * ∫ z : ℝ in Ioi 0, Real.exp (-z) * (z + (Real.log Y + h))^(-d) := by
  have hs := integral_comp_log_Ioi
    (fun w : ℝ => Real.exp (-w) * (w+h)^(-d)) hy
  simp only [smul_eq_mul] at hs
  have he : (∫ t in Ioi Y, (t^2)⁻¹ * (Real.log t + h)^(-d)) =
      ∫ t in Ioi Y, t⁻¹ * (Real.exp (-Real.log t) * (Real.log t+h)^(-d)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hp : 0 < t := hy.trans ht
    dsimp
    rw [Real.exp_neg, Real.exp_log hp, pow_two, mul_inv]
    ring
  rw [he, hs]
  have hshift := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0:ℝ)) (f := fun z : ℝ => z+Real.log Y) (f' := fun _ => (1:ℝ))
    measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const _).hasDerivWithinAt)
    (fun x _ y _ hxy => add_right_cancel hxy)
    (fun w : ℝ => Real.exp (-w) * (w+h)^(-d))
  rw [Set.image_add_const_Ioi, zero_add] at hshift
  simp only [abs_one, one_smul] at hshift
  rw [hshift, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Y), Real.exp_log hy,
    add_assoc x (Real.log Y) h]
  ring

theorem subtraction_lower_bound {Y h d : ℝ} (hy : 1 ≤ Y)
    (hc : 0 < Real.log Y+h) (hd : 0 ≤ d) :
    (1-Y⁻¹)*(1+(Real.log Y+h))^(-d) ≤
      (Y-1)*(∫ t in Ioi Y, (t^2)⁻¹*(Real.log t+h)^(-d)) := by
  have hp : 0 < Y := by linarith
  rw [subtraction_change_variables hp, ← mul_assoc]
  have he : (Y-1)*Y⁻¹ = 1-Y⁻¹ := by field_simp [hp.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left (exponential_subtraction hc hd)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy))

#print axioms subtraction_lower_bound

/-- When a single local sieve weight drops from a to a', the truncated
denominator retains at least the fraction (1+a')/(1+a). -/
theorem retain_local_weight {R T a a' : ℝ}
    (hT : 0 ≤ T) (hTR : T ≤ R) (ha' : 0 ≤ a') (ha : a' ≤ a) :
    ((1+a')/(1+a))*(R+a*T) ≤ R+a'*T := by
  have hpos : 0 < 1+a := by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hpos).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hTR)]

/-- Product of retained fractions is at least one minus total losses. -/
theorem product_retention {ι : Type*} (s : Finset ι) (l : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ 1) :
    1 - (∑ i ∈ s, l i) ≤ ∏ i ∈ s, (1-l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hx := hl i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, 0 ≤ l j ∧ l j ≤ 1 :=
      fun j hj => hl j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, l j := Finset.sum_nonneg fun j hj => (hs j hj).1
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hh := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hx.2)
    nlinarith only [hh, mul_nonneg hx.1 hsum]

#print axioms retain_local_weight
#print axioms product_retention

end OPN

