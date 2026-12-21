import RestrictedWithExceptions

open Set MeasureTheory
namespace OPNTable

def ExCountInput (count : ℕ → ℝ → ℝ) : Prop :=
  ∀ j : ℕ, (j=3∨j=5) → ∀ t : ℝ, Real.exp (967/20)≤t →
    let Y := Real.exp (967/20)
    let u := Real.exp (-2)*Real.sqrt t
    let H := Real.log t+OPN.sieveH j
    let L := if t<Real.exp (2*(967/20)+4) then 0 else exceptionLoss j
    count j t ≤ 5*u + (OPN.sieveK j/H^(399/200:ℝ))*((1018316/1000000:ℝ)*t-(Y-1)) +
      (OPN.sieveK j/H^(399/200:ℝ))*(L/(1-L)*((1018316/1000000:ℝ)*t))

noncomputable def cutoffYEx : ℝ := Real.exp (967/20)
noncomputable def sieveAEx : ℝ := 1018316/1000000
noncomputable def tailStartEx : ℝ := Real.exp (2*(967/20)+4)

noncomputable def baselineEx (j : ℕ) (t : ℝ) : ℝ :=
  (OPN.sieveK j*sieveAEx)*(t⁻¹*(Real.log t+OPN.sieveH j)^(-(399/200):ℝ))
noncomputable def lostCostEx (j : ℕ) (t : ℝ) : ℝ :=
  (Ioi tailStartEx).indicator (fun t =>
    (OPN.sieveK j*sieveAEx*(exceptionLoss j/(1-exceptionLoss j))) *
      (t⁻¹*(Real.log t+OPN.sieveH j)^(-(399/200):ℝ))) t
noncomputable def lengthSavingEx (j : ℕ) (t : ℝ) : ℝ :=
  (OPN.sieveK j*(cutoffYEx-1))*((t^2)⁻¹*(Real.log t+OPN.sieveH j)^(-(399/200):ℝ))
noncomputable def exceptionCostEx (t : ℝ) : ℝ :=
  (5*Real.exp (-2))*((t^2)⁻¹*Real.sqrt t)

theorem baselineEx_integral (j : ℕ) (hj : j=3 ∨ j=5) :
    (∫ t in Ioi cutoffYEx, baselineEx j t) =
      OPN.sieveK j*sieveAEx * ((967/20+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1)) := by
  unfold baselineEx
  rw [integral_const_mul, OPN.shifted_log_tail (h := OPN.sieveH j) (d := 399/200)
      (by exact Real.exp_pos _) (by
        unfold cutoffYEx OPN.sieveH
        rw [Real.log_exp]
        rcases hj with rfl | rfl <;> norm_num) (by norm_num)]
  unfold cutoffYEx
  rw [Real.log_exp]

private theorem yLargeEx : (10:ℝ)^16 ≤ cutoffYEx :=
  (by norm_num : (10:ℝ)^16≤10^20).trans exp4835_ge_1e20

theorem saving_integral_lowerEx (j : ℕ) (hj : j=3 ∨ j=5) :
    (99999/100000:ℝ)*OPN.sieveK j*(1+(967/20+OPN.sieveH j))^(-(399/200):ℝ) ≤
      ∫ t in Ioi cutoffYEx, lengthSavingEx j t := by
  have hY : 1 ≤ cutoffYEx := (by norm_num : (1:ℝ) ≤ 10^16).trans yLargeEx
  have hk : 0 ≤ OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
  have h1 : 0 < Real.log cutoffYEx+OPN.sieveH j := by
    unfold cutoffYEx OPN.sieveH
    rw [Real.log_exp]
    rcases hj with rfl | rfl <;> norm_num
  have hs := OPN.subtraction_lower_bound hY h1 (d := 399/200) (by norm_num)
  have hs' := mul_le_mul_of_nonneg_left hs hk
  have hq : cutoffYEx⁻¹ ≤ (1:ℝ)/100000 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (100000:ℝ) ≤ 10^16).trans yLargeEx)
  have hpow : 0 ≤ (1+(967/20+OPN.sieveH j))^(-(399/200):ℝ) := by
    apply Real.rpow_nonneg _ _
    unfold OPN.sieveH
    rcases hj with rfl | rfl <;> norm_num
  have hlow : (99999/100000:ℝ)*OPN.sieveK j ≤ OPN.sieveK j*(1-cutoffYEx⁻¹) := by
    nlinarith only [mul_le_mul_of_nonneg_left hq hk]
  unfold lengthSavingEx
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hlow hpow)
  change _ ≤ OPN.sieveK j*(cutoffYEx-1)*(∫ t in Ioi cutoffYEx, (t^2)⁻¹*(Real.log t+OPN.sieveH j)^(-(399/200):ℝ))
  have he : Real.log cutoffYEx = 967/20 := Real.log_exp _
  rw [he] at hs'
  convert hs' using 1 <;> ring




theorem loss_integralEx (j : ℕ) (hj : j=3 ∨ j=5) :
    (∫ t in Ioi cutoffYEx, lostCostEx j t) =
       (OPN.sieveK j*sieveAEx*(exceptionLoss j/(1-exceptionLoss j))) *
         ((2*(967/20)+4+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1)) := by
  have hY : cutoffYEx ≤ tailStartEx := by
    unfold cutoffYEx tailStartEx
    exact Real.exp_le_exp.mpr (by norm_num)
  unfold lostCostEx
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hY),
    integral_const_mul,OPN.shifted_log_tail (h := OPN.sieveH j) (d := 399/200)
      (by exact Real.exp_pos _) (by
        unfold tailStartEx OPN.sieveH
        rw [Real.log_exp]
        rcases hj with rfl | rfl <;> norm_num) (by norm_num)]
  unfold tailStartEx
  rw [Real.log_exp]

theorem exception_integralEx :
    (∫ t in Ioi cutoffYEx, exceptionCostEx t) =
      10*Real.exp (-2)*(Real.sqrt cutoffYEx)⁻¹ := by
  unfold exceptionCostEx
  rw [integral_const_mul, OPN.sqrt_cost_integral (by exact Real.exp_pos _)]
  ring




theorem model_integrableEx (j : ℕ) (hj : j=3 ∨ j=5) :
    IntegrableOn (baselineEx j) (Ioi cutoffYEx) ∧
    IntegrableOn (lostCostEx j) (Ioi cutoffYEx) ∧
    IntegrableOn (lengthSavingEx j) (Ioi cutoffYEx) ∧
    IntegrableOn exceptionCostEx (Ioi cutoffYEx) := by
  have hY : 0 < cutoffYEx := Real.exp_pos _
  have hh : 1 ≤ Real.log cutoffYEx+OPN.sieveH j := by
    unfold cutoffYEx OPN.sieveH
    rw [Real.log_exp]
    rcases hj with rfl | rfl <;> norm_num
  have ht : 0 < Real.log tailStartEx+OPN.sieveH j := by
    unfold tailStartEx OPN.sieveH
    rw [Real.log_exp]
    rcases hj with rfl | rfl <;> norm_num
  refine ⟨?_,?_,?_,?_⟩
  · exact (OPN.shifted_log_tail_integrable hY (by linarith) (by norm_num)).const_mul _
  · unfold lostCostEx
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (OPN.shifted_log_tail_integrable (Real.exp_pos _) ht (by norm_num)).const_mul _
  · exact (OPN.shifted_log_square_integrable hY hh (by norm_num)).const_mul _
  · unfold exceptionCostEx
    have hi : IntegrableOn (fun t : ℝ => (t^2)⁻¹*Real.sqrt t) (Ioi cutoffYEx) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hY).congr_fun ?_ measurableSet_Ioi
      intro t ht
      dsimp
      have hp : 0 < t := hY.trans ht
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_neg hp.le,
        ← Real.rpow_add hp]
      norm_num
    exact hi.const_mul _




theorem pointwise_modelEx {count : ℕ → ℝ → ℝ} (h : ExCountInput count)
    (j : ℕ) (hj : j=3 ∨ j=5) {t : ℝ} (ht : cutoffYEx < t)
    (hneq : t ≠ tailStartEx) :
    (t^2)⁻¹*count j t ≤ baselineEx j t+lostCostEx j t+exceptionCostEx t-lengthSavingEx j t := by
  have hp : 0 < t := (Real.exp_pos _).trans ht
  have h0 := h j hj t (show Real.exp (967/20) ≤ t from ht.le)
  dsimp only at h0
  have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (sq_nonneg t))
  have hs : (Real.log t+OPN.sieveH j)^(399/200:ℝ) ≠ 0 := by
    apply (Real.rpow_pos_of_pos _ _).ne'
    have hh := Real.log_le_log (Real.exp_pos _) ht.le
    rw [Real.log_exp] at hh
    unfold OPN.sieveH
    rcases hj with rfl | rfl <;> norm_num <;> linarith
  have he : (Real.log t+OPN.sieveH j)^(-(399/200):ℝ) =
      ((Real.log t+OPN.sieveH j)^(399/200:ℝ))⁻¹ := by
    apply Real.rpow_neg
    have hh := Real.log_le_log (Real.exp_pos _) ht.le
    rw [Real.log_exp] at hh
    unfold OPN.sieveH
    rcases hj with rfl | rfl <;> norm_num <;> linarith
  have h2 : baselineEx j t + lostCostEx j t + exceptionCostEx t - lengthSavingEx j t =
      (t^2)⁻¹*(5*(Real.exp (-2)*Real.sqrt t) +
        (OPN.sieveK j/(Real.log t+OPN.sieveH j)^(399/200:ℝ))*(sieveAEx*t-(cutoffYEx-1)) +
        (OPN.sieveK j/(Real.log t+OPN.sieveH j)^(399/200:ℝ)) *
          ((if t < tailStartEx then 0 else exceptionLoss j) /
            (1-(if t < tailStartEx then 0 else exceptionLoss j))*(sieveAEx*t))) := by
    unfold baselineEx lostCostEx exceptionCostEx lengthSavingEx
    by_cases hb : t < tailStartEx
    · rw [Set.indicator_of_notMem (show t ∉ Ioi tailStartEx from not_lt_of_ge hb.le),
        if_pos hb,he]
      field_simp [hp.ne',hs]
      <;> ring
    · have hgt : tailStartEx < t := lt_of_le_of_ne (le_of_not_gt hb) hneq.symm
      rw [Set.indicator_of_mem hgt, if_neg hb,he]
      field_simp [hp.ne',hs]
      <;> ring
  rw [h2]
  exact h1




theorem pointwise_modelEx_all {count : ℕ → ℝ → ℝ} (h : ExCountInput count)
    (j : ℕ) (hj : j=3 ∨ j=5) :
    ∀ᵐ t ∂volume.restrict (Ioi cutoffYEx),
      (t^2)⁻¹*count j t ≤ baselineEx j t+lostCostEx j t+exceptionCostEx t-lengthSavingEx j t := by
  have hsing : ∀ᵐ t ∂volume.restrict (Ioi cutoffYEx), t ≠ tailStartEx := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [Measure.ae_ne volume tailStartEx] with x hx
    exact fun _ => hx
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := cutoffYEx)),hsing]
    with x hx hn
  exact pointwise_modelEx h j hj hx hn

theorem integrate_modelEx {j : ℕ} {count : ℕ → ℝ → ℝ}
    (h : ExCountInput count) (hj : j=3 ∨ j=5)
    (s : Finset ℕ) (hmin : ∀ p ∈ s, cutoffYEx ≤ (p:ℝ))
    (hc : ∀ t ∈ Ioi cutoffYEx, count j t =
      ((s.filter (fun p : ℕ => (p:ℝ) < t)).card:ℝ)) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤
      (∫ t in Ioi cutoffYEx, baselineEx j t) + (∫ t in Ioi cutoffYEx, lostCostEx j t) +
      (∫ t in Ioi cutoffYEx, exceptionCostEx t) - (∫ t in Ioi cutoffYEx, lengthSavingEx j t) := by
  classical
  have hY : 0 < cutoffYEx := Real.exp_pos _
  rw [OPN.reciprocal_sum_eq_count_integral s hY hmin]
  have ⟨hb,hl,hs,he⟩ := model_integrableEx j hj
  have hi := OPN.step_count_integrable s hY hmin
  have hm := pointwise_modelEx_all h j hj
  have hbound :
      ∀ᵐ t ∂volume.restrict (Ioi cutoffYEx),
        (∑ p ∈ s, (Ioi (p:ℝ)).indicator (fun x : ℝ => (x^2)⁻¹) t) ≤
        baselineEx j t+lostCostEx j t+exceptionCostEx t-lengthSavingEx j t := by
    filter_upwards [hm,ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := cutoffYEx))] with t ht ht'
    rw [hc t ht'] at ht
    rw [Finset.cast_card, Finset.mul_sum, Finset.sum_filter] at ht
    simp only [mul_ite,mul_one,mul_zero, Set.indicator_apply, Set.mem_Ioi] at ht ⊢
    exact ht
  have ht := integral_mono_ae hi (((hb.add hl).add he).sub hs) hbound
  have hdecomp :
      (∫ t in Ioi cutoffYEx, baselineEx j t+lostCostEx j t+exceptionCostEx t-lengthSavingEx j t) =
      (∫ t in Ioi cutoffYEx, baselineEx j t) + (∫ t in Ioi cutoffYEx, lostCostEx j t) +
      (∫ t in Ioi cutoffYEx, exceptionCostEx t) - (∫ t in Ioi cutoffYEx, lengthSavingEx j t) := by
    calc
      _ = (∫ t in Ioi cutoffYEx, baselineEx j t+lostCostEx j t+exceptionCostEx t) -
        (∫ t in Ioi cutoffYEx, lengthSavingEx j t) := integral_sub ((hb.add hl).add he) hs
      _ = _ := by rw [integral_add (f := fun t => baselineEx j t+lostCostEx j t) (hb.add hl) he, integral_add hb hl]
  exact ht.trans_eq hdecomp
#print axioms integrate_modelEx
end OPNTable
