import ConditionalSieve
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory Set

namespace OPN

/-- Integrability companion to the positive logarithmic tail formula. -/
theorem shifted_log_tail_integrable {Y h d : ℝ} (hy : 0 < Y)
    (hh : 0 < Real.log Y+h) (hd : 1 < d) :
    IntegrableOn (fun t : ℝ => t⁻¹ * (Real.log t+h)^(-d)) (Ioi Y) := by
  have hs := integrableOn_comp_log_Ioi (fun z : ℝ => (z+h)^(-d)) hy
  simp only [smul_eq_mul] at hs
  apply hs.mpr
  have ha := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioi (Real.log Y)) (f := fun z : ℝ => z+h) (f' := fun _ => (1 : ℝ))
    measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const h).hasDerivWithinAt)
    (fun x _ y _ e => add_right_cancel e)
    (fun z : ℝ => z ^ (-d))
  rw [Set.image_add_const_Ioi] at ha
  simp only [abs_one, one_smul] at ha
  exact ha.mp (integrableOn_Ioi_rpow_of_lt (by linarith : -d < -1) hh)

theorem shifted_log_square_integrable {Y h d : ℝ} (hy : 0 < Y)
    (hh : 1 ≤ Real.log Y+h) (hd : 0 ≤ d) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹*(Real.log t+h)^(-d)) (Ioi Y) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hy
  apply hi.mono'
  · exact (by fun_prop : Measurable (fun t : ℝ => (t^2)⁻¹*(Real.log t+h)^(-d))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Y))] with t ht
    have hp : 0 < t := hy.trans ht
    have hc := hh.trans (add_le_add_left (Real.log_le_log hy ht.le) h)
    have hr : (Real.log t+h)^(-d) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hc (show -d ≤ 0 by linarith)
    have he : t^(-2:ℝ) = (t^2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hp.le]
      norm_num
    rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa using mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (sq_nonneg t))

#print axioms shifted_log_tail_integrable
#print axioms shifted_log_square_integrable
end OPN

namespace OPN
/-- Integrated square-root cost for the exception count. -/
theorem sqrt_cost_integral {Y : ℝ} (hY : 0 < Y) :
    (∫ t in Ioi Y, (t^2)⁻¹ * Real.sqrt t) = 2*(Real.sqrt Y)⁻¹ := by
  have he : (∫ t in Ioi Y, (t^2)⁻¹ * Real.sqrt t) =
      ∫ t in Ioi Y, t^(-3/2:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hp : 0 < t := hY.trans ht
    dsimp
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_neg hp.le,
      ← Real.rpow_add hp]
    norm_num
  rw [he,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hY,
    Real.sqrt_eq_rpow]
  norm_num
  rw [Real.rpow_neg hY.le]
  ring

#print axioms sqrt_cost_integral
end OPN

namespace OPN
theorem combined_small_terms {Y m : ℝ} (hY : Real.exp (241/5) ≤ Y) (hm : Y ≤ m) :
    20*Real.exp (-2)*(Real.sqrt Y)⁻¹ + m⁻¹ + 1/(m-1) ≤ (1:ℝ)/10^8 := by
  have hY' : (2:ℝ)^64 ≤ Y := by
    apply le_trans _ hY
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hs : (2:ℝ)^32 ≤ Real.sqrt Y := by
    have h := Real.sqrt_le_sqrt hY'
    rw [show (2:ℝ)^64 = ((2:ℝ)^32)^2 by ring, Real.sqrt_sq (by positivity)] at h
    exact h
  have hsinv := inv_anti₀ (by positivity : 0 < (2:ℝ)^32) hs
  have he : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpos : 0 ≤ (Real.sqrt Y)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h0 := mul_le_mul_of_nonneg_right he hpos
  have hm' := hY'.trans hm
  have hm1 := inv_anti₀ (by positivity : 0 < (2:ℝ)^64) hm'
  have hm2 : 1/(m-1) ≤ 1/((2:ℝ)^64-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sub_le_sub_right hm' 1)
  norm_num at hsinv hm1 hm2 ⊢
  nlinarith only [h0,hsinv,hm1,hm2]

#print axioms combined_small_terms
end OPN

namespace OPN
noncomputable def cutoffY : ℝ := Real.exp (241/5)
noncomputable def sieveA : ℝ := 1018316/1000000
noncomputable def sieveK (j : ℕ) : ℝ := if j=3 then 128175/10000 else 21715/1000
noncomputable def sieveH (j : ℕ) : ℝ := 2*(if j=3 then 3283/1000 else 3520/1000)-4
noncomputable def smallLoss (j : ℕ) : ℝ := ((j-1:ℕ):ℝ)/10^15
noncomputable def tailStart : ℝ := Real.exp (2*(241/5)+4)

noncomputable def baseline (j : ℕ) (t : ℝ) : ℝ :=
  (sieveK j*sieveA)*(t⁻¹*(Real.log t+sieveH j)^(-(399/200):ℝ))
noncomputable def lostCost (j : ℕ) (t : ℝ) : ℝ :=
  (Ioi tailStart).indicator (fun t =>
    (sieveK j*sieveA*(smallLoss j/(1-smallLoss j))) *
      (t⁻¹*(Real.log t+sieveH j)^(-(399/200):ℝ))) t
noncomputable def lengthSaving (j : ℕ) (t : ℝ) : ℝ :=
  (sieveK j*(cutoffY-1))*((t^2)⁻¹*(Real.log t+sieveH j)^(-(399/200):ℝ))
noncomputable def exceptionCost (t : ℝ) : ℝ :=
  (5*Real.exp (-2))*((t^2)⁻¹*Real.sqrt t)

theorem baseline_integral (j : ℕ) (hj : j=3 ∨ j=5) :
    (∫ t in Ioi cutoffY, baseline j t) =
      sieveK j*sieveA * ((241/5+sieveH j)^(1-399/200:ℝ)/(399/200-1)) := by
  unfold baseline
  rw [integral_const_mul, shifted_log_tail (h := sieveH j) (d := 399/200)
      (by exact Real.exp_pos _) (by
        unfold cutoffY sieveH
        rw [Real.log_exp]
        rcases hj with rfl | rfl <;> norm_num) (by norm_num)]
  unfold cutoffY
  rw [Real.log_exp]

private theorem yLarge : (10:ℝ)^16 ≤ cutoffY := by
  have h16 : Real.log 10 ≤ Real.log ((2 : ℝ)^4) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h16
  norm_num at h16
  unfold cutoffY
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow, Real.log_exp]
  norm_num
  linarith [Real.log_two_lt_d9]

theorem saving_integral_lower (j : ℕ) (hj : j=3 ∨ j=5) :
    (99999/100000:ℝ)*sieveK j*(1+(241/5+sieveH j))^(-(399/200):ℝ) ≤
      ∫ t in Ioi cutoffY, lengthSaving j t := by
  have hY : 1 ≤ cutoffY := (by norm_num : (1:ℝ) ≤ 10^16).trans yLarge
  have hk : 0 ≤ sieveK j := by unfold sieveK; split_ifs <;> norm_num
  have h1 : 0 < Real.log cutoffY+sieveH j := by
    unfold cutoffY sieveH
    rw [Real.log_exp]
    rcases hj with rfl | rfl <;> norm_num
  have hs := subtraction_lower_bound hY h1 (d := 399/200) (by norm_num)
  have hs' := mul_le_mul_of_nonneg_left hs hk
  have hq : cutoffY⁻¹ ≤ (1:ℝ)/100000 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (100000:ℝ) ≤ 10^16).trans yLarge)
  have hpow : 0 ≤ (1+(241/5+sieveH j))^(-(399/200):ℝ) := by
    apply Real.rpow_nonneg _ _
    unfold sieveH
    rcases hj with rfl | rfl <;> norm_num
  have hlow : (99999/100000:ℝ)*sieveK j ≤ sieveK j*(1-cutoffY⁻¹) := by
    nlinarith only [mul_le_mul_of_nonneg_left hq hk]
  unfold lengthSaving
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hlow hpow)
  change _ ≤ sieveK j*(cutoffY-1)*(∫ t in Ioi cutoffY, (t^2)⁻¹*(Real.log t+sieveH j)^(-(399/200):ℝ))
  have he : Real.log cutoffY = 241/5 := Real.log_exp _
  rw [he] at hs'
  convert hs' using 1 <;> ring

#print axioms baseline_integral
#print axioms saving_integral_lower
end OPN

namespace OPN
theorem loss_integral (j : ℕ) (hj : j=3 ∨ j=5) :
    (∫ t in Ioi cutoffY, lostCost j t) =
       (sieveK j*sieveA*(smallLoss j/(1-smallLoss j))) *
         ((2*(241/5)+4+sieveH j)^(1-399/200:ℝ)/(399/200-1)) := by
  have hY : cutoffY ≤ tailStart := by
    unfold cutoffY tailStart
    exact Real.exp_le_exp.mpr (by norm_num)
  unfold lostCost
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hY),
    integral_const_mul,shifted_log_tail (h := sieveH j) (d := 399/200)
      (by exact Real.exp_pos _) (by
        unfold tailStart sieveH
        rw [Real.log_exp]
        rcases hj with rfl | rfl <;> norm_num) (by norm_num)]
  unfold tailStart
  rw [Real.log_exp]

theorem exception_integral :
    (∫ t in Ioi cutoffY, exceptionCost t) =
      10*Real.exp (-2)*(Real.sqrt cutoffY)⁻¹ := by
  unfold exceptionCost
  rw [integral_const_mul, sqrt_cost_integral (by exact Real.exp_pos _)]
  ring

#print axioms loss_integral
#print axioms exception_integral
end OPN

namespace OPN
theorem correction_budget_split {N q : ℕ} (hQ : q ∈ N.primeFactors)
    (hmin : ∀ p ∈ N.primeFactors, cutoffY ≤ (p:ℝ))
    (s3 s5 : Finset ℕ) (hS : insert q (s3 ∪ s5) = N.primeFactors)
    (hq : q ∉ s3 ∪ s5) (hd : Disjoint s3 s5)
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    {B : ℝ} (hmain : (∑ p ∈ s3, (p:ℝ)⁻¹) + (∑ p ∈ s5, (p:ℝ)⁻¹) ≤
      B+20*Real.exp (-2)*(Real.sqrt cutoffY)⁻¹) :
    Real.log 2 ≤ B+(1:ℝ)/10^8 := by
  classical
  let S := N.primeFactors
  let m := S.min' ⟨q,hQ⟩
  have hm : m ∈ S := Finset.min'_mem _ _
  have hmY := hmin m hm
  have hmy : (1:ℝ) < m := by
    have hh : (10:ℝ)^16 ≤ (m:ℝ) := yLarge.trans hmY
    exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 10^16) hh
  have hn' : 1 < m := by exact_mod_cast hmy
  have hmin' (p : ℕ) (hp : p ∈ S) : m ≤ p := Finset.min'_le _ _ hp
  have hcorr := reciprocal_correction_bound S m hn' hmin'
  have hqInv : (q:ℝ)⁻¹ ≤ (m:ℝ)⁻¹ :=
    inv_anti₀ (by linarith) (by exact_mod_cast hmin' q hQ)
  have hs := combined_small_terms (Y := cutoffY) (m := m) le_rfl hmY
  have hlog := perfect_log_abundancy hN hperf
  rw [← hS, Finset.sum_insert hq, Finset.sum_union hd, hS] at hlog
  change _ ≤ _ + ∑ p ∈ S, _ at hlog
  have hcorr' : (∑ p ∈ S, (1:ℝ)/((p:ℝ)*((p:ℝ)-1))) ≤ 1/((m:ℝ)-1) := hcorr
  change 20*Real.exp (-2)*(Real.sqrt cutoffY)⁻¹ + (m:ℝ)⁻¹ + 1/((m:ℝ)-1) ≤ (1:ℝ)/10^8 at hs
  linarith only [hlog,hcorr',hqInv,hs,hmain]

#print axioms correction_budget_split
end OPN

namespace OPN
theorem model_integrable (j : ℕ) (hj : j=3 ∨ j=5) :
    IntegrableOn (baseline j) (Ioi cutoffY) ∧
    IntegrableOn (lostCost j) (Ioi cutoffY) ∧
    IntegrableOn (lengthSaving j) (Ioi cutoffY) ∧
    IntegrableOn exceptionCost (Ioi cutoffY) := by
  have hY : 0 < cutoffY := Real.exp_pos _
  have hh : 1 ≤ Real.log cutoffY+sieveH j := by
    unfold cutoffY sieveH
    rw [Real.log_exp]
    rcases hj with rfl | rfl <;> norm_num
  have ht : 0 < Real.log tailStart+sieveH j := by
    unfold tailStart sieveH
    rw [Real.log_exp]
    rcases hj with rfl | rfl <;> norm_num
  refine ⟨?_,?_,?_,?_⟩
  · exact (shifted_log_tail_integrable hY (by linarith) (by norm_num)).const_mul _
  · unfold lostCost
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (shifted_log_tail_integrable (Real.exp_pos _) ht (by norm_num)).const_mul _
  · exact (shifted_log_square_integrable hY hh (by norm_num)).const_mul _
  · unfold exceptionCost
    have hi : IntegrableOn (fun t : ℝ => (t^2)⁻¹*Real.sqrt t) (Ioi cutoffY) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hY).congr_fun ?_ measurableSet_Ioi
      intro t ht
      dsimp
      have hp : 0 < t := hY.trans ht
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_neg hp.le,
        ← Real.rpow_add hp]
      norm_num
    exact hi.const_mul _

#print axioms model_integrable
end OPN

namespace OPN
theorem pointwise_model {N : ℕ} {count : ℕ → ℝ → ℝ} (h : RestrictedSieveInput N count)
    (j : ℕ) (hj : j=3 ∨ j=5) {t : ℝ} (ht : cutoffY < t)
    (hneq : t ≠ tailStart) :
    (t^2)⁻¹*count j t ≤ baseline j t+lostCost j t+exceptionCost t-lengthSaving j t := by
  have hp : 0 < t := (Real.exp_pos _).trans ht
  have h0 := restricted_sieve_envelope h hj (show Real.exp (241/5) ≤ t from ht.le)
  dsimp only at h0
  have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (sq_nonneg t))
  have hs : (Real.log t+sieveH j)^(399/200:ℝ) ≠ 0 := by
    apply (Real.rpow_pos_of_pos _ _).ne'
    have hh := Real.log_le_log (Real.exp_pos _) ht.le
    rw [Real.log_exp] at hh
    unfold sieveH
    rcases hj with rfl | rfl <;> norm_num <;> linarith
  have he : (Real.log t+sieveH j)^(-(399/200):ℝ) =
      ((Real.log t+sieveH j)^(399/200:ℝ))⁻¹ := by
    apply Real.rpow_neg
    have hh := Real.log_le_log (Real.exp_pos _) ht.le
    rw [Real.log_exp] at hh
    unfold sieveH
    rcases hj with rfl | rfl <;> norm_num <;> linarith
  have h2 : baseline j t + lostCost j t + exceptionCost t - lengthSaving j t =
      (t^2)⁻¹*(5*(Real.exp (-2)*Real.sqrt t) +
        (sieveK j/(Real.log t+sieveH j)^(399/200:ℝ))*(sieveA*t-(cutoffY-1)) +
        (sieveK j/(Real.log t+sieveH j)^(399/200:ℝ)) *
          ((if t < tailStart then 0 else smallLoss j) /
            (1-(if t < tailStart then 0 else smallLoss j))*(sieveA*t))) := by
    unfold baseline lostCost exceptionCost lengthSaving
    by_cases hb : t < tailStart
    · rw [Set.indicator_of_notMem (show t ∉ Ioi tailStart from not_lt_of_ge hb.le),
        if_pos hb,he]
      field_simp [hp.ne',hs]
      <;> ring
    · have hgt : tailStart < t := lt_of_le_of_ne (le_of_not_gt hb) hneq.symm
      rw [Set.indicator_of_mem hgt, if_neg hb,he]
      field_simp [hp.ne',hs]
      <;> ring
  rw [h2]
  have hb' : Real.log t+2*(if j=3 then 3283/1000 else 3520/1000)-4 =
      Real.log t+sieveH j := by unfold sieveH; ring
  rw [hb'] at h1
  exact h1

#print axioms pointwise_model
end OPN

namespace OPN
theorem pointwise_model_all {N : ℕ} {count : ℕ → ℝ → ℝ} (h : RestrictedSieveInput N count)
    (j : ℕ) (hj : j=3 ∨ j=5) :
    ∀ᵐ t ∂volume.restrict (Ioi cutoffY),
      (t^2)⁻¹*count j t ≤ baseline j t+lostCost j t+exceptionCost t-lengthSaving j t := by
  have hsing : ∀ᵐ t ∂volume.restrict (Ioi cutoffY), t ≠ tailStart := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [Measure.ae_ne volume tailStart] with x hx
    exact fun _ => hx
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := cutoffY)),hsing]
    with x hx hn
  exact pointwise_model h j hj hx hn

theorem step_count_integrable (s : Finset ℕ) {Y : ℝ}
    (hy : 0 < Y) (hmin : ∀ p ∈ s, Y ≤ (p:ℝ)) :
    IntegrableOn (fun t => ∑ p ∈ s, (Ioi (p:ℝ)).indicator (fun x : ℝ => (x^2)⁻¹) t) (Ioi Y) := by
  classical
  apply integrable_finsetSum
  intro p hp
  apply Integrable.integrableOn
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have hp' := hy.trans_le (hmin p hp)
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hp').congr_fun ?_ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := hp'.trans ht
  dsimp
  rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg ht'.le]
  norm_num

#print axioms pointwise_model_all
#print axioms step_count_integrable
end OPN

namespace OPN
theorem integrate_model {N j : ℕ} {count : ℕ → ℝ → ℝ}
    (h : RestrictedSieveInput N count) (hj : j=3 ∨ j=5)
    (s : Finset ℕ) (hmin : ∀ p ∈ s, cutoffY ≤ (p:ℝ))
    (hc : ∀ t ∈ Ioi cutoffY, count j t =
      ((s.filter (fun p : ℕ => (p:ℝ) < t)).card:ℝ)) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤
      (∫ t in Ioi cutoffY, baseline j t) + (∫ t in Ioi cutoffY, lostCost j t) +
      (∫ t in Ioi cutoffY, exceptionCost t) - (∫ t in Ioi cutoffY, lengthSaving j t) := by
  classical
  have hY : 0 < cutoffY := Real.exp_pos _
  rw [reciprocal_sum_eq_count_integral s hY hmin]
  have ⟨hb,hl,hs,he⟩ := model_integrable j hj
  have hi := step_count_integrable s hY hmin
  have hm := pointwise_model_all h j hj
  have hbound :
      ∀ᵐ t ∂volume.restrict (Ioi cutoffY),
        (∑ p ∈ s, (Ioi (p:ℝ)).indicator (fun x : ℝ => (x^2)⁻¹) t) ≤
        baseline j t+lostCost j t+exceptionCost t-lengthSaving j t := by
    filter_upwards [hm,ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := cutoffY))] with t ht ht'
    rw [hc t ht'] at ht
    rw [Finset.cast_card, Finset.mul_sum, Finset.sum_filter] at ht
    simp only [mul_ite,mul_one,mul_zero, Set.indicator_apply, Set.mem_Ioi] at ht ⊢
    exact ht
  have ht := integral_mono_ae hi (((hb.add hl).add he).sub hs) hbound
  have hdecomp :
      (∫ t in Ioi cutoffY, baseline j t+lostCost j t+exceptionCost t-lengthSaving j t) =
      (∫ t in Ioi cutoffY, baseline j t) + (∫ t in Ioi cutoffY, lostCost j t) +
      (∫ t in Ioi cutoffY, exceptionCost t) - (∫ t in Ioi cutoffY, lengthSaving j t) := by
    calc
      _ = (∫ t in Ioi cutoffY, baseline j t+lostCost j t+exceptionCost t) -
        (∫ t in Ioi cutoffY, lengthSaving j t) := integral_sub ((hb.add hl).add he) hs
      _ = _ := by rw [integral_add (f := fun t => baseline j t+lostCost j t) (hb.add hl) he, integral_add hb hl]
  exact ht.trans_eq hdecomp

#print axioms integrate_model
end OPN
