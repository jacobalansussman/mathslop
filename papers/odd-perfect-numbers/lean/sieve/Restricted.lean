import Verification
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
namespace OPN

private theorem inv_sq_eq (t : ℝ) (ht : 0 ≤ t) : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht]
  norm_num

theorem reciprocal_integral (p : ℝ) (hp : 0 < p) :
    (∫ t in Ioi p, (t ^ 2)⁻¹) = p⁻¹ := by
  calc
    _ = ∫ t in Ioi p, t ^ (-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact inv_sq_eq t (hp.trans ht).le
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hp]
      rw [show (-2 : ℝ) + 1 = -(1 : ℝ) by norm_num, Real.rpow_neg hp.le]
      norm_num

/-- Counting by steps and integrating each step recovers the reciprocal sum.
Strict cutoffs avoid endpoints, which do not affect the integral. -/
theorem reciprocal_sum_eq_count_integral (s : Finset ℕ) {Y : ℝ}
    (hY : 0 < Y) (hmin : ∀ p ∈ s, Y ≤ (p : ℝ)) :
    (∑ p ∈ s, (p : ℝ)⁻¹) =
      ∫ t in Ioi Y, ∑ p ∈ s, (Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹) t := by
  classical
  have hs (p : ℕ) (hp : p ∈ s) : Ioi (p : ℝ) ⊆ Ioi Y :=
    Ioi_subset_Ioi (hmin p hp)
  have hi (p : ℕ) (hp : p ∈ s) : IntegrableOn
      ((Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹)) (Ioi Y) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioi).2
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (hY.trans_le (hmin p hp))).congr_fun
        (fun t ht => (inv_sq_eq t ((hY.trans_le (hmin p hp)).trans ht).le).symm)
        measurableSet_Ioi
  rw [integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro p hp
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (hs p hp)]
  exact (reciprocal_integral p (hY.trans_le (hmin p hp))).symm

#print axioms reciprocal_sum_eq_count_integral

/-- Integral of the positive sieve envelope after the log substitution. -/
theorem shifted_log_tail {Y h d : ℝ} (hy : 0 < Y)
    (hh : 0 < Real.log Y + h) (hd : 1 < d) :
    (∫ t in Ioi Y, t⁻¹ * (Real.log t + h) ^ (-d)) =
      (Real.log Y + h) ^ (1-d) / (d-1) := by
  have hs := integral_comp_log_Ioi (fun z : ℝ => (z + h) ^ (-d)) hy
  simp only [smul_eq_mul] at hs
  rw [hs]
  have ha := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (Real.log Y)) (f := fun z : ℝ => z+h) (f' := fun _ => (1 : ℝ))
    measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const h).hasDerivWithinAt)
    (fun x _ y _ e => add_right_cancel e)
    (fun z : ℝ => z ^ (-d))
  rw [Set.image_add_const_Ioi] at ha
  simp only [abs_one, one_smul] at ha
  rw [← ha, integral_Ioi_rpow_of_lt (by linarith : -d < -1) hh]
  rw [show -d + 1 = 1 - d by ring, show 1-d = -(d-1) by ring, div_neg, neg_div, neg_neg]

#print axioms shifted_log_tail

/-- Pointwise loss split used by Proof A. This keeps the interval-length
subtraction on the whole range and charges loss only to the positive term. -/
theorem length_loss_split {A Y t L : ℝ}
    (hY : 1 ≤ Y) (hL₀ : 0 ≤ L) (hL : L < 1) :
    (A*t-Y+1)/(1-L) ≤ A*t-(Y-1) + L/(1-L)*(A*t) := by
  have hp : 0 < 1-L := by linarith
  apply (div_le_iff₀ hp).2
  have he : (A*t-(Y-1) + L/(1-L)*(A*t))*(1-L) =
      A*t-Y+1 + L*(Y-1) := by
    field_simp [hp.ne']
    <;> ring
  rw [he]
  linarith [mul_nonneg hL₀ (sub_nonneg.mpr hY)]

/-- Conditional closing step for the restricted draft, with the analytic
upper bound exposed rather than assumed as a global axiom. -/
theorem exp482_of_sieve {s : Finset ℕ}
    (h : (∀ p ∈ s, Real.exp (241/5) ≤ (p : ℝ)) →
      Real.log 2 ≤ (692870222025058 : ℝ) / 10^15) :
    ∃ p ∈ s, (p : ℝ) < Real.exp (241/5) := by
  by_contra! hn
  exact conditional_closures.1 (h hn)

#print axioms length_loss_split
#print axioms exp482_of_sieve

/-- Jensen step for the subtraction, with the density and its mean
expressed as properties of the supplied probability measure. -/
theorem inverse_power_jensen {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : Integrable (fun x : ℝ => x) μ)
    (hm : (∫ x, x ∂μ) = 1)
    (hj : Integrable (fun x : ℝ => (x+c)^(-d)) μ) :
    (1+c)^(-d) ≤ ∫ x, (x+c)^(-d) ∂μ := by
  let f := fun x : ℝ => (x+c)^(-d)
  have hd₀ : 0 ≤ -d * (-d-1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hder (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (-d * (x+c)^(-d-1)) x := by
    have hx' : 0 < x+c := by linarith
    simpa [f] using ((hasDerivAt_id x).add_const c).rpow_const (p := -d) (Or.inl hx'.ne')
  have hder₂ (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun z : ℝ => -d * (z+c)^(-d-1))
        (-d * ((-d-1) * (x+c)^(-d-1-1))) x := by
    have hx' : 0 < x+c := by linarith
    simpa using (((hasDerivAt_id x).add_const c).rpow_const
      (p := -d-1) (Or.inl hx'.ne')).const_mul (-d)
  have hcont : ContinuousOn f (Ici 0) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hconv : ConvexOn ℝ (Ici 0) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => -d * (x+c)^(-d-1))
      (f'' := fun x => -d * ((-d-1) * (x+c)^(-d-1-1))) (convex_Ici _) hcont
    · exact fun x hx => (hder x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => (hder₂ x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      rw [← mul_assoc]
      have hx0 : 0 ≤ x := interior_subset hx
      exact mul_nonneg hd₀ (Real.rpow_nonneg (by linarith) _)
  have h := hconv.map_integral_le hcont isClosed_Ici hs hi hj
  rwa [hm] at h

#print axioms inverse_power_jensen

/-- Glue between a pointwise sieve counting estimate and the number
theoretic reciprocal sum. The sieve itself remains an input. -/
theorem reciprocal_le_integral_envelope (s : Finset ℕ) {Y : ℝ}
    (hy : 0 < Y) (hm : ∀ p ∈ s, Y ≤ (p : ℝ))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi Y))
    (hcount : ∀ t ∈ Ioi Y,
      (∑ p ∈ s, (Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹) t) ≤ g t) :
    (∑ p ∈ s, (p : ℝ)⁻¹) ≤ ∫ t in Ioi Y, g t := by
  classical
  rw [reciprocal_sum_eq_count_integral s hy hm]
  have hstep (p : ℕ) (hp : p ∈ s) : IntegrableOn
      ((Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹)) (Ioi Y) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioi).2
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (hy.trans_le (hm p hp))).congr_fun
        (fun t ht => (inv_sq_eq t ((hy.trans_le (hm p hp)).trans ht).le).symm)
        measurableSet_Ioi
  have hsum : IntegrableOn
      (fun t => ∑ p ∈ s, (Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹) t)
      (Ioi Y) := integrable_finsetSum s hstep
  exact setIntegral_mono_on hsum hg measurableSet_Ioi hcount

#print axioms reciprocal_le_integral_envelope

/-- Restricted bound from separate integrated envelopes for the square
and fourth-power primes. The count bounds may be supplied by the large
sieve; no assumption states the desired least-prime conclusion. -/
theorem exp482_from_count_envelopes
    (s s3 s5 : Finset ℕ) (q : ℕ)
    (hs : insert q (s3 ∪ s5) = s) (hq : q ∉ s3 ∪ s5)
    (hd : Disjoint s3 s5)
    (hlog : Real.log 2 ≤
      (∑ p ∈ s, (p : ℝ)⁻¹) + ∑ p ∈ s, 1 / ((p : ℝ) * ((p : ℝ)-1)))
    (hsmall : ∀ t : ℝ, Real.exp (241/5) ≤ t →
      t⁻¹ + 1/(t-1) ≤ (1 : ℝ)/10^8)
    (env : ℕ → ℝ → ℝ)
    (henv : (∀ p ∈ s, Real.exp (241/5) ≤ (p : ℝ)) →
      ∀ j ∈ ({3,5} : Finset ℕ),
        IntegrableOn (env j) (Ioi (Real.exp (241/5))) ∧
        (∀ t ∈ Ioi (Real.exp (241/5)),
          (∑ p ∈ (if j = 3 then s3 else s5),
            (Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹) t) ≤ env j t))
    (harea : (∫ t in Ioi (Real.exp (241/5)), env 3 t) +
      (∫ t in Ioi (Real.exp (241/5)), env 5 t) + (1 : ℝ)/10^8 ≤
        (692870222025058 : ℝ) / 10^15) :
    ∃ p ∈ s, (p : ℝ) < Real.exp (241/5) := by
  apply exp482_of_sieve
  intro hmin
  let Y := Real.exp (241/5)
  have hy : 0 < Y := Real.exp_pos _
  have hin : s3 ∪ s5 ⊆ s := by
    rw [← hs]
    exact Finset.subset_insert _ _
  have hqY : Y ≤ (q : ℝ) := hmin q (by rw [← hs]; simp)
  have h3 := henv hmin 3 (by simp)
  have h5 := henv hmin 5 (by simp)
  have hc3 := reciprocal_le_integral_envelope s3 hy
    (fun p hp => hmin p (hin (Finset.mem_union_left _ hp))) (env 3) h3.1
    (by simpa using h3.2)
  have hc5 := reciprocal_le_integral_envelope s5 hy
    (fun p hp => hmin p (hin (Finset.mem_union_right _ hp))) (env 5) h5.1
    (by simpa using h5.2)
  -- For the discrete correction use the least prime, not a rounded real cutoff.
  let m := s.min' ⟨q, by rw [← hs]; simp⟩
  have hm : m ∈ s := Finset.min'_mem _ _
  have hmY : Y ≤ (m : ℝ) := hmin m hm
  have hYm : (2 : ℝ) < Y := by
    calc
      2 < Real.exp (1 : ℝ) := by
        rw [← Real.log_lt_log_iff (by norm_num) (Real.exp_pos _), Real.log_exp]
        linarith [Real.log_two_lt_d9]
      _ ≤ Y := Real.exp_le_exp.mpr (by norm_num)
  have hm2 : 1 < m := by
    have : (1 : ℝ) < m := by linarith
    exact_mod_cast this
  have hcorr := reciprocal_correction_bound s m hm2 (fun p hp => Finset.min'_le _ _ hp)
  have hqm : (q : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := by
    have hh : (0 : ℝ) < m := by linarith
    exact inv_anti₀ hh (by exact_mod_cast Finset.min'_le s q (by rw [← hs]; simp))
  have hsmall' := hsmall m hmY
  rw [← hs, Finset.sum_insert hq, Finset.sum_union hd] at hlog
  rw [hs] at hlog
  linarith only [hc3, hc5, hcorr, hqm, hsmall', harea, hlog]

#print axioms exp482_from_count_envelopes

theorem exp482_small_terms {t : ℝ} (ht : Real.exp (241/5) ≤ t) :
    t⁻¹ + 1/(t-1) ≤ (1 : ℝ)/10^8 := by
  have h10 : Real.log 10 < (3 : ℝ) := by
    have h2 := Real.log_two_lt_d9
    have h16 : Real.log 10 ≤ Real.log ((2 : ℝ)^4) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h16
    norm_num at h16
    linarith
  have he : (10 : ℝ)^10 ≤ Real.exp (241/5) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_pow]
    norm_num
    linarith
  have ht' : (10 : ℝ)^10 ≤ t := he.trans ht
  have a : t⁻¹ ≤ ((10 : ℝ)^10)⁻¹ := inv_anti₀ (by positivity) ht'
  have b : 1/(t-1) ≤ 1/((10 : ℝ)^10-1) := by
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) (sub_le_sub_right ht' 1)
  linarith [a,b, show ((10 : ℝ)^10)⁻¹ + 1/((10 : ℝ)^10-1) ≤ 1/10^8 by norm_num]

#print axioms exp482_small_terms

end OPN

