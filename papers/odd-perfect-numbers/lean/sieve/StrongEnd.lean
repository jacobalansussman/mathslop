import StrongTail

open Set MeasureTheory
namespace NewBounds

noncomputable def strong_mainAndTail (t : ℝ) : ℝ :=
  if t≤strong_gridT 311 then strong_cumulativeEnvelope 0 311 t else strong_tailEnvelope t

theorem strong_mainAndTail_integrable :
    IntegrableOn strong_mainAndTail (Ioi (strong_gridT 0)) ∧
    (∫ t in Ioi (strong_gridT 0), strong_mainAndTail t) =
      strong_partialArea 0 311+(∫ t in Ioi (strong_gridT 311),strong_tailEnvelope t) := by
  have hA := strong_cumulative_integral (i := 0) (by decide) (n := 311) le_rfl
  have hx : 0<strong_gridT 311 := Real.exp_pos _
  have hlog : 0<Real.log (strong_gridT 311)+0 := by
    rw [strong_gridT,Real.log_exp,add_zero]
    linarith only [strong_terminal_large]
  have hI := OPN.shifted_log_tail_integrable hx hlog (by norm_num : (1:ℝ)<399/200)
  have hG : IntegrableOn strong_tailEnvelope (Ioi (strong_gridT 311)) := by
    have hh := hI.const_mul (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))
    have heq : strong_tailEnvelope = fun t : ℝ =>
        (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))*(t⁻¹*(Real.log t+0)^(-(399/200):ℝ)) := by
      funext t
      simp [strong_tailEnvelope]
      ring
    rw [heq]
    exact hh
  have ht : strong_gridT 0≤strong_gridT 311 := Real.exp_le_exp.mpr (strong_xGrid_mono (Nat.zero_le _) le_rfl)
  have he : Ioc (strong_gridT 0) (strong_gridT 311) ∪ Ioi (strong_gridT 311) = Ioi (strong_gridT 0) := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans_lt h
    · intro h
      by_cases hh : x≤strong_gridT 311
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr (lt_of_not_ge hh)
  have hdis : Disjoint (Ioc (strong_gridT 0) (strong_gridT 311)) (Ioi (strong_gridT 311)) := by
    rw [Set.disjoint_left]
    exact fun _ a b => a.2.not_gt b
  have hl : ∀ t∈Ioc (strong_gridT 0) (strong_gridT 311), strong_mainAndTail t = strong_cumulativeEnvelope 0 311 t :=
    fun t ht => if_pos ht.2
  have hr : ∀ t∈Ioi (strong_gridT 311), strong_mainAndTail t = strong_tailEnvelope t :=
    fun t ht => if_neg (not_le.mpr ht)
  have hL := hA.1.congr_fun (fun t ht => (hl t ht).symm) measurableSet_Ioc
  have hR := hG.congr_fun (fun t ht => (hr t ht).symm) measurableSet_Ioi
  constructor
  · exact he ▸ hL.union hR
  · have hh := setIntegral_union hdis measurableSet_Ioi hL hR
    rw [he,setIntegral_congr_fun measurableSet_Ioc hl,setIntegral_congr_fun measurableSet_Ioi hr,hA.2] at hh
    exact hh

theorem strong_broad_full_envelope (hRR : OPNTable.RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ j, (j=3∨j=5) → ∀ k < 311, strong_actualMass N j k≤strong_signedMass j k)
    {t : ℝ} (ht : t∈Ioi (strong_gridT 0)) :
    OPN.weightedCount (strong_selectedMode N q 1 E) t ≤
      strong_mainAndTail t+2*t^(-(3/2):ℝ)-strong_savingTerm t := by
  classical
  unfold strong_mainAndTail strong_savingTerm
  split_ifs with h
  · exact strong_cumulative_mode1_subtraction (q := q) (E := E) hRR hLS hN hperf ho le_rfl hmin hMass ⟨ht,h⟩
  · have ht0 : 0<t := (Real.exp_pos _).trans ht
    have h3 := strong_tail_pointwise (q := q) (E := E) hRR hLS hN hperf ho (Or.inl rfl) hmin (le_of_lt (lt_of_not_ge h))
    have h5 := strong_tail_pointwise (q := q) (E := E) hRR hLS hN hperf ho (Or.inr rfl) hmin (le_of_lt (lt_of_not_ge h))
    have hsub : (strong_selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)<t) ⊆
        (strong_selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)≤t) := by
      intro p hp
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨ha,hb.le⟩
    rw [OPN.weightedCount_eq_card]
    have hc : (((strong_selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)<t)).card:ℝ) ≤
        ((OPN.countMode N q 3 1 E t).card:ℝ)+((OPN.countMode N q 5 1 E t).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq strong_selected_count_split
    apply (mul_le_mul_of_nonneg_right (hc.trans (add_le_add h3 h5)) (inv_nonneg.mpr (sq_nonneg t))).trans
    apply le_of_eq
    have he : t^(-(3/2):ℝ)=Real.sqrt t/t^2 := by
      rw [show (-(3/2):ℝ)=(1/2)-((2:ℕ):ℝ) by norm_num,Real.rpow_sub ht0,Real.rpow_natCast,← Real.sqrt_eq_rpow]
    rw [he]
    unfold strong_tailEnvelope
    simp only [Finset.sum_insert,Finset.mem_singleton,show (3:ℕ)≠5 by decide,not_false_eq_true,Finset.sum_singleton]
    field_simp [ht0.ne'] <;> ring

theorem strong_exceptional_mass_and_log_correction {N q : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hclass : ∀ p∈N.primeFactors, p≠q → p∉E → 3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1)
    (hE : ∑ p∈E, (p:ℝ)⁻¹≤3/1000) :
    Real.log 2 ≤ (∑ p∈strong_selectedMode N q 1 E,(p:ℝ)⁻¹)+ (3/1000+1/10^20+1/(10^20-1)) := by
  classical
  let s := strong_selectedMode N q 1 E
  have he : s=(N.primeFactors.erase q)\E := by
    unfold s strong_selectedMode
    rw [OPN.broadAssigned_partition hclass]
    simp [Nat.mod_one]
  have hs : s⊆N.primeFactors := by
    rw [he]
    exact Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  let r := N.primeFactors\s
  have hR : r.erase q⊆E := by
    intro p hp
    obtain ⟨hpq,hpr⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpN,hps⟩ := Finset.mem_sdiff.mp hpr
    by_contra hpE
    exact hps (he.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hpq,hpN⟩,hpE⟩)
  have hh := (Finset.sum_le_sum_of_subset_of_nonneg hR
    (fun p _ _ => by positivity : ∀ p∈E, p∉r.erase q → 0≤(p:ℝ)⁻¹)).trans hE
  have hRmass : (∑ p∈r,(p:ℝ)⁻¹)≤3/1000+1/10^20 := by
    by_cases hq : q∈r
    · have hqN := (Finset.mem_sdiff.mp hq).1
      have hqL := inv_anti₀ (by norm_num : (0:ℝ)<10^20) (strong_log_min_prime_large hmin hqN)
      rw [← Finset.insert_erase hq,Finset.sum_insert (Finset.notMem_erase _ _)]
      linarith only [hh,hqL]
    · rw [Finset.erase_eq_of_notMem hq] at hh
      linarith only [hh,show (0:ℝ)≤1/10^20 by positivity]
  have hsum : (∑ p∈r,(p:ℝ)⁻¹)+(∑ p∈s,(p:ℝ)⁻¹) = ∑ p∈N.primeFactors,(p:ℝ)⁻¹ := Finset.sum_sdiff hs
  have hcor := OPN.reciprocal_correction_bound N.primeFactors (10^20) (by norm_num)
    (fun p hp => by exact_mod_cast strong_log_min_prime_large hmin hp)
  norm_num only [Nat.cast_ofNat,show (10:ℝ)^20=100000000000000000000 by norm_num] at hcor
  have hperfL := OPN.perfect_log_abundancy hN hperf
  change _ ≤ (∑ p∈s,(p:ℝ)⁻¹)+ _
  linarith only [hperfL,hcor,hsum,hRmass]

#print axioms strong_broad_full_envelope
#print axioms strong_exceptional_mass_and_log_correction
end NewBounds

namespace NewBounds

theorem strong_error_and_exception_budget :
    (4/10^10:ℝ)+(3/1000+1/10^20+1/(10^20-1)) ≤ (strong_traceBudget:ℝ)/D := by
  have h : strong_traceBudget=3000010000000 := by native_decide
  rw [h]
  norm_num [D]

/-- Proof B: above exp(50.5), the unassigned nonspecial primes must
have reciprocal mass strictly above 0.001. External analytic inputs
are stated as hypotheses; all finite computation is checked. -/
theorem strong_least_prime_505_or_exceptional_mass
    (hRR : OPNTable.RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N)
    (hmin : ∀ p∈N.primeFactors, Real.exp (6332/125)≤(p:ℝ)) :
    (3/1000:ℝ) < ∑ p ∈ N.primeFactors.filter (fun p =>
      p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1), (p:ℝ)⁻¹ := by
  classical
  by_contra! hE
  let E := N.primeFactors.filter (fun p =>
    p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1)
  have hClass (p : ℕ) (hp : p∈N.primeFactors) (hq : p≠q) (he : p∉E) :
      3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1 := by
    by_contra! h
    exact he (Finset.mem_filter.mpr ⟨hp,hq,h⟩)
  have hmin' (p : ℕ) (hp : p∈N.primeFactors) : (6332/125:ℝ)≤Real.log (p:ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (6332/125)) (hmin p hp)
    rwa [Real.log_exp] at h
  have hGrid := strong_broad_actual_grid_induction (q := q) (E := E) hRR hLS hN hperf ho
    hmin' hClass hE
  have hMass (j : ℕ) (hj : j=3∨j=5) (k : ℕ) (hk : k<311) :
      strong_actualMass N j k≤strong_signedMass j k := by
    rcases hj with rfl|rfl
    · simpa [strong_modeMass,strong_actualMass,strong_gridT,strong_broadMode,strong_signedMass,strong_scaledRow,strong_primeMode] using
        (hGrid (1:Fin 3) k hk.le).1
    · simpa [strong_modeMass,strong_actualMass,strong_gridT,strong_broadMode,strong_signedMass,strong_scaledRow,strong_primeMode] using
        (hGrid (2:Fin 3) k hk.le).1
  let s := strong_selectedMode N q 1 E
  have hsub : s⊆N.primeFactors := by
    have he : s=(N.primeFactors.erase q)\E := by
      unfold s strong_selectedMode
      rw [OPN.broadAssigned_partition hClass]
      simp [Nat.mod_one]
    rw [he]
    exact Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  have hY : 0<strong_gridT 0 := Real.exp_pos _
  have hMin : ∀ p∈s, strong_gridT 0≤(p:ℝ) := by
    intro p hp
    simpa only [strong_gridT,strong_xGrid_start] using hmin p (hsub hp)
  have hI := OPN.step_count_integrable s hY hMin
  have hErr : IntegrableOn (fun t : ℝ => 2*t^(-(3/2):ℝ)) (Ioi (strong_gridT 0)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) hY).const_mul _
  have hh := setIntegral_mono_on hI ((strong_mainAndTail_integrable.1.add hErr).sub strong_savingTerm_integrable)
    measurableSet_Ioi (fun t ht => strong_broad_full_envelope (q := q) (E := E) hRR hLS hN hperf ho hmin' hMass ht)
  rw [← OPN.reciprocal_sum_eq_count_integral s hY hMin] at hh
  change _ ≤ (∫ t in Ioi (strong_gridT 0), strong_mainAndTail t+2*t^(-(3/2):ℝ)-strong_savingTerm t) at hh
  have hSubEq : (∫ t in Ioi (strong_gridT 0), strong_mainAndTail t+2*t^(-(3/2):ℝ)-strong_savingTerm t) =
      (∫ t in Ioi (strong_gridT 0), strong_mainAndTail t+2*t^(-(3/2):ℝ))-
      (∫ t in Ioi (strong_gridT 0), strong_savingTerm t) := by
    exact integral_sub (strong_mainAndTail_integrable.1.add hErr) strong_savingTerm_integrable
  have hAddEq : (∫ t in Ioi (strong_gridT 0), strong_mainAndTail t+2*t^(-(3/2):ℝ)) =
      (∫ t in Ioi (strong_gridT 0), strong_mainAndTail t)+(∫ t in Ioi (strong_gridT 0), 2*t^(-(3/2):ℝ)) := by
    exact integral_add strong_mainAndTail_integrable.1 hErr
  rw [hSubEq,hAddEq,strong_mainAndTail_integrable.2] at hh
  have herr : (∫ t in Ioi (strong_gridT 0), 2*t^(-(3/2):ℝ)) ≤ 4/10^10 := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) hY,
      show (-(3/2:ℝ)+1)= -(1/2) by norm_num,Real.rpow_neg hY.le,← Real.sqrt_eq_rpow]
    have h := strong_grid_root_inv_bound (n := 0) (by decide)
    linarith only [h]
  have hArea : strong_partialArea 0 311≤(strong_traceArea:ℝ)/D := by
    have h := (hGrid (0:Fin 3) 311 le_rfl).2
    change strong_partialArea 0 311≤(((strong_computedTrace.integrals[0]!)[311]! :ℕ):ℝ)/D at h
    rwa [strong_terminal_grid_value.2.2] at h
  have hPerf := strong_exceptional_mass_and_log_correction (q := q) (E := E) hN hperf hmin' hClass hE
  apply strong_broad_closes_from_envelopes (M := strong_partialArea 0 311+
    (∫ t in Ioi (strong_gridT 311),strong_tailEnvelope t)+(strong_traceBudget:ℝ)/D)
    (S := ∫ t in Ioi (strong_gridT 0),strong_savingTerm t)
  · linarith only [hh,hPerf,herr,strong_error_and_exception_budget]
  · rw [add_div,add_div]
    linarith only [hArea,strong_broad_tail_rounded]
  · exact strong_broad_saving_rounded

/-- In particular, if there are no exceptional nonspecial primes,
the least prime divisor is strictly below exp(50.5). -/
theorem strong_least_prime_505
    (hRR : OPNTable.RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hclass : ∀ p∈N.primeFactors, p≠q → 3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1) :
    ∃ p∈N.primeFactors, (p:ℝ)<Real.exp (6332/125) := by
  classical
  by_contra! hmin
  have h := strong_least_prime_505_or_exceptional_mass (q := q) hRR hLS hN hperf ho hmin
  have he : N.primeFactors.filter (fun p => p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hq,h3,h5⟩ := Finset.mem_filter.mp hp
    exact (hclass p hp hq).elim h3 h5
  rw [he,Finset.sum_empty] at h
  norm_num at h

#print axioms strong_least_prime_505_or_exceptional_mass
#print axioms strong_least_prime_505
end NewBounds
