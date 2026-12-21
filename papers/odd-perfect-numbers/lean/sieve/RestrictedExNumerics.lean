import RestrictedExIntegrals

open Set MeasureTheory
namespace OPNTable

theorem p50916 : ((50916:ℝ)/1000)^(-(199/200):ℝ) < ((NewBounds.power 50916:ℝ)+1)/1000000000000000 := by
  have hv : NewBounds.goodPower 50916 = true := by native_decide
  simpa [NewBounds.D,NewBounds.U] using (NewBounds.goodPower_bounds (by decide : 0<50916) hv).2

theorem p51390 : ((51390:ℝ)/1000)^(-(199/200):ℝ) < ((NewBounds.power 51390:ℝ)+1)/1000000000000000 := by
  have hv : NewBounds.goodPower 51390 = true := by native_decide
  simpa [NewBounds.D,NewBounds.U] using (NewBounds.goodPower_bounds (by decide : 0<51390) hv).2

theorem p103266 : ((103266:ℝ)/1000)^(-(199/200):ℝ) < ((NewBounds.power 103266:ℝ)+1)/1000000000000000 := by
  have hv : NewBounds.goodPower 103266 = true := by native_decide
  simpa [NewBounds.D,NewBounds.U] using (NewBounds.goodPower_bounds (by decide : 0<103266) hv).2

theorem p103740 : ((103740:ℝ)/1000)^(-(199/200):ℝ) < ((NewBounds.power 103740:ℝ)+1)/1000000000000000 := by
  have hv : NewBounds.goodPower 103740 = true := by native_decide
  simpa [NewBounds.D,NewBounds.U] using (NewBounds.goodPower_bounds (by decide : 0<103740) hv).2

theorem p51916 : (NewBounds.power 51916:ℝ)/1000000000000000 ≤ ((51916:ℝ)/1000)^(-(199/200):ℝ) := by
  have hv : NewBounds.goodPower 51916 = true := by native_decide
  simpa [NewBounds.D,NewBounds.U] using (NewBounds.goodPower_bounds (by decide : 0<51916) hv).1

theorem p52390 : (NewBounds.power 52390:ℝ)/1000000000000000 ≤ ((52390:ℝ)/1000)^(-(199/200):ℝ) := by
  have hv : NewBounds.goodPower 52390 = true := by native_decide
  simpa [NewBounds.D,NewBounds.U] using (NewBounds.goodPower_bounds (by decide : 0<52390) hv).1

noncomputable def exceptionBaselineTotal : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), OPN.sieveK j*OPN.sieveA *
    ((967/20+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1))
noncomputable def exceptionLossTotal : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), OPN.sieveK j*OPN.sieveA*(exceptionLoss j/(1-exceptionLoss j)) *
    ((2*(967/20)+4+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1))
noncomputable def exceptionSavingTotal : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), (99999/100000:ℝ)*OPN.sieveK j *
    (1+(967/20+OPN.sieveH j))^(-(399/200):ℝ)

theorem exception_main_arithmetic :
    exceptionBaselineTotal+exceptionLossTotal+1/1000+1/10^8-exceptionSavingTotal <
      (69314/100000:ℝ) := by
  have h₁ := p50916
  have h₂ := p51390
  have h₃ := p103266
  have h₄ := p103740
  have h₅ : (NewBounds.power 51916:ℝ)/1000000000000000 / (51916/1000:ℝ) ≤
      (51916/1000:ℝ)^(-(399/200):ℝ) := by
    rw [show (-(399/200):ℝ) = -(199/200)-1 by norm_num,
      Real.rpow_sub (by norm_num : 0 < (51916/1000:ℝ)), Real.rpow_one]
    exact div_le_div_of_nonneg_right p51916 (by norm_num)
  have h₆ : (NewBounds.power 52390:ℝ)/1000000000000000 / (52390/1000:ℝ) ≤
      (52390/1000:ℝ)^(-(399/200):ℝ) := by
    rw [show (-(399/200):ℝ) = -(199/200)-1 by norm_num,
      Real.rpow_sub (by norm_num : 0 < (52390/1000:ℝ)), Real.rpow_one]
    exact div_le_div_of_nonneg_right p52390 (by norm_num)
  have hv : NewBounds.power 50916 = 20029955921555 ∧
      NewBounds.power 51390 = 19846127421472 ∧
      NewBounds.power 103266 = 9910884883999 ∧
      NewBounds.power 103740 = 9865826814663 ∧
      NewBounds.power 51916 = 19646051689540 ∧
      NewBounds.power 52390 = 19469188212256 := by native_decide
  rw [hv.1] at h₁
  rw [hv.2.1] at h₂
  rw [hv.2.2.1] at h₃
  rw [hv.2.2.2.1] at h₄
  rw [hv.2.2.2.2.1] at h₅
  rw [hv.2.2.2.2.2] at h₆
  norm_num [exceptionBaselineTotal, exceptionLossTotal, exceptionSavingTotal,
    OPN.sieveK, OPN.sieveA, OPN.sieveH, exceptionLoss, Finset.sum_insert] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

#print axioms exception_main_arithmetic
end OPNTable

namespace OPNTable
open NewBounds

theorem integrated_exception_count {j : ℕ} {count : ℕ → ℝ → ℝ}
    (h : ExCountInput count) (hj : j=3∨j=5)
    (s : Finset ℕ) (hmin : ∀ p∈s,cutoffYEx≤(p:ℝ))
    (hc : ∀ t∈Ioi cutoffYEx, count j t=((s.filter (fun p : ℕ => (p:ℝ)<t)).card:ℝ)) :
    (∑ p∈s,(p:ℝ)⁻¹) ≤
      OPN.sieveK j*OPN.sieveA*((967/20+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1)) +
      OPN.sieveK j*OPN.sieveA*(exceptionLoss j/(1-exceptionLoss j)) *
        ((2*(967/20)+4+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1)) +
      10*Real.exp (-2)*(Real.sqrt cutoffYEx)⁻¹ -
      (99999/100000:ℝ)*OPN.sieveK j*(1+(967/20+OPN.sieveH j))^(-(399/200):ℝ) := by
  have hh := integrate_modelEx h hj s hmin hc
  rw [baselineEx_integral j hj,loss_integralEx j hj,exception_integralEx] at hh
  exact le_trans hh (by
    change _ ≤ _
    have hs := saving_integral_lowerEx j hj
    unfold sieveAEx OPN.sieveA at *
    linarith only [hs])

theorem exception_budget {N q : ℕ} {E : Finset ℕ} (hN : N≠0)
    (hperf : ArithmeticFunction.sigma 1 N=2*N) (hq : q∈N.primeFactors)
    (hmin : ∀ p∈N.primeFactors, cutoffYEx≤(p:ℝ))
    (hSum : ∑ p∈E,(p:ℝ)⁻¹≤1/1000)
    {s3 s5 : Finset ℕ}
    (hs : s3∪s5 = N.primeFactors\insert q E) (hd : Disjoint s3 s5) :
    Real.log 2 ≤ (∑ p∈s3,(p:ℝ)⁻¹)+(∑ p∈s5,(p:ℝ)⁻¹)+(1/1000+1/10^20+1/(10^20-1)) := by
  classical
  let r := N.primeFactors.filter (fun p => p∈insert q E)
  have hR : r.erase q⊆E := by
    intro p hp
    obtain ⟨hpq,hr⟩ := Finset.mem_erase.mp hp
    exact (Finset.mem_insert.mp (Finset.mem_filter.mp hr).2).resolve_left hpq
  have hE' := (Finset.sum_le_sum_of_subset_of_nonneg hR
    (fun p _ _ => by positivity : ∀ p∈E, p∉r.erase q → 0≤(p:ℝ)⁻¹)).trans hSum
  have hqR : q∈r := Finset.mem_filter.mpr ⟨hq,Finset.mem_insert_self _ _⟩
  have hq' := inv_anti₀ (by norm_num : (0:ℝ)<10^20) (exp4835_ge_1e20.trans (hmin q hq))
  have hEr : (∑ p∈r,(p:ℝ)⁻¹)≤1/1000+1/10^20 := by
    rw [← Finset.insert_erase hqR,Finset.sum_insert (Finset.notMem_erase _ _)]
    linarith only [hE',hq']
  have hsplit := Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p∈insert q E) (fun p : ℕ => (p:ℝ)⁻¹)
  have hfilter : N.primeFactors.filter (fun p => p∉insert q E) = N.primeFactors\insert q E := by
    ext p; simp
  rw [hfilter,← hs,Finset.sum_union hd] at hsplit
  have hc := OPN.reciprocal_correction_bound N.primeFactors (10^20) (by norm_num)
    (fun p hp => by exact_mod_cast exp4835_ge_1e20.trans (hmin p hp))
  norm_num only [Nat.cast_ofNat,show (10:ℝ)^20=100000000000000000000 by norm_num] at hc
  have hperfL := OPN.perfect_log_abundancy hN hperf
  change (∑ p∈r,(p:ℝ)⁻¹)+((∑ p∈s3,(p:ℝ)⁻¹)+(∑ p∈s5,(p:ℝ)⁻¹)) = _ at hsplit
  linarith only [hperfL,hc,hsplit,hEr]

theorem exception_small_total :
    20*Real.exp (-2)*(Real.sqrt cutoffYEx)⁻¹+1/10^20+1/(10^20-1) ≤ (1/10^8:ℝ) := by
  have hs := Real.sqrt_le_sqrt exp4835_ge_1e20
  change Real.sqrt ((10:ℝ)^20) ≤ Real.sqrt cutoffYEx at hs
  rw [show (10:ℝ)^20=((10:ℝ)^10)^2 by ring,Real.sqrt_sq (by norm_num)] at hs
  have hi := inv_anti₀ (by norm_num : (0:ℝ)<10^10) hs
  have hE := (Real.exp_le_one_iff.mpr (by norm_num : (-2:ℝ)≤0))
  have hh := mul_le_mul hE hi (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ)≤1)
  norm_num at hh ⊢
  linarith only [hh]

/-- Proof A with exceptional nonspecial primes of total reciprocal mass
at most 0.001. The two analytic inputs are explicit hypotheses. -/
theorem restricted_least_prime_4835
    (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hq : q∈N.primeFactors)
    {E : Finset ℕ} (hE : E⊆N.primeFactors)
    (he : ∀ p∈N.primeFactors, p∉insert q E → N.factorization p=2 ∨ N.factorization p=4)
    (hSum : ∑ p∈E,(p:ℝ)⁻¹≤1/1000) :
    ∃ p∈N.primeFactors, (p:ℝ)<Real.exp (967/20) := by
  classical
  by_contra! hmin
  let s3 := N.primeFactors.filter (fun p => p∉insert q E ∧ N.factorization p=2)
  let s5 := N.primeFactors.filter (fun p => p∉insert q E ∧ N.factorization p=4)
  have hs : s3∪s5 = N.primeFactors\insert q E := by
    ext p
    simp only [s3,s5,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hp,hne⟩
      rcases he p hp hne with ha|ha
      · exact Or.inl ⟨hp,hne,ha⟩
      · exact Or.inr ⟨hp,hne,ha⟩
  have hd : Disjoint s3 s5 := by
    rw [Finset.disjoint_left]
    intro p h3 h5
    have ha := (Finset.mem_filter.mp h3).2.2
    have hb := (Finset.mem_filter.mp h5).2.2
    omega
  have hcap (p : ℕ) (hp : p∈N.primeFactors) (hne : p∉insert q E) : N.factorization p≤4 := by
    rcases he p hp hne with h|h <;> omega
  have hc : ExCountInput (fun j t => ((OPN.generalPrimes N (insert q E) j t).card:ℝ)) :=
    fun j hj t ht => exception_count_envelope hRR hLS hN hperf ho hq hE hcap hmin hSum hj ht
  have h3 := integrated_exception_count hc (j := 3) (Or.inl rfl) s3
    (fun p hp => hmin p (Finset.mem_filter.mp hp).1) (by
      intro t ht
      norm_num [OPN.generalPrimes,s3,Finset.filter_filter,and_assoc])
  have h5 := integrated_exception_count hc (j := 5) (Or.inr rfl) s5
    (fun p hp => hmin p (Finset.mem_filter.mp hp).1) (by
      intro t ht
      norm_num [OPN.generalPrimes,s5,Finset.filter_filter,and_assoc])
  have hBound := exception_budget hN hperf hq hmin hSum hs hd
  have hArithmetic := exception_main_arithmetic
  simp [exceptionBaselineTotal,exceptionLossTotal,exceptionSavingTotal,Finset.sum_insert] at hArithmetic
  linarith only [h3,h5,hBound,hArithmetic,exception_small_total,Real.log_two_gt_d9]

#print axioms restricted_least_prime_4835
end OPNTable
