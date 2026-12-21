import PowerBounds
import RestrictedFinish

open MeasureTheory Set
namespace OPNTable

def restrictedPoints : List ℕ := [50766,51240,102966,103440,51766,52240]

def bracketsOK : Bool :=
  restrictedPoints.all fun x =>
    let y := NewBounds.power x
    decide (y^200*x^199 ≤ NewBounds.D^200*NewBounds.U^199 ∧
      NewBounds.D^200*NewBounds.U^199 < (y+1)^200*x^199)

theorem checked_restricted_brackets : bracketsOK = true := by native_decide

theorem restricted_power {x : ℕ} (hx : x ∈ restrictedPoints) :
    (NewBounds.power x : ℝ)/NewBounds.D ≤
      ((x:ℝ)/NewBounds.U)^(-(199/200):ℝ) ∧
      ((x:ℝ)/NewBounds.U)^(-(199/200):ℝ) <
        ((NewBounds.power x:ℝ)+1)/NewBounds.D := by
  have h := List.all_eq_true.mp checked_restricted_brackets x hx
  have h' := of_decide_eq_true h
  have hpos : 0 < x := by
    simp [restrictedPoints] at hx
    omega
  exact inverse_power_bracket hpos h'.1 h'.2

#print axioms checked_restricted_brackets
#print axioms restricted_power
end OPNTable

namespace OPNTable
theorem p50766 : ((50766:ℝ)/1000)^(-(199/200):ℝ) <
    ((NewBounds.power 50766:ℝ)+1)/1000000000000000 := by
  simpa [NewBounds.U,NewBounds.D] using (restricted_power (x := 50766) (by decide)).2

theorem p51240 : ((51240:ℝ)/1000)^(-(199/200):ℝ) <
    ((NewBounds.power 51240:ℝ)+1)/1000000000000000 := by
  simpa [NewBounds.U,NewBounds.D] using (restricted_power (x := 51240) (by decide)).2

theorem p102966 : ((102966:ℝ)/1000)^(-(199/200):ℝ) <
    ((NewBounds.power 102966:ℝ)+1)/1000000000000000 := by
  simpa [NewBounds.U,NewBounds.D] using (restricted_power (x := 102966) (by decide)).2

theorem p103440 : ((103440:ℝ)/1000)^(-(199/200):ℝ) <
    ((NewBounds.power 103440:ℝ)+1)/1000000000000000 := by
  simpa [NewBounds.U,NewBounds.D] using (restricted_power (x := 103440) (by decide)).2

theorem p51766 : (NewBounds.power 51766:ℝ)/1000000000000000 ≤
    ((51766:ℝ)/1000)^(-(199/200):ℝ) := by
  simpa [NewBounds.U,NewBounds.D] using (restricted_power (x := 51766) (by decide)).1

theorem p52240 : (NewBounds.power 52240:ℝ)/1000000000000000 ≤
    ((52240:ℝ)/1000)^(-(199/200):ℝ) := by
  simpa [NewBounds.U,NewBounds.D] using (restricted_power (x := 52240) (by decide)).1
end OPNTable

namespace OPNTable
noncomputable def restrictedBaselineTotal : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), OPN.sieveK j*OPN.sieveA *
    ((241/5+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1))
noncomputable def restrictedLossTotal : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), OPN.sieveK j*OPN.sieveA*(OPN.smallLoss j/(1-OPN.smallLoss j)) *
    ((2*(241/5)+4+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1))
noncomputable def restrictedSavingTotal : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), (99999/100000:ℝ)*OPN.sieveK j *
    (1+(241/5+OPN.sieveH j))^(-(399/200):ℝ)

theorem restricted_main_arithmetic :
    restrictedBaselineTotal+restrictedLossTotal+1/10^8-restrictedSavingTotal <
      (69314/100000:ℝ) := by
  have h₁ := p50766
  have h₂ := p51240
  have h₃ := p102966
  have h₄ := p103440
  have h₅ : (NewBounds.power 51766:ℝ)/1000000000000000 / (51766/1000:ℝ) ≤
      (51766/1000:ℝ)^(-(399/200):ℝ) := by
    rw [show (-(399/200):ℝ) = -(199/200)-1 by norm_num,
      Real.rpow_sub (by norm_num : 0 < (51766/1000:ℝ)), Real.rpow_one]
    exact div_le_div_of_nonneg_right p51766 (by norm_num)
  have h₆ : (NewBounds.power 52240:ℝ)/1000000000000000 / (52240/1000:ℝ) ≤
      (52240/1000:ℝ)^(-(399/200):ℝ) := by
    rw [show (-(399/200):ℝ) = -(199/200)-1 by norm_num,
      Real.rpow_sub (by norm_num : 0 < (52240/1000:ℝ)), Real.rpow_one]
    exact div_le_div_of_nonneg_right p52240 (by norm_num)
  have hv : NewBounds.power 50766 = 20088842752512 ∧
      NewBounds.power 51240 = 19903934073721 ∧
      NewBounds.power 102966 = 9939616480934 ∧
      NewBounds.power 103440 = 9894296729322 ∧
      NewBounds.power 51766 = 19702694118821 ∧
      NewBounds.power 52240 = 19524811403333 := by native_decide
  rw [hv.1] at h₁
  rw [hv.2.1] at h₂
  rw [hv.2.2.1] at h₃
  rw [hv.2.2.2.1] at h₄
  rw [hv.2.2.2.2.1] at h₅
  rw [hv.2.2.2.2.2] at h₆
  norm_num [restrictedBaselineTotal, restrictedLossTotal, restrictedSavingTotal,
    OPN.sieveK, OPN.sieveA, OPN.sieveH, OPN.smallLoss, Finset.sum_insert] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

#print axioms restricted_main_arithmetic
end OPNTable

open MeasureTheory Set
namespace OPNTable
theorem integrated_count_bound {N j : ℕ} {count : ℕ → ℝ → ℝ}
    (h : OPN.RestrictedSieveInput N count) (hj : j=3 ∨ j=5)
    (s : Finset ℕ) (hmin : ∀ p ∈ s, OPN.cutoffY ≤ (p:ℝ))
    (hc : ∀ t ∈ Ioi OPN.cutoffY, count j t =
      ((s.filter (fun p : ℕ => (p:ℝ) < t)).card:ℝ)) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤
      OPN.sieveK j*OPN.sieveA*((241/5+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1)) +
      OPN.sieveK j*OPN.sieveA*(OPN.smallLoss j/(1-OPN.smallLoss j)) *
        ((2*(241/5)+4+OPN.sieveH j)^(1-399/200:ℝ)/(399/200-1)) +
      10*Real.exp (-2)*(Real.sqrt OPN.cutoffY)⁻¹ -
      (99999/100000:ℝ)*OPN.sieveK j*(1+(241/5+OPN.sieveH j))^(-(399/200):ℝ) := by
  have hh := OPN.integrate_model h hj s hmin hc
  rw [OPN.baseline_integral j hj, OPN.loss_integral j hj, OPN.exception_integral] at hh
  linarith only [hh,OPN.saving_integral_lower j hj]

theorem restricted_bound_from_published_sieve
    {N q : ℕ} (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (hq : q ∈ N.primeFactors)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q →
      N.factorization p = 2 ∨ N.factorization p = 4)
    (hSieve : (∀ p ∈ N.primeFactors, OPN.cutoffY ≤ (p:ℝ)) →
      OPN.RestrictedSieveInput N (fun j t => ((N.primeFactors.filter
        (fun p : ℕ => p ≠ q ∧ N.factorization p = j-1 ∧ (p:ℝ) < t)).card:ℝ))) :
    ∃ p ∈ N.primeFactors, (p:ℝ) < OPN.cutoffY := by
  classical
  by_contra! hmin
  let s3 := N.primeFactors.filter (fun p => p ≠ q ∧ N.factorization p=2)
  let s5 := N.primeFactors.filter (fun p => p ≠ q ∧ N.factorization p=4)
  have hs : insert q (s3 ∪ s5) = N.primeFactors := by
    ext p
    simp only [s3,s5,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (rfl | h | h)
      · exact hq
      · exact h.1
      · exact h.1
    · intro hp
      by_cases he : p=q
      · exact Or.inl he
      · rcases hexp p hp he with ha | ha
        · exact Or.inr (Or.inl ⟨hp,he,ha⟩)
        · exact Or.inr (Or.inr ⟨hp,he,ha⟩)
  have hq' : q ∉ s3 ∪ s5 := by simp [s3,s5]
  have hd : Disjoint s3 s5 := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have ha := (Finset.mem_filter.mp hp).2.2
    have hb := (Finset.mem_filter.mp hp').2.2
    omega
  have h3 := integrated_count_bound (hSieve hmin) (j := 3) (Or.inl rfl) s3
    (fun p hp => hmin p (Finset.mem_filter.mp hp).1) (by
      intro t ht
      norm_num [s3,Finset.filter_filter,and_assoc])
  have h5 := integrated_count_bound (hSieve hmin) (j := 5) (Or.inr rfl) s5
    (fun p hp => hmin p (Finset.mem_filter.mp hp).1) (by
      intro t ht
      norm_num [s5,Finset.filter_filter,and_assoc])
  have hb : (∑ p ∈ s3, (p:ℝ)⁻¹)+(∑ p ∈ s5, (p:ℝ)⁻¹) ≤
      (restrictedBaselineTotal+restrictedLossTotal-restrictedSavingTotal)+
        20*Real.exp (-2)*(Real.sqrt OPN.cutoffY)⁻¹ := by
    simp [restrictedBaselineTotal,restrictedLossTotal,restrictedSavingTotal,Finset.sum_insert]
    linarith only [h3,h5]
  have hl := OPN.correction_budget_split hq hmin s3 s5 hs hq' hd hN hperf hb
  have hlt := restricted_main_arithmetic
  linarith only [hl,hlt,Real.log_two_gt_d9]

#print axioms restricted_bound_from_published_sieve
end OPNTable
