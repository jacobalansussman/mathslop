import StrongSlice

open Set MeasureTheory
namespace NewBounds
open OPNTable

noncomputable def strong_gridT (k : ℕ) : ℝ := Real.exp (strong_xGrid k)

noncomputable def strong_selectedMode (N q m : ℕ) (E : Finset ℕ) : Finset ℕ := by
  classical
  exact ((OPN.broadAssigned N q 3 E ∪ OPN.broadAssigned N q 5 E)).filter (fun p => p%m=1%m)

theorem strong_selected_count_split {N q m : ℕ} {E : Finset ℕ} {t : ℝ} :
    ((strong_selectedMode N q m E).filter (fun p : ℕ => (p:ℝ)≤t)).card =
      (OPN.countMode N q 3 m E t).card+(OPN.countMode N q 5 m E t).card := by
  classical
  have hh : (strong_selectedMode N q m E).filter (fun p : ℕ => (p:ℝ)≤t) =
      OPN.countMode N q 3 m E t ∪ OPN.countMode N q 5 m E t := by
    ext p
    simp only [strong_selectedMode,OPN.countMode,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [hh,Finset.card_union_of_disjoint]
  exact (OPN.broadAssigned_disjoint N q E).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

noncomputable def strong_shapeTerm (j i n : ℕ) (t : ℝ) : ℝ :=
  if strong_broadMode i=j then 0 else strong_sliceC j (strong_broadMode i) n *
    (Real.log t+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ)

noncomputable def strong_sliceIntegral (j i n : ℕ) : ℝ :=
  ∫ t in Ioc (strong_gridT n) (strong_gridT (n+1)), t⁻¹*strong_shapeTerm j i n t

theorem strong_slice_integral_bound {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311) :
    strong_sliceIntegral j i n ≤ (strong_integralPart strong_computedTrace j i n:ℝ)/D := by
  by_cases h : strong_broadMode i=j
  · simp [strong_sliceIntegral,strong_shapeTerm,strong_integralPart,h]
  have hY : 0<strong_gridT n := Real.exp_pos _
  have hYB : strong_gridT n≤strong_gridT (n+1) := Real.exp_le_exp.mpr (strong_xGrid_step hn).le
  have hh : 0<Real.log (strong_gridT n)+strong_sliceH j (strong_broadMode i) := by
    rw [strong_gridT,Real.log_exp]
    linarith only [strong_xGrid_min (by omega : n≤311),strong_slice_H_pos hj hi]
  have he : strong_sliceIntegral j i n = strong_sliceC j (strong_broadMode i) n*
     ((strong_xGrid n+strong_sliceH j (strong_broadMode i))^(-(199/200):ℝ)-
       (strong_xGrid (n+1)+strong_sliceH j (strong_broadMode i))^(-(199/200):ℝ))/(199/200) := by
    have hEq : (fun t : ℝ => t⁻¹*strong_shapeTerm j i n t) =
      fun t => strong_sliceC j (strong_broadMode i) n*
        (t⁻¹*(Real.log t+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ)) := by
      funext t
      simp [strong_shapeTerm,h]
      ring
    unfold strong_sliceIntegral
    rw [hEq,integral_const_mul,OPN.shifted_log_window hY hYB hh (by norm_num : (1:ℝ)<399/200)]
    simp only [strong_gridT,Real.log_exp]
    rw [show (1-399/200:ℝ)=-(199/200) by norm_num,
      show (399/200-1:ℝ)=199/200 by norm_num]
    ring
  rw [he]
  exact strong_slice_round_area hj hi hn h

theorem strong_slice_endpoint_bound {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311) :
    strong_shapeTerm j i n (strong_gridT (n+1)) ≤ (strong_endpointPart strong_computedTrace j i n:ℝ)/D := by
  by_cases h : strong_broadMode i=j
  · simp [strong_shapeTerm,strong_endpointPart,h]
  simpa only [strong_shapeTerm,if_neg h,strong_gridT,Real.log_exp] using strong_slice_round_edge hj hi hn h

noncomputable def strong_partialArea (i n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (strong_sliceIntegral 3 i k+strong_sliceIntegral 5 i k)

theorem strong_partialArea_step {i n : ℕ} (hi : i<3) (hn : n<311) :
    strong_partialArea i (n+1)-strong_partialArea i n ≤
      ((strong_integralPart strong_computedTrace 3 i n:ℝ)+strong_integralPart strong_computedTrace 5 i n)/D := by
  unfold strong_partialArea
  rw [Finset.sum_range_succ,add_sub_cancel_left,add_div]
  exact add_le_add (strong_slice_integral_bound (Or.inl rfl) hi hn) (strong_slice_integral_bound (Or.inr rfl) hi hn)

#print axioms strong_partialArea_step
#print axioms strong_slice_endpoint_bound
end NewBounds

namespace NewBounds
open OPNTable

theorem strong_selected_prefix_count (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q i n : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hi : i<3) (hn : n<311) (hmN : strong_broadMode i ∉ N.primeFactors)
    {t : ℝ} (ht : strong_gridT 0≤t) (hEdge : Real.log t≤strong_xGrid (n+1))
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ j, (j=3∨j=5) → ∀ k ≤ n, strong_actualMass N j k≤strong_signedMass j k) :
    (((strong_selectedMode N q (strong_broadMode i) E).filter (fun p : ℕ => (p:ℝ)≤t)).card:ℝ) ≤
      2*Real.sqrt t + t*(strong_shapeTerm 3 i n t+strong_shapeTerm 5 i n t) := by
  have ht' : Real.exp (6332/125)≤t := by simpa only [strong_gridT,strong_xGrid_start] using ht
  have h3 := strong_simplify_count_envelope (q := q) (E := E) hRR hLS hN hperf ho
    (Or.inl rfl) hi hn hmN ht' hEdge hmin (hMass 3 (Or.inl rfl))
  have h5 := strong_simplify_count_envelope (q := q) (E := E) hRR hLS hN hperf ho
    (Or.inr rfl) hi hn hmN ht' hEdge hmin (hMass 5 (Or.inr rfl))
  rw [strong_selected_count_split,Nat.cast_add]
  have hr (j : ℕ) : (if strong_broadMode i=j then 0 else
      strong_sliceC j (strong_broadMode i) n*t*(Real.log t+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ)) =
      t*strong_shapeTerm j i n t := by
    unfold strong_shapeTerm
    split_ifs <;> ring
  rw [hr] at h3 h5
  nlinarith only [h3,h5]

noncomputable def strong_mainEnvelope (i n : ℕ) (t : ℝ) : ℝ :=
  t⁻¹*(strong_shapeTerm 3 i n t+strong_shapeTerm 5 i n t)

theorem strong_mainEnvelope_integrable {i n : ℕ} (hi : i<3) (hn : n<311) :
    IntegrableOn (strong_mainEnvelope i n) (Ioc (strong_gridT n) (strong_gridT (n+1))) := by
  have haux (j : ℕ) (hj : j=3∨j=5) :
      IntegrableOn (fun t => t⁻¹*strong_shapeTerm j i n t) (Ioc (strong_gridT n) (strong_gridT (n+1))) := by
    have hp : 0 < Real.log (strong_gridT n)+strong_sliceH j (strong_broadMode i) := by
      rw [strong_gridT,Real.log_exp]
      linarith only [strong_xGrid_min (by omega : n≤311),strong_slice_H_pos hj hi]
    have h := (OPN.shifted_log_tail_integrable (Real.exp_pos _) hp (by norm_num : (1:ℝ)<399/200)).mono_set
      (show Ioc (strong_gridT n) (strong_gridT (n+1)) ⊆ Ioi (strong_gridT n) from fun _ ht => ht.1)
    by_cases he : strong_broadMode i=j
    · simp [strong_shapeTerm,he]
    · have hh := h.const_mul (strong_sliceC j (strong_broadMode i) n)
      have heq : (fun t : ℝ => t⁻¹*strong_shapeTerm j i n t) =
          fun t => strong_sliceC j (strong_broadMode i) n*(t⁻¹*(Real.log t+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ)) := by
        funext t
        simp [strong_shapeTerm,he]
        ring
      rw [heq]
      exact hh
  have heq : strong_mainEnvelope i n =
      fun t => t⁻¹*strong_shapeTerm 3 i n t+t⁻¹*strong_shapeTerm 5 i n t := by
    funext t
    simp [strong_mainEnvelope,mul_add]
  rw [heq]
  exact (haux 3 (Or.inl rfl)).add (haux 5 (Or.inr rfl))

theorem strong_mainEnvelope_integral {i n : ℕ} (hi : i<3) (hn : n<311) :
    (∫ t in Ioc (strong_gridT n) (strong_gridT (n+1)), strong_mainEnvelope i n t) =
      strong_sliceIntegral 3 i n+strong_sliceIntegral 5 i n := by
  have haux (j : ℕ) (hj : j=3∨j=5) :
      IntegrableOn (fun t => t⁻¹*strong_shapeTerm j i n t) (Ioc (strong_gridT n) (strong_gridT (n+1))) := by
    have hp : 0 < Real.log (strong_gridT n)+strong_sliceH j (strong_broadMode i) := by
      rw [strong_gridT,Real.log_exp]
      linarith only [strong_xGrid_min (by omega : n≤311),strong_slice_H_pos hj hi]
    have h := (OPN.shifted_log_tail_integrable (Real.exp_pos _) hp (by norm_num : (1:ℝ)<399/200)).mono_set
      (show Ioc (strong_gridT n) (strong_gridT (n+1)) ⊆ Ioi (strong_gridT n) from fun _ ht => ht.1)
    by_cases he : strong_broadMode i=j
    · simp [strong_shapeTerm,he]
    · have hh := h.const_mul (strong_sliceC j (strong_broadMode i) n)
      have heq : (fun t : ℝ => t⁻¹*strong_shapeTerm j i n t) =
          fun t => strong_sliceC j (strong_broadMode i) n*(t⁻¹*(Real.log t+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ)) := by
        funext t
        simp [strong_shapeTerm,he]
        ring
      rw [heq]
      exact hh
  simp only [strong_mainEnvelope,mul_add,strong_sliceIntegral]
  exact integral_add (haux 3 (Or.inl rfl)) (haux 5 (Or.inr rfl))

#print axioms strong_selected_prefix_count
#print axioms strong_mainEnvelope_integral
end NewBounds

namespace NewBounds

theorem strong_combined_piecewise_integral {f g : ℝ→ℝ} {a b c : ℝ}
    (hab : a≤b) (hbc : b≤c) (hf : IntegrableOn f (Ioc a b)) (hg : IntegrableOn g (Ioc b c)) :
    IntegrableOn (fun t => if t≤b then f t else g t) (Ioc a c) ∧
    (∫ t in Ioc a c, if t≤b then f t else g t) =
      (∫ t in Ioc a b, f t)+(∫ t in Ioc b c, g t) := by
  let F := fun t => if t≤b then f t else g t
  have hU : Ioc a b ∪ Ioc b c = Ioc a c := by
    ext t
    simp only [mem_union,mem_Ioc]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨h1,h2.trans hbc⟩
      · exact ⟨hab.trans_lt h1,h2⟩
    · rintro ⟨h1,h2⟩
      by_cases ht : t≤b
      · exact Or.inl ⟨h1,ht⟩
      · exact Or.inr ⟨lt_of_not_ge ht,h2⟩
  have hd : Disjoint (Ioc a b) (Ioc b c) := by rw [Set.disjoint_left]; exact fun _ h h' => h.2.not_gt h'.1
  have hleft : ∀ t∈Ioc a b, F t=f t := fun t ht => if_pos ht.2
  have hright : ∀ t∈Ioc b c, F t=g t := fun t ht => if_neg (not_le.mpr ht.1)
  have hleftI := hf.congr_fun (fun t ht => (hleft t ht).symm) measurableSet_Ioc
  have hrightI := hg.congr_fun (fun t ht => (hright t ht).symm) measurableSet_Ioc
  constructor
  · exact hU ▸ hleftI.union hrightI
  · have hh := setIntegral_union hd measurableSet_Ioc hleftI hrightI
    rw [hU,setIntegral_congr_fun measurableSet_Ioc hleft,setIntegral_congr_fun measurableSet_Ioc hright] at hh
    exact hh

noncomputable def strong_cumulativeEnvelope (i : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun t => if t≤strong_gridT n then strong_cumulativeEnvelope i n t else strong_mainEnvelope i n t

theorem strong_cumulative_integral {i : ℕ} (hi : i<3) {n : ℕ} (hn : n≤311) :
    IntegrableOn (strong_cumulativeEnvelope i n) (Ioc (strong_gridT 0) (strong_gridT n)) ∧
    (∫ t in Ioc (strong_gridT 0) (strong_gridT n), strong_cumulativeEnvelope i n t) = strong_partialArea i n := by
  induction n with
  | zero => simp [strong_partialArea,strong_cumulativeEnvelope]
  | succ n ih =>
    have hN : n<311 := by omega
    have h01 : strong_gridT 0 ≤ strong_gridT n := Real.exp_le_exp.mpr (strong_xGrid_mono (Nat.zero_le _) (by omega : n≤311))
    have h12 : strong_gridT n ≤ strong_gridT (n+1) := Real.exp_le_exp.mpr (strong_xGrid_step hN).le
    have ⟨hI,hV⟩ := ih (by omega)
    have hh := strong_combined_piecewise_integral h01 h12 hI (strong_mainEnvelope_integrable hi hN)
    constructor
    · exact hh.1
    · rw [strong_cumulativeEnvelope,hh.2,hV,strong_mainEnvelope_integral hi hN]
      unfold strong_partialArea
      rw [Finset.sum_range_succ]

theorem strong_cumulative_count_estimate (hRR : OPNTable.RRBounds) (hLS : OPN.LargeSieveInput)
    {N q i n : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hi : i<3) (hn : n≤311) (hmN : strong_broadMode i∉N.primeFactors)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ j, (j=3∨j=5) → ∀ k < n, strong_actualMass N j k≤strong_signedMass j k)
    {t : ℝ} (ht : t∈Ioc (strong_gridT 0) (strong_gridT n)) :
    OPN.weightedCount (strong_selectedMode N q (strong_broadMode i) E) t ≤
      strong_cumulativeEnvelope i n t+2*t^(-(3/2):ℝ) := by
  induction n with
  | zero => exact (ht.1.not_ge ht.2).elim
  | succ n ih =>
    have hN' : n<311 := by omega
    simp only [strong_cumulativeEnvelope]
    split_ifs with h
    · exact ih (by omega) (fun j hj k hk => hMass j hj k (by omega)) ⟨ht.1,h⟩
    · have ht0 : 0<t := (Real.exp_pos _).trans ht.1
      have htlog := Real.log_le_log ht0 ht.2
      rw [strong_gridT,Real.log_exp] at htlog
      have hc := strong_selected_prefix_count (q := q) (E := E) hRR hLS hN hperf ho hi hN' hmN ht.1.le
        htlog hmin (fun j hj k hk => hMass j hj k (by omega))
      classical
      rw [OPN.weightedCount_eq_card]
      have hle : (((strong_selectedMode N q (strong_broadMode i) E).filter (fun p : ℕ => (p:ℝ)<t)).card:ℝ) ≤
          (((strong_selectedMode N q (strong_broadMode i) E).filter (fun p : ℕ => (p:ℝ)≤t)).card:ℝ) := by
        have hsub : (strong_selectedMode N q (strong_broadMode i) E).filter (fun p : ℕ => (p:ℝ)<t) ⊆
            (strong_selectedMode N q (strong_broadMode i) E).filter (fun p : ℕ => (p:ℝ)≤t) := by
          intro p hp
          have hhp := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hhp.1,le_of_lt hhp.2⟩
        exact_mod_cast Finset.card_le_card hsub
      have hh := mul_le_mul_of_nonneg_right (hle.trans hc) (inv_nonneg.mpr (sq_nonneg t))
      apply hh.trans
      apply le_of_eq
      have he : t^(-(3/2):ℝ) = Real.sqrt t/(t^2) := by
        rw [show (-(3/2):ℝ)=(1/2)-((2:ℕ):ℝ) by norm_num,Real.rpow_sub ht0,Real.rpow_natCast,← Real.sqrt_eq_rpow]
      rw [he]
      unfold strong_mainEnvelope
      field_simp [ht0.ne'] <;> ring

#print axioms strong_cumulative_integral
#print axioms strong_cumulative_count_estimate
end NewBounds

namespace NewBounds

theorem strong_log_min_prime_large {N : ℕ}
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    {p : ℕ} (hp : p∈N.primeFactors) : (10:ℝ)^20≤p := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hs : Real.log 10 ≤ (233/100:ℝ) := by
    have hh := (OPNTable.logsMatch_sound OPNTable.checked_logs_match (n := 10) (by decide) (by decide)).2
    have hv : (OPNTable.logs 10).2≤2330000000000000 := by native_decide
    have hv' : ((OPNTable.logs 10).2:ℝ)≤2330000000000000 := by exact_mod_cast hv
    rw [show (OPNTable.D:ℝ)=1000000000000000 by norm_num [OPNTable.D]] at hh
    change 1000000000000000*Real.log (10:ℝ)≤((OPNTable.logs 10).2:ℝ) at hh
    linarith only [hh,hv']
  rw [← Real.log_le_log_iff (by positivity) hp0,Real.log_pow]
  norm_num
  linarith only [hs,hmin p hp]

theorem strong_grid_root_inv_bound {n : ℕ} (hn : n≤311) :
    (Real.sqrt (strong_gridT n))⁻¹ ≤ 1/10^10 := by
  have hY : (10:ℝ)^20≤ strong_gridT n := by
    have hh := (OPNTable.logsMatch_sound OPNTable.checked_logs_match (n := 10) (by decide) (by decide)).2
    have hv : (OPNTable.logs 10).2≤2330000000000000 := by native_decide
    have hv' : ((OPNTable.logs 10).2:ℝ)≤2330000000000000 := by exact_mod_cast hv
    rw [show (OPNTable.D:ℝ)=1000000000000000 by norm_num [OPNTable.D]] at hh
    change 1000000000000000*Real.log (10:ℝ)≤((OPNTable.logs 10).2:ℝ) at hh
    have h := strong_xGrid_min hn
    unfold strong_gridT
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_pow]
    norm_num
    linarith only [h,hh,hv']
  have hS := Real.sqrt_le_sqrt hY
  rw [show (10:ℝ)^20=((10:ℝ)^10)^2 by ring,Real.sqrt_sq (by norm_num)] at hS
  simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<10^10) hS

theorem strong_grid_error_integral {n : ℕ} (hn : n≤311) :
    (∫ t in Ioc (strong_gridT 0) (strong_gridT n), 2*t^(-(3/2):ℝ)) ≤ 4/10^10 := by
  have h0 : 0<strong_gridT 0 := Real.exp_pos _
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) h0).const_mul 2
  have h := setIntegral_mono_set hi
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
      have ht' : 0<t := h0.trans ht
      exact mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg ht'.le _)))
    (show Ioc (strong_gridT 0) (strong_gridT n) ⊆ Ioi (strong_gridT 0) from fun _ ht => ht.1).eventuallySubset
  apply h.trans
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) h0,
    show (-(3/2:ℝ)+1)= -(1/2) by norm_num,Real.rpow_neg h0.le,← Real.sqrt_eq_rpow]
  have hb := strong_grid_root_inv_bound (n := 0) (by decide)
  linarith only [hb]

theorem strong_budget_small_enough :
    ((3/1000:ℝ)+1/10^20+6/10^10) ≤ (ceil (rat D*(3/1000+err)):ℝ)/D := by
  have h : ceil (rat D*(3/1000+err)) = 3000010000000 := by native_decide
  rw [h]
  norm_num [D]

#print axioms strong_grid_error_integral
end NewBounds

namespace NewBounds

noncomputable def strong_modeMass (N m k : ℕ) : ℝ :=
  if k=0 then 0 else OPN.binMass (N.primeFactors.filter (fun p => p%m=1%m)) (strong_gridT k)

theorem strong_actualMode_bound_with_area (hRR : OPNTable.RRBounds) (hLS : OPN.LargeSieveInput)
    {N q i n : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hi : i<3) (hn : n<311) (hmN : strong_broadMode i∉N.primeFactors)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hclass : ∀ p∈N.primeFactors, p≠q → p∉E → 3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1)
    (hE : ∑ p ∈ E, (p:ℝ)⁻¹ ≤ 3/1000)
    (hMass : ∀ j, (j=3∨j=5) → ∀ k ≤ n, strong_actualMass N j k≤strong_signedMass j k) :
    let B := strong_gridT (n+1)
    strong_modeMass N (strong_broadMode i) (n+1) ≤ strong_partialArea i (n+1) +
      (strong_shapeTerm 3 i n B+strong_shapeTerm 5 i n B) + (3/1000+1/10^20+6/10^10) := by
  classical
  let B := strong_gridT (n+1)
  let Y := strong_gridT 0
  let P := strong_selectedMode N q (strong_broadMode i) E
  let s := P.filter (fun p : ℕ => (p:ℝ)≤B)
  have hmode (p : ℕ) : p%strong_broadMode i=1%strong_broadMode i ↔
      (strong_broadMode i=1 ∨ p%strong_broadMode i=1) := by
    rcases strong_mode_cases hi with h|h|h <;> rw [h] <;> norm_num [Nat.mod_one]
  let r := (N.primeFactors.filter (fun p => p%strong_broadMode i=1%strong_broadMode i)).filter (fun p : ℕ => (p:ℝ)≤B)
  have hS : s ⊆ r := by
    intro p hp
    have ⟨hpP,hpB⟩ := Finset.mem_filter.mp hp
    have ⟨hpA,hpm⟩ := Finset.mem_filter.mp hpP
    have hpN : p∈N.primeFactors := by
      rw [OPN.broadAssigned_partition hclass] at hpA
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hpA).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpN,hpm⟩,hpB⟩
  have hexc : r\s ⊆ insert q E := by
    intro p hp
    have ⟨hpr,hps⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpM,hpB⟩ := Finset.mem_filter.mp hpr
    have ⟨hpN,hpm⟩ := Finset.mem_filter.mp hpM
    by_cases he : p=q∨p∈E
    · exact Finset.mem_insert.mpr he
    · push Not at he
      apply False.elim
      apply hps
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_,hpm⟩,hpB⟩
      rw [OPN.broadAssigned_partition hclass]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨he.1,hpN⟩,he.2⟩
  have hExcBound : (∑ p ∈ r\s, (p:ℝ)⁻¹) ≤ 3/1000+1/10^20 := by
    let z := (r\s).erase q
    have hzE : z⊆E := by
      intro p hp
      have ⟨hpq,hpr⟩ := Finset.mem_erase.mp hp
      exact (Finset.mem_insert.mp (hexc hpr)).resolve_left hpq
    have hh := (Finset.sum_le_sum_of_subset_of_nonneg hzE
      (fun p _ _ => by positivity : ∀ p ∈ E, p∉z → 0≤(p:ℝ)⁻¹)).trans hE
    by_cases hq : q∈r\s
    · have hnq : q∈N.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).1
      have hhq : (q:ℝ)⁻¹≤1/10^20 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (strong_log_min_prime_large hmin hnq)
      rw [← Finset.insert_erase hq,Finset.sum_insert (Finset.notMem_erase _ _)]
      change _ + (∑ p∈z, (p:ℝ)⁻¹) ≤ _
      linarith only [hh,hhq]
    · have hZ : z=r\s := Finset.erase_eq_of_notMem hq
      rw [← hZ]
      linarith only [hh]
  have hY : 0<Y := Real.exp_pos _
  have hB : 0<B := Real.exp_pos _
  have hYB : Y≤B := Real.exp_le_exp.mpr (strong_xGrid_mono (Nat.zero_le _) (by omega))
  have hsMin (p : ℕ) (hp : p∈s) : Y≤(p:ℝ) := by
    have hpN := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS hp)).1).1
    have hp0 : (0:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpN).pos
    unfold Y strong_gridT
    rw [strong_xGrid_start,← Real.exp_log hp0]
    exact Real.exp_le_exp.mpr (hmin p hpN)
  have hsMax : ∀ p∈s, (p:ℝ)≤B := fun _ hp => (Finset.mem_filter.mp hp).2
  have hc := strong_cumulative_integral hi (n := n+1) (by omega)
  have herror := strong_grid_error_integral (n := n+1) (by omega)
  have hierr : IntegrableOn (fun t : ℝ => 2*t^(-(3/2):ℝ)) (Ioc Y B) := by
    have hh : IntegrableOn (fun t : ℝ => 2*t^(-(3/2):ℝ)) (Ioi Y) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) hY).const_mul 2
    exact hh.mono_set (fun _ h => h.1)
  have hpw (t : ℝ) (ht : t∈Ioc Y B) :
      OPN.weightedCount s t≤strong_cumulativeEnvelope i (n+1) t+2*t^(-(3/2):ℝ) := by
    have h := strong_cumulative_count_estimate (q := q) (E := E) hRR hLS hN hperf ho hi
      (by omega) hmN hmin (fun j hj k hk => hMass j hj k (by omega)) ht
    apply le_trans _ h
    rw [OPN.weightedCount_eq_card,OPN.weightedCount_eq_card]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (fun p hp => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩)
  have hEdge := strong_selected_prefix_count (q := q) (E := E) hRR hLS hN hperf ho hi hn hmN hYB
    (by simp [B,strong_gridT]) hmin hMass
  have hEd : (s.card:ℝ)*B⁻¹ ≤ strong_shapeTerm 3 i n B+strong_shapeTerm 5 i n B+2/10^10 := by
    have h := mul_le_mul_of_nonneg_right hEdge (inv_nonneg.mpr hB.le)
    change _ ≤ _ at h
    have he : (2*Real.sqrt B+B*(strong_shapeTerm 3 i n B+strong_shapeTerm 5 i n B))*B⁻¹ =
      strong_shapeTerm 3 i n B+strong_shapeTerm 5 i n B+2*(Real.sqrt B)⁻¹ := by
      have hs0 := Real.sqrt_pos.2 hB
      have he : B=(Real.sqrt B)^2 := (Real.sq_sqrt hB.le).symm
      have hh : Real.sqrt B * B⁻¹ = (Real.sqrt B)⁻¹ := by
        apply (mul_left_cancel₀ hs0.ne')
        calc
          Real.sqrt B*(Real.sqrt B*B⁻¹) = B*B⁻¹ := by rw [← mul_assoc,← pow_two,← he]
          _ = Real.sqrt B*(Real.sqrt B)⁻¹ := by rw [mul_inv_cancel₀ hB.ne',mul_inv_cancel₀ hs0.ne']
      calc
        _ = 2*(Real.sqrt B*B⁻¹)+(strong_shapeTerm 3 i n B+strong_shapeTerm 5 i n B)*(B*B⁻¹) := by ring
        _ = _ := by rw [hh,mul_inv_cancel₀ hB.ne',mul_one]; ring
    change (s.card:ℝ)*B⁻¹ ≤ _ at h
    rw [he] at h
    have hroot := strong_grid_root_inv_bound (n := n+1) (by omega)
    linarith only [h,hroot]
  have hInt : (∫ t in Ioc Y B, strong_cumulativeEnvelope i (n+1) t+2*t^(-(3/2):ℝ)) ≤
      strong_partialArea i (n+1)+4/10^10 := by
    rw [integral_add hc.1 hierr,hc.2]
    exact add_le_add le_rfl herror
  have hs := OPN.window_bound s hY hsMin hsMax hYB _ (hc.1.add hierr) hpw hInt hEd
  have hsum : strong_modeMass N (strong_broadMode i) (n+1) =
      (∑ p∈s, (p:ℝ)⁻¹)+(∑ p∈r\s, (p:ℝ)⁻¹) := by
    unfold strong_modeMass OPN.binMass
    rw [if_neg (by omega)]
    change (∑ p∈r, (p:ℝ)⁻¹) = _
    exact (Finset.sum_sdiff hS).symm.trans (add_comm _ _)
  rw [hsum]
  linarith only [hs,hExcBound]

#print axioms strong_actualMode_bound_with_area
end NewBounds

namespace NewBounds

theorem strong_broad_actual_grid_induction (hRR : OPNTable.RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hclass : ∀ p∈N.primeFactors, p≠q → p∉E → 3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1)
    (hE : ∑ p∈E, (p:ℝ)⁻¹ ≤ 3/1000) :
    ∀ i : Fin 3, ∀ n ≤ 311,
      strong_modeMass N (strong_broadMode i.val) n ≤ (((strong_computedTrace.bounds[i.val]!)[n]! : ℕ):ℝ)/D ∧
      strong_partialArea i.val n ≤ (((strong_computedTrace.integrals[i.val]!)[n]! : ℕ):ℝ)/D := by
  let A := fun i : Fin 3 => strong_modeMass N (strong_broadMode i.val)
  let I := fun i : Fin 3 => strong_partialArea i.val
  let E' := fun (i : Fin 3) k => strong_shapeTerm 3 i.val (k-1) (strong_gridT k)+strong_shapeTerm 5 i.val (k-1) (strong_gridT k)
  let B := (3/1000+1/10^20+6/10^10:ℝ)
  have hA0 : ∀ i : Fin 3, A i 0 ≤ (((strong_computedTrace.bounds[i.val]!)[0]! : ℕ):ℝ)/D := by
    intro i
    simp only [A,strong_modeMass,if_true]
    positivity
  have hI0 : ∀ i : Fin 3, I i 0 ≤ (((strong_computedTrace.integrals[i.val]!)[0]! : ℕ):ℝ)/D := by
    intro i
    simp only [I,strong_partialArea,Finset.range_zero,Finset.sum_empty]
    positivity
  apply strong_trace_induction_from_estimates A I E' B hA0 hI0 strong_budget_small_enough
  intro n hn hInd i
  refine ⟨strong_partialArea_step i.isLt hn,?_,?_⟩
  · change _ ≤ _
    unfold E'
    rw [Nat.add_sub_cancel]
    rw [add_div]
    exact add_le_add (strong_slice_endpoint_bound (Or.inl rfl) i.isLt hn)
      (strong_slice_endpoint_bound (Or.inr rfl) i.isLt hn)
  · have hmN : strong_broadMode i.val∉N.primeFactors := by
      intro hm
      have ht := strong_log_min_prime_large hmin hm
      have h := strong_mode_cases i.isLt
      rcases h with h|h|h <;> rw [h] at ht <;> norm_num at ht
    have hMass (j : ℕ) (hj : j=3∨j=5) (k : ℕ) (hk : k≤n) :
        strong_actualMass N j k≤strong_signedMass j k := by
      rcases hj with rfl|rfl
      · have hh := hInd (1:Fin 3) k hk
        simpa [A,strong_modeMass,strong_actualMass,strong_gridT,strong_broadMode,strong_signedMass,strong_scaledRow,strong_primeMode] using hh
      · have hh := hInd (2:Fin 3) k hk
        simpa [A,strong_modeMass,strong_actualMass,strong_gridT,strong_broadMode,strong_signedMass,strong_scaledRow,strong_primeMode] using hh
    have hh := strong_actualMode_bound_with_area (q := q) (E := E) hRR hLS hN hperf ho i.isLt hn
      hmN hmin hclass hE hMass
    simpa only [A,I,E',Nat.add_sub_cancel,B] using hh

#print axioms strong_broad_actual_grid_induction
end NewBounds
