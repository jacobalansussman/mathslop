import StrongCountBound

open Set MeasureTheory
namespace NewBounds
open OPNTable

noncomputable def strong_sliceH (j m : ℕ) : ℝ := 2*shift j-4-strong_modeLog m

noncomputable def strong_sliceC (j m n : ℕ) : ℝ :=
  OPN.sieveK j*(1018316/1000000)/((max 1 (m-1):ℝ)*(1-(strong_stepLoss strong_computedTrace j n:ℝ)/D))

theorem strong_stepCoeff_cast {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311) :
    (strong_stepCoeff strong_computedTrace j i n:ℝ) = strong_sliceC j (strong_broadMode i) n := by
  have hh := strong_checked_loss_step hn hj
  unfold strong_lossOKAt at hh
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
  have hL := (of_decide_eq_true h).2
  have hD : (0:ℝ)<D := by norm_num [D]
  have hL' : (strong_stepLoss strong_computedTrace j n:ℝ)<D := by exact_mod_cast hL
  unfold strong_stepCoeff strong_sliceC
  push_cast [rat,aFactor,Nat.cast_sub hL.le]
  have hd : (D:ℝ) - (strong_stepLoss strong_computedTrace j n:ℝ) ≠ 0 := sub_ne_zero.mpr hL'.ne'
  have hden : 1-(strong_stepLoss strong_computedTrace j n:ℝ)/D ≠ 0 := by
    exact (sub_pos.mpr ((div_lt_one hD).mpr hL')).ne'
  have hk : (k j:ℝ) = OPN.sieveK j := by rcases hj with rfl|rfl <;> norm_num [k,OPN.sieveK]
  rw [hk]
  have hi' : i=0∨i=1∨i=2 := by omega
  have hM' : ((strong_broadMode i-1:ℕ):ℝ) = (strong_broadMode i:ℝ)-1 := by
    rcases hi' with rfl|(rfl|rfl) <;> norm_num [strong_broadMode]
  rw [hM']
  have hM : (max 1 ((strong_broadMode i:ℝ)-1):ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  field_simp [hD.ne',hden,hd,hM]

theorem strong_broadH_cast {j i : ℕ} (hj : j=3∨j=5) (hi : i<3) :
    (strong_broadH j i:ℝ)/U = strong_sliceH j (strong_broadMode i) := by
  have hi' : i=0∨i=1∨i=2 := by omega
  rcases hj with rfl|rfl <;> rcases hi' with rfl|(rfl|rfl) <;>
    norm_num [strong_broadH,strong_broadMode,strong_broadShift,b,U,strong_sliceH,strong_modeLog,shift]

theorem strong_broadH_pos {j i : ℕ} (hj : j=3∨j=5) (hi : i<3) :
    0 < strong_broadH j i := by
  have hi' : i=0∨i=1∨i=2 := by omega
  rcases hj with rfl|rfl <;> rcases hi' with rfl|(rfl|rfl) <;> decide

theorem strong_sliceC_nonneg {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311) :
    0 ≤ strong_sliceC j (strong_broadMode i) n := by
  have hh := strong_checked_loss_step hn hj
  unfold strong_lossOKAt at hh
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
  have hL := (of_decide_eq_true h).2
  have hD : (0:ℝ)<D := by norm_num [D]
  have hL' : (strong_stepLoss strong_computedTrace j n:ℝ)<D := by exact_mod_cast hL
  have hPos := sub_pos.mpr ((div_lt_one hD).mpr hL')
  have hk : 0 < OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
  unfold strong_sliceC
  positivity

theorem strong_slice_round_area {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311)
    (hjm : strong_broadMode i ≠ j) :
    strong_sliceC j (strong_broadMode i) n *
      ((strong_xGrid n+strong_sliceH j (strong_broadMode i))^(-(199/200):ℝ)-
        (strong_xGrid (n+1)+strong_sliceH j (strong_broadMode i))^(-(199/200):ℝ))/(199/200) ≤
      (strong_integralPart strong_computedTrace j i n:ℝ)/D := by
  have hA : 0 < strong_computedTrace.grid[n]!+strong_broadH j i := Nat.add_pos_right _ (strong_broadH_pos hj hi)
  have hB : 0 < strong_computedTrace.grid[n+1]!+strong_broadH j i := Nat.add_pos_right _ (strong_broadH_pos hj hi)
  have hr := strong_trace_row hi hn
  have ⟨ha,hb⟩ := if hj' : j=3 then
      (show strong_goodPower (strong_computedTrace.grid[n]!+strong_broadH j i)=true ∧
          strong_goodPower (strong_computedTrace.grid[n+1]!+strong_broadH j i)=true from
        hj'.symm ▸ ⟨hr.2.2.1,hr.2.2.2.1⟩)
    else (show strong_goodPower (strong_computedTrace.grid[n]!+strong_broadH j i)=true ∧
          strong_goodPower (strong_computedTrace.grid[n+1]!+strong_broadH j i)=true from
        (hj.resolve_left hj').symm ▸ ⟨hr.2.2.2.2.1,hr.2.2.2.2.2⟩)
  have hc := strong_sliceC_nonneg hj hi hn
  rw [← strong_stepCoeff_cast hj hi hn] at hc
  have hh := rounded_interval hA hB ha hb (strong_stepCoeff strong_computedTrace j i n) hc
  unfold strong_integralPart strong_stepArea
  rw [if_neg hjm]
  push_cast [add_div,strong_xGrid,strong_broadH_cast hj hi,strong_stepCoeff_cast hj hi hn] at hh
  exact hh

#print axioms strong_slice_round_area
end NewBounds

namespace NewBounds
open OPNTable

theorem strong_slice_round_edge {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311)
    (hjm : strong_broadMode i ≠ j) :
    strong_sliceC j (strong_broadMode i) n *
        (strong_xGrid (n+1)+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ) ≤
      (strong_endpointPart strong_computedTrace j i n:ℝ)/D := by
  have hB : 0 < strong_computedTrace.grid[n+1]!+strong_broadH j i := Nat.add_pos_right _ (strong_broadH_pos hj hi)
  have hr := strong_trace_row hi hn
  have hb : strong_goodPower (strong_computedTrace.grid[n+1]!+strong_broadH j i)=true := by
    rcases hj with rfl|rfl
    · exact hr.2.2.2.1
    · exact hr.2.2.2.2.2
  have hc := strong_sliceC_nonneg hj hi hn
  rw [← strong_stepCoeff_cast hj hi hn] at hc
  have hh := rounded_endpoint hB hb (strong_stepCoeff strong_computedTrace j i n) hc
  unfold strong_endpointPart
  dsimp only
  rw [if_neg hjm]
  push_cast [add_div,strong_xGrid,strong_broadH_cast hj hi,strong_stepCoeff_cast hj hi hn] at hh
  exact hh

theorem strong_mode_cases {i : ℕ} (hi : i<3) : strong_broadMode i=1∨strong_broadMode i=3∨strong_broadMode i=5 := by
  have h : i=0∨i=1∨i=2 := by omega
  rcases h with rfl|(rfl|rfl) <;> decide

theorem strong_slice_H_pos {j i : ℕ} (hj : j=3∨j=5) (hi : i<3) :
    0<strong_sliceH j (strong_broadMode i) := by
  rw [← strong_broadH_cast hj hi]
  exact div_pos (by exact_mod_cast strong_broadH_pos hj hi) (by norm_num [U])

theorem strong_simplify_count_envelope (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q j i n : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hj : j=3∨j=5) (hi : i<3) (hn : n<311)
    (hmN : strong_broadMode i∉N.primeFactors) {t : ℝ} (ht : Real.exp (6332/125)≤t)
    (hEdge : Real.log t≤strong_xGrid (n+1))
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ k ≤ n, strong_actualMass N j k≤strong_signedMass j k) :
    ((OPN.countMode N q j (strong_broadMode i) E t).card:ℝ) ≤
      Real.sqrt t +
      (if strong_broadMode i=j then 0 else
        strong_sliceC j (strong_broadMode i) n*t*(Real.log t+strong_sliceH j (strong_broadMode i))^(-(399/200):ℝ)) := by
  classical
  by_cases he : strong_broadMode i=j
  · rw [if_pos he,add_zero]
    have hh : OPN.countMode N q j (strong_broadMode i) E t = ∅ := by
      rw [he]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ⟨ha,hm,_⟩ := Finset.mem_filter.mp hp
      have hpn := (Finset.mem_filter.mp ha).1
      have hexp := (Finset.mem_filter.mp ha).2.2.2.1
      have hjN : ¬j∣N := by
        intro hd
        have hjp : j.Prime := by rcases hj with rfl|rfl <;> decide
        apply hmN
        rw [he]
        exact Nat.mem_primeFactors.mpr ⟨hjp,hd,hN⟩
      have hh := OPN.broad_diagonal_zero hN hperf hpn ho hj hjN hexp
      apply hh
      rcases hj with rfl|rfl <;> exact hm
    rw [hh,Finset.card_empty,Nat.cast_zero]
    exact Real.sqrt_nonneg _
  · rw [if_neg he]
    have hh := strong_pointwise_trace_count (q := q) (E := E) hRR hLS hN hperf ho hj (strong_mode_cases hi)
      (Ne.symm he) hmN hn ht hEdge hmin hMass
    let m := strong_broadMode i
    let L := (strong_stepLoss strong_computedTrace j n:ℝ)/D
    let H := Real.log t+2*shift j-4-strong_modeLog m
    let A := (1018316/1000000:ℝ)
    let Y := Real.exp (6332/125)
    let u := Real.exp (-2)*Real.sqrt (t/m)
    have hL : L<1 := by
      have hh := strong_checked_loss_step hn hj
      unfold strong_lossOKAt at hh
      have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
      exact (div_lt_one (by norm_num [D])).mpr (by exact_mod_cast (of_decide_eq_true h).2)
    have ht0 : 0<t := (Real.exp_pos _).trans_le ht
    have hlog : (6332/125:ℝ)≤Real.log t := by
      have hh := Real.log_le_log (Real.exp_pos _) ht
      rwa [Real.log_exp] at hh
    have hp : 0<H := by
      have hp := strong_slice_H_pos hj hi
      unfold strong_sliceH at hp
      dsimp [H,m]
      linarith only [hp,hlog]
    have hK : 0<OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
    have hm : (1:ℝ)≤m := by rcases strong_mode_cases hi with h|h|h <;> change (1:ℝ)≤↑(strong_broadMode i) <;> rw [h] <;> norm_num
    have hmy : (m:ℝ)≤Y := by
      have h5 : (m:ℝ)≤5 := by
        rcases strong_mode_cases hi with h|h|h <;> change (strong_broadMode i:ℝ)≤5 <;> rw [h] <;> norm_num
      have hexp := OPN.exp482_ge_ten16.trans (Real.exp_le_exp.mpr (show (241/5:ℝ)≤6332/125 by norm_num))
      exact h5.trans ((by norm_num : (5:ℝ)≤10^16).trans hexp)
    have hu : u ≤ Real.sqrt t := by
      have hdiv : t/(m:ℝ)≤t := (div_le_iff₀ (by linarith : (0:ℝ)<m)).mpr
        (by nlinarith only [mul_nonneg ht0.le (sub_nonneg.mpr hm)])
      unfold u
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by norm_num)))
    have hd : 0 < (max 1 (m-1):ℝ)*(1-L) := mul_pos
      ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)) (sub_pos.mpr hL)
    have hden := mul_pos hd (Real.rpow_pos_of_pos hp (399/200:ℝ))
    change _ ≤ u+OPN.sieveK j*(A*t-Y+m)/((max 1 (m-1):ℝ)*(1-L)*H^(399/200:ℝ)) at hh
    apply hh.trans
    apply add_le_add hu
    have hn' := mul_le_mul_of_nonneg_left (show A*t-Y+m≤A*t by linarith only [hmy]) hK.le
    refine (div_le_div_of_nonneg_right hn' hden.le).trans (le_of_eq ?_)
    have hH : Real.log t+strong_sliceH j (strong_broadMode i) = H := by unfold H strong_sliceH m; ring
    rw [hH]
    change _ = (OPN.sieveK j*A/((max 1 (m-1):ℝ)*(1-L)))*t*H^(-(399/200):ℝ)
    rw [Real.rpow_neg hp.le]
    generalize hd' : (max 1 (m-1):ℝ)*(1-L) = Q at *
    ring

#print axioms strong_slice_round_edge
#print axioms strong_simplify_count_envelope
end NewBounds
