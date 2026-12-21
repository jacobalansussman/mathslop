import BroadCountBound

open Set MeasureTheory
namespace NewBounds
open OPNTable

noncomputable def sliceH (j m : ℕ) : ℝ := 2*shift j-4-modeLog m

noncomputable def sliceC (j m n : ℕ) : ℝ :=
  OPN.sieveK j*(1018316/1000000)/((max 1 (m-1):ℝ)*(1-(stepLoss computedTrace j n:ℝ)/D))

theorem stepCoeff_cast {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311) :
    (stepCoeff computedTrace j i n:ℝ) = sliceC j (broadMode i) n := by
  have hh := checked_loss_step hn hj
  unfold lossOKAt at hh
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
  have hL := (of_decide_eq_true h).2
  have hD : (0:ℝ)<D := by norm_num [D]
  have hL' : (stepLoss computedTrace j n:ℝ)<D := by exact_mod_cast hL
  unfold stepCoeff sliceC
  push_cast [rat,aFactor,Nat.cast_sub hL.le]
  have hd : (D:ℝ) - (stepLoss computedTrace j n:ℝ) ≠ 0 := sub_ne_zero.mpr hL'.ne'
  have hden : 1-(stepLoss computedTrace j n:ℝ)/D ≠ 0 := by
    exact (sub_pos.mpr ((div_lt_one hD).mpr hL')).ne'
  have hk : (k j:ℝ) = OPN.sieveK j := by rcases hj with rfl|rfl <;> norm_num [k,OPN.sieveK]
  rw [hk]
  have hi' : i=0∨i=1∨i=2 := by omega
  have hM' : ((broadMode i-1:ℕ):ℝ) = (broadMode i:ℝ)-1 := by
    rcases hi' with rfl|(rfl|rfl) <;> norm_num [broadMode]
  rw [hM']
  have hM : (max 1 ((broadMode i:ℝ)-1):ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  field_simp [hD.ne',hden,hd,hM]

theorem broadH_cast {j i : ℕ} (hj : j=3∨j=5) (hi : i<3) :
    (broadH j i:ℝ)/U = sliceH j (broadMode i) := by
  have hi' : i=0∨i=1∨i=2 := by omega
  rcases hj with rfl|rfl <;> rcases hi' with rfl|(rfl|rfl) <;>
    norm_num [broadH,broadMode,broadShift,b,U,sliceH,modeLog,shift]

theorem broadH_pos {j i : ℕ} (hj : j=3∨j=5) (hi : i<3) :
    0 < broadH j i := by
  have hi' : i=0∨i=1∨i=2 := by omega
  rcases hj with rfl|rfl <;> rcases hi' with rfl|(rfl|rfl) <;> decide

theorem sliceC_nonneg {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311) :
    0 ≤ sliceC j (broadMode i) n := by
  have hh := checked_loss_step hn hj
  unfold lossOKAt at hh
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
  have hL := (of_decide_eq_true h).2
  have hD : (0:ℝ)<D := by norm_num [D]
  have hL' : (stepLoss computedTrace j n:ℝ)<D := by exact_mod_cast hL
  have hPos := sub_pos.mpr ((div_lt_one hD).mpr hL')
  have hk : 0 < OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
  unfold sliceC
  positivity

theorem slice_round_area {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311)
    (hjm : broadMode i ≠ j) :
    sliceC j (broadMode i) n *
      ((xGrid n+sliceH j (broadMode i))^(-(199/200):ℝ)-
        (xGrid (n+1)+sliceH j (broadMode i))^(-(199/200):ℝ))/(199/200) ≤
      (integralPart computedTrace j i n:ℝ)/D := by
  have hA : 0 < computedTrace.grid[n]!+broadH j i := Nat.add_pos_right _ (broadH_pos hj hi)
  have hB : 0 < computedTrace.grid[n+1]!+broadH j i := Nat.add_pos_right _ (broadH_pos hj hi)
  have hr := trace_row hi hn
  have ⟨ha,hb⟩ := if hj' : j=3 then
      (show goodPower (computedTrace.grid[n]!+broadH j i)=true ∧
          goodPower (computedTrace.grid[n+1]!+broadH j i)=true from
        hj'.symm ▸ ⟨hr.2.2.1,hr.2.2.2.1⟩)
    else (show goodPower (computedTrace.grid[n]!+broadH j i)=true ∧
          goodPower (computedTrace.grid[n+1]!+broadH j i)=true from
        (hj.resolve_left hj').symm ▸ ⟨hr.2.2.2.2.1,hr.2.2.2.2.2⟩)
  have hc := sliceC_nonneg hj hi hn
  rw [← stepCoeff_cast hj hi hn] at hc
  have hh := rounded_interval hA hB ha hb (stepCoeff computedTrace j i n) hc
  unfold integralPart stepArea
  rw [if_neg hjm]
  push_cast [add_div,xGrid,broadH_cast hj hi,stepCoeff_cast hj hi hn] at hh
  exact hh

#print axioms slice_round_area
end NewBounds

namespace NewBounds
open OPNTable

theorem slice_round_edge {j i n : ℕ} (hj : j=3∨j=5) (hi : i<3) (hn : n<311)
    (hjm : broadMode i ≠ j) :
    sliceC j (broadMode i) n *
        (xGrid (n+1)+sliceH j (broadMode i))^(-(399/200):ℝ) ≤
      (endpointPart computedTrace j i n:ℝ)/D := by
  have hB : 0 < computedTrace.grid[n+1]!+broadH j i := Nat.add_pos_right _ (broadH_pos hj hi)
  have hr := trace_row hi hn
  have hb : goodPower (computedTrace.grid[n+1]!+broadH j i)=true := by
    rcases hj with rfl|rfl
    · exact hr.2.2.2.1
    · exact hr.2.2.2.2.2
  have hc := sliceC_nonneg hj hi hn
  rw [← stepCoeff_cast hj hi hn] at hc
  have hh := rounded_endpoint hB hb (stepCoeff computedTrace j i n) hc
  unfold endpointPart
  dsimp only
  rw [if_neg hjm]
  push_cast [add_div,xGrid,broadH_cast hj hi,stepCoeff_cast hj hi hn] at hh
  exact hh

theorem mode_cases {i : ℕ} (hi : i<3) : broadMode i=1∨broadMode i=3∨broadMode i=5 := by
  have h : i=0∨i=1∨i=2 := by omega
  rcases h with rfl|(rfl|rfl) <;> decide

theorem slice_H_pos {j i : ℕ} (hj : j=3∨j=5) (hi : i<3) :
    0<sliceH j (broadMode i) := by
  rw [← broadH_cast hj hi]
  exact div_pos (by exact_mod_cast broadH_pos hj hi) (by norm_num [U])

theorem simplify_count_envelope (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q j i n : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hj : j=3∨j=5) (hi : i<3) (hn : n<311)
    (hmN : broadMode i∉N.primeFactors) {t : ℝ} (ht : Real.exp (101/2)≤t)
    (hEdge : Real.log t≤xGrid (n+1))
    (hmin : ∀ p∈N.primeFactors, (101/2:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ k ≤ n, actualMass N j k≤signedMass j k) :
    ((OPN.countMode N q j (broadMode i) E t).card:ℝ) ≤
      Real.sqrt t +
      (if broadMode i=j then 0 else
        sliceC j (broadMode i) n*t*(Real.log t+sliceH j (broadMode i))^(-(399/200):ℝ)) := by
  classical
  by_cases he : broadMode i=j
  · rw [if_pos he,add_zero]
    have hh : OPN.countMode N q j (broadMode i) E t = ∅ := by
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
    have hh := pointwise_trace_count (q := q) (E := E) hRR hLS hN hperf ho hj (mode_cases hi)
      (Ne.symm he) hmN hn ht hEdge hmin hMass
    let m := broadMode i
    let L := (stepLoss computedTrace j n:ℝ)/D
    let H := Real.log t+2*shift j-4-modeLog m
    let A := (1018316/1000000:ℝ)
    let Y := Real.exp (101/2)
    let u := Real.exp (-2)*Real.sqrt (t/m)
    have hL : L<1 := by
      have hh := checked_loss_step hn hj
      unfold lossOKAt at hh
      have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
      exact (div_lt_one (by norm_num [D])).mpr (by exact_mod_cast (of_decide_eq_true h).2)
    have ht0 : 0<t := (Real.exp_pos _).trans_le ht
    have hlog : (101/2:ℝ)≤Real.log t := by
      have hh := Real.log_le_log (Real.exp_pos _) ht
      rwa [Real.log_exp] at hh
    have hp : 0<H := by
      have hp := slice_H_pos hj hi
      unfold sliceH at hp
      dsimp [H,m]
      linarith only [hp,hlog]
    have hK : 0<OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
    have hm : (1:ℝ)≤m := by rcases mode_cases hi with h|h|h <;> change (1:ℝ)≤↑(broadMode i) <;> rw [h] <;> norm_num
    have hmy : (m:ℝ)≤Y := by
      have h5 : (m:ℝ)≤5 := by
        rcases mode_cases hi with h|h|h <;> change (broadMode i:ℝ)≤5 <;> rw [h] <;> norm_num
      have hexp := OPN.exp482_ge_ten16.trans (Real.exp_le_exp.mpr (show (241/5:ℝ)≤101/2 by norm_num))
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
    have hH : Real.log t+sliceH j (broadMode i) = H := by unfold H sliceH m; ring
    rw [hH]
    change _ = (OPN.sieveK j*A/((max 1 (m-1):ℝ)*(1-L)))*t*H^(-(399/200):ℝ)
    rw [Real.rpow_neg hp.le]
    generalize hd' : (max 1 (m-1):ℝ)*(1-L) = Q at *
    ring

#print axioms slice_round_edge
#print axioms simplify_count_envelope
end NewBounds
