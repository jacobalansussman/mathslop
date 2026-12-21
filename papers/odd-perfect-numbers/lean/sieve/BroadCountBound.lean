import BroadProgressions
import BroadBins

namespace OPNTable

theorem omitted_progression_weight {N j m u : ℕ} (hj : j=3∨j=5)
    (hm : m=1∨m=3∨m=5) (hjm : j≠m) (hmN : m∉N.primeFactors) :
    (max 1 (m-1):ℝ)/(m:ℝ) * OPN.sieveSum (broadWeight N j) u ≤
      OPN.sieveSum (OPN.progWeight N j m) u := by
  classical
  have hw (r : ℕ) : 0≤broadWeight N j r := by
    unfold broadWeight
    split_ifs with hr
    · have hp := Nat.prime_of_mem_primeFactors hr
      have hh : (1:ℝ)<r := by exact_mod_cast hp.one_lt
      positivity
    · exact localWeight_nonneg hj r
  rcases hm with rfl|hm
  · have he : OPN.sieveSum (broadWeight N j) u =
        OPN.sieveSum (OPN.progWeight N j 1) u := by
      apply sieveSum_congr_primes
      intro r hr _
      unfold OPN.progWeight
      rw [OPN.progress_card (Or.inl rfl) hr,if_neg hr.ne_one.symm,← broadWeight_at_prime hj hr]
    norm_num
    exact he.le
  · have hp : m.Prime := by rcases hm with rfl|rfl <;> decide
    have hmj : m%j≠1 := by
      rcases hj with rfl|rfl <;> rcases hm with rfl|rfl <;> decide
    have hlocal : localCount j m = 1 := by
      unfold localCount
      rw [if_neg (Nat.not_le_of_lt hp.one_lt),if_neg (Ne.symm hjm),if_neg hmj]
    have hc : broadWeight N j m = 1/((m:ℝ)-1) := by
      simp [broadWeight,hmN,localWeight,hlocal]
    have he : OPN.sieveSum (Function.update (broadWeight N j) m 0) u =
          OPN.sieveSum (OPN.progWeight N j m) u := by
      apply sieveSum_congr_primes
      intro r hr _
      unfold OPN.progWeight
      rw [OPN.progress_card (Or.inr hm) hr]
      by_cases h : r=m
      · subst r
        simp
      · rw [if_neg (Ne.symm h),Function.update_of_ne h,← broadWeight_at_prime hj hr]
    have hh := OPN.sieve_weight_update (broadWeight N j) hw hp u 0 le_rfl (hw m)
    rw [he,hc] at hh
    have hC : (1+0:ℝ)/(1+1/((m:ℝ)-1)) = (max 1 (m-1):ℝ)/(m:ℝ) := by
      rcases hm with rfl|rfl <;> norm_num
    rwa [← hC]

end OPNTable

namespace NewBounds
open OPNTable

noncomputable def modeLog (m : ℕ) : ℝ := if m=1 then 0 else if m=3 then 1099/1000 else 1610/1000

theorem log_mode_le {m : ℕ} (hm : m=1∨m=3∨m=5) : Real.log (m:ℝ)≤modeLog m := by
  rcases hm with rfl|hm
  · simp [modeLog]
  · have hm0 : 0<m := by rcases hm with rfl|rfl <;> decide
    have hmX : m≤X := by rcases hm with rfl|rfl <;> decide
    have hh := (logsMatch_sound checked_logs_match hm0 hmX).2
    have hp : (logs m).2 ≤ if m=3 then 1099000000000000 else 1610000000000000 := by
      rcases hm with rfl|rfl <;> native_decide
    have hc : ((logs m).2:ℝ) ≤ if m=3 then 1099000000000000 else 1610000000000000 := by
      split_ifs at hp ⊢ <;> exact_mod_cast hp
    have hd : (D:ℝ)=1000000000000000 := by norm_num [OPNTable.D,D]
    have hd' : (OPNTable.D:ℝ)=1000000000000000 := by norm_num [OPNTable.D]
    rw [hd'] at hh
    rcases hm with rfl|rfl
    · rw [if_pos rfl] at hc
      change Real.log (3:ℝ) ≤ 1099/1000
      change 1000000000000000 * Real.log (3:ℝ) ≤ ((logs 3).2:ℝ) at hh
      linarith only [hh,hc]
    · rw [if_neg (by decide : (5:ℕ)≠3)] at hc
      change Real.log (5:ℝ) ≤ 1610/1000
      change 1000000000000000 * Real.log (5:ℝ) ≤ ((logs 5).2:ℝ) at hh
      linarith only [hh,hc]

theorem pointwise_trace_count (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q j m n : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hj : j=3∨j=5) (hm : m=1∨m=3∨m=5) (hjm : j≠m) (hmN : m∉N.primeFactors)
    (hn : n<311) {t : ℝ} (ht : Real.exp (101/2)≤t) (hEdge : Real.log t≤xGrid (n+1))
    (hmin : ∀ p∈N.primeFactors, (101/2:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ k ≤ n, actualMass N j k≤signedMass j k) :
    let u := Real.exp (-2)*Real.sqrt (t/m)
    let H := Real.log t+2*shift j-4-modeLog m
    let L := (stepLoss computedTrace j n:ℝ)/D
    ((OPN.countMode N q j m E t).card:ℝ) ≤ u +
      (OPN.sieveK j*((1018316/1000000:ℝ)*t-Real.exp (101/2)+m)) /
        ((max 1 (m-1):ℝ)*(1-L)*H^(399/200:ℝ)) := by
  dsimp only
  let y := Real.exp (101/2)
  let u := Real.exp (-2)*Real.sqrt (t/m)
  let v := Real.log (t/m)/2-2
  let H := Real.log t+2*shift j-4-modeLog m
  let L := (stepLoss computedTrace j n:ℝ)/D
  let d := (max 1 (m-1):ℝ)
  have ht0 : 0<t := (Real.exp_pos _).trans_le ht
  have hm0 : (0:ℝ)<m := by rcases hm with rfl|(rfl|rfl) <;> norm_num
  have hm1 : (1:ℝ)≤m := by rcases hm with rfl|(rfl|rfl) <;> norm_num
  have hu : 0≤u := by dsimp [u]; positivity
  have htlog := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at htlog
  have hml := log_mode_le hm
  have hml' : modeLog m≤(1610/1000:ℝ) := by rcases hm with rfl|(rfl|rfl) <;> norm_num [modeLog]
  have hlogm := Real.log_nonneg hm1
  have hvX : Real.log (X:ℝ)≤v := by
    unfold v
    rw [Real.log_div ht0.ne' hm0.ne']
    linarith only [log_cutoffs.2,htlog,hml,hml']
  have hvEdge : v≤xGrid (n+1)/2-2 := by
    unfold v
    rw [Real.log_div ht0.ne' hm0.ne']
    linarith only [hEdge,hlogm]
  have huv : u=Real.exp v := by
    unfold u v
    rw [Real.sqrt_eq_rpow,← Real.exp_log (div_pos ht0 hm0),← Real.exp_mul,← Real.exp_add, Real.log_exp]
    congr 1
    ring
  have hRet := denominator_retains_certificate hRR hj hn hvX hvEdge hmin hMass
  have hOmit := omitted_progression_weight (u := ⌊u⌋₊) hj hm hjm hmN
  have hFull := restricted_denominator_from_theta hj
    (fun t ht => (theta_from_RR hRR hj ht).1) (theta_from_RR hRR hj le_rfl).2 hvX
  have hvb : 0<v+shift j := by
    have hh : 0<shift j := by rcases hj with rfl|rfl <;> norm_num [shift]
    linarith only [hh,hvX,log_cutoffs.1]
  have hLt : L<1 := by
    have hh := checked_loss_step hn hj
    unfold lossOKAt at hh
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
    have h' := (of_decide_eq_true h).2
    unfold L
    exact (div_lt_one (by norm_num [D])).mpr (by exact_mod_cast h')
  have hK : 0<OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
  have hH : 0<H := by
    have hh : 0<shift j := by rcases hj with rfl|rfl <;> norm_num [shift]
    dsimp [H]; linarith only [hh,htlog,hml']
  have hdenpos : 0<d*(1-L)*H^(399/200:ℝ) := by
    have hd : 0<d := by rcases hm with rfl|(rfl|rfl) <;> norm_num [d]
    exact mul_pos (mul_pos hd (sub_pos.mpr hLt)) (Real.rpow_pos_of_pos hH _)
  have hScaled : H^(399/200:ℝ)/OPN.sieveK j ≤ OPN.sieveSum (localWeight j) ⌊u⌋₊ := by
    have ha : H ≤ 2*(v+shift j) := by
      dsimp [H,v]
      rw [Real.log_div ht0.ne' hm0.ne']
      linarith only [hml]
    have hh := Real.rpow_le_rpow hH.le ha (by norm_num : (0:ℝ)≤399/200)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hvb.le] at hh
    have hk : (2:ℝ)^(399/200:ℝ) ≤ OPN.sieveK j*(if j=3 then 311/1000 else 18357/100000) := by
      rcases hj with rfl|rfl
      · exact scaled_constants.1
      · exact scaled_constants.2
    rw [huv]
    apply le_trans _ hFull
    apply (div_le_iff₀ hK).mpr
    have h := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hvb.le (399/200:ℝ))
    exact hh.trans (by convert h using 1 <;> ring)
  have hRet' : (1-L)*OPN.sieveSum (localWeight j) ⌊u⌋₊ ≤
      OPN.sieveSum (broadWeight N j) ⌊u⌋₊ := by rwa [huv]
  have hd : 0<d := by rcases hm with rfl|(rfl|rfl) <;> norm_num [d]
  have hDen := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hScaled (sub_nonneg.mpr hLt.le)).trans hRet')
      (div_nonneg hd.le hm0.le)).trans hOmit
  have hDen' : d*(1-L)*H^(399/200:ℝ)/(m*OPN.sieveK j) ≤
      OPN.sieveSum (OPN.progWeight N j m) ⌊u⌋₊ := by convert hDen using 1 <;> ring
  have hDenPos := (div_pos hdenpos (mul_pos hm0 hK)).trans_le hDen'
  have hmin' (p : ℕ) (hp : p∈N.primeFactors) : y≤(p:ℝ) := by
    have hp' : (0:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact (Real.exp_log hp') ▸ Real.exp_le_exp.mpr (hmin p hp)
  have hs := OPN.broad_progression_count (q := q) (E := E) hN hperf ho hj hm hLS (Real.one_le_exp (by norm_num))
    ht hu hmin' hDenPos
  apply hs.trans
  apply add_le_add_right
  have hnum : (t-y)/m+1+u^2 ≤ ((1018316/1000000:ℝ)*t-y+m)/m := by
    have heu : u^2=Real.exp (-4)*(t/m) := by
      unfold u
      rw [mul_pow, Real.sq_sqrt (div_nonneg ht0.le hm0.le),← Real.exp_natCast_mul]
      norm_num
    have hh := mul_le_mul_of_nonneg_right exp_minus_four_bound.le (div_nonneg ht0.le hm0.le)
    rw [heu]
    have he : ((1018316/1000000:ℝ)*t-y+m)/m = (t-y)/m+1+(18316/1000000:ℝ)*(t/m) := by
      field_simp [hm0.ne'] <;> ring
    rw [he]
    linarith only [hh]
  have hnum0 : 0≤(t-y)/m+1+u^2 := by
    exact add_nonneg (add_nonneg (div_nonneg (sub_nonneg.mpr ht) hm0.le) zero_le_one) (sq_nonneg _)
  have hFinal := div_le_div₀ (hnum0.trans hnum) hnum (div_pos hdenpos (mul_pos hm0 hK)) hDen'
  refine hFinal.trans (le_of_eq ?_)
  change (((1018316/1000000:ℝ)*t-y+m)/m)/(d*(1-L)*H^(399/200:ℝ)/(m*OPN.sieveK j)) =
    (OPN.sieveK j*((1018316/1000000:ℝ)*t-y+m))/(d*(1-L)*H^(399/200:ℝ))
  generalize hdp : d*(1-L)*H^(399/200:ℝ) = Q at *
  field_simp [hm0.ne',hK.ne',hdenpos.ne']

#print axioms pointwise_trace_count
end NewBounds
