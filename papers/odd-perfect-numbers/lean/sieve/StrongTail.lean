import StrongMass
import StrongClosing

open Set MeasureTheory
namespace NewBounds
open OPNTable

theorem strong_perfect_mass_below_694 {N : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ)) :
    ∑ p∈N.primeFactors, (p:ℝ)⁻¹ < (694/1000:ℝ) := by
  classical
  have hprod := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) hN
  simp only [Nat.mul_one,hperf] at hprod
  let f := fun p : ℕ => (∑ k ∈ Finset.range (N.factorization p+1), (p:ℝ)^k) /
    (p:ℝ)^N.factorization p
  have hfprod : (∏ p∈N.primeFactors, f p)=2 := by
    unfold f
    rw [Finset.prod_div_distrib]
    have h1 : (∏ p∈N.primeFactors, ∑ k ∈ Finset.range (N.factorization p+1), (p:ℝ)^k)=2*(N:ℝ) := by
      exact_mod_cast hprod.symm
    have h2 : (∏ p∈N.primeFactors, (p:ℝ)^N.factorization p) = (N:ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hN).symm
    rw [h1,h2,mul_div_cancel_right₀ _ (by exact_mod_cast hN)]
  have hf (p : ℕ) (hp : p∈N.primeFactors) : 1+(p:ℝ)⁻¹ ≤ f p := by
    have hp0 : (0:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have he : 0<N.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (show p∈N.factorization.support by simpa using hp))
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    unfold f
    rw [ha]
    have hG : (p:ℝ)^a+(p:ℝ)^(a+1) ≤
        ∑ k ∈ Finset.range (a+1+1), (p:ℝ)^k := by
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have h := Finset.sum_nonneg (fun k _ => pow_nonneg hp0.le k :
        ∀ k∈Finset.range a, 0≤(p:ℝ)^k)
      linarith only [h]
    apply (le_div_iff₀ (pow_pos hp0 _)).mpr
    rw [pow_succ]
    field_simp [hp0.ne'] at *
    rw [pow_succ] at hG
    nlinarith only [hG]
  have hpos (p : ℕ) (hp : p∈N.primeFactors) : 0<f p :=
    (show (0:ℝ)<1+(p:ℝ)⁻¹ by positivity).trans_le (hf p hp)
  have hlog : (∑ p∈N.primeFactors, Real.log (f p)) = Real.log 2 := by
    rw [← Real.log_prod (fun p hp => (hpos p hp).ne'),hfprod]
  have hterm (p : ℕ) (hp : p∈N.primeFactors) :
      (p:ℝ)⁻¹-1/((p:ℝ)*((p:ℝ)-1)) ≤ Real.log (f p) := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (0:ℝ)<p := by linarith
    have hq : 0 < 1+(p:ℝ)⁻¹ := by positivity
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at hh
    apply le_trans _ (Real.log_le_log hq (hf p hp))
    have he : 1-(1+(p:ℝ)⁻¹)⁻¹ = 1/((p:ℝ)+1) := by
      field_simp [hp0.ne',show (p:ℝ)+1≠0 by linarith]
      <;> ring
    have h' : 1/((p:ℝ)+1) ≤ Real.log (1+(p:ℝ)⁻¹) := by linarith only [hh,he]
    apply le_trans _ h'
    have hp2 : 0 < (p:ℝ)-1 := by linarith
    have hh : 1/((p:ℝ)*((p:ℝ)+1)) ≤ 1/((p:ℝ)*((p:ℝ)-1)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hp0 hp2) (by nlinarith)
    have he' : (p:ℝ)⁻¹-1/((p:ℝ)*((p:ℝ)+1)) = 1/((p:ℝ)+1) := by
      field_simp [hp0.ne',show (p:ℝ)+1≠0 by linarith]
      <;> ring
    linarith only [hh,he']
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib,hlog] at hsum
  have hc := OPN.reciprocal_correction_bound N.primeFactors (10^20) (by norm_num)
    (fun p hp => by exact_mod_cast strong_log_min_prime_large hmin hp)
  norm_num only [Nat.cast_ofNat,show (10:ℝ)^20=100000000000000000000 by norm_num] at hc
  linarith only [hsum,hc,Real.log_two_lt_d9]

#print axioms strong_perfect_mass_below_694
end NewBounds

namespace NewBounds
open OPNTable

theorem strong_exp_tail_lt_seventeen : Real.exp ((4001/1000:ℝ)*(694/1000)) < 17 := by
  have hh := (logsMatch_sound checked_logs_match (n := 17) (by decide) (by decide)).1
  have hv : 2780000000000000≤(logs 17).1 := by native_decide
  have hv' : (2780000000000000:ℝ)≤((logs 17).1:ℝ) := by exact_mod_cast hv
  rw [show (OPNTable.D:ℝ)=1000000000000000 by norm_num [OPNTable.D]] at hh
  change ((logs 17).1:ℝ)≤1000000000000000*Real.log (17:ℝ) at hh
  rw [← Real.exp_log (by norm_num : (0:ℝ)<17), Real.exp_lt_exp]
  linarith only [hh,hv']

theorem strong_tail_local {j r : ℕ} (hj : j=3∨j=5) (hr : r.Prime) (hbig : (10:ℝ)^20≤r) :
    Real.exp (-(4001/1000:ℝ)/r)*(1+localWeight j r) ≤ 1+zeroWeight j r := by
  have hjr : j<r := by
    have hh : (j:ℝ)<r := by
      rcases hj with rfl|rfl <;> change (10:ℝ)^20≤(r:ℝ) at hbig <;> norm_num at hbig ⊢ <;> linarith
    exact_mod_cast hh
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr.pos
  have hr1 : (1:ℝ)<r := by exact_mod_cast hr.one_lt
  have hden : 0<(r:ℝ)-j := sub_pos.mpr (by exact_mod_cast hjr)
  have hK : (j:ℝ)-1≤4 := by rcases hj with rfl|rfl <;> norm_num
  have hJ : (j:ℝ)≤5 := by rcases hj with rfl|rfl <;> norm_num
  have hrel : ((j:ℝ)-1)/((r:ℝ)-j) ≤ (4001/1000:ℝ)/r := by
    apply (div_le_div_iff₀ hden hr0).mpr
    rw [show (10:ℝ)^20=100000000000000000000 by norm_num] at hbig
    have hh := mul_le_mul_of_nonneg_right hK hr0.le
    linarith only [hh,hJ,hbig]
  rw [zeroWeight_prime hj hr]
  unfold localWeight localCount
  rw [if_neg (Nat.not_le_of_lt hr.one_lt),if_neg (Ne.symm hjr.ne)]
  split_ifs
  · have hE : ((r:ℝ)-1)/((r:ℝ)-j) ≤ Real.exp ((4001/1000:ℝ)/r) := by
      have hh := Real.add_one_le_exp ((4001/1000:ℝ)/r)
      have he : ((r:ℝ)-1)/((r:ℝ)-j) = 1+((j:ℝ)-1)/((r:ℝ)-j) := by
        field_simp [hden.ne']; ring
      rw [he]
      linarith only [hh,hrel]
    rw [show (-(4001/1000:ℝ)/r)= -((4001/1000:ℝ)/r) by ring, Real.exp_neg]
    have hpos := Real.exp_pos ((4001/1000:ℝ)/r)
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hpos).mpr
    have h := mul_le_mul_of_nonneg_left hE (show (0:ℝ)≤1+1/((r:ℝ)-1) by positivity)
    convert h using 1 <;> field_simp [hden.ne',(sub_pos.mpr hr1).ne'] <;> ring
  · rw [Nat.cast_one]
    have hh : Real.exp (-(4001/1000:ℝ)/r)≤1 := Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr0.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh
      (show (0:ℝ)≤1+1/((r:ℝ)-1) by positivity)

theorem strong_sieve_product_retention (a w f : ℕ → ℝ) (R : Finset ℕ) (u : ℕ)
    (hR : ∀ p∈R, p.Prime)
    (hw : ∀ p, 0≤w p ∧ w p≤a p)
    (hf : ∀ p∈R, 0≤f p ∧ f p*(1+a p)≤1+w p) :
    (∏ p∈R, f p)*OPN.sieveSum a u ≤
      OPN.sieveSum (fun p => if p∈R then w p else a p) u := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hpR ih =>
    let c := fun q => if q∈R then w q else a q
    have hc : ∀ q, 0≤c q := by
      intro q
      unfold c
      split_ifs
      · exact (hw q).1
      · exact (hw q).1.trans (hw q).2
    have hcp : c p=a p := by simp [c,hpR]
    have hU : (fun q => if q∈insert p R then w q else a q) = Function.update c p (w p) := by
      funext q
      by_cases h : q=p
      · subst q; simp
      · simp [c,h,Function.update_of_ne]
    have h1 := ih (fun q h => hR q (Finset.mem_insert_of_mem h))
      (fun q h => hf q (Finset.mem_insert_of_mem h))
    have h2 := OPN.sieve_weight_update c hc (hR p (Finset.mem_insert_self _ _)) u (w p) (hw p).1
      (hcp.symm ▸ (hw p).2)
    have hf' := hf p (Finset.mem_insert_self _ _)
    have hpc : f p ≤ (1+w p)/(1+c p) := (le_div_iff₀ (by linarith only [hc p])).mpr (by rw [hcp]; exact hf'.2)
    rw [Finset.prod_insert hpR,hU,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hf'.1).trans
      ((mul_le_mul_of_nonneg_right hpc (Finset.sum_nonneg fun k _ => OPN.squarefreeWeight_nonneg c hc k)).trans h2)

theorem strong_tail_denominator (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    {j : ℕ} (hj : j=3∨j=5) (u : ℕ) :
    OPN.sieveSum (localWeight j) u/17 ≤ OPN.sieveSum (broadWeight N j) u := by
  classical
  let f := fun p : ℕ => Real.exp (-(4001/1000:ℝ)/p)
  have h := strong_sieve_product_retention (localWeight j) (zeroWeight j) f N.primeFactors u
    (fun _ hr => Nat.prime_of_mem_primeFactors hr) (zeroWeight_bounds hj)
    (fun p hp => ⟨(Real.exp_pos _).le,strong_tail_local hj (Nat.prime_of_mem_primeFactors hp)
      (strong_log_min_prime_large hmin hp)⟩)
  have he : OPN.sieveSum (fun p => if p∈N.primeFactors then zeroWeight j p else localWeight j p) u =
      OPN.sieveSum (broadWeight N j) u := by
    apply sieveSum_congr_primes
    intro p hp _
    unfold broadWeight
    split_ifs <;> simp [zeroWeight_prime hj hp]
  rw [he] at h
  have hprod : (∏ p∈N.primeFactors, f p) = Real.exp (-(4001/1000:ℝ)*(∑ p∈N.primeFactors, (p:ℝ)⁻¹)) := by
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    unfold f
    rw [div_eq_mul_inv]
  have hlow : (1:ℝ)/17 ≤ ∏ p∈N.primeFactors, f p := by
    rw [hprod,neg_mul,Real.exp_neg,one_div]
    apply inv_anti₀ (Real.exp_pos _)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (strong_perfect_mass_below_694 hN hperf hmin).le (by norm_num))).trans strong_exp_tail_lt_seventeen.le
  rw [div_eq_inv_mul,← one_div]
  exact (mul_le_mul_of_nonneg_right hlow (Finset.sum_nonneg fun k _ =>
    OPN.squarefreeWeight_nonneg _ (localWeight_nonneg hj) k)).trans h

#print axioms strong_tail_denominator
end NewBounds

namespace NewBounds
open OPNTable

theorem strong_terminal_grid_value : strong_computedTrace.grid[311]! = strong_traceRight ∧
    strong_traceRight=10048791814 ∧ (strong_computedTrace.integrals[0]!)[311]! = strong_traceArea := by native_decide

theorem strong_terminal_large : (10^7:ℝ)≤strong_xGrid 311 := by
  rw [strong_xGrid,strong_terminal_grid_value.1,strong_terminal_grid_value.2.1]
  norm_num [U]

theorem strong_tail_pointwise (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q j : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hj : j=3∨j=5)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    {t : ℝ} (ht : strong_gridT 311≤t) :
    ((OPN.countMode N q j 1 E t).card:ℝ) ≤ Real.sqrt t +
      (17*(1018316/1000000:ℝ)*OPN.sieveK j)*t*(Real.log t)^(-(399/200):ℝ) -
      OPN.sieveK j*(strong_gridT 0-1)*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ) := by
  let u := Real.exp (-2)*Real.sqrt t
  let v := Real.log t/2-2
  let H := Real.log t+strong_sliceH j 1
  let K := OPN.sieveK j
  let A := (1018316/1000000:ℝ)
  let Y := strong_gridT 0
  have ht0 : 0<t := (Real.exp_pos _).trans_le ht
  have hl := Real.log_le_log (Real.exp_pos (strong_xGrid 311)) ht
  change Real.log (Real.exp (strong_xGrid 311)) ≤ _ at hl
  rw [Real.log_exp] at hl
  have hY : 1≤Y := Real.one_le_exp (by rw [strong_xGrid_start]; norm_num)
  have hyt : Y≤t := (Real.exp_le_exp.mpr (strong_xGrid_mono (Nat.zero_le _) le_rfl)).trans ht
  have hLX : Real.log (X:ℝ)≤v := by dsimp [v]; linarith only [hl,strong_terminal_large,log_cutoffs.2]
  have huv : u=Real.exp v := by
    unfold u v
    rw [Real.sqrt_eq_rpow,← Real.exp_log ht0,← Real.exp_mul,← Real.exp_add,Real.log_exp]
    congr 1
    ring
  have hFull : H^(399/200:ℝ)/K ≤ OPN.sieveSum (localWeight j) ⌊u⌋₊ := by
    have h := full_denominator hj hRR (show Real.exp (241/5)≤t from
      (Real.exp_le_exp.mpr (show (241/5:ℝ)≤6332/125 by norm_num)).trans
        (by simpa only [Y,strong_gridT,strong_xGrid_start] using hyt))
    simpa [H,strong_sliceH,strong_modeLog,K,u,OPN.sieveK,add_sub_assoc] using h
  have hH' : 0<strong_sliceH j 1 := by
    rcases hj with rfl|rfl <;> norm_num [strong_sliceH,shift,strong_modeLog]
  have hlog : 0<Real.log t := by linarith only [hl,strong_terminal_large]
  have hH : 0<H := by dsimp [H]; linarith only [hlog,hH']
  have hK : 0<K := by dsimp [K,OPN.sieveK]; split_ifs <;> norm_num
  have hD : H^(399/200:ℝ)/(17*K) ≤ OPN.sieveSum (OPN.progWeight N j 1) ⌊u⌋₊ := by
    have h := strong_tail_denominator hN hperf hmin hj ⌊u⌋₊
    have ho := omitted_progression_weight (N := N) (u := ⌊u⌋₊) hj (Or.inl rfl)
      (by rcases hj with rfl|rfl <;> decide) (by simp [Nat.not_prime_one])
    norm_num only [Nat.cast_one,sub_self,max_eq_left (by norm_num : (0:ℝ)≤1),div_one,one_mul] at ho
    have hh := (div_le_div_of_nonneg_right hFull (show (0:ℝ)≤17 by norm_num)).trans (h.trans ho)
    simpa only [div_div,mul_comm] using hh
  have hDpos : (0:ℝ)<H^(399/200:ℝ)/(17*K) := div_pos (Real.rpow_pos_of_pos hH _) (by positivity)
  have hmin' (p : ℕ) (hp : p∈N.primeFactors) : Y≤(p:ℝ) := by
    have hp' : (0:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold Y strong_gridT
    rw [strong_xGrid_start,← Real.exp_log hp']
    exact Real.exp_le_exp.mpr (hmin p hp)
  have hCount := OPN.broad_progression_count (q := q) (E := E) (j := j) (m := 1) hN hperf ho hj
    (Or.inl rfl) hLS hY hyt (by unfold u; positivity) hmin' (hDpos.trans_le hD)
  simp only [Nat.cast_one,div_one] at hCount
  have hu2 : u^2=Real.exp (-4)*t := by
    unfold u
    rw [mul_pow,Real.sq_sqrt ht0.le,← Real.exp_natCast_mul]
    norm_num
  have hnum : t-Y+1+u^2 ≤ A*t-Y+1 := by
    rw [hu2]
    have h := mul_le_mul_of_nonneg_right exp_minus_four_bound.le ht0.le
    unfold A
    linarith only [h]
  have hnum0 : 0≤A*t-Y+1 := by linarith only [hnum,show 0≤t-Y+1+u^2 by nlinarith only [hyt,sq_nonneg u]]
  have hh := hCount.trans (add_le_add_right (div_le_div₀ hnum0 hnum hDpos hD) _)
  have huS : u≤Real.sqrt t := (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (Real.exp_le_one_iff.mpr (by norm_num)))
  have hInv : H^(-(399/200):ℝ) ≤ (Real.log t)^(-(399/200):ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlog (show Real.log t≤H by dsimp [H]; linarith only [hH']) (by norm_num)
  apply hh.trans
  change u+(A*t-Y+1)/(H^(399/200:ℝ)/(17*K)) ≤
    Real.sqrt t+17*A*K*t*(Real.log t)^(-(399/200):ℝ)-K*(Y-1)*H^(-(399/200):ℝ)
  have he : (A*t-Y+1)/(H^(399/200:ℝ)/(17*K)) =
      (17*A*K*t-17*K*(Y-1))*H^(-(399/200):ℝ) := by
    rw [Real.rpow_neg hH.le,div_div_eq_mul_div]
    ring
  rw [he]
  have hM := mul_le_mul_of_nonneg_left hInv (show 0≤17*A*K*t by unfold A; positivity)
  have hS := mul_nonneg (show 0≤16*K*(Y-1) by positivity) (Real.rpow_nonneg hH.le (-(399/200):ℝ))
  nlinarith only [hM,hS,huS]

#print axioms strong_tail_pointwise
end NewBounds

namespace NewBounds
open OPNTable

set_option maxHeartbeats 900000 in
theorem strong_cumulative_mode1_subtraction (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q n : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hn : n≤311)
    (hmin : ∀ p∈N.primeFactors, (6332/125:ℝ)≤Real.log (p:ℝ))
    (hMass : ∀ j, (j=3∨j=5) → ∀ k < n, strong_actualMass N j k≤strong_signedMass j k)
    {t : ℝ} (ht : t∈Ioc (strong_gridT 0) (strong_gridT n)) :
    OPN.weightedCount (strong_selectedMode N q 1 E) t ≤
      strong_cumulativeEnvelope 0 n t+2*t^(-(3/2):ℝ) -
      (∑ j ∈ ({3,5}:Finset ℕ), OPN.sieveK j*(strong_gridT 0-1)*
        (t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ)) := by
  induction n with
  | zero => exact (ht.1.not_ge ht.2).elim
  | succ n ih =>
    simp only [strong_cumulativeEnvelope]
    split_ifs with h
    · exact ih (by omega) (fun j hj k hk => hMass j hj k (by omega)) ⟨ht.1,h⟩
    · have hN' : n<311 := by omega
      have ht0 : 0<t := (Real.exp_pos _).trans ht.1
      have htlog := Real.log_le_log ht0 ht.2
      change Real.log t ≤ Real.log (Real.exp (strong_xGrid (n+1))) at htlog
      rw [Real.log_exp] at htlog
      have htlog0 := Real.log_le_log (Real.exp_pos (strong_xGrid 0)) ht.1.le
      change Real.log (Real.exp (strong_xGrid 0)) ≤ Real.log t at htlog0
      rw [Real.log_exp,strong_xGrid_start] at htlog0
      have htY : Real.exp (6332/125)≤t := by simpa only [strong_gridT,strong_xGrid_start] using ht.1.le
      have htYY : 1≤strong_gridT 0 := Real.one_le_exp (by rw [strong_xGrid_start]; norm_num)
      have haux (j : ℕ) (hj : j=3∨j=5) :
          ((OPN.countMode N q j 1 E t).card:ℝ) ≤ Real.sqrt t+
            strong_shapeTerm j 0 n t*t - OPN.sieveK j*(strong_gridT 0-1)*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ) := by
        have hh := strong_pointwise_trace_count (q := q) (E := E) hRR hLS hN hperf ho hj (Or.inl rfl)
          (by rcases hj with rfl|rfl <;> decide) (by simp [Nat.not_prime_one]) hN' htY htlog hmin
          (fun k hk => hMass j hj k (by omega))
        let H := Real.log t+2*shift j-4-strong_modeLog 1
        let L := (strong_stepLoss strong_computedTrace j n:ℝ)/D
        let A := (1018316/1000000:ℝ)
        let K := OPN.sieveK j
        let Y := strong_gridT 0
        have hL₀ : 0≤L := by unfold L; positivity
        have hL : L<1 := by
          have hh := strong_checked_loss_step hN' hj
          unfold strong_lossOKAt at hh
          have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1).1
          exact (div_lt_one (by norm_num [D])).mpr (by exact_mod_cast (of_decide_eq_true h).2)
        have hH : 0<H := by
          have hh : 0<strong_sliceH j 1 := by rcases hj with rfl|rfl <;> norm_num [strong_sliceH,shift,strong_modeLog]
          unfold strong_sliceH at hh
          dsimp [H]
          linarith only [hh,htlog0]
        have hK : 0<K := by unfold K OPN.sieveK; split_ifs <;> norm_num
        have hhs : Real.exp (-2)*Real.sqrt (t/(1:ℝ)) ≤ Real.sqrt t := by
          rw [div_one]
          exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by norm_num))
        have hnum : ((OPN.countMode N q j 1 E t).card:ℝ) ≤ Real.sqrt t+
            K*(A*t-Y+1)/((1-L)*H^(399/200:ℝ)) := by
          dsimp only at hh
          have hmax : max 1 (((1:ℕ):ℝ)-1)=1 := by norm_num
          rw [hmax,one_mul,Nat.cast_one] at hh
          have hYeq : Y = Real.exp (6332/125) := by simp only [Y,strong_gridT,strong_xGrid_start]
          rw [hYeq]
          exact hh.trans (add_le_add hhs le_rfl)
        apply hnum.trans
        have he : strong_shapeTerm j 0 n t = K*A/(1-L)*H^(-(399/200):ℝ) := by
          have hj1 : strong_broadMode 0≠j := by rcases hj with rfl|rfl <;> decide
          unfold strong_shapeTerm strong_sliceC
          rw [if_neg hj1]
          have he : Real.log t+strong_sliceH j 1=H := by unfold H strong_sliceH; ring
          change K*A/(max 1 ((1:ℝ)-1)*(1-L))*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ) = _
          rw [he]
          norm_num
        rw [he,show Real.log t+strong_sliceH j 1=H by unfold H strong_sliceH; ring]
        have hp := Real.rpow_pos_of_pos hH (399/200:ℝ)
        change _ ≤ Real.sqrt t+K*A/(1-L)*H^(-(399/200):ℝ)*t-K*(Y-1)*H^(-(399/200):ℝ)
        rw [Real.rpow_neg hH.le]
        apply (le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr hL) hp))
        field_simp [(sub_pos.mpr hL).ne',hp.ne']
        nlinarith only [mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr htYY)) hL₀]
      have hcount := add_le_add (haux 3 (Or.inl rfl)) (haux 5 (Or.inr rfl))
      classical
      rw [OPN.weightedCount_eq_card]
      have hhsub : (strong_selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)<t) ⊆
          (strong_selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)≤t) := by
        intro p hp
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨ha,hb.le⟩
      have hc : (((strong_selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)<t)).card:ℝ) ≤
          ((OPN.countMode N q 3 1 E t).card:ℝ)+((OPN.countMode N q 5 1 E t).card:ℝ) := by
        exact_mod_cast (Finset.card_le_card hhsub).trans_eq strong_selected_count_split
      apply (mul_le_mul_of_nonneg_right (hc.trans hcount) (inv_nonneg.mpr (sq_nonneg t))).trans
      apply le_of_eq
      have he : t^(-(3/2):ℝ)=Real.sqrt t/t^2 := by
        rw [show (-(3/2):ℝ)=(1/2)-((2:ℕ):ℝ) by norm_num,Real.rpow_sub ht0,Real.rpow_natCast,← Real.sqrt_eq_rpow]
      rw [he]
      unfold strong_mainEnvelope
      simp only [Finset.sum_insert,Finset.mem_singleton,show (3:ℕ)≠5 by decide,not_false_eq_true,Finset.sum_singleton]
      field_simp [ht0.ne'] <;> ring

#print axioms strong_cumulative_mode1_subtraction
end NewBounds

namespace NewBounds

noncomputable def strong_savingTerm (t : ℝ) : ℝ :=
  ∑ j ∈ ({3,5}:Finset ℕ), OPN.sieveK j*(strong_gridT 0-1)*
        (t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ)

noncomputable def strong_tailEnvelope (t : ℝ) : ℝ :=
  (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))*t⁻¹*(Real.log t)^(-(399/200):ℝ)

theorem strong_savingTerm_integrable : IntegrableOn strong_savingTerm (Ioi (strong_gridT 0)) := by
  unfold strong_savingTerm
  apply integrable_finsetSum
  intro j hj
  have hj' : j=3∨j=5 := by simpa using hj
  have hY : 0<strong_gridT 0 := Real.exp_pos _
  have hh : 1≤Real.log (strong_gridT 0)+strong_sliceH j 1 := by
    rw [strong_gridT,Real.log_exp,strong_xGrid_start]
    rcases hj' with rfl|rfl <;> norm_num [strong_sliceH,OPNTable.shift,strong_modeLog]
  have hi := OPN.shifted_log_square_integrable hY hh (by norm_num : (0:ℝ)≤399/200)
  have he : (fun t : ℝ => OPN.sieveK j*(strong_gridT 0-1)*(t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ)) =
      fun t => (OPN.sieveK j*(strong_gridT 0-1))*((t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ)) := by
    funext t
    ring
  rw [he]
  exact hi.const_mul _

theorem strong_tail_integral_closed :
    (∫ t in Ioi (strong_gridT 311),strong_tailEnvelope t) =
      (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))*
        (strong_xGrid 311)^(-(199/200):ℝ)/(199/200) := by
  unfold strong_tailEnvelope
  have hY : 0<strong_gridT 311 := Real.exp_pos _
  have hh : 0<Real.log (strong_gridT 311)+0 := by
    rw [strong_gridT,Real.log_exp,add_zero]
    linarith only [strong_terminal_large]
  have he := OPN.shifted_log_tail hY hh (by norm_num : (1:ℝ)<399/200)
  simp only [add_zero,strong_gridT,Real.log_exp] at he
  rw [show (1-399/200:ℝ)=-(199/200) by norm_num,show (399/200-1:ℝ)=199/200 by norm_num] at he
  have hf : (fun t : ℝ => (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))*t⁻¹*(Real.log t)^(-(399/200):ℝ)) =
      fun t => (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))*(t⁻¹*(Real.log t)^(-(399/200):ℝ)) := by
    funext t; ring
  rw [hf,integral_const_mul]
  change _ = _
  unfold strong_gridT
  rw [he]
  ring

theorem strong_broad_tail_rounded : (∫ t in Ioi (strong_gridT 311),strong_tailEnvelope t) ≤ (strong_traceTail:ℝ)/D := by
  rw [strong_tail_integral_closed]
  have hp : strong_goodPower strong_traceRight = true := by native_decide
  have hz : 0<strong_traceRight := by rw [strong_terminal_grid_value.2.1]; decide
  have hh := (strong_goodPower_bounds hz hp).2.le
  have hx : strong_xGrid 311=(strong_traceRight:ℝ)/U := by unfold strong_xGrid; rw [strong_terminal_grid_value.1]
  rw [hx]
  have hD : 0<(D:ℝ) := by norm_num [D]
  apply (le_div_iff₀ hD).mpr
  have hh' := (le_div_iff₀ hD).mp hh
  have hc := le_ceil_real (17*aFactor*(k 3+k 5)*rat (power strong_traceRight+1)*200/199)
  unfold strong_traceTail
  have hc' : (17*(1018316/1000000:ℝ)*(OPN.sieveK 3+OPN.sieveK 5))*
      (((power strong_traceRight:ℝ)+1))*200/199 ≤
      (ceil (17*aFactor*(k 3+k 5)*rat (power strong_traceRight+1)*200/199):ℝ) := by
    norm_num [Rat.cast_mul,Rat.cast_div,Rat.cast_add,rat,k,OPN.sieveK,aFactor] at hc ⊢
    exact hc
  let C : ℝ := 17*(1018316/1000000)*(OPN.sieveK 3+OPN.sieveK 5)
  have hC : 0≤C*200/199 := by unfold C; norm_num [OPN.sieveK]
  have hh'' := mul_le_mul_of_nonneg_left hh' hC
  calc
    _ = (C*200/199)*(((strong_traceRight:ℝ)/U)^(-(199/200):ℝ)*D) := by unfold C; ring
    _ ≤ (C*200/199)*((power strong_traceRight:ℝ)+1) := hh''
    _ = C*((power strong_traceRight:ℝ)+1)*200/199 := by ring
    _ ≤ _ := hc' 

theorem strong_broad_saving_rounded : (strong_traceSaving:ℝ)/D ≤ (∫ t in Ioi (strong_gridT 0), strong_savingTerm t) := by
  have hY : 1≤strong_gridT 0 := Real.one_le_exp (by rw [strong_xGrid_start]; norm_num)
  have hY0 : 0<strong_gridT 0 := Real.exp_pos _
  have hq : (strong_gridT 0)⁻¹ ≤ (1:ℝ)/100000 := by
    rw [one_div]
    apply inv_anti₀ (by norm_num)
    have h := OPN.exp482_ge_ten16.trans (Real.exp_le_exp.mpr (show (241/5:ℝ)≤6332/125 by norm_num))
    simpa only [strong_gridT,strong_xGrid_start] using ((by norm_num : (100000:ℝ)≤10^16).trans h)
  have hsave (j : ℕ) (hj : j=3∨j=5) :
      (99999/100000:ℝ)*OPN.sieveK j*(1+(6332/125+strong_sliceH j 1))^(-(399/200):ℝ) ≤
      ∫ t in Ioi (strong_gridT 0), OPN.sieveK j*(strong_gridT 0-1)*
        (t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ) := by
    have hk : 0≤OPN.sieveK j := by unfold OPN.sieveK; split_ifs <;> norm_num
    have h1 : 0<Real.log (strong_gridT 0)+strong_sliceH j 1 := by
      rw [strong_gridT,Real.log_exp,strong_xGrid_start]
      rcases hj with rfl|rfl <;> norm_num [strong_sliceH,OPNTable.shift,strong_modeLog]
    have hs := mul_le_mul_of_nonneg_left (OPN.subtraction_lower_bound hY h1 (d := 399/200) (by norm_num)) hk
    have hlow : (99999/100000:ℝ)*OPN.sieveK j ≤ OPN.sieveK j*(1-(strong_gridT 0)⁻¹) := by
      nlinarith only [mul_le_mul_of_nonneg_left hq hk]
    have hpow : 0≤(1+(6332/125+strong_sliceH j 1))^(-(399/200):ℝ) := by
      apply Real.rpow_nonneg _ _
      rcases hj with rfl|rfl <;> norm_num [strong_sliceH,OPNTable.shift,strong_modeLog]
    have h := mul_le_mul_of_nonneg_right hlow hpow
    rw [show Real.log (strong_gridT 0)=6332/125 by unfold strong_gridT; rw [Real.log_exp,strong_xGrid_start]] at hs
    have hEq : (fun t : ℝ => OPN.sieveK j*(strong_gridT 0-1)*(t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ)) =
        fun t => (OPN.sieveK j*(strong_gridT 0-1))*((t^2)⁻¹*(Real.log t+strong_sliceH j 1)^(-(399/200):ℝ)) := by
      funext t; ring
    rw [hEq,integral_const_mul]
    exact h.trans (by convert hs using 1 <;> ring)
  have h3 := hsave 3 (Or.inl rfl)
  have h5 := hsave 5 (Or.inr rfl)
  have hsplit : (∫ t in Ioi (strong_gridT 0), strong_savingTerm t) =
    (∫ t in Ioi (strong_gridT 0), OPN.sieveK 3*(strong_gridT 0-1)*(t^2)⁻¹*(Real.log t+strong_sliceH 3 1)^(-(399/200):ℝ))+
    (∫ t in Ioi (strong_gridT 0), OPN.sieveK 5*(strong_gridT 0-1)*(t^2)⁻¹*(Real.log t+strong_sliceH 5 1)^(-(399/200):ℝ)) := by
    unfold strong_savingTerm
    rw [integral_finsetSum]
    · simp [Finset.sum_insert]
    intro j hj
    have hj' : j=3∨j=5 := by simpa using hj
    have hh : 1≤Real.log (strong_gridT 0)+strong_sliceH j 1 := by
      rw [strong_gridT,Real.log_exp,strong_xGrid_start]
      rcases hj' with rfl|rfl <;> norm_num [strong_sliceH,OPNTable.shift,strong_modeLog]
    have h := (OPN.shifted_log_square_integrable hY0 hh (by norm_num : (0:ℝ)≤399/200)).const_mul
      (OPN.sieveK j*(strong_gridT 0-1))
    convert h using 1
    funext t
    ring
  rw [hsplit]
  apply le_trans _ (add_le_add h3 h5)
  have hv : strong_traceSaving = 11852683754522 := by native_decide
  rw [hv]
  have h3' := (strong_goodPower_bounds (x := 54222) (by decide) (by native_decide)).1
  have h5' := (strong_goodPower_bounds (x := 54696) (by decide) (by native_decide)).1
  have hp3 : power 54222 = 18814615395972 := by native_decide
  have hp5 : power 54696 = 18652378123287 := by native_decide
  rw [hp3] at h3'
  rw [hp5] at h5'
  have hr (x : ℝ) (hx : 0<x) :
      x^(-(399/200):ℝ)=x^(-(199/200):ℝ)/x := by
    rw [show (-(399/200):ℝ)= -(199/200)-1 by norm_num, Real.rpow_sub hx,Real.rpow_one]
  norm_num [strong_sliceH,OPNTable.shift,strong_modeLog,OPN.sieveK,D,U] at h3' h5' ⊢
  rw [hr _ (by norm_num),hr _ (by norm_num)]
  linarith only [h3',h5']

#print axioms strong_broad_tail_rounded
#print axioms strong_broad_saving_rounded
end NewBounds
