import BroadRetention
import BroadShort

namespace OPNTable

noncomputable def broadDenLoss (j v r : ℝ) : ℝ :=
  let z := (v-Real.log r+j+4)/(v+j)
  z*(1+199*z)/200

theorem broad_denominator_loss_from_ratio (hRR : RRBounds) {N j : ℕ} (hj : j=3∨j=5)
    {v : ℝ} (hv : Real.log (X:ℝ)≤v)
    (hmin : ∀ r ∈ N.primeFactors, (10:ℝ)^16 ≤ (r:ℝ)) :
    let u := ⌊Real.exp v⌋₊
    let G := OPN.sieveSum (localWeight j) u
    (G-OPN.sieveSum (broadWeight N j) u)/G ≤
      (1005/1000:ℝ)*(j-1)*∑ r ∈ N.primeFactors.filter (fun r => r≤u ∧ r%j=1),
        (r:ℝ)⁻¹ * broadDenLoss (shift j) v r := by
  classical
  dsimp only
  let u := ⌊Real.exp v⌋₊
  let G := OPN.sieveSum (localWeight j) u
  have hB : 0<shift j := by rcases hj with rfl | rfl <;> norm_num [shift]
  have hvb : 0<v+shift j := by
    have hh := log_cutoffs.1
    linarith only [hh,hv,hB]
  have hG : 0<G := by
    have hh := restricted_denominator_from_theta hj
      (fun t ht => (theta_from_RR hRR hj ht).1) (theta_from_RR hRR hj le_rfl).2 hv
    exact (mul_pos (by rcases hj with rfl | rfl <;> norm_num)
      (Real.rpow_pos_of_pos hvb _)).trans_le hh
  have hmain := div_le_div_of_nonneg_right (broad_loss_sum N hj u) hG.le
  apply hmain.trans
  rw [Finset.sum_div,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro r hr
  have hp := Nat.prime_of_mem_primeFactors hr
  have hr0 : (0:ℝ)<r := by exact_mod_cast hp.pos
  have hl := broad_loss_local hj hp (hmin r hr)
  by_cases hrU : r≤u
  · by_cases hm : r%j=1
    · rw [if_pos hm] at hl
      rw [if_pos ⟨hrU,hm⟩]
      have hrv : Real.log (r:ℝ)≤v := by
        have hh := (Nat.le_floor_iff (Real.exp_pos v).le).mp hrU
        have h := Real.log_le_log hr0 hh
        rwa [Real.log_exp] at h
      let w := v-Real.log (r:ℝ)
      have hw : 0≤w := sub_nonneg.mpr hrv
      have hwv : w≤v := by
        have h := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ)≤r)
        dsimp [w]; linarith
      have hf : ⌊Real.exp w⌋₊ = u/r := by
        dsimp [w,u]
        rw [Real.exp_sub,Real.exp_log hr0]
        exact Nat.floor_div_natCast (Real.exp v) r
      have hratio := ratio_actual_all hRR hj hw hwv hv
      rw [hf] at hratio
      have hz : 0≤(w+shift j+4)/(v+shift j) := by positivity
      have hpoly := OPN.polynomial_dominates_power hz
      have hdelta : 0 ≤ localWeight j r-zeroWeight j r := sub_nonneg.mpr (zeroWeight_bounds hj r).2
      have hsmall := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ)≤1004/1000)
      have hR : 0≤OPN.sieveSum (localWeight j) (u/r)/G := by
        exact div_nonneg (Finset.sum_nonneg fun n _ => OPN.squarefreeWeight_nonneg _ (localWeight_nonneg hj) n) hG.le
      have hX := mul_le_mul hl (hratio.trans hsmall) hR (hdelta.trans hl)
      have hJ : 0≤(j:ℝ)-1 := by rcases hj with rfl|rfl <;> norm_num
      have hP : 0≤broadDenLoss (shift j) v r := by
        unfold broadDenLoss
        exact OPN.weightPol_nonneg hz
      calc
        _ = (localWeight j r-zeroWeight j r)*(OPN.sieveSum (localWeight j) (u/r)/G) := by ring
        _ ≤ ((100001/100000:ℝ)*(j-1)/r)*((1004/1000)*broadDenLoss (shift j) v r) := hX
        _ ≤ _ := by
          rw [inv_eq_one_div]
          rw [show ((100001/100000:ℝ)*(j-1)/r)*(1004/1000*broadDenLoss (shift j) v r) =
            (100001/100000*1004/1000)*(((j:ℝ)-1)/r*broadDenLoss (shift j) v r) by ring,
            show (1005/1000:ℝ)*(j-1)*(1/r*broadDenLoss (shift j) v r) =
              (1005/1000)*(((j:ℝ)-1)/r*broadDenLoss (shift j) v r) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (div_nonneg hJ hr0.le) hP)
    · rw [if_neg hm] at hl
      rw [if_neg (by simp [hm])]
      have hS : 0 ≤ OPN.sieveSum (localWeight j) (u/r) :=
        Finset.sum_nonneg fun n _ => OPN.squarefreeWeight_nonneg _ (localWeight_nonneg hj) n
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hl hS) hG.le
  · rw [if_neg (show ¬(r≤⌊Real.exp v⌋₊ ∧ r%j=1) from fun h => hrU h.1)]
    have hz : u/r=0 := Nat.div_eq_of_lt (lt_of_not_ge hrU)
    simp [hz,OPN.sieveSum]

#print axioms broad_denominator_loss_from_ratio
end OPNTable
