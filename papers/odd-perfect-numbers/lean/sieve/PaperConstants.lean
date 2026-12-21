import IntegralCheck

namespace OPNTable
theorem lower_range_theta_margin :
    ((2052818 : ℝ)/10^6 + 4*(1412480/10^6))/2000 + (1610/1000)/4000000 < 5/1000 ∧
    ((2052818 : ℝ)/10^6 + 2*(1798158/10^6))/2000 + (1610/1000)/4000000 < 5/1000 := by
  norm_num

theorem upper_range_theta_margin :
    (213 : ℝ)/10^6 + 4560/10^6 + (1610/1000)/10^10 < 5/1000 := by norm_num

theorem shift_rewrite (v b : ℝ) :
    v/2-2+b = (v+(2*b-4))/2 := by ring

#print axioms lower_range_theta_margin
#print axioms upper_range_theta_margin
end OPNTable

namespace OPNTable
set_option exponentiation.threshold 1024 in
theorem denominator_coeff_3 {L : ℝ} (hL : 0 < L+3283/1000)
    (hX : L ≤ (1520181:ℝ)/100000) :
    (311/1000:ℝ) ≤ ((599/200)*(64638/100))/((L+3283/1000)^(599/200:ℝ)) := by
  have hL' : (L+3283/1000)^(599/200:ℝ) ≤
      ((1520181/100000+3283/1000:ℝ))^(599/200:ℝ) :=
    Real.rpow_le_rpow hL.le (by linarith) (by norm_num)
  have hpow : (1520181/100000+3283/1000:ℝ)^(599/200:ℝ) <
      ((599/200)*(64638/100))/(311/1000) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (200:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast (_ ^ (_:ℝ)) 200, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
  have hh := (le_div_iff₀ (by norm_num : (0:ℝ)<311/1000)).mp (hL'.trans hpow.le)
  nlinarith only [hh]

#print axioms denominator_coeff_3
end OPNTable

namespace OPNTable
set_option exponentiation.threshold 1024 in
theorem denominator_coeff_5 {L : ℝ} (hL : 0 < L+3520/1000)
    (hX : L ≤ (1520181:ℝ)/100000) :
    (18357/100000:ℝ) ≤ ((599/200)*(39637/100))/((L+3520/1000)^(599/200:ℝ)) := by
  have hL' : (L+3520/1000)^(599/200:ℝ) ≤
      ((1520181/100000+3520/1000:ℝ))^(599/200:ℝ) :=
    Real.rpow_le_rpow hL.le (by linarith) (by norm_num)
  have hpow : (1520181/100000+3520/1000:ℝ)^(599/200:ℝ) <
      ((599/200)*(39637/100))/(18357/100000) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (200:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast (_ ^ (_:ℝ)) 200, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
  have hh := (le_div_iff₀ (by norm_num : (0:ℝ)<18357/100000)).mp (hL'.trans hpow.le)
  nlinarith only [hh]

#print axioms denominator_coeff_5
end OPNTable

namespace OPNTable
theorem scaled_sieve_denominator {x b c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hx : 0 ≤ x/2-2+b)
    (hK' : (2:ℝ)^(399/200:ℝ) ≤ K*c)
    (G : ℝ) (hG : c*(x/2-2+b)^(399/200:ℝ) ≤ G) :
    (x+2*b-4)^(399/200:ℝ)/K ≤ G := by
  have he : x+2*b-4 = (2:ℝ)*(x/2-2+b) := by ring
  rw [he, Real.mul_rpow (by norm_num) hx]
  apply le_trans _ hG
  apply (div_le_iff₀ hK).mpr
  have h := mul_le_mul_of_nonneg_right hK'
    (Real.rpow_nonneg hx (399/200:ℝ))
  convert h using 1 <;> ring

#print axioms scaled_sieve_denominator
end OPNTable

namespace OPNTable
set_option exponentiation.threshold 1024 in
theorem scaled_constants :
    (2:ℝ)^(399/200:ℝ) ≤ (128175/10000)*(311/1000) ∧
    (2:ℝ)^(399/200:ℝ) ≤ (21715/1000)*(18357/100000) := by
  constructor
  · apply le_of_lt
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (200:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast ((2:ℝ)^(399/200:ℝ)) 200, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  · apply le_of_lt
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (200:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast ((2:ℝ)^(399/200:ℝ)) 200, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]

#print axioms scaled_constants
end OPNTable

namespace OPNTable
set_option exponentiation.threshold 1024 in
theorem exp_minus_four_bound : Real.exp (-4) < (18316:ℝ)/10^6 := by
  have h := Real.exp_one_gt_d9
  have h4 := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 2.7182818283) (by decide : (4:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  have hh : (10^6 / 18316 : ℝ) < Real.exp 4 :=
    lt_trans (by norm_num) h4
  have hp := (div_lt_iff₀ (by norm_num : (0:ℝ) < 18316)).mp hh
  nlinarith only [hp]

theorem sieve_cutoff_ge {t : ℝ} (ht : Real.exp (241/5) ≤ t) :
    (4000000:ℝ) ≤ Real.exp (-2)*Real.sqrt t := by
  have e : Real.exp (-2)*Real.sqrt (Real.exp (241/5)) =
      Real.exp ((241/5)/2-2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
    congr 1 <;> ring
  have h1 : (4000000:ℝ) ≤ (2:ℝ)^22 := by norm_num
  have h2 : (2:ℝ)^22 ≤ Real.exp ((241/5)/2-2) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact h1.trans (h2.trans (e ▸ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (Real.exp_pos _).le))

#print axioms exp_minus_four_bound
#print axioms sieve_cutoff_ge
end OPNTable

namespace OPNTable
theorem theta_linear_bridge {c : ℕ → ℝ} {t : ℝ}
    (ht : 4000000 ≤ t) {ordinary progression exceptional : ℝ}
    (hθ : OPN.theta c t = ordinary+progression+exceptional)
    (hE : 0 ≤ exceptional ∧ exceptional ≤ 1610/1000)
    (herr : |ordinary-t| + |progression-t| ≤ (5/1000:ℝ)*t-exceptional) :
    (399/200:ℝ)*t ≤ OPN.theta c t ∧ OPN.theta c t ≤ (401/200:ℝ)*t := by
  rw [hθ]
  have e1 := le_abs_self (ordinary-t)
  have e2 := le_abs_self (progression-t)
  have e3 : -(ordinary-t) ≤ |ordinary-t| := by simpa only [abs_neg] using le_abs_self (-(ordinary-t))
  have e4 : -(progression-t) ≤ |progression-t| := by simpa only [abs_neg] using le_abs_self (-(progression-t))
  constructor <;> linarith only [hE.1,hE.2,herr,e1,e2,e3,e4]

#print axioms theta_linear_bridge
end OPNTable
