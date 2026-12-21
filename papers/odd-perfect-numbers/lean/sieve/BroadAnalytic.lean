import BroadMoment

namespace OPN

theorem weighted_tail_upper (c : ℕ → ℝ) {X δ U b t : ℝ} (hX : 0 < X)
    (hhigh : ∀ x ≥ X, theta c x ≤ U*x)
    (hlow : δ*X ≤ theta c X)
    (hcut : weighted c X ≤ U*Real.log X+b-(U-δ))
    (ht : X ≤ t) : weighted c t ≤ U*Real.log t+b := by
  have htneg (x : ℝ) : theta (fun n => -c n) x = -theta c x := by
    simp [theta,Finset.sum_neg_distrib]
  have hwneg (x : ℝ) : weighted (fun n => -c n) x = -weighted c x := by
    simp [weighted,Finset.sum_neg_distrib]
  have h := weighted_tail (fun n => -c n) (δ := -U) (U := -δ) (b := b) hX
    (fun x hx => by rw [htneg]; linarith only [hhigh x hx])
    (by rw [htneg]; linarith only [hlow])
    (by rw [hwneg]; linarith only [hcut]) ht
  rw [hwneg] at h
  linarith only [h]

/-- Converted to an integrable tail by the elementary bound
log x ≤ 16 (x/X)^(1/2) for x ≥ X, with X = 4,000,000. -/
theorem log_tail_term {x : ℝ} (hx : 4000000 ≤ x)
    (hLX : Real.log 4000000 ≤ 16) :
    50*Real.log x/x^2 ≤ (2/5:ℝ)*x^(-(3/2):ℝ) := by
  have hx0 : 0 < x := by linarith
  have he : Real.sqrt (x/4000000) = Real.sqrt x/2000 := by
    rw [Real.sqrt_div (by positivity : 0≤x), show Real.sqrt 4000000 = 2000 by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2000)]; norm_num]
  have h1 : 1 ≤ Real.sqrt (x/4000000) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt (x/4000000) := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hrew : Real.log x = 2*Real.log (Real.sqrt (x/4000000)) + Real.log 4000000 := by
    have hh := Real.log_pow (Real.sqrt (x/4000000)) 2
    rw [Real.sq_sqrt (by positivity),Real.log_div (by positivity) (by norm_num)] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh]
  have hl : Real.log x ≤ 16*(Real.sqrt x/2000) := by
    linarith only [he,h1,hlog,hrew,hLX]
  have he' : (2/5:ℝ)*x^(-(3/2):ℝ) = (2/5)*Real.sqrt x/x^2 := by
    rw [show (-(3/2):ℝ) = (1/2)-2 by norm_num, Real.rpow_sub hx0,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow]
    ring
  rw [he']
  exact div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity)

#print axioms weighted_tail_upper
#print axioms log_tail_term
end OPN
