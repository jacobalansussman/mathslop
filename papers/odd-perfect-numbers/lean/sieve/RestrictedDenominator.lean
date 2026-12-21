import PrimeScan
import PaperConstants

namespace OPNTable

noncomputable def primeDensity (j n : ℕ) : ℝ :=
  if n.Prime then (localCount j n:ℝ)*Real.log (n:ℝ) else 0

noncomputable def localWeight (j p : ℕ) : ℝ :=
  (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))

noncomputable def shift (j : ℕ) : ℝ := if j=3 then 3283/1000 else 3520/1000

theorem localWeight_nonneg {j : ℕ} (hj : j=3 ∨ j=5) (p : ℕ) :
    0 ≤ localWeight j p := by
  apply div_nonneg (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  have hh : localCount j p ≤ p := by
    rcases hj with rfl | rfl <;> unfold localCount <;> split_ifs <;> omega
  exact_mod_cast hh

theorem weighted_primeDensity {j : ℕ} (hj : j=3 ∨ j=5) (t : ℝ) :
    OPN.weighted (primeDensity j) t = OPN.primeWeightLog (localWeight j) ⌊t⌋₊ := by
  classical
  unfold localWeight
  rw [primeWeight_as_rho hj]
  unfold OPN.weighted
  rw [Finset.sum_filter]
  calc
    _ = ∑ p ∈ Finset.Icc 1 ⌊t⌋₊, (p:ℝ)⁻¹ * primeDensity j p := ?_
    _ = _ := ?_
  · symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_Icc] at hp ⊢
      exact ⟨Nat.zero_le _,hp.2⟩
    · intro p hp hn
      have hp0 : p = 0 := by simp only [Finset.mem_Icc] at hp hn; omega
      simp [hp0]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p
    · simp only [primeDensity,if_pos hp]
      rw [div_eq_mul_inv]
      ring
    · simp [primeDensity,hp]

theorem log_cutoffs :
    0 ≤ Real.log (X:ℝ) ∧ Real.log (X:ℝ) ≤ (1520181:ℝ)/100000 := by
  constructor
  · exact Real.log_nonneg (by norm_num [X])
  · have h := (logsMatch_sound checked_logs_match (n := X) (by norm_num [X]) le_rfl).2
    have h' : (logs X).2 ≤ 15201810000000000 := by native_decide
    have h'' : ((logs X).2:ℝ) ≤ 15201810000000000 := by exact_mod_cast h'
    have hD : (D:ℝ) = 1000000000000000 := by norm_num [D]
    rw [hD] at h
    linarith only [h,h'']

/-- The only analytic input is the stated pair of Chebyshev bounds for the actual sums. -/
theorem restricted_denominator_from_theta {j : ℕ} (hj : j=3 ∨ j=5)
    (hlow : ∀ t ≥ (X:ℝ), (399/200:ℝ)*t ≤ OPN.theta (primeDensity j) t)
    (hhigh : OPN.theta (primeDensity j) X ≤ (401/200:ℝ)*X)
    {v : ℝ} (hv : Real.log (X:ℝ) ≤ v) :
    (if j=3 then 311/1000 else 18357/100000 : ℝ)*(v+shift j)^(399/200:ℝ) ≤
      OPN.sieveSum (localWeight j) ⌊Real.exp v⌋₊ := by
  let J : ℝ := if j=3 then 64638/100 else 39637/100
  have hb : 0 < Real.log (X:ℝ)+shift j := by
    have hh := log_cutoffs.1
    rcases hj with rfl | rfl <;> norm_num [shift] <;> linarith
  have ⟨hf,he⟩ := verified_finite_prime_inputs hj
  have hg := OPN.squarefree_growth_from_cutoff (localWeight j) (localWeight_nonneg hj) X
    (by norm_num [X]) v (shift j) (399/200) J (401/200) hv hb (by norm_num)
    (primeDensity j) (fun t _ => weighted_primeDensity hj t) ?_ hlow hhigh ?_ (proven_start_cutoff j hj)
  · apply le_trans _ hg
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith only [hv,hb]) _)
    rcases hj with rfl | rfl
    · have h := denominator_coeff_3 (show 0 < Real.log (X:ℝ)+3283/1000 from hb) log_cutoffs.2
      simpa [shift,J,show (1+399/200:ℝ) = 599/200 by norm_num] using h
    · have h := denominator_coeff_5 (show 0 < Real.log (X:ℝ)+3520/1000 from hb) log_cutoffs.2
      simpa [shift,J,show (1+399/200:ℝ) = 599/200 by norm_num] using h
  · intro t h1 hX
    rw [weighted_primeDensity hj]
    exact hf t h1 hX
  · rw [weighted_primeDensity hj, Nat.floor_natCast]
    have h : (401/200-399/200:ℝ) = 1/100 := by norm_num
    rw [h]
    exact he

#print axioms restricted_denominator_from_theta
end OPNTable

namespace OPNTable

noncomputable def chebyshev (k : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊,
    if n.Prime ∧ n % k = 1 % k then Real.log (n:ℝ) else 0

/-- External estimates, Ramaré–Rumely 1996, Theorems 1 and 2,
Tables 1 and 2. The k = 1 sum is the ordinary theta function. -/
structure RRBounds : Prop where
  small1 : ∀ t : ℝ, 1 ≤ t → t ≤ 10^10 →
    |chebyshev 1 t-t| ≤ (2052818:ℝ)/10^6*Real.sqrt t
  small3 : ∀ t : ℝ, 1 ≤ t → t ≤ 10^10 →
    |chebyshev 3 t-t/2| ≤ (1798158:ℝ)/10^6*Real.sqrt t
  small5 : ∀ t : ℝ, 1 ≤ t → t ≤ 10^10 →
    |chebyshev 5 t-t/4| ≤ (1412480:ℝ)/10^6*Real.sqrt t
  large1 : ∀ t : ℝ, (10:ℝ)^10 ≤ t →
    |chebyshev 1 t-t| ≤ (213:ℝ)/10^6*t
  large3 : ∀ t : ℝ, (10:ℝ)^10 ≤ t →
    |chebyshev 3 t-t/2| ≤ (4560:ℝ)/10^6*(t/2)
  large5 : ∀ t : ℝ, (10:ℝ)^10 ≤ t →
    |chebyshev 5 t-t/4| ≤ (4560:ℝ)/10^6*(t/4)

theorem primeDensity_split {j : ℕ} (hj : j=3 ∨ j=5) (n : ℕ) :
    primeDensity j n =
      (if n.Prime then Real.log (n:ℝ) else 0) +
      (j-1:ℝ)*(if n.Prime ∧ n % j = 1 % j then Real.log (n:ℝ) else 0) +
      (if n=j then Real.log (j:ℝ) else 0) := by
  by_cases hn : n.Prime
  · have hn1 := Nat.not_le_of_lt hn.one_lt
    by_cases he : n=j
    · subst n
      rcases hj with rfl | rfl <;> norm_num [primeDensity,localCount,hn] <;> ring
    · rcases hj with rfl | rfl
      · by_cases hm : n%3=1 <;>
          simp [primeDensity,localCount,hn,hn1,he,hm] <;> ring
      · by_cases hm : n%5=1 <;>
          simp [primeDensity,localCount,hn,hn1,he,hm] <;> ring
  · have he : n≠j := by rintro rfl; rcases hj with rfl | rfl <;> exact hn (by decide)
    simp [primeDensity,hn,he]

theorem theta_split {j : ℕ} (hj : j=3 ∨ j=5) {t : ℝ} (ht : (X:ℝ) ≤ t) :
    OPN.theta (primeDensity j) t = chebyshev 1 t + (j-1:ℝ)*chebyshev j t + Real.log j := by
  classical
  have ht0 : 0 ≤ t := (by norm_num [X] : (0:ℝ) ≤ X).trans ht
  have hmem : j ∈ Finset.Icc 0 ⌊t⌋₊ := Finset.mem_Icc.mpr ⟨Nat.zero_le _,
    (Nat.le_floor_iff ht0).mpr ((by rcases hj with rfl | rfl <;> norm_num [X] : (j:ℝ) ≤ X).trans ht)⟩
  unfold OPN.theta chebyshev
  simp only [primeDensity_split hj,Finset.sum_add_distrib,Finset.mul_sum,Nat.mod_one, and_true]
  have hx : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, if n=j then Real.log (j:ℝ) else 0) =
      Real.log (j:ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hn
      exact (hn hmem).elim
  rw [hx]

theorem theta_from_RR (h : RRBounds) {j : ℕ} (hj : j=3 ∨ j=5)
    {t : ℝ} (ht : (X:ℝ) ≤ t) :
    (399/200:ℝ)*t ≤ OPN.theta (primeDensity j) t ∧
    OPN.theta (primeDensity j) t ≤ (401/200:ℝ)*t := by
  have ht' : 4000000 ≤ t := by simpa [X] using ht
  have h1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hlog : 0 ≤ Real.log (j:ℝ) ∧ Real.log (j:ℝ) ≤ 1610/1000 := by
    constructor
    · exact Real.log_nonneg (by rcases hj with rfl | rfl <;> norm_num)
    · have h5 : Real.log 5 ≤ (1610/1000:ℝ) := by
        have hx := (logsMatch_sound checked_logs_match (n := 5) (by decide) (by decide)).2
        have hv : (logs 5).2 ≤ 1610000000000000 := by native_decide
        have hh : ((logs 5).2:ℝ) ≤ 1610000000000000 := by exact_mod_cast hv
        have hD : (D:ℝ) = 1000000000000000 := by norm_num [D]
        rw [hD] at hx
        change 1000000000000000 * Real.log (5:ℝ) ≤ ((logs 5).2:ℝ) at hx
        linarith only [hx,hh]
      exact (Real.log_le_log (by rcases hj with rfl | rfl <;> norm_num)
        (by rcases hj with rfl | rfl <;> norm_num : (j:ℝ) ≤ 5)).trans h5
  apply theta_linear_bridge ht' (theta_split hj ht) hlog
  by_cases hs : t ≤ (10:ℝ)^10
  · have hx : 2000 ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2000)]
      apply Real.sqrt_le_sqrt
      norm_num
      exact ht'
    have hsq : Real.sqrt t ≤ t/2000 := by
      have hh := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg t)
      rw [Real.mul_self_sqrt ht0] at hh
      linarith only [hh]
    have hh := h.small1 t h1 hs
    have hm := lower_range_theta_margin
    rcases hj with rfl | rfl
    · have hh' := h.small3 t h1 hs
      norm_num only [Nat.cast_ofNat, Nat.cast_one] at ⊢
      rw [show 2*chebyshev 3 t-t = 2*(chebyshev 3 t-t/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith only [hh,hh',hm.2,ht',hsq,hlog.2]
    · have hh' := h.small5 t h1 hs
      norm_num only [Nat.cast_ofNat, Nat.cast_one] at ⊢
      rw [show 4*chebyshev 5 t-t = 4*(chebyshev 5 t-t/4) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith only [hh,hh',hm.1,ht',hsq,hlog.2]
  · have hs' := (not_le.mp hs).le
    have hh := h.large1 t hs'
    have hm := upper_range_theta_margin
    rcases hj with rfl | rfl
    · have hh' := h.large3 t hs'
      norm_num only [Nat.cast_ofNat, Nat.cast_one] at ⊢
      rw [show 2*chebyshev 3 t-t = 2*(chebyshev 3 t-t/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith only [hh,hh',hm,hs',hlog.2]
    · have hh' := h.large5 t hs'
      norm_num only [Nat.cast_ofNat, Nat.cast_one] at ⊢
      rw [show 4*chebyshev 5 t-t = 4*(chebyshev 5 t-t/4) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith only [hh,hh',hm,hs',hlog.2]

#print axioms theta_from_RR

end OPNTable

namespace OPNTable

theorem full_denominator {j : ℕ} (hj : j=3 ∨ j=5) (hRR : RRBounds)
    {t : ℝ} (ht : Real.exp (241/5) ≤ t) :
    (Real.log t + 2*shift j-4)^(399/200:ℝ)/(if j=3 then 128175/10000 else 21715/1000) ≤
      OPN.sieveSum (localWeight j) ⌊Real.exp (-2)*Real.sqrt t⌋₊ := by
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
  have he : Real.exp (-2)*Real.sqrt t = Real.exp (Real.log t/2-2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_log ht0, ← Real.exp_mul, ← Real.exp_add, Real.log_exp]
    congr 1 <;> ring
  have hX : (X:ℝ) ≤ Real.exp (-2)*Real.sqrt t := by simpa [X] using sieve_cutoff_ge ht
  have hv : Real.log (X:ℝ) ≤ Real.log t/2-2 := by
    have h := Real.log_le_log (by norm_num [X] : 0 < (X:ℝ)) hX
    rwa [he,Real.log_exp] at h
  have hb : 0 ≤ Real.log t/2-2+shift j := by
    have hL := log_cutoffs.1
    rcases hj with rfl | rfl <;> norm_num [shift] <;> linarith only [hL,hv]
  rw [he]
  have hG := restricted_denominator_from_theta hj
    (fun y hy => (theta_from_RR hRR hj hy).1) (theta_from_RR hRR hj le_rfl).2 hv
  rcases hj with rfl | rfl
  · exact scaled_sieve_denominator (c := 311/1000) (by norm_num) (by norm_num) hb
      scaled_constants.1 _ hG
  · exact scaled_sieve_denominator (c := 18357/100000) (by norm_num) (by norm_num) hb
      scaled_constants.2 _ hG

#print axioms full_denominator
end OPNTable
