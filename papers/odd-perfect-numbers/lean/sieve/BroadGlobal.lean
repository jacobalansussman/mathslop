import BroadUpper
import BroadAnalytic
import Mathlib.Analysis.SumIntegralComparisons

open Set MeasureTheory
namespace OPNTable

theorem upper_tail_small (u : ℕ) (hu : X ≤ u) :
    (∑ n ∈ Finset.Ioc X u, 50*Real.log (n:ℝ)/(n:ℝ)^2) ≤ (1/1000:ℝ) := by
  let f := fun x : ℝ => (2/5:ℝ)*x^(-(3/2):ℝ)
  have hLX : Real.log 4000000 ≤ 16 := by
    have h := log_cutoffs.2
    change Real.log (4000000:ℝ) ≤ _ at h
    linarith only [h]
  have hpos : 0 < (X:ℝ) := by norm_num [X]
  have hanti : AntitoneOn f (Icc (X:ℝ) (u:ℝ)) := by
    intro a ha b hb hab
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos (hpos.trans_le ha.1) hab (by norm_num)
  have hI : IntegrableOn f (Ioi (X:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) hpos).const_mul _
  have hInt := AntitoneOn.sum_Ico_le_integral hanti hI (fun t ht =>
    mul_nonneg (by norm_num) (Real.rpow_nonneg (hpos.trans ht).le _))
  have hsum : (∑ n ∈ Finset.Ioc X u, f n) = ∑ n ∈ Finset.Ico X u, f (n+1:ℕ) := by
    symm
    apply Finset.sum_bij (fun n _ => n+1)
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      exact Finset.mem_Ioc.mpr (by omega)
    · intro a ha b hb hab
      omega
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      exact ⟨b-1,Finset.mem_Ico.mpr (by omega),by omega⟩
    · intros
      rfl
  have hval : (∫ x in Ioi (X:ℝ), f x) = (1/2500:ℝ) := by
    unfold f
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) hpos]
    rw [show (-(3/2:ℝ)+1) = -(1/2) by norm_num,Real.rpow_neg hpos.le,← Real.sqrt_eq_rpow]
    have h : Real.sqrt (X:ℝ)=2000 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2000)]
      norm_num [X]
    rw [h]
    norm_num
  calc
    _ ≤ ∑ n ∈ Finset.Ioc X u, f n := by
      apply Finset.sum_le_sum
      intro n hn
      apply OPN.log_tail_term _ hLX
      exact_mod_cast ((Finset.mem_Ioc.mp hn).1.le : X≤n)
    _ ≤ _ := by
      rw [hsum]
      have h : (∑ n ∈ Finset.Ico X u, f (n+1:ℕ)) ≤ 1/2500 := by
        rw [← hval]
        exact hInt
      linarith only [h]

theorem upper_all_scales (hRR : RRBounds) {j : ℕ} (hj : j=3 ∨ j=5) {t : ℝ} (ht : 1≤t) :
    OPN.upperPrimeWeightLog (localWeight j) ⌊t⌋₊ ≤ (401/200:ℝ)*Real.log t+1 := by
  by_cases htX : t ≤ X
  · exact upper_finite hj ht htX
  have hX : (X:ℝ) ≤ t := (not_le.mp htX).le
  have hx0 : 0 < (X:ℝ) := by norm_num [X]
  have hInc := (upper_increment hj hX).trans (upper_tail_small _ ((Nat.le_floor_iff (by linarith)).mpr hX))
  have hweighted : OPN.weighted (primeDensity j) t - OPN.weighted (primeDensity j) X ≤
      (401/200:ℝ)*(Real.log t-Real.log (X:ℝ))+1/100 := by
    have h := OPN.weighted_tail_upper (primeDensity j) (δ := 399/200) (U := 401/200)
      (b := OPN.weighted (primeDensity j) X - (401/200)*Real.log (X:ℝ)+1/100)
      hx0 (fun y hy => (theta_from_RR hRR hj hy).2) (theta_from_RR hRR hj le_rfl).1
      (by ring_nf; exact le_rfl) hX
    linarith only [h]
  rw [weighted_primeDensity hj,weighted_primeDensity hj,Nat.floor_natCast] at hweighted
  have hcut := upper_at_cutoff hj
  linarith only [hInc,hweighted,hcut]

#print axioms upper_all_scales
end OPNTable

namespace OPNTable

theorem broad_lower_prime_all (hRR : RRBounds) {j : ℕ} (hj : j=3 ∨ j=5) {x : ℝ} (hx : 0≤x) :
    (399/200:ℝ)*x-shift j ≤ OPN.primeWeightLog (localWeight j) ⌊Real.exp x⌋₊ := by
  have ⟨hsmall,hcut⟩ := verified_finite_prime_inputs hj
  have h := OPN.weighted_all_scales (primeDensity j) (δ := 399/200) (U := 401/200)
    (b := shift j) (by norm_num [X] : (0:ℝ)<X)
    (fun t ht htX => by rw [weighted_primeDensity hj]; exact hsmall t ht htX)
    (fun t ht => (theta_from_RR hRR hj ht).1)
    (theta_from_RR hRR hj le_rfl).2
    (by rw [weighted_primeDensity hj,Nat.floor_natCast]
        have he : (401/200-399/200:ℝ)=1/100 := by norm_num
        rwa [he])
    (Real.exp x) (Real.one_le_exp hx)
  rwa [weighted_primeDensity hj,Real.log_exp] at h

theorem broad_lower_moment (hRR : RRBounds) {j : ℕ} (hj : j=3 ∨ j=5)
    (U : ℕ) {x : ℝ} (hU : ⌊Real.exp x⌋₊ ≤ U) :
    (1+399/200:ℝ)*OPN.weightPrimitive ((Finset.Icc 1 U).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (OPN.squarefreeWeight (localWeight j)) x ≤
        (x+shift j)*OPN.sieveSum (localWeight j) ⌊Real.exp x⌋₊ := by
  classical
  let a := localWeight j
  let S := (Finset.Icc 1 U).filter Squarefree
  let B := fun z : ℝ => OPN.primeWeightLog a ⌊Real.exp z⌋₊
  rw [← OPN.weightSum_log_squarefree a U hU]
  apply OPN.moment_to_denominator S _ _ rfl
  refine (OPN.weighted_prime_moment S _ _ B (fun n _ =>
    OPN.squarefreeWeight_nonneg a (localWeight_nonneg hj) n) (fun z hz =>
    broad_lower_prime_all hRR hj hz)).trans ?_
  let u := ⌊Real.exp x⌋₊
  have he : S.filter (fun n : ℕ => Real.log (n:ℝ) ≤ x) =
      (Finset.Icc 1 u).filter Squarefree := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,hs⟩,hl⟩
      have hn : (0:ℝ) < n := by exact_mod_cast h1
      have hh : (n:ℝ) ≤ Real.exp x := by
        rw [← Real.log_le_log_iff hn (Real.exp_pos _),Real.log_exp]
        exact hl
      exact ⟨⟨h1,(Nat.le_floor_iff (Real.exp_pos x).le).mpr hh⟩,hs⟩
    · rintro ⟨⟨h1,h2⟩,hs⟩
      have hn : (0:ℝ) < n := by exact_mod_cast h1
      refine ⟨⟨⟨h1,h2.trans hU⟩,hs⟩,?_⟩
      rw [← Real.log_exp x]
      exact Real.log_le_log hn ((Nat.le_floor_iff (Real.exp_pos x).le).mp h2)
  rw [← Finset.sum_filter,← Finset.sum_filter,he]
  refine le_trans ?_ (OPN.sieve_moment_reindexed a (localWeight_nonneg hj) u)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hf : ⌊Real.exp (x - Real.log (n:ℝ))⌋₊ = u/n := by
    rw [Real.exp_sub,Real.exp_log hn']
    exact Nat.floor_div_natCast (Real.exp x) n
  unfold B
  rw [hf]

theorem ratio_actual_large (hRR : RRBounds) {j : ℕ} (hj : j=3 ∨ j=5)
    {w v : ℝ} (hw : 8≤w) (hwv : w≤v) (hv : Real.log (X:ℝ)≤v) :
    OPN.sieveSum (localWeight j) ⌊Real.exp w⌋₊/OPN.sieveSum (localWeight j) ⌊Real.exp v⌋₊ ≤
      (3005/2995:ℝ)*((w+shift j)/(w-1))*((w+shift j)/(v+shift j))^(399/200:ℝ) := by
  let a := localWeight j
  let U := ⌊Real.exp v⌋₊
  let S := (Finset.Icc 1 U).filter Squarefree
  let I := OPN.weightPrimitive S (fun n => Real.log (n:ℝ)) (OPN.squarefreeWeight a)
  let G := fun x : ℝ => OPN.sieveSum a ⌊Real.exp x⌋₊
  have hb0 : 0 < shift j := by rcases hj with rfl | rfl <;> norm_num [shift]
  have hwu : ⌊Real.exp w⌋₊≤U := Nat.floor_le_floor (Real.exp_le_exp.mpr hwv)
  have hb : 0 < w+shift j := by linarith
  have hb' : 0 < v+shift j := by linarith
  have hGw : 0≤G w := Finset.sum_nonneg fun n _ => OPN.squarefreeWeight_nonneg _ (localWeight_nonneg hj) n
  have hGv : 0<G v := by
    have hh := restricted_denominator_from_theta hj (fun t ht => (theta_from_RR hRR hj ht).1)
      (theta_from_RR hRR hj le_rfl).2 hv
    exact (mul_pos (by rcases hj with rfl | rfl <;> norm_num) (Real.rpow_pos_of_pos hb' _)).trans_le hh
  have hlo := broad_lower_moment hRR hj U (x := v) le_rfl
  have hup := OPN.upper_moment_at a (localWeight_nonneg hj) U hwu (d := 401/200) (fun z hz => by
    have hh := upper_all_scales hRR hj (Real.one_le_exp hz)
    rwa [Real.log_exp] at hh)
  have hratio : I w/(w+shift j)^(1+399/200:ℝ) ≤ I v/(v+shift j)^(1+399/200:ℝ) := by
    apply OPN.denominator_primitive_ratio (G := G) hwv hb (by norm_num)
    · exact (OPN.continuous_weightPrimitive _ _ _).continuousOn
    · intro x hx
      have hx' : ⌊Real.exp x⌋₊ ≤ U := Nat.floor_le_floor (Real.exp_le_exp.mpr hx.2.le)
      have hh := OPN.weightPrimitive_right S (fun n => Real.log (n:ℝ)) (OPN.squarefreeWeight a) x
      rwa [OPN.weightSum_log_squarefree a U hx'] at hh
    · intro x hx
      exact broad_lower_moment hRR hj U (Nat.floor_le_floor (Real.exp_le_exp.mpr hx.2))
  have H := OPN.ratio_from_moments hb hb' (by linarith : 1<w)
    (by norm_num : (0:ℝ)≤399/200) (by norm_num : (0:ℝ)≤401/200) hGw hGv hup hlo hratio
  have hC : (1+401/200:ℝ)/(1+399/200) = 3005/2995 := by norm_num
  rwa [hC] at H

#print axioms ratio_actual_large
end OPNTable

namespace OPNTable

theorem envelope_shift_bernoulli {w b : ℝ} (hw : 8≤w)
    (hb : b=3283/1000 ∨ b=3520/1000) :
    (w+b)/(w-1) ≤ (1+4/(w+b))^(399/200:ℝ) := by
  have hwb : 0<w+b := by rcases hb with rfl | rfl <;> linarith
  have hw1 : 0<w-1 := by linarith
  have hb1 : 0≤b+1 := by rcases hb with rfl | rfl <;> norm_num
  have hconst : (b+1)*(8+b) ≤ 28*(399/200:ℝ) := by rcases hb with rfl | rfl <;> norm_num
  have hlin : (b+1)*(w+b) ≤ 4*(399/200:ℝ)*(w-1) := by
    have hsl : 0≤4*(399/200:ℝ)-(b+1) := by rcases hb with rfl | rfl <;> norm_num
    have hh := mul_nonneg hsl (show 0≤w-8 by linarith)
    nlinarith only [hh,hconst]
  have hbnd : (b+1)/(w-1) ≤ 4*(399/200:ℝ)/(w+b) :=
    (div_le_div_iff₀ hw1 hwb).mpr hlin
  have hBern := one_add_mul_self_le_rpow_one_add (s := 4/(w+b)) (p := 399/200)
    (by linarith [show (0:ℝ)≤4/(w+b) by positivity]) (by norm_num)
  have hr : (w+b)/(w-1) = 1+(b+1)/(w-1) := by field_simp [hw1.ne']; ring
  rw [hr]
  rw [show (399/200:ℝ)*(4/(w+b)) = 4*(399/200)/(w+b) by ring] at hBern
  linarith only [hbnd,hBern]

theorem ratio_shifted_large (hRR : RRBounds) {j : ℕ} (hj : j=3 ∨ j=5)
    {w v : ℝ} (hw : 8≤w) (hwv : w≤v) (hv : Real.log (X:ℝ)≤v) :
    OPN.sieveSum (localWeight j) ⌊Real.exp w⌋₊/OPN.sieveSum (localWeight j) ⌊Real.exp v⌋₊ ≤
      (1004/1000:ℝ)*((w+shift j+4)/(v+shift j))^(399/200:ℝ) := by
  have hb : shift j=3283/1000 ∨ shift j=3520/1000 := by rcases hj with rfl | rfl <;> simp [shift]
  have hwp : 0<w+shift j := by rcases hb with h|h <;> rw [h] <;> linarith
  have hvp : 0<v+shift j := by linarith
  have ha := ratio_actual_large hRR hj hw hwv hv
  have hbnd := envelope_shift_bernoulli hw hb
  have hreplace : (1+4/(w+shift j))*((w+shift j)/(v+shift j)) =
      (w+shift j+4)/(v+shift j) := by field_simp [hwp.ne',hvp.ne']
  have hnon : 0 ≤ ((w+shift j)/(v+shift j))^(399/200:ℝ) := by positivity
  apply ha.trans
  calc
    _ ≤ (3005/2995:ℝ)*((1+4/(w+shift j))^(399/200:ℝ)*
          ((w+shift j)/(v+shift j))^(399/200:ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbnd hnon) (by norm_num)
    _ ≤ _ := by
      rw [← Real.mul_rpow (by positivity : 0≤1+4/(w+shift j)) (by positivity),hreplace]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms ratio_shifted_large
end OPNTable
