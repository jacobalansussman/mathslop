import RootExceptions
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter
open scoped Topology
namespace OPN

/-- Analytic propagation of the lower denominator estimate, valid even
at jumps since only a right derivative of the integrated sum is used. -/
theorem denominator_growth {G I : ℝ → ℝ} {a v b d J : ℝ}
    (hav : a ≤ v) (hab : 0 < a+b) (hd : 0 ≤ d)
    (hcont : ContinuousOn I (Icc a v))
    (hder : ∀ x ∈ Ico a v, HasDerivWithinAt I (G x) (Ici x) x)
    (hI : J ≤ I a)
    (hineq : ∀ x ∈ Icc a v, (1+d)*I x ≤ (x+b)*G x) :
    ((1+d)*J/(a+b)^(1+d))*(v+b)^d ≤ G v := by
  let e := 1+d
  let F := fun x : ℝ => -(I x * (x+b)^(-e))
  have hp (x : ℝ) (hx : a ≤ x) : 0 < x+b := by linarith
  have hr (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun y : ℝ => (y+b)^(-e)) (-e*(x+b)^(-e-1)) x := by
    simpa using ((hasDerivAt_id x).add_const b).rpow_const (p := -e)
      (Or.inl (hp x hx).ne')
  have hFcont : ContinuousOn F (Icc a v) :=
    (hcont.mul (fun x hx => (hr x hx.1).continuousAt.continuousWithinAt)).neg
  have hFder (x : ℝ) (hx : x ∈ Ico a v) :
      HasDerivWithinAt F
        (-(G x*(x+b)^(-e) + I x*(-e*(x+b)^(-e-1)))) (Ici x) x := by
    have hh := ((hder x hx).mul (hr x hx.1).hasDerivWithinAt).neg
    change HasDerivWithinAt F _ _ _ at hh
    convert hh using 1 <;> ring
  have hdec (x : ℝ) (hx : x ∈ Ico a v) :
      -(G x*(x+b)^(-e) + I x*(-e*(x+b)^(-e-1))) ≤ 0 := by
    have hh := hineq x ⟨hx.1,hx.2.le⟩
    have hxx := hp x hx.1
    have hpow : (x+b)^(-e) = (x+b)^(-e-1)*(x+b) := by
      calc
        _ = (x+b)^((-e-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hxx, Real.rpow_one]
    nth_rewrite 1 [hpow]
    have hhm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hxx.le (-e-1))
    dsimp [e] at *
    nlinarith only [hhm]
  have hmono : F v ≤ F a :=
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ => F a) (B' := fun _ => 0) hFcont hFder le_rfl
      continuousOn_const (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) hdec
      ⟨hav, le_rfl⟩
  have ha' := hp a le_rfl
  have hv' := hp v hav
  have hnorm : I a / (a+b)^e ≤ I v / (v+b)^e := by
    dsimp [F] at hmono
    simp only [Real.rpow_neg ha'.le, Real.rpow_neg hv'.le, ← div_eq_mul_inv] at hmono
    linarith
  have hden : 0 < (a+b)^e := Real.rpow_pos_of_pos ha' _
  have hvden : 0 < (v+b)^e := Real.rpow_pos_of_pos hv' _
  have hIv := (le_div_iff₀ hvden).mp ((div_le_div_of_nonneg_right hI hden.le).trans hnorm)
  have hGe := hineq v ⟨hav, le_rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hIv (show 0 ≤ e by dsimp [e]; linarith)
  have hratio : (v+b)^e = (v+b)^d*(v+b) := by
    rw [show e = d+1 by dsimp [e]; ring, Real.rpow_add hv', Real.rpow_one]
  apply (le_of_mul_le_mul_left ?_ hv')
  rw [hratio] at hmul
  dsimp [e] at hmul
  convert hmul.trans hGe using 1 <;> ring

#print axioms denominator_growth
noncomputable def weightSum {ι : Type*} (s : Finset ι) (τ w : ι → ℝ) (v : ℝ) :=
  ∑ i ∈ s, if τ i ≤ v then w i else 0

noncomputable def weightPrimitive {ι : Type*} (s : Finset ι) (τ w : ι → ℝ) (v : ℝ) :=
  ∑ i ∈ s, w i * max (v-τ i) 0

theorem continuous_weightPrimitive {ι : Type*} (s : Finset ι) (τ w : ι → ℝ) :
    Continuous (weightPrimitive s τ w) := by
  unfold weightPrimitive
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))

theorem weightPrimitive_right {ι : Type*} (s : Finset ι) (τ w : ι → ℝ) (v : ℝ) :
    HasDerivWithinAt (weightPrimitive s τ w) (weightSum s τ w v) (Ici v) v := by
  unfold weightPrimitive weightSum
  apply HasDerivWithinAt.fun_sum
  intro i _
  split_ifs with hi
  · have h := ((hasDerivAt_id v).sub_const (τ i)).const_mul (w i)
    apply (by simpa using h.hasDerivWithinAt :
      HasDerivWithinAt (fun x : ℝ => w i*(x-τ i)) (w i) (Ici v) v).congr
    · intro x hx
      rw [max_eq_left (sub_nonneg.mpr (hi.trans hx))]
    · rw [max_eq_left (sub_nonneg.mpr hi)]
  · have hi' : v < τ i := lt_of_not_ge hi
    apply ((hasDerivAt_const v (0:ℝ)).hasDerivWithinAt).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi')] with x hx
      rw [max_eq_right (sub_nonpos.mpr hx.le), mul_zero]
    · simp [max_eq_right (sub_nonpos.mpr hi'.le)]

theorem finite_denominator_growth {ι : Type*} (s : Finset ι) (τ w : ι → ℝ)
    {a v b d J : ℝ} (hav : a ≤ v) (hab : 0 < a+b) (hd : 0 ≤ d)
    (hI : J ≤ weightPrimitive s τ w a)
    (hineq : ∀ x ∈ Icc a v, (1+d)*weightPrimitive s τ w x ≤ (x+b)*weightSum s τ w x) :
    ((1+d)*J/(a+b)^(1+d))*(v+b)^d ≤ weightSum s τ w v :=
  denominator_growth hav hab hd (continuous_weightPrimitive s τ w).continuousOn
    (fun x _ => weightPrimitive_right s τ w x) hI hineq

#print axioms finite_denominator_growth

/-- Algebraic transition from prime-factor unpacking to the differential
inequality. The unpacked weighted prime sum is kept as its own hypothesis. -/
theorem moment_to_denominator {ι : Type*} (s : Finset ι)
    (τ w : ι → ℝ) {v b d M : ℝ}
    (hM : M = ∑ i ∈ s, if τ i ≤ v then w i * τ i else 0)
    (hlower : d * weightPrimitive s τ w v - b * weightSum s τ w v ≤ M) :
    (1+d)*weightPrimitive s τ w v ≤ (v+b)*weightSum s τ w v := by
  have hi : weightPrimitive s τ w v = v*weightSum s τ w v-M := by
    rw [hM]
    unfold weightPrimitive weightSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : τ i ≤ v
    · simp only [h, if_true, max_eq_left (sub_nonneg.mpr h)]
      ring
    · have hh : v < τ i := lt_of_not_ge h
      simp [h, max_eq_right (sub_nonpos.mpr hh.le)]
  nlinarith only [hi,hlower]

/-- Positive weights transport a pointwise lower bound on the weighted
prime sum to the lower moment bound used above. -/
theorem weighted_prime_moment {ι : Type*} (s : Finset ι)
    (τ w : ι → ℝ) (B : ℝ → ℝ) {v b d : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hb : ∀ z : ℝ, 0 ≤ z → d*z-b ≤ B z) :
    d*weightPrimitive s τ w v-b*weightSum s τ w v ≤
      ∑ i ∈ s, if τ i ≤ v then w i * B (v-τ i) else 0 := by
  unfold weightPrimitive weightSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : τ i ≤ v
  · simp only [h, if_true, max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (hb (v-τ i) (sub_nonneg.mpr h)) (hw i hi)]
  · simp [h, max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le)]

#print axioms moment_to_denominator
#print axioms weighted_prime_moment

/-- Combine the weighted prime estimate and the prime-factor moment
comparison with the finite denominator propagation. -/
theorem denominator_from_prime_moment {ι : Type*} (s : Finset ι) (τ w : ι → ℝ)
    (B : ℝ → ℝ) {a v b d J : ℝ} (hav : a ≤ v) (hab : 0 < a+b) (hd : 0 ≤ d)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hb : ∀ z : ℝ, 0 ≤ z → d*z-b ≤ B z)
    (hstart : J ≤ weightPrimitive s τ w a)
    (hfactor : ∀ x ∈ Icc a v,
      (∑ i ∈ s, if τ i ≤ x then w i * B (x-τ i) else 0) ≤
      ∑ i ∈ s, if τ i ≤ x then w i * τ i else 0) :
    ((1+d)*J/(a+b)^(1+d))*(v+b)^d ≤ weightSum s τ w v := by
  apply finite_denominator_growth s τ w hav hab hd hstart
  intro x hx
  exact moment_to_denominator s τ w rfl
    ((weighted_prime_moment s τ w B hw hb).trans (hfactor x hx))

#print axioms denominator_from_prime_moment
end OPN

