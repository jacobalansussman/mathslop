import BroadSieve
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Set Filter
open scoped Topology
namespace OPN

theorem denominator_primitive_ratio {G I : ℝ → ℝ} {a v b d : ℝ}
    (hav : a ≤ v) (hab : 0 < a+b) (hd : 0 ≤ d)
    (hcont : ContinuousOn I (Icc a v))
    (hder : ∀ x ∈ Ico a v, HasDerivWithinAt I (G x) (Ici x) x)
    (hineq : ∀ x ∈ Icc a v, (1+d)*I x ≤ (x+b)*G x) :
    I a / (a+b)^(1+d) ≤ I v / (v+b)^(1+d) := by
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
  exact hnorm

/-- Ratio bound from the two complementary moment inequalities. -/
theorem ratio_from_moments {Gw Gv Iw Iv w v b d D : ℝ}
    (hbw : 0 < w+b) (hbv : 0 < v+b) (hw : 1 < w) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hGw : 0 ≤ Gw) (hGv : 0 < Gv)
    (hUpper : (w-1)*Gw ≤ (1+D)*Iw)
    (hLower : (1+d)*Iv ≤ (v+b)*Gv)
    (hRatio : Iw/(w+b)^(1+d) ≤ Iv/(v+b)^(1+d)) :
    Gw/Gv ≤ ((1+D)/(1+d))*((w+b)/(w-1))*((w+b)/(v+b))^d := by
  have hwp := Real.rpow_pos_of_pos hbw d
  have hvp := Real.rpow_pos_of_pos hbv d
  have hw1 := sub_pos.mpr hw
  have hd1 : 0 < 1+d := by linarith
  have hD1 : 0 < 1+D := by linarith
  rw [show (1+d:ℝ)=d+1 by ring, Real.rpow_add hbw, Real.rpow_add hbv, Real.rpow_one,
    Real.rpow_one] at hRatio
  rw [Real.div_rpow hbw.le hbv.le]
  have hiw : (w-1)*Gw/(1+D) ≤ Iw := (div_le_iff₀ hD1).mpr (by
    calc
      _ ≤ (1+D)*Iw := hUpper
      _ = _ := mul_comm _ _)
  have hiv := (le_div_iff₀ hd1).mpr (by linarith only [hLower] : Iv*(1+d) ≤ (v+b)*Gv)
  have hx := (div_le_div_of_nonneg_right hiw (mul_nonneg hwp.le hbw.le)).trans
    (hRatio.trans (div_le_div_of_nonneg_right hiv (mul_nonneg hvp.le hbv.le)))
  have he : ((v+b)*Gv/(1+d))/( (v+b)^d*(v+b)) = Gv/( (v+b)^d*(1+d)) := by
    field_simp [hbv.ne',hvp.ne',hd1.ne']
  rw [he] at hx
  have hh := (div_le_div_iff₀ (mul_pos (mul_pos hD1 hwp) hbw) (mul_pos hvp hd1)).mp
    (by simpa only [div_div,mul_assoc] using hx)
  apply (div_le_iff₀ hGv).mpr
  apply (le_of_mul_le_mul_right _ (show 0 < (1+d)*(w-1)*(v+b)^d by positivity))
  field_simp [hvp.ne',hw1.ne',hd1.ne']
  convert hh using 1 <;> ring

theorem polynomial_dominates_power {z : ℝ} (hz : 0 ≤ z) :
    z^(399/200:ℝ) ≤ z*(1+199*z)/200 := by
  have hh := rpow_one_add_le_one_add_mul_self
    (s := z-1) (p := 199/200) (by linarith) (by norm_num) (by norm_num)
  have he : (1+(z-1):ℝ)=z := by ring
  rw [he] at hh
  rw [show (399/200:ℝ)=1+199/200 by norm_num,Real.rpow_one_add' hz (by norm_num)]
  have hh' := mul_le_mul_of_nonneg_left hh hz
  nlinarith only [hh']

#print axioms denominator_primitive_ratio
#print axioms ratio_from_moments
#print axioms polynomial_dominates_power
end OPN
