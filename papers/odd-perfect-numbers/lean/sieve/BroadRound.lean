import BroadRatio
import Mathlib.Data.Rat.Floor

namespace NewBounds

theorem le_ceil_real (x : ℚ) : (x:ℝ) ≤ (ceil x:ℝ) := by
  unfold ceil
  have h : x ≤ (x.ceil:ℚ) := Rat.le_ceil
  have hh : (x:ℝ) ≤ (x.ceil:ℝ) := by exact_mod_cast h
  exact hh.trans (by exact_mod_cast Int.self_le_toNat x.ceil)

theorem bracket_difference {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hpa : goodPower a = true) (hpb : goodPower b = true) :
    ((a:ℝ)/U)^(-(199/200):ℝ)-((b:ℝ)/U)^(-(199/200):ℝ) ≤
      ((power a+1-power b:ℕ):ℝ)/D := by
  have h := sub_le_sub (goodPower_bounds ha hpa).2.le (goodPower_bounds hb hpb).1
  rw [← sub_div] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  by_cases hp : power b ≤ power a+1
  · rw [Nat.cast_sub hp,Nat.cast_add,Nat.cast_one]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hp),Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast (lt_of_not_ge hp).le)

theorem rounded_interval {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hpa : goodPower a = true) (hpb : goodPower b = true)
    (C : ℚ) (hC : 0 ≤ (C:ℝ)) :
    (C:ℝ)*(((a:ℝ)/U)^(-(199/200):ℝ)-((b:ℝ)/U)^(-(199/200):ℝ))/(199/200) ≤
      ((ceil (C*rat (power a+1-power b)*200/199):ℕ):ℝ)/D := by
  have hD : 0 < (D:ℝ) := by norm_num [D]
  apply (le_div_iff₀ hD).mpr
  have h := (le_div_iff₀ hD).mp (bracket_difference ha hb hpa hpb)
  have hh := mul_le_mul_of_nonneg_left h hC
  have hc := le_ceil_real (C*rat (power a+1-power b)*200/199)
  have hc' : (C:ℝ)*((power a+1-power b:ℕ):ℝ)*200/199 ≤
      (ceil (C*rat (power a+1-power b)*200/199):ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,rat,Rat.cast_natCast] using hc
  refine le_trans ?_ hc'
  convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (200/199:ℝ) by norm_num) using 1 <;> ring

theorem rounded_endpoint {b : ℕ} (hb : 0<b) (hpb : goodPower b = true)
    (C : ℚ) (hC : 0 ≤ (C:ℝ)) :
    (C:ℝ)*((b:ℝ)/U)^(-(399/200):ℝ) ≤
      ((ceil (C*rat (power b+1)*rat U/rat b):ℕ):ℝ)/D := by
  have hD : 0 < (D:ℝ) := by norm_num [D]
  have hU : 0 < (U:ℝ) := by norm_num [U]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hbase := div_pos hb' hU
  have h := (goodPower_bounds hb hpb).2.le
  have hh := (le_div_iff₀ hD).mp h
  have he := div_le_div_of_nonneg_right hh hbase.le
  have hx := mul_le_mul_of_nonneg_left he hC
  have hc := le_ceil_real (C*rat (power b+1)*rat U/rat b)
  simp only [Rat.cast_mul,Rat.cast_div,rat,Rat.cast_natCast] at hc
  rw [Nat.cast_add,Nat.cast_one] at hc
  rw [show (-(399/200):ℝ)= -(199/200)-1 by norm_num,
    Real.rpow_sub hbase,Real.rpow_one]
  apply (le_div_iff₀ hD).mpr
  apply le_trans _ hc
  convert hx using 1 <;> field_simp [hb'.ne',hU.ne'] <;> ring

#print axioms rounded_interval
#print axioms rounded_endpoint
end NewBounds
