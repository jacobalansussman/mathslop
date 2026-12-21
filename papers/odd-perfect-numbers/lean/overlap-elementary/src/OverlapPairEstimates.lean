import OddPerfectConditional
open scoped BigOperators
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Page 2 main estimate, from the displayed determinant equations.
The arithmetic construction of these parameters is not assumed to be proved by this lemma. -/
theorem determinant_estimate {p q A B u v h k δ : ℝ}
    (hp : 1<p) (hq : 1<q) (hA : 0<A) (hB : 0<B) (hu : 0<u) (hv : 0<v)
    (hh : δ*h = q*B+(p-1)*u) (hk : δ*k = p*A+(q-1)*v)
    (hUV : (p-1)*(q-1)*u*v < p*q*A*B) :
    δ^2*h*k/(p*q*A^2*B^2) <
      2/(A*B) + q/((p-1)*A*u) + p/((q-1)*B*v) := by
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hpm : 0<p-1 := by linarith
  have hqm : 0<q-1 := by linarith
  have hexp : δ^2*h*k = p*q*A*B + q*(q-1)*B*v +
      p*(p-1)*A*u + (p-1)*(q-1)*u*v := by
    calc
      _ = (δ*h)*(δ*k) := by ring
      _ = (q*B+(p-1)*u)*(p*A+(q-1)*v) := by rw [hh,hk]
      _ = _ := by ring
  have ht1 : (q-1)*v/(p*A^2*B) < q/((p-1)*A*u) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hUV hA]
  have ht2 : (p-1)*u/(q*A*B^2) < p/((q-1)*B*v) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hUV hB]
  have ht3 : (p-1)*(q-1)*u*v/(p*q*A^2*B^2) < 1/(A*B) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hUV (mul_pos hA hB)]
  have he : δ^2*h*k/(p*q*A^2*B^2) =
      1/(A*B) + (q-1)*v/(p*A^2*B) + (p-1)*u/(q*A*B^2) +
      (p-1)*(q-1)*u*v/(p*q*A^2*B^2) := by
    rw [hexp]
    field_simp
    <;> ring
  rw [he]
  have htwo : 2/(A*B) = 1/(A*B)+1/(A*B) := by ring
  rw [htwo]
  linarith only [ht1,ht2,ht3]

theorem large_delta_finish {δ F : ℝ} (hd : 3 ≤ δ)
    (hF : δ^2*F < 3+δ/2) : F < 1 := by
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn (sq_nonneg δ)
  nlinarith [sq_nonneg (δ-3)]

/-- Denominator-cleared form of the weighted reciprocal estimate on page 3. -/
theorem weighted_reciprocal_core {α β u v : ℝ}
    (hu : 1≤u) (hv : 1≤v) (hβ : 0≤β) (hab : β≤α) :
    α*v+β*u ≤ α*u*v+β := by
  have ha : 0 ≤ α := hβ.trans hab
  have hh : 0 ≤ α*v-β := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hh]

theorem delta_one_finish {F D α β u v : ℝ}
    (hD : 0<D) (hu : 1≤u) (hv : 1≤v) (hβ : 0<β) (hab : β≤α)
    (hUV : D<u*v) (hF : F < 2/D+α/u+β/v) :
    F < 2/D+α+β/D := by
  have hu0 : 0<u := by linarith
  have hv0 : 0<v := by linarith
  have hs : α/u+β/v ≤ α+β/(u*v) := by
    have he : α/u+β/v = (α*v+β*u)/(u*v) := by field_simp <;> ring
    have he2 : α+β/(u*v) = (α*u*v+β)/(u*v) := by field_simp <;> ring
    rw [he,he2]
    exact div_le_div_of_nonneg_right (weighted_reciprocal_core hu hv hβ.le hab)
      (mul_pos hu0 hv0).le
  have ht : β/(u*v) < β/D := (div_lt_div_iff₀ (mul_pos hu0 hv0) hD).2
    (mul_lt_mul_of_pos_left hUV hβ)
  linarith

theorem delta_one_B_large_numeric : (2:ℚ)/15+5/6+1/75 < 1 := by norm_num

/-- The monotonic range estimate can be replaced by this explicit polynomial test. -/
theorem boundary_rational {p A : ℝ} (hp : 1<p) (hA : 0<A)
    (hpoly : 0 < p*A-2*A-5*p+3) :
    2/A+(p+1/A)/(2*(p-1))+p/(2*(p-1)*A) < 1 := by
  have he : 2/A+(p+1/A)/(2*(p-1))+p/(2*(p-1)*A) =
      (p*A+5*p-3)/(2*(p-1)*A) := by field_simp <;> ring
  rw [he, div_lt_one (by positivity : 0<2*(p-1)*A)]
  nlinarith

theorem boundary_ranges {p A : ℝ}
    (hcase : (7≤p ∧ p≤A) ∨ (p=5 ∧ 25≤A) ∨ (p=3 ∧ 27≤A)) :
    0 < p*A-2*A-5*p+3 := by
  rcases hcase with ⟨hp,hA⟩ | ⟨rfl,hA⟩ | ⟨rfl,hA⟩
  · have h1 := mul_nonneg (show 0≤p-2 by linarith) (show 0≤A-p by linarith)
    nlinarith [sq_nonneg (p-7)]
  · linarith
  · linarith

/-- Exact finite leftovers; the bounds come from the divisibilities and q<pA. -/
theorem exceptional_3_3 (q : ℕ) (hp : q.Prime) (hlo : 3<q) (hhi : q<9)
    (hd : q-1 ∣ 8) : ¬ (2*(q-1) ∣ 9*q-1) := by
  interval_cases q <;> norm_num at *

theorem exceptional_3_9 (q : ℕ) (hp : q.Prime) (hlo : 3<q) (hhi : q<27)
    (hd : q-1 ∣ 26) : False := by
  interval_cases q <;> norm_num at *
  exact (by decide : ¬ Nat.Prime 14) hp

theorem exceptional_5_5 (q : ℕ) (hp : q.Prime) (hlo : 5<q) (hhi : q<25)
    (hd : q-1 ∣ 24) (hd2 : 4 ∣ q-1) : ¬ (4*(q-1) ∣ 25*q-1) := by
  interval_cases q <;> norm_num at *
  exact (by decide : ¬ Nat.Prime 9) hp

#print axioms determinant_estimate
#print axioms large_delta_finish
#print axioms delta_one_finish
#print axioms boundary_rational
#print axioms boundary_ranges
#print axioms exceptional_3_3
#print axioms exceptional_3_9
#print axioms exceptional_5_5

theorem large_delta_coefficients {p q A B u v δ : ℝ}
    (hp : 3≤p) (hq : p+2≤q) (hA : 1≤A) (hB : 1≤B)
    (hu : 1≤u) (hv : 1≤v) (hd : 3≤δ) (hmax : q≤max (p*A) δ) :
    q/((p-1)*A*u) ≤ δ/2 ∧ p/((q-1)*B*v) ≤ 1 := by
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hpm : 0<p-1 := by linarith
  have hqm : 0<q-1 := by linarith
  have hA0 : 0<A := by linarith
  have hB0 : 0<B := by linarith
  have hu0 : 0<u := by linarith
  have hv0 : 0<v := by linarith
  have hAu : 1≤A*u := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hu)]
  have hBv : 1≤B*v := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hv)]
  have hden : 2≤(p-1)*A*u := by
    nlinarith [mul_nonneg (show 0≤p-1 by linarith) (sub_nonneg.mpr hAu)]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rcases le_max_iff.mp hmax with hh | hh
    · have ht := mul_nonneg (show 0≤δ-3 by linarith) (show 0≤(p-1)*A*u by positivity)
      have ht2 := mul_nonneg (show 0≤p-3 by linarith) hA0.le
      have ht3 := mul_nonneg (show 0≤(p-1)*A by positivity) (sub_nonneg.mpr hu)
      nlinarith only [hh, ht, ht2, ht3]
    · nlinarith [mul_nonneg (show 0≤δ by linarith) (show 0≤(p-1)*A*u-2 by linarith)]
  · rw [div_le_one (by positivity : 0<(q-1)*B*v)]
    nlinarith [mul_nonneg (show 0≤q-1 by linarith) (sub_nonneg.mpr hBv)]

theorem special_delta_finish {p q A B u h k : ℝ}
    (hp : 3≤p) (hq : 0<q) (hA : 1≤A) (hB : 0<B) (hu : 0<u)
    (hk : 0<k) (hkB : k≤B) (hx : h*A < u*k) (huk : p*u*k < 2*q*B) :
    h*k < p*q*A^2*B^2 := by
  have hp0 : 0<p := by linarith
  have hA0 : 0<A := by linarith
  have h1 := mul_lt_mul_of_pos_right hx (mul_pos hp0 hk)
  have h2 := mul_lt_mul_of_pos_right huk hk
  have h3 := mul_le_mul_of_nonneg_left hkB (show 0≤2*q*B by positivity)
  have hp2 : 9≤p^2 := by nlinarith [sq_nonneg (p-3)]
  have hA2 : 1≤A^2 := by nlinarith [sq_nonneg (A-1)]
  have hA3 : 1≤A^3 := by nlinarith [mul_nonneg (show 0≤A^2 by positivity) (sub_nonneg.mpr hA)]
  have ht : 2 < p^2*A^3 := by nlinarith [mul_nonneg (show 0≤p^2 by positivity) (sub_nonneg.mpr hA3)]
  have h4 := mul_lt_mul_of_pos_right ht (show 0<q*B^2 by positivity)
  have hf : p*A*(h*k) < p*A*(p*q*A^2*B^2) := by nlinarith only [h1,h2,h3,h4]
  exact (mul_lt_mul_iff_right₀ (mul_pos hp0 hA0)).mp hf

#print axioms large_delta_coefficients
#print axioms special_delta_finish

end OverlapElementary
