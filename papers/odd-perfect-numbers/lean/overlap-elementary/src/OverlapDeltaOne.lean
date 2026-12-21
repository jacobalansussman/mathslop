import OverlapPairData
open scoped BigOperators
namespace OverlapElementary
namespace PairData
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
noncomputable def alpha (d : PairData) : ℝ := ((d.p:ℝ)+1/d.A)/(2*(d.p-1))
noncomputable def beta (d : PairData) : ℝ := (d.p:ℝ)/((d.q-1)*d.B)

theorem alpha_eq (d : PairData) :
    d.alpha=((d.p:ℝ)*d.A+1)/(2*(d.p-1)*d.A) := by
  have hA : (0:ℝ)<d.A := Nat.cast_pos.mpr d.Apos
  have hp : (1:ℝ)<d.p := by exact_mod_cast d.pp.one_lt
  unfold alpha
  field_simp
  <;> ring

theorem alpha_half (d : PairData) : (1:ℝ)/2≤d.alpha := by
  have hA : (0:ℝ)<d.A := Nat.cast_pos.mpr d.Apos
  have hp : (1:ℝ)<d.p := by exact_mod_cast d.pp.one_lt
  rw [d.alpha_eq,le_div_iff₀ (by positivity : (0:ℝ)<2*(d.p-1)*d.A)]
  nlinarith

theorem alpha_small (d : PairData) (hd : d.delta=1) : d.alpha≤(5:ℝ)/6 := by
  have hA : (0:ℝ)<d.A := Nat.cast_pos.mpr d.Apos
  have hp : (3:ℝ)≤d.p := by exact_mod_cast d.p3
  have hAp : (d.p:ℝ)≤d.A := by exact_mod_cast d.delta_one_A hd
  have hpm : 0<(d.p:ℝ)-1 := by linarith
  rw [d.alpha_eq,div_le_iff₀ (by positivity : (0:ℝ)<2*(d.p-1)*d.A)]
  nlinarith [mul_nonneg (show 0≤(d.p:ℝ)-3 by linarith) hA.le]

theorem beta_large_B (d : PairData) (hB : 1<d.B) : d.beta≤(1:ℝ)/5 := by
  have hBq : d.q≤d.B := by
    obtain ⟨b,hb⟩ := d.Bq
    have hb0 : b≠0 := by intro hz; rw [hz,pow_zero] at hb; omega
    rw [hb]
    simpa using Nat.pow_le_pow_right d.qp.pos (show 1≤b by omega)
  have hBr : (d.q:ℝ)≤d.B := by exact_mod_cast hBq
  have hp : (3:ℝ)≤d.p := by exact_mod_cast d.p3
  have hq : (d.p:ℝ)+2≤d.q := by exact_mod_cast d.qgap
  have hB0 : (0:ℝ)<d.B := Nat.cast_pos.mpr d.Bpos
  have hqm : 0<(d.q:ℝ)-1 := by linarith
  unfold beta
  rw [div_le_iff₀ (by positivity : (0:ℝ)<(d.q-1)*d.B)]
  nlinarith [mul_nonneg (show 0≤(d.q:ℝ)-1 by linarith) (sub_nonneg.mpr hBr),
    sq_nonneg ((d.q:ℝ)-3)]

theorem delta_one_reciprocal (d : PairData) (hd : d.delta=1)
    (hab : d.beta≤d.alpha) :
    d.value < 2/((d.A:ℝ)*d.B)+d.alpha+d.beta/((d.A:ℝ)*d.B) := by
  have hp : (1:ℝ)<d.p := by exact_mod_cast d.pp.one_lt
  have hq : (1:ℝ)<d.q := by exact_mod_cast d.qp.one_lt
  have hA : (0:ℝ)<d.A := Nat.cast_pos.mpr d.Apos
  have hB : (0:ℝ)<d.B := Nat.cast_pos.mpr d.Bpos
  have hu : (1:ℝ)≤d.u := by exact_mod_cast d.up
  have hv : (1:ℝ)≤d.v := by exact_mod_cast d.vp
  have hqb : 2*(d.q:ℝ)≤d.p*d.A+1 := by exact_mod_cast d.delta_one_q hd
  have hcoeff : (d.q:ℝ)/((d.p-1)*d.A)≤d.alpha := by
    rw [d.alpha_eq,div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := mul_le_mul_of_nonneg_right hqb (show 0≤((d.p:ℝ)-1)*d.A by positivity)
    nlinarith only [ht]
  have hcoeff2 := div_le_div_of_nonneg_right hcoeff (show (0:ℝ)≤d.u by positivity)
  have hmain := d.main_estimate
  have hdR : (d.delta:ℝ)=1 := by exact_mod_cast hd
  rw [hdR] at hmain
  norm_num only [one_pow,one_mul] at hmain
  have hF : d.value < 2/((d.A:ℝ)*d.B)+d.alpha/d.u+d.beta/d.v := by
    simp only [div_div, beta] at hcoeff2 ⊢
    linarith only [hmain,hcoeff2]
  exact delta_one_finish (mul_pos hA hB) hu hv
    (by unfold beta; positivity) hab
    (by exact_mod_cast d.UV_lower) hF

theorem delta_one_large_B (d : PairData) (hd : d.delta=1) (hB : 1<d.B) : d.value<1 := by
  have hb := d.beta_large_B hB
  have ha := d.alpha_small hd
  have hah := d.alpha_half
  have hab : d.beta≤d.alpha := by linarith
  have hf := d.delta_one_reciprocal hd hab
  have hD : (15:ℝ)≤(d.A:ℝ)*d.B := by
    have hAp := d.delta_one_A hd
    have hBq : d.q≤d.B := by
      obtain ⟨b,hb⟩ := d.Bq
      have hb0 : b≠0 := by intro hz; rw [hz,pow_zero] at hb; omega
      rw [hb]
      simpa using Nat.pow_le_pow_right d.qp.pos (show 1≤b by omega)
    have hA3 : 3≤d.A := d.p3.trans hAp
    have hB5 : 5≤d.B := by have := d.p3; have := d.qgap; omega
    exact_mod_cast (show 15≤d.A*d.B by nlinarith)
  have htwo : 2/((d.A:ℝ)*d.B)≤(2:ℝ)/15 := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ)<(d.A:ℝ)*d.B) (by norm_num)]
    linarith
  have hbeta : d.beta/((d.A:ℝ)*d.B)≤(1:ℝ)/75 := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ)<(d.A:ℝ)*d.B) (by norm_num)]
    linarith
  linarith only [hf,ha,htwo,hbeta]

#print axioms alpha_eq
#print axioms alpha_half
#print axioms alpha_small
#print axioms beta_large_B
#print axioms delta_one_reciprocal
#print axioms delta_one_large_B

theorem small33 (q : ℕ) (hp : q.Prime) (hl : 3<q) (hh : q<9)
    (hd : (q:ℤ)-1 ∣ 8) (hc : 2*((q:ℤ)-1) ∣ 9*q-1) : False := by
  interval_cases q <;> norm_num at *
theorem small39 (q : ℕ) (hp : q.Prime) (hl : 3<q) (hh : q<27)
    (hd : (q:ℤ)-1 ∣ 26) : False := by
  interval_cases q <;> norm_num at *
  exact (by decide : ¬ Nat.Prime 14) hp
theorem small55 (q : ℕ) (hp : q.Prime) (hl : 5<q) (hh : q<25)
    (hd : (q:ℤ)-1 ∣ 24) (hd2 : 4 ∣ (q:ℤ)-1)
    (hc : 4*((q:ℤ)-1) ∣ 25*q-1) : False := by
  interval_cases q <;> norm_num at *
  exact (by decide : ¬ Nat.Prime 9) hp

theorem delta_one_not_small (d : PairData) (hd : d.delta=1) (hB : d.B=1) :
    ¬ ((d.p=3 ∧ d.A=3) ∨ (d.p=3 ∧ d.A=9) ∨ (d.p=5 ∧ d.A=5)) := by
  have hdiv1 := d.divisor_relations.1
  have hdiv2 := d.divisor_relations.2
  simp only [hd,hB,Nat.cast_one,mul_one] at hdiv1 hdiv2
  have hcancel : ((d.p:ℤ)-1)*(d.q-1) ∣ d.p*d.q*d.A-1 := by
    refine ⟨(d.u:ℤ)*d.v,?_⟩
    have he := hd
    unfold delta at he
    simp only [hB,Nat.cast_one,mul_one] at he
    nlinarith only [he]
  intro hs
  rcases hs with ⟨hp,hA⟩ | ⟨hp,hA⟩ | ⟨hp,hA⟩
  · apply small33 d.q d.qp (by simpa [hp] using d.pq)
      (by have h := d.delta_one_q hd; rw [hp,hA] at h; omega)
      (by simpa [hp,hA] using hdiv1)
    convert hcancel using 1 <;> simp only [hp,hA,Nat.cast_ofNat] <;> ring
  · exact small39 d.q d.qp (by simpa [hp] using d.pq)
      (by have h := d.delta_one_q hd; rw [hp,hA] at h; omega)
      (by simpa [hp,hA] using hdiv1)
  · apply small55 d.q d.qp (by simpa [hp] using d.pq)
      (by have h := d.delta_one_q hd; rw [hp,hA] at h; omega)
      (by simpa [hp,hA] using hdiv1)
      (by simpa [hp] using hdiv2)
    convert hcancel using 1 <;> simp only [hp,hA,Nat.cast_ofNat] <;> ring

theorem delta_one_ranges (d : PairData) (hd : d.delta=1) (hB : d.B=1) :
    (7≤d.p ∧ d.p≤d.A) ∨ (d.p=5 ∧ 25≤d.A) ∨ (d.p=3 ∧ 27≤d.A) := by
  have hAp := d.delta_one_A hd
  have hnot := d.delta_one_not_small hd hB
  by_cases hp7 : 7≤d.p
  · exact Or.inl ⟨hp7,hAp⟩
  · have hp35 : d.p=3 ∨ d.p=5 := by have := d.p3; have := d.po; omega
    obtain ⟨a,ha⟩ := d.Ap
    rcases hp35 with hp | hp
    · rw [hp] at ha
      by_cases ha3 : 3≤a
      · have hh := Nat.pow_le_pow_right (by decide : 0<3) ha3
        norm_num at hh
        exact Or.inr (Or.inr ⟨hp,by omega⟩)
      · interval_cases a <;> norm_num at ha <;> omega
    · rw [hp] at ha
      by_cases ha2 : 2≤a
      · have hh := Nat.pow_le_pow_right (by decide : 0<5) ha2
        norm_num at hh
        exact Or.inr (Or.inl ⟨hp,by omega⟩)
      · interval_cases a <;> norm_num at ha <;> omega

theorem delta_one_B_one (d : PairData) (hd : d.delta=1) (hB : d.B=1) : d.value<1 := by
  have hp : (1:ℝ)<d.p := by exact_mod_cast d.pp.one_lt
  have hq : (1:ℝ)<d.q := by exact_mod_cast d.qp.one_lt
  have hA : (0:ℝ)<d.A := Nat.cast_pos.mpr d.Apos
  have hpm : 0<(d.p:ℝ)-1 := by linarith
  have hqm : 0<(d.q:ℝ)-1 := by linarith
  have hq2 : 2*((d.p:ℝ)-1)≤d.q-1 := by
    have hdiv := d.divisor_relations.2
    simp only [hd,hB,Nat.cast_one,mul_one] at hdiv
    have hh := divisibility_half_bound (q:=(d.p:ℤ)) (x:=(d.q:ℤ))
      (by exact_mod_cast d.pp.one_lt) (by exact_mod_cast d.qp.one_lt)
      (by exact_mod_cast (Nat.ne_of_lt d.pq)) hdiv
    have hhR : 2*(d.p:ℝ)≤d.q+1 := by exact_mod_cast hh
    linarith
  have hb : d.beta≤(d.p:ℝ)/(2*(d.p-1)) := by
    simp only [beta,hB,Nat.cast_one,mul_one]
    rw [div_le_div_iff₀ hqm (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hq2 (show (0:ℝ)≤d.p by positivity)]
  have ha : (d.p:ℝ)/(2*(d.p-1))≤d.alpha := by
    rw [d.alpha_eq,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hf := d.delta_one_reciprocal hd (hb.trans ha)
  simp only [hB,Nat.cast_one,mul_one] at hf
  have hbd := div_le_div_of_nonneg_right hb hA.le
  have hranges : (7≤(d.p:ℝ) ∧ (d.p:ℝ)≤d.A) ∨
      ((d.p:ℝ)=5 ∧ (25:ℝ)≤d.A) ∨ ((d.p:ℝ)=3 ∧ (27:ℝ)≤d.A) := by
    exact_mod_cast d.delta_one_ranges hd hB
  have hh := boundary_rational hp hA (boundary_ranges hranges)
  change 2/(d.A:ℝ)+d.alpha+d.p/(2*(d.p-1)*d.A)<1 at hh
  rw [div_div] at hbd
  linarith only [hf,hbd,hh]

theorem delta_one (d : PairData) (hd : d.delta=1) : d.value<1 := by
  by_cases hB : d.B=1
  · exact d.delta_one_B_one hd hB
  · exact d.delta_one_large_B hd (by have := d.Bpos; omega)

theorem all_branches (d : PairData) : d.value<1 := by
  by_cases he : d.delta=(d.p:ℤ)*d.A
  · exact d.special_delta he
  · by_cases hd : d.delta=1
    · exact d.delta_one hd
    · exact d.large_delta (by have := d.delta_pos; have := d.delta_mod_two; omega) he

#print axioms delta_one_not_small
#print axioms delta_one_ranges
#print axioms delta_one_B_one
#print axioms delta_one
#print axioms all_branches

end PairData
end OverlapElementary
