import OverlapReduction
open scoped BigOperators
open OddPerfectABC OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
structure PairData where
  p : ℕ
  q : ℕ
  A : ℕ
  B : ℕ
  h : ℕ
  k : ℕ
  u : ℕ
  v : ℕ
  pp : p.Prime
  qp : q.Prime
  po : p%2=1
  qo : q%2=1
  pq : p<q
  Ap : ∃ a : ℕ, A=p^a
  Bq : ∃ b : ℕ, B=q^b
  hp : ∃ i : ℕ, h=p^i
  kq : ∃ j : ℕ, k=q^j
  up : 0<u
  vp : 0<v
  xbig : 1<A*h
  ybig : 1<B*k
  geom1 : (p:ℤ)*A*h=(p-1)*u*k+1
  geom2 : (q:ℤ)*B*k=(q-1)*v*h+1

namespace PairData
def delta (d : PairData) : ℤ :=
  (d.p:ℤ)*d.q*d.A*d.B-(d.p-1)*(d.q-1)*d.u*d.v
theorem p3 (d : PairData) : 3≤d.p := by have := d.pp.two_le; have := d.po; omega
theorem qgap (d : PairData) : d.p+2≤d.q := by have := d.po; have := d.qo; have := d.pq; omega
theorem Apos (d : PairData) : 0<d.A := by obtain ⟨a,ha⟩ := d.Ap; rw [ha]; exact pow_pos d.pp.pos _
theorem Bpos (d : PairData) : 0<d.B := by obtain ⟨a,ha⟩ := d.Bq; rw [ha]; exact pow_pos d.qp.pos _
theorem hpos (d : PairData) : 0<d.h := by obtain ⟨a,ha⟩ := d.hp; rw [ha]; exact pow_pos d.pp.pos _
theorem kpos (d : PairData) : 0<d.k := by obtain ⟨a,ha⟩ := d.kq; rw [ha]; exact pow_pos d.qp.pos _
theorem equations (d : PairData) :
    d.delta*d.h=d.q*d.B+(d.p-1)*d.u ∧
    d.delta*d.k=d.p*d.A+(d.q-1)*d.v :=
  determinant_identities d.geom1 d.geom2
theorem delta_pos (d : PairData) : 0<d.delta := by
  have hh := d.equations.1
  have hp : (1:ℤ)<d.p := by exact_mod_cast d.pp.one_lt
  have hq : (0:ℤ)<d.q := by exact_mod_cast d.qp.pos
  have hB : (0:ℤ)<d.B := by exact_mod_cast d.Bpos
  have hu : (0:ℤ)<d.u := by exact_mod_cast d.up
  have hhpos : (0:ℤ)<d.h := by exact_mod_cast d.hpos
  have ht : 0 < (d.q:ℤ)*d.B+(d.p-1)*d.u := by positivity
  by_contra! hn
  have hh2 := mul_nonpos_of_nonpos_of_nonneg hn hhpos.le
  linarith only [hh,ht,hh2]
theorem delta_mod_two (d : PairData) : d.delta%2=1 := by
  have hp : (d.p:ℤ)%2=1 := by exact_mod_cast d.po
  have hq : (d.q:ℤ)%2=1 := by exact_mod_cast d.qo
  have hA : (d.A:ℤ)%2=1 := by
    obtain ⟨a,ha⟩ := d.Ap
    have hn : d.A%2=1 := by rw [ha, Nat.pow_mod,d.po]; simp
    exact_mod_cast hn
  have hB : (d.B:ℤ)%2=1 := by
    obtain ⟨a,ha⟩ := d.Bq
    have hn : d.B%2=1 := by rw [ha, Nat.pow_mod,d.qo]; simp
    exact_mod_cast hn
  have hm : ((d.p:ℤ)-1)%2=0 := by omega
  simp [delta, Int.sub_emod, Int.mul_emod, hp,hq,hA,hB,hm]

theorem divisor_relations (d : PairData) :
    (d.q:ℤ)-1 ∣ d.p*d.A-d.delta ∧
    (d.p:ℤ)-1 ∣ d.q*d.B-d.delta := by
  apply determinant_divisibility _ _ d.equations.1 d.equations.2
  · obtain ⟨i,hi⟩ := d.hp
    exact ⟨i,by exact_mod_cast hi⟩
  · obtain ⟨j,hj⟩ := d.kq
    exact ⟨j,by exact_mod_cast hj⟩


theorem sigma_larger (d : PairData) : d.A*d.h<d.u*d.k ∧ d.B*d.k<d.v*d.h := by
  constructor
  · have he := d.geom1
    have hb : (1:ℤ)<d.A*d.h := by exact_mod_cast d.xbig
    have hp : (1:ℤ)<d.p := by exact_mod_cast d.pp.one_lt
    have ht : (d.A:ℤ)*d.h<d.u*d.k := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn (show 0≤(d.p:ℤ)-1 by omega)
      nlinarith only [he,hb,hm]
    exact_mod_cast ht
  · have he := d.geom2
    have hb : (1:ℤ)<d.B*d.k := by exact_mod_cast d.ybig
    have hp : (1:ℤ)<d.q := by exact_mod_cast d.qp.one_lt
    have ht : (d.B:ℤ)*d.k<d.v*d.h := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn (show 0≤(d.q:ℤ)-1 by omega)
      nlinarith only [he,hb,hm]
    exact_mod_cast ht

theorem UV_lower (d : PairData) : d.A*d.B<d.u*d.v := by
  have hx := d.sigma_larger.1
  have hy := d.sigma_larger.2
  have ht := Nat.mul_lt_mul_of_lt_of_le hx hy.le (Nat.mul_pos d.vp d.hpos)
  have hh : d.A*d.B*(d.h*d.k) < d.u*d.v*(d.h*d.k) := by nlinarith only [ht]
  exact (Nat.mul_lt_mul_right (Nat.mul_pos d.hpos d.kpos)).mp hh

noncomputable def value (d : PairData) : ℝ := (d.h:ℝ)*d.k/(d.p*d.q*d.A^2*d.B^2)

theorem main_estimate (d : PairData) :
    (d.delta:ℝ)^2*d.value <
      2/((d.A:ℝ)*d.B)+d.q/((d.p-1)*(d.A:ℝ)*d.u)+d.p/((d.q-1)*(d.B:ℝ)*d.v) := by
  have hp : (1:ℝ)<d.p := by exact_mod_cast d.pp.one_lt
  have hq : (1:ℝ)<d.q := by exact_mod_cast d.qp.one_lt
  have hA : (0:ℝ)<d.A := by exact_mod_cast d.Apos
  have hB : (0:ℝ)<d.B := by exact_mod_cast d.Bpos
  have hu : (0:ℝ)<d.u := by exact_mod_cast d.up
  have hv : (0:ℝ)<d.v := by exact_mod_cast d.vp
  have he1 : (d.delta:ℝ)*d.h=d.q*d.B+(d.p-1)*d.u := by exact_mod_cast d.equations.1
  have he2 : (d.delta:ℝ)*d.k=d.p*d.A+(d.q-1)*d.v := by exact_mod_cast d.equations.2
  have hUV : ((d.p:ℝ)-1)*(d.q-1)*d.u*d.v < d.p*d.q*d.A*d.B := by
    have h := d.delta_pos
    unfold delta at h
    have hh : (0:ℝ)<(d.p:ℝ)*d.q*d.A*d.B-(d.p-1)*(d.q-1)*d.u*d.v := by exact_mod_cast h
    linarith only [hh]
  have ht := determinant_estimate hp hq hA hB hu hv he1 he2 hUV
  simpa only [value, mul_div_assoc, mul_assoc] using ht

#print axioms sigma_larger
#print axioms UV_lower
#print axioms main_estimate


theorem large_delta (d : PairData) (hd : 3≤d.delta)
    (hne : d.delta≠(d.p:ℤ)*d.A) : d.value<1 := by
  have hp : (3:ℝ)≤d.p := by exact_mod_cast d.p3
  have hq : (d.p:ℝ)+2≤d.q := by exact_mod_cast d.qgap
  have hA : (1:ℝ)≤d.A := by exact_mod_cast d.Apos
  have hB : (1:ℝ)≤d.B := by exact_mod_cast d.Bpos
  have hu : (1:ℝ)≤d.u := by exact_mod_cast d.up
  have hv : (1:ℝ)≤d.v := by exact_mod_cast d.vp
  have hdR : (3:ℝ)≤d.delta := by exact_mod_cast hd
  have hmax : (d.q:ℝ)≤max ((d.p:ℝ)*d.A) (d.delta:ℝ) := by
    have hb := divisibility_max_bound
      (q:=(d.q:ℤ)) (x:=(d.p:ℤ)*d.A) (y:=d.delta)
      (by exact_mod_cast d.qp.one_lt)
      (by exact_mod_cast (Nat.mul_pos d.pp.pos d.Apos))
      (by have := d.delta_pos; omega) hne.symm d.divisor_relations.1
    exact_mod_cast hb
  have hc := large_delta_coefficients hp hq hA hB hu hv hdR hmax
  have hab : (1:ℝ)≤(d.A:ℝ)*d.B := by exact_mod_cast (Nat.mul_pos d.Apos d.Bpos)
  have htwo : 2/((d.A:ℝ)*d.B) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<(d.A:ℝ)*d.B)]
    linarith
  apply large_delta_finish hdR
  linarith only [d.main_estimate,hc.1,hc.2,htwo]

#print axioms large_delta


theorem UV_upper (d : PairData) : d.u*d.v<2*d.A*d.B := by
  have hp : (3:ℤ)≤d.p := by exact_mod_cast d.p3
  have hq : (5:ℤ)≤d.q := by exact_mod_cast (show 5≤d.q by have := d.qgap; have := d.p3; omega)
  have hA : (0:ℤ)<d.A := by exact_mod_cast d.Apos
  have hB : (0:ℤ)<d.B := by exact_mod_cast d.Bpos
  have hc : (d.p:ℤ)*d.q < 2*(d.p-1)*(d.q-1) := by
    nlinarith [mul_nonneg (show 0≤(d.p:ℤ)-3 by omega) (show 0≤(d.q:ℤ)-5 by omega)]
  have hc2 := mul_lt_mul_of_pos_right hc (mul_pos hA hB)
  have hd := d.delta_pos
  unfold delta at hd
  have ht : (d.u:ℤ)*d.v<2*d.A*d.B := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn (mul_nonneg (by omega : 0≤(d.p:ℤ)-1) (by omega : 0≤(d.q:ℤ)-1))
    nlinarith only [hc2,hd,hm]
  exact_mod_cast ht

theorem special_delta (d : PairData) (hd : d.delta=(d.p:ℤ)*d.A) : d.value<1 := by
  have hp : (3:ℤ)≤d.p := by exact_mod_cast d.p3
  have hq : (1:ℤ)<d.q := by exact_mod_cast d.qp.one_lt
  have hA : (0:ℤ)<d.A := by exact_mod_cast d.Apos
  have hB : (0:ℤ)<d.B := by exact_mod_cast d.Bpos
  have hu : (0:ℤ)<d.u := by exact_mod_cast d.up
  have hv : (0:ℤ)<d.v := by exact_mod_cast d.vp
  have hk : (0:ℤ)<d.k := by exact_mod_cast d.kpos
  have he := d.equations.2
  rw [hd] at he
  have hk1 : (1:ℤ)<d.k := by
    have hh : 0<((d.q:ℤ)-1)*d.v := by positivity
    have hpA : 0<(d.p:ℤ)*d.A := by positivity
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hpA.le
    nlinarith only [he,hh,hm]
  have hqk : d.q≤d.k := by
    obtain ⟨j,hj⟩ := d.kq
    have hj0 : j≠0 := by intro hz; rw [hz,pow_zero] at hj; omega
    rw [hj]
    simpa using Nat.pow_le_pow_right d.qp.pos (show 1≤j by omega)
  have hqkI : (d.q:ℤ)≤d.k := by exact_mod_cast hqk
  have hvc : (d.p:ℤ)*d.A*d.k ≤ d.q*d.v := by
    have hid : ((d.q:ℤ)-1)*(d.q*d.v-d.p*d.A*d.k) = d.p*d.A*(d.k-d.q) := by
      nlinarith only [congrArg (fun z : ℤ => (d.q:ℤ)*z) he,he]
    have hm : 0≤((d.q:ℤ)-1)*(d.q*d.v-d.p*d.A*d.k) := by
      rw [hid]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hqkI)
    have hh := nonneg_of_mul_nonneg_right hm (show 0<(d.q:ℤ)-1 by omega)
    omega
  have huk : (d.p:ℤ)*d.u*d.k < 2*d.q*d.B := by
    have hm := mul_le_mul_of_nonneg_left hvc hu.le
    have hupp : (d.u:ℤ)*d.v<2*d.A*d.B := by exact_mod_cast d.UV_upper
    have hh := mul_lt_mul_of_pos_left hupp (show 0<(d.q:ℤ) by omega)
    have hc : (d.A:ℤ)*(d.p*d.u*d.k) < d.A*(2*d.q*d.B) := by nlinarith only [hm,hh]
    exact (mul_lt_mul_iff_right₀ hA).mp hc
  have hgap : d.k<d.q*d.B := by
    have hpuk : 3*(d.k:ℤ) ≤ d.p*d.u*d.k := by
      have hu1 : (1:ℤ)≤d.u := by omega
      have hp1 : (3:ℤ)≤d.p*d.u := by nlinarith [mul_nonneg (show 0≤(d.p:ℤ) by omega) (sub_nonneg.mpr hu1)]
      nlinarith only [mul_le_mul_of_nonneg_right hp1 hk.le]
    have ht : (d.k:ℤ)<d.q*d.B := by nlinarith only [hpuk,huk,hk]
    exact_mod_cast ht
  have hkB := power_gap d.qp.one_lt d.Bq d.kq hgap
  have hfinish := special_delta_finish
    (p:=(d.p:ℝ)) (q:=(d.q:ℝ)) (A:=(d.A:ℝ)) (B:=(d.B:ℝ))
    (u:=(d.u:ℝ)) (h:=(d.h:ℝ)) (k:=(d.k:ℝ))
    (by exact_mod_cast d.p3) (by exact_mod_cast d.qp.pos)
    (by exact_mod_cast d.Apos) (by exact_mod_cast d.Bpos)
    (by exact_mod_cast d.up) (by exact_mod_cast d.kpos)
    (by exact_mod_cast hkB) (by simpa [mul_comm] using (show (d.A:ℝ)*d.h<d.u*d.k by exact_mod_cast d.sigma_larger.1))
    (by exact_mod_cast huk)
  have hpr : (0:ℝ)<d.p := Nat.cast_pos.mpr d.pp.pos
  have hqr : (0:ℝ)<d.q := Nat.cast_pos.mpr d.qp.pos
  have hAr : (0:ℝ)<d.A := Nat.cast_pos.mpr d.Apos
  have hBr : (0:ℝ)<d.B := Nat.cast_pos.mpr d.Bpos
  unfold value
  rw [div_lt_one (by positivity : (0:ℝ)<d.p*d.q*d.A^2*d.B^2)]
  exact hfinish

#print axioms UV_upper
#print axioms special_delta


theorem delta_one_A (d : PairData) (hd : d.delta=1) : d.p≤d.A := by
  have hA1 : d.A≠1 := by
    intro he
    have hdiv := d.divisor_relations.1
    simp only [hd,he,Nat.cast_one,mul_one] at hdiv
    have hb := divisibility_max_bound (q:=(d.q:ℤ)) (x:=(d.p:ℤ)) (y:=1)
      (by exact_mod_cast d.qp.one_lt) (by exact_mod_cast d.pp.pos) (by norm_num)
      (by have := d.pp.one_lt; exact_mod_cast (show d.p≠1 by omega)) hdiv
    have hpq : (d.p:ℤ)<d.q := by exact_mod_cast d.pq
    have hp1 : (1:ℤ)≤d.p := by exact_mod_cast d.pp.pos
    rw [max_eq_left hp1] at hb
    omega
  obtain ⟨a,ha⟩ := d.Ap
  have ha0 : a≠0 := by intro hz; rw [hz,pow_zero] at ha; exact hA1 ha
  rw [ha]
  simpa using Nat.pow_le_pow_right d.pp.pos (show 1≤a by omega)

theorem q_ne_pA (d : PairData) : d.q≠d.p*d.A := by
  intro he
  have hd : d.p ∣ d.q := by rw [he]; exact dvd_mul_right _ _
  have hh := (Nat.prime_dvd_prime_iff_eq d.pp d.qp).mp hd
  exact (Nat.ne_of_lt d.pq) hh

theorem delta_one_q (d : PairData) (hd : d.delta=1) : 2*d.q≤d.p*d.A+1 := by
  have hdiv := d.divisor_relations.1
  rw [hd] at hdiv
  have hpa : (1:ℤ)<(d.p:ℤ)*d.A := by
    have hp : (3:ℤ)≤d.p := by exact_mod_cast d.p3
    have hA : (1:ℤ)≤d.A := by exact_mod_cast d.Apos
    nlinarith
  have hh := divisibility_half_bound (q:=(d.q:ℤ)) (x:=(d.p:ℤ)*d.A)
    (by exact_mod_cast d.qp.one_lt) hpa (by exact_mod_cast d.q_ne_pA) hdiv
  exact_mod_cast hh

#print axioms delta_one_A
#print axioms q_ne_pA
#print axioms delta_one_q

end PairData
#print axioms PairData.delta_pos
#print axioms PairData.delta_mod_two
#print axioms PairData.divisor_relations
end OverlapElementary
