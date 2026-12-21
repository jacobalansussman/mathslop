import OverlapPairData
open scoped BigOperators
open OddPerfectABC OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

noncomputable def pairOfPrimePowers (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpo : p%2=1) (hqo : q%2=1)
    (hpq : p<q) (ha : 0<a) (hb : 0<b) : PairData := by
  let h := Nat.gcd (p^a) (g q b)
  let k := Nat.gcd (q^b) (g p a)
  refine {
    p:=p, q:=q, A:=p^a/h, B:=q^b/k, h:=h, k:=k, u:=g p a/k, v:=g q b/h
    pp:=hp, qp:=hq, po:=hpo, qo:=hqo, pq:=hpq
    Ap:=?_, Bq:=?_, hp:=?_, kq:=?_, up:=?_, vp:=?_, xbig:=?_, ybig:=?_
    geom1:=(reduction_equations hp hq).1
    geom2:=(reduction_equations hp hq).2 }
  · obtain ⟨i,j,_,_,hh⟩ := reduced_prime_power (a:=a) (s:=g q b) hp
    exact ⟨j,hh⟩
  · obtain ⟨i,j,_,_,hh⟩ := reduced_prime_power (a:=b) (s:=g p a) hq
    exact ⟨j,hh⟩
  · obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^a) (g q b))
    exact ⟨i,hi⟩
  · obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q^b) (g p a))
    exact ⟨j,hj⟩
  · exact Nat.div_pos (Nat.le_of_dvd (g_pos p a) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (g_pos p a))
  · exact Nat.div_pos (Nat.le_of_dvd (g_pos q b) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (g_pos q b))
  · change 1<p^a / Nat.gcd (p^a) (g q b) * Nat.gcd (p^a) (g q b)
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact one_lt_pow₀ hp.one_lt ha.ne'
  · change 1<q^b / Nat.gcd (q^b) (g p a) * Nat.gcd (q^b) (g p a)
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact one_lt_pow₀ hq.one_lt hb.ne'

theorem prime_power_value (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpo : p%2=1) (hqo : q%2=1)
    (hpq : p<q) (ha : 0<a) (hb : 0<b) :
    ((p^a*q^b:ℕ):ℝ)/((R (p^a*q^b):ℝ)*(D (p^a*q^b):ℝ)^3)
      = (pairOfPrimePowers p q a b hp hq hpo hqo hpq ha hb).value := by
  have hpq' : p.Coprime q := (Nat.coprime_primes hp hq).2 (Nat.ne_of_lt hpq)
  have hr : R (p^a*q^b) = p*q := by
    rw [radical_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
      ((hpq'.pow_left a).pow_right b),radical_prime_pow hp ha.ne',radical_prime_pow hq hb.ne']
  let h := Nat.gcd (p^a) (g q b)
  let k := Nat.gcd (q^b) (g p a)
  let A := p^a/h
  let B := q^b/k
  have hA : 0<A := Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos _) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _))
  have hB : 0<B := Nat.div_pos (Nat.le_of_dvd (pow_pos hq.pos _) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (pow_pos hq.pos _))
  have hx : (p:ℝ)^a=(A:ℝ)*h := by exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left (p^a) (g q b))).symm
  have hy : (q:ℝ)^b=(B:ℝ)*k := by exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left (q^b) (g p a))).symm
  rw [hr,two_prime_denominator hp hq (Nat.ne_of_lt hpq)]
  change ((p^a*q^b:ℕ):ℝ)/((p*q:ℕ)*(A*B:ℕ)^3) = (h:ℝ)*k/((p:ℝ)*q*A^2*B^2)
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [hx,hy]
  have hAr : (0:ℝ)<A := Nat.cast_pos.mpr hA
  have hBr : (0:ℝ)<B := Nat.cast_pos.mpr hB
  field_simp
  <;> ring

#print axioms pairOfPrimePowers
#print axioms prime_power_value
end OverlapElementary
