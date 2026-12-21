import MultiplierTransferCubicSmallV88

namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries
def cubicABCConstant (C : ℕ) : ℕ := C^2*24^101

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem abc_weight_elimination (n P p X T U D Y Q C : ℕ)
 (hT : 0<T) (hdef : U≤2*D)
 (hab : X^99*T^202*Q^202≤C^2*3^101*p^406*Y^101)
 (hw : Y*P^3≤2*n*U^2*T) :
 P^303*(X*T)^99*Q^202≤cubicABCConstant C*p^406*n^101*D^202 := by
 have hU := Nat.pow_le_pow_left hdef 2
 have hw' : Y*P^3≤8*n*D^2*T := by
  calc
   Y*P^3≤2*n*U^2*T := hw
   _≤2*n*(2*D)^2*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)
   _=8*n*D^2*T := by ring
 have ht := natural_power_mono T 200 202 hT (by omega)
 apply cancel_positive_power T 101 _ _ hT
 calc
  T^101*(P^303*(X*T)^99*Q^202)=P^303*X^99*Q^202*T^200 := by ring
  _≤P^303*X^99*Q^202*T^202 := Nat.mul_le_mul_left _ ht
  _=P^303*(X^99*T^202*Q^202) := by ring
  _≤P^303*(C^2*3^101*p^406*Y^101) := Nat.mul_le_mul_left _ hab
  _=C^2*3^101*p^406*(Y*P^3)^101 := by ring
  _≤C^2*3^101*p^406*(8*n*D^2*T)^101 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw' 101)
  _=T^101*(cubicABCConstant C*p^406*n^101*D^202) := by unfold cubicABCConstant; ring
#print axioms abc_weight_elimination

theorem original_cubic_abc_data (C m P U D p a A d : ℕ)
 (habc : ABC101At C) (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0)
 (hU : 0<U) (hD : 0<D) (hA : 0<A) (hAs : IsSquare A) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A) (hs : sigma 1 (p^a)=d*P)
 (hb : U*m*P=D*(P+1)*sigma 1 m) (hdef : U≤2*D) :
 ∃Q : ℕ, 0<Q ∧ radical A^2*Q^2=A ∧
 P^303*(p^a)^99*Q^202≤cubicABCConstant C*p^406*(m*P)^101*D^202 := by
 obtain ⟨Q,hQ,hAQ,hraw⟩ := original_prime_abc_eliminated C m P U D p a A d
  habc hp hp3 hP hU hA hAs hd hc hm hs hb
 let t := (P+1).factorization p
 let e := D*sigma 1 A/p^(a-t)
 let L := ordCompl[p] (P+1)
 obtain ⟨ht,he,hbal,hPL⟩ := canonical_prime_reduction m P U D p a A d hp hp3 hP hA hD hd hc hm hs hb
 have hsig := prime_power_sigma_upper p a hp hp3
 rw [hs] at hsig
 have hsize : d*P≤2*p^a := by omega
 have hw := reduced_weight_comparison m P U p a A e d (p^t) L hm hbal hPL hsize
 have hh := abc_weight_elimination (m*P) P p (p^(a-t)) (p^t) U D (U*e*d^2) Q C
  (pow_pos hp.pos _) hdef hraw (by simpa only [mul_assoc] using hw)
 have hpow : p^(a-t)*p^t=p^a := by rw [←pow_add,Nat.sub_add_cancel ht]
 rw [hpow] at hh
 exact ⟨Q,hQ,hAQ,hh⟩
#print axioms original_cubic_abc_data

theorem radical_coprime_mul (a b : ℕ) (ha : a≠0) (hb : b≠0) (hc : a.Coprime b) :
 radical (a*b)=radical a*radical b := by
 unfold radical
 rw [Nat.primeFactors_mul ha hb]
 apply Finset.prod_union
 apply Finset.disjoint_left.mpr
 intro p hpa hpb
 have hp := Nat.prime_of_mem_primeFactors hpa
 have h1 : p∣1 := by
  rw [←hc.gcd_eq_one]
  exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
 exact hp.ne_one (Nat.dvd_one.mp h1)
#print axioms radical_coprime_mul

theorem supplier_radical_identity (m P p a A : ℕ) (hP : P.Prime) (hp : p.Prime)
 (hA : 0<A) (ha : 0<a) (hc : p.Coprime A) (hPm : P.Coprime m) (hm : m=p^a*A) :
 radical (m*P)=P*p*radical A := by
 have hmpos : 0<m := by rw [hm]; exact Nat.mul_pos (pow_pos hp.pos a) hA
 rw [radical_coprime_mul m P hmpos.ne' hP.ne_zero hPm.symm]
 rw [hm,radical_coprime_mul (p^a) A (pow_ne_zero _ hp.ne_zero) hA.ne' (hc.pow_left a)]
 rw [rad_prime_pow hp ha.ne']
 have hrP : radical P=P := by simpa using rad_prime_pow hP (by decide : (1:ℕ)≠0)
 rw [hrP]
 ring
#print axioms supplier_radical_identity

set_option maxRecDepth 10000 in
theorem failure_supplier_square (m P p a A D Q : ℕ) (hm : 0<m) (hP : 0<P)
 (hma : m=p^a*A) (hr : radical (m*P)=P*p*radical A)
 (hAQ : radical A^2*Q^2=A)
 (hf : radical (m*P)*D^3≤m*P) :
 P*p^2*D^6≤(m*P)*p^a*Q^2 := by
 have hs := Nat.pow_le_pow_left hf 2
 apply cancel_positive_power (m*P) 1 _ _ (Nat.mul_pos hm hP)
 calc
  (m*P)^1*(P*p^2*D^6)=p^a*Q^2*(radical (m*P)*D^3)^2 := by
   rw [hr]
   conv_lhs => rw [hma,←hAQ]
   ring
  _≤p^a*Q^2*(m*P)^2 := Nat.mul_le_mul_left _ hs
  _=(m*P)^1*((m*P)*p^a*Q^2) := by ring
#print axioms failure_supplier_square

theorem failure_supplier_linear (m P p ell A D : ℕ)
 (hr : radical (m*P)=P*p*radical A) (hD : p^ell≤D)
 (hf : radical (m*P)*D^3≤m*P) : P*p^(1+3*ell)≤m*P := by
 have hR : 1≤radical A := rad_pos A
 calc
  P*p^(1+3*ell)=P*p*(p^ell)^3 := by rw [pow_add,pow_one,pow_mul]; ring
  _≤P*p*D^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 3)
  _≤P*p*radical A*D^3 := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left (P*p) hR)
  _=radical (m*P)*D^3 := by rw [hr]
  _≤m*P := hf
#print axioms failure_supplier_linear
end MultiplierTransferCubic
