import MultiplierTransferCubicPowersV87

namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries

set_option maxRecDepth 10000 in
theorem supplier_denominator_gap (n P U D p ell e d T Y : ℕ)
 (hU : 0<U) (he : 0<e) (hd : 0<d)
 (hY : Y=U*e*d^2) (hw : Y*P^3≤2*n*U^2*T)
 (hdef : U≤2*D) (hDe : D≤p^ell*e) (hT : T≤2*d) :
 d*P^3≤8*n*p^ell := by
 apply cancel_positive_power (U*e*d) 1 _ _ (by positivity)
 calc
  (U*e*d)^1*(d*P^3)=Y*P^3 := by rw [hY]; ring
  _≤2*n*U^2*T := hw
  _=2*n*U*U*T := by ring
  _≤2*n*U*(2*D)*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdef)
  _≤2*n*U*(2*(p^ell*e))*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hDe))
  _≤2*n*U*(2*(p^ell*e))*(2*d) := Nat.mul_le_mul_left _ hT
  _=(U*e*d)^1*(8*n*p^ell) := by ring
#print axioms supplier_denominator_gap

set_option maxRecDepth 10000 in
theorem small_supplier_first_power (n P p a ell d : ℕ)
 (hP : 0<P) (hd : 0<d) (he : ell≤a)
 (hgap : d*P^3≤8*n*p^ell) (hsize : p^a≤d*P) :
 P^(3*a-ell)≤8^a*n^a := by
 have hg := Nat.pow_le_pow_left hgap a
 have hs := Nat.pow_le_pow_left hsize ell
 have hdle := natural_power_mono d ell a hd he
 apply cancel_positive_power (d^ell*P^ell) 1 _ _ (by positivity)
 calc
  (d^ell*P^ell)^1*P^(3*a-ell)=d^ell*P^(3*a) := by
   simp only [pow_one,mul_assoc,←pow_add]
   rw [Nat.add_sub_of_le (by omega : ell≤3*a)]
  _≤d^a*P^(3*a) := Nat.mul_le_mul_right _ hdle
  _=(d*P^3)^a := by simp only [mul_pow,←pow_mul]
  _≤(8*n*p^ell)^a := hg
  _=8^a*n^a*(p^a)^ell := by simp only [mul_pow,←pow_mul,Nat.mul_comm]
  _≤8^a*n^a*(d*P)^ell := Nat.mul_le_mul_left _ hs
  _=(d^ell*P^ell)^1*(8^a*n^a) := by rw [mul_pow]; ring
#print axioms small_supplier_first_power

theorem small_supplier_second_power (n P p a ell : ℕ)
 (hf : P*p^(1+3*ell)≤n) (hs : P≤2*p^a) :
 P^(a+1+3*ell)≤2^(1+3*ell)*n^a := by
 have hg := Nat.pow_le_pow_left hf a
 have hp := Nat.pow_le_pow_left hs (1+3*ell)
 calc
  P^(a+1+3*ell)=P^a*P^(1+3*ell) := by rw [←pow_add]; congr 1; omega
  _≤P^a*(2*p^a)^(1+3*ell) := Nat.mul_le_mul_left _ hp
  _=2^(1+3*ell)*(P*p^(1+3*ell))^a := by
   simp only [mul_pow,←pow_mul]
   rw [Nat.mul_comm a (1+3*ell)]
   ring
  _≤2^(1+3*ell)*n^a := Nat.mul_le_mul_left _ hg
#print axioms small_supplier_second_power

def smallCubicConstant : ℕ := (8^6+2^19)^3

theorem small_exponent_cubic_bound (n P p a ell d : ℕ)
 (hP : 1≤P) (hd : 0<d) (ha : a=2 ∨ a=4 ∨ a=6) (he : ell≤a)
 (hgap : d*P^3≤8*n*p^ell) (hsize : p^a≤d*P)
 (hf : P*p^(1+3*ell)≤n) (hs : P≤2*p^a) :
 P^8≤smallCubicConstant*n^3 := by
 have ha1 : 1≤a := by rcases ha with h|h|h <;> omega
 have ha6 : a≤6 := by rcases ha with h|h|h <;> omega
 have hcase : 8*a≤3*(3*a-ell) ∨ 8*a≤3*(a+1+3*ell) := by
  rcases ha with h|h|h <;> omega
 rcases hcase with hfirst | hsecond
 · have hh:=small_supplier_first_power n P p a ell d hP hd he hgap hsize
   have hc : 8^a≤8^6+2^19 := (natural_power_mono 8 a 6 (by omega) ha6).trans (Nat.le_add_right _ _)
   have hb:=hh.trans (Nat.mul_le_mul_right _ hc)
   exact exponent_transfer_eighths P n (8^6+2^19) (3*a-ell) a hP (by norm_num) ha1 hfirst hb
 · have hh:=small_supplier_second_power n P p a ell hf hs
   have hc : 2^(1+3*ell)≤8^6+2^19 := by
    have hh:=natural_power_mono 2 (1+3*ell) 19 (by omega) (by omega)
    omega
   have hb:=hh.trans (Nat.mul_le_mul_right _ hc)
   exact exponent_transfer_eighths P n (8^6+2^19) (a+1+3*ell) a hP (by norm_num) ha1 hsecond hb
#print axioms small_exponent_cubic_bound
end MultiplierTransferCubic
