import MultiplierTransferCubicABCV86

namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries

theorem exponent_transfer_eighths (P n K a b : ℕ) (hP : 1≤P) (hK : 1≤K)
 (hb : 1≤b) (hab : 8*b≤3*a) (h : P^a≤K*n^b) : P^8≤K^3*n^3 := by
 have hpow:=Nat.pow_le_pow_left h 3
 have hleft : (P^8)^b≤(P^a)^3 := by
  simpa only [←pow_mul] using natural_power_mono P (8*b) (a*3) hP (by omega)
 have hKpow : K^3≤K^(3*b) := natural_power_mono K 3 (3*b) hK (by omega)
 have hh : (P^8)^b≤(K^3*n^3)^b := by
  calc
   (P^8)^b≤(P^a)^3 := hleft
   _≤(K*n^b)^3 := hpow
   _=K^3*n^(3*b) := by simp only [mul_pow,←pow_mul,Nat.mul_comm]
   _≤K^(3*b)*n^(3*b) := Nat.mul_le_mul_right _ hKpow
   _=(K^3*n^3)^b := by simp only [mul_pow,←pow_mul]
 exact power_le_cancel_nat _ _ b hb hh
#print axioms exponent_transfer_eighths

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cubic_denominator_cancellation (n P p X D Q B : ℕ)
 (hp : 0<p) (hX : 0<X) (hD : 0<D) (hQ : 0<Q)
 (ha : P^303*X^99*Q^202≤B*p^406*n^101*D^202)
 (hf : P*p^2*D^6≤n*X*Q^2) :
 P^1010*X^196≤B^3*p^1016*n^404 := by
 have hh:=Nat.mul_le_mul (Nat.pow_le_pow_left ha 3) (Nat.pow_le_pow_left hf 101)
 have hcan : P^1010*X^196*Q^404≤B^3*p^1016*n^404 := by
  apply cancel_positive_power (p^202*X^101*D^606*Q^202) 1 _ _ (by positivity)
  convert hh using 1 <;> ring
 have hq : 1≤Q^404 := one_le_pow₀ hQ
 calc
  P^1010*X^196≤P^1010*X^196*Q^404 := by simpa using Nat.mul_le_mul_left (P^1010*X^196) hq
  _≤B^3*p^1016*n^404 := hcan
#print axioms cubic_denominator_cancellation

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem large_exponent_cubic_bound (n P p a D Q B : ℕ)
 (hP : 1≤P) (hp : 1≤p) (hD : 0<D) (hQ : 0<Q) (hB : 1≤B) (ha : 8≤a)
 (hsize : P≤2*p^a)
 (hab : P^303*(p^a)^99*Q^202≤B*p^406*n^101*D^202)
 (hf : P*p^2*D^6≤n*p^a*Q^2) :
 P^8≤(2^69*B^3)^3*n^3 := by
 have hh:=cubic_denominator_cancellation n P p (p^a) D Q B hp (pow_pos hp a) hD hQ hab hf
 have hex : p^1016*(p^a)^69≤(p^a)^196 := by
  simp only [←pow_mul,←pow_add]
  exact natural_power_mono p _ _ hp (by omega)
 have hPpow:=Nat.pow_le_pow_left hsize 69
 have hbig : P^1079≤(2^69*B^3)*n^404 := by
  apply cancel_positive_power p 1016 _ _ hp
  calc
   p^1016*P^1079=P^1010*p^1016*P^69 := by ring
   _≤P^1010*p^1016*(2*p^a)^69 := Nat.mul_le_mul_left _ hPpow
   _=2^69*P^1010*(p^1016*(p^a)^69) := by ring
   _≤2^69*P^1010*(p^a)^196 := Nat.mul_le_mul_left _ hex
   _=2^69*(P^1010*(p^a)^196) := by ring
   _≤2^69*(B^3*p^1016*n^404) := Nat.mul_le_mul_left _ hh
   _=p^1016*((2^69*B^3)*n^404) := by ring
 exact exponent_transfer_eighths P n (2^69*B^3) 1079 404 hP (Nat.mul_pos (pow_pos (by omega) _) (pow_pos hB _)) (by omega) (by omega) hbig
#print axioms large_exponent_cubic_bound
end MultiplierTransferCubic
