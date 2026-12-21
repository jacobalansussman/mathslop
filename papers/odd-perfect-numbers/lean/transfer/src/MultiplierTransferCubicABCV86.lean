import MultiplierTransferRepeatedCompleteV85
namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries
def ABC101At (C : ℕ) : Prop :=
 ∀a b : ℕ, 0<a → 0<b → a.Coprime b → (a+b)^100≤C*(radical (a*b*(a+b)))^101
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem multiplier_abc_radical (C p b t v U A d : ℕ)
 (habc : ABC101At C) (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hw : p^(b+1)+v ∣ (p-1)*U*A) (hval : p^t*v ≤ p*d)
 (hcop : (p^(b+1)).Coprime v) :
 (p^(b+1))^100*(p^t)^101 ≤ C*(p^3*d*U*radical A)^101 := by
 have ha := habc _ _ (pow_pos hp.pos _) hv hcop
 have hu : (p^(b+1))^100 ≤ (p^(b+1)+v)^100 :=
   Nat.pow_le_pow_left (Nat.le_add_right _ _) _
 have hr := multiplier_radical_bound p b t v U A d hp hv hU hA hw hval
 calc
  (p^(b+1))^100*(p^t)^101 ≤
    (C*(radical (p^(b+1)*v*(p^(b+1)+v)))^101)*(p^t)^101 :=
      Nat.mul_le_mul_right _ (hu.trans ha)
  _ = C*(p^t*radical (p^(b+1)*v*(p^(b+1)+v)))^101 := by
    rw [mul_pow]; ring
  _ ≤ C*(p^3*d*U*radical A)^101 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
#print axioms multiplier_radical_bound
#print axioms multiplier_abc_radical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem radical_from_reduction (C p b t v U A d e : ℕ)
 (habc : ABC101At C) (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hbalance : e*(p^(b+1)+v)=(p-1)*U*A)
 (hlocal : p^t*v+1=(p-1)*d)
 (hprimitive : ¬p∣p^(b+1)+v) :
 (p^(b+1))^100*(p^t)^101 ≤ C*(p^3*d*U*radical A)^101 := by
 apply multiplier_abc_radical C p b t v U A d habc hp hv hU hA
 · exact ⟨e,by rw [←hbalance]; ring⟩
 · have hh := Nat.mul_le_mul_right d (Nat.sub_le p 1)
   omega
 · apply Nat.Coprime.pow_left
   apply hp.coprime_iff_not_dvd.mpr
   intro hd
   apply hprimitive
   exact Nat.dvd_add (dvd_pow_self p (by omega : b+1≠0)) hd

theorem square_radical_saving (L C B R Q A : ℕ)
 (h : L ≤ C*(B*R)^101) (hA : R^2*Q^2=A) :
 L^2*Q^202 ≤ C^2*B^202*A^101 := by
 have hs : R^202*Q^202=A^101 := by
   calc
    R^202*Q^202=(R^2*Q^2)^101 := by simp only [mul_pow,←pow_mul]
    _=A^101 := by rw [hA]
 calc
  L^2*Q^202 ≤ (C*(B*R)^101)^2*Q^202 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  _ = C^2*B^202*(R^202*Q^202) := by simp only [mul_pow,←pow_mul]; ring
  _ = C^2*B^202*A^101 := by rw [hs]
#print axioms radical_from_reduction

#print axioms square_radical_saving

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem constructed_square_radical_saving (A L C B : ℕ) (hA : 0<A) (hs : IsSquare A)
 (h : L≤C*(B*radical A)^101) :
 ∃Q : ℕ, 0<Q ∧ radical A^2*Q^2=A ∧
 L^2*Q^202≤C^2*B^202*A^101 := by
 obtain ⟨Q,hQ,hAQ⟩ := square_radical_factor A hA hs
 exact ⟨Q,hQ,hAQ,square_radical_saving L C B (radical A) Q A h hAQ⟩
#print axioms constructed_square_radical_saving

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem prime_reduction_abc (C p a t d P U A e L : ℕ)
 (habc : ABC101At C)
 (hp : p.Prime) (hp3 : 3≤p) (hd : 0<d) (ht : t≤a)
 (hU : 0<U) (hA : 0<A)
 (hL : p.Coprime L) (hs : sigma 1 (p^a)=d*P)
 (hPL : P+1=p^t*L) (hb : U*A=e*d*L) :
 (p^(a-t+1))^100*(p^t)^101≤
 C*(p^3*d*U*MultiplierTransferRadical.radical A)^101 := by
 obtain ⟨v,hv,hbalance,hlocal,hprimitive⟩ :=
  primitive_prime_triple p a t d P U A e L hp hp3 hd ht hL hs hPL hb
 exact radical_from_reduction C p (a-t) t v U A d e
   habc hp hv hU hA hbalance hlocal hprimitive
#print axioms prime_reduction_abc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem eliminate_square_size (p X T U A e d Q C : ℕ) (hp : 0<p) (hX : 0<X)
 (hsize : U*A≤3*e*X)
 (hab : (X*p)^200*T^202*Q^202≤C^2*(p^3*d*U)^202*A^101) :
 X^99*T^202*Q^202≤C^2*3^101*p^406*(U*e*d^2)^101 := by
 have hpow := Nat.pow_le_pow_left hsize 101
 have hh :
 (p^200*X^101)*(X^99*T^202*Q^202)≤
 (p^200*X^101)*(C^2*3^101*p^406*(U*e*d^2)^101) := by
  calc
   (p^200*X^101)*(X^99*T^202*Q^202)=(X*p)^200*T^202*Q^202 := by ring
   _≤C^2*(p^3*d*U)^202*A^101 := hab
   _=C^2*p^606*d^202*U^101*(U*A)^101 := by ring
   _≤C^2*p^606*d^202*U^101*(3*e*X)^101 := Nat.mul_le_mul_left _ hpow
   _=(p^200*X^101)*(C^2*3^101*p^406*(U*e*d^2)^101) := by ring
 by_contra hn
 have hpos : 0<p^200*X^101 := by positivity
 have hlt := Nat.mul_lt_mul_of_pos_left
  (show C^2*3^101*p^406*(U*e*d^2)^101<X^99*T^202*Q^202 by omega) hpos
 omega
#print axioms eliminate_square_size

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem original_prime_abc_eliminated (C m P U D p a A d : ℕ)
 (habc : ABC101At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A) (hAs : IsSquare A) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) :
 ∃Q : ℕ, 0<Q ∧ MultiplierTransferRadical.radical A^2*Q^2=A ∧
 (p^(a-(P+1).factorization p))^99*(p^((P+1).factorization p))^202*Q^202≤
 C^2*3^101*p^406*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^101 := by
 let t := (P+1).factorization p
 let L := ordCompl[p] (P+1)
 have ht : t≤a := prime_multiplier_valuation_le p a d P hp hp3 hd hs
 obtain ⟨e,he,hbal⟩ :=
  canonical_reduction_from_original m P U D p a A 1 d P hp hP hc hm (by simp) hs hb (by simpa [t] using ht)
 have he' : D*sigma 1 A=p^(a-t)*e := by simpa [t] using he
 have hbal' : U*A=e*d*L := by simpa [L] using hbal
 have hPL : P+1=p^t*L := (Nat.ordProj_mul_ordCompl_eq_self (P+1) p).symm
 have hL : p.Coprime L := Nat.coprime_ordCompl hp (by omega)
 have hab := prime_reduction_abc C p a t d P U A e L habc hp hp3 hd ht hU hA hL hs hPL hbal'
 obtain ⟨Q,hQ,hAQ,hbig⟩ := constructed_square_radical_saving A
  ((p^(a-t+1))^100*(p^t)^101) C (p^3*d*U) hA hAs hab
 have hsize := reduction_size_bound p a t U A e d P L hp hp3 ht (Nat.pos_of_ne_zero hP) hs hPL hbal'
 have hleft : ((p^(a-t+1))^100*(p^t)^101)^2 =
  ((p^(a-t))*p)^200*(p^t)^202 := by
  rw [pow_add,pow_one]
  simp only [mul_pow,←pow_mul,Nat.mul_assoc]
 rw [hleft] at hbig
 have hnew := eliminate_square_size p (p^(a-t)) (p^t) U A e d Q C
  hp.pos (pow_pos hp.pos _) hsize hbig
 have heval : e=D*sigma 1 A/p^(a-t) := by
  rw [he',Nat.mul_comm]
  exact (Nat.mul_div_cancel e (pow_pos hp.pos _)).symm
 rw [heval] at hnew
 exact ⟨Q,hQ,hAQ,hnew⟩
#print axioms original_prime_abc_eliminated
end MultiplierTransferCubic
