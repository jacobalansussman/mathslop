import MultiplierTransferCubicCanonicalV91

namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries
def cubicConstant (C : ℕ) : ℕ :=
 8^3+smallCubicConstant+(2^69*(cubicABCConstant C)^3)^3

theorem cubic_constant_positive (C : ℕ) : 0<cubicConstant C := by
 unfold cubicConstant
 omega

theorem deficient_prime_three_eighths (C n P : ℕ)
 (habc : ABC101At C) (hC : 0<C) (hn : 0<n) (ho : n%2=1)
 (hdef : sigma 1 n<2*n) (h4 : ¬4∣sigma 1 n)
 (hf : radical n*(reducedDenominator n)^3≤n)
 (hP : P.Prime) (hPn : P∣n) :
 P^8≤cubicConstant C*n^3 := by
 let U:=reducedNumerator n
 let D:=reducedDenominator n
 have hU : 0<U := reduced_numerator_positive n hn
 have hD : 0<D := denominator_positive n hn
 have hUD : U≤2*D := (reduced_deficiency n hn hdef).le
 have hbal : U*n=D*sigma 1 n := reduced_sigma_balance n hn
 have hfailP : P*D^3≤n := prime_failure_denominator n P D hn hP hPn hf
 by_cases hPU : P≤U
 · have hh:=small_prime_cubic_bound n P U D hP.one_le hPU hUD hfailP
   exact hh.trans (Nat.mul_le_mul_right _ (by unfold cubicConstant; omega))
 have hUP : U<P := by omega
 let j:=n.factorization P
 let m:=ordCompl[P] n
 have hm : 0<m := Nat.ordCompl_pos P hn.ne'
 have hc : P.Coprime m := Nat.coprime_ordCompl hP hn.ne'
 have he : n=P^j*m := (Nat.ordProj_mul_ordCompl_eq_self n P).symm
 by_cases hj : 2≤j
 · have hh:=repeated_prime_cubic_bound n P U D j m hP hm hD hc he hj hbal hUD hfailP
   exact hh.trans (Nat.mul_le_mul_right _ (by unfold cubicConstant; omega))
 have hjpos : 0<j := hP.factorization_pos_of_dvd hn.ne' hPn
 have hj1 : n.factorization P=1 := by change j=1; omega
 have he1 : n=P*m := (simple_prime_sigma n P hn hP hj1).1
 have hmn : n=m*P := he1.trans (Nat.mul_comm _ _)
 have hsig : sigma 1 n=(P+1)*sigma 1 m := (simple_prime_sigma n P hn hP hj1).2
 have hmod := simple_prime_sigma_two_mod_four n P hn ho hP hPn hj1 h4
 have hms : IsSquare m := odd_sigma_simple_prime_complement_square n P hn ho hmod hP hPn hj1
 have hmdvd : m∣n := ⟨P,hmn⟩
 have hmo := odd_divisor_mod_two n m ho hmdvd
 have hDm : D∣m := denominator_in_simple_complement n P hn hP hj1 hUP
 have hb : U*m*P=D*(P+1)*sigma 1 m := by
  calc
   U*m*P=U*n := by rw [hmn]; ring
   _=D*sigma 1 n := hbal
   _=D*(P+1)*sigma 1 m := by rw [hsig]; ring
 have hfail : radical (m*P)*D^3≤m*P := by rw [←hmn]; exact hf
 obtain ⟨p,a,d,A,hp,ha,haEven,hd,hA,hAs,hcA,hma,hs⟩ :=
  MultiplierTransferResultants.supplier_data m P U D P hm hD hms hP dvd_rfl hUP
   (by nlinarith only [hb])
 have hpd : p∣m := by rw [hma]; exact dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') A
 have hpo := odd_divisor_mod_two m p hmo hpd
 have hp3 : 3≤p := by have hp2:=hp.two_le; omega
 by_cases ha8 : 8≤a
 · have hh:=original_large_cubic_bound C m P U D p a A d habc hC hm hP hp hp3 hA hAs
    hU hD hd hcA hc hma ha8 hs hb hUD hfail
   rw [←hmn] at hh
   exact hh.trans (Nat.mul_le_mul_right _ (by unfold cubicConstant; omega))
 · have hacases : a=2 ∨ a=4 ∨ a=6 := by obtain ⟨k,hk⟩:=haEven; omega
   have hh:=original_small_cubic_bound m P U D p a A d hm hP hp hp3 hA hU hD hd hcA hc hma hDm
    hacases hs hb hUD hfail
   rw [←hmn] at hh
   exact hh.trans (Nat.mul_le_mul_right _ (by unfold cubicConstant; omega))
#print axioms deficient_prime_three_eighths

def ABC101 : Prop :=
 ∃C : ℕ, 0<C ∧ ∀a b c : ℕ, 0<a → 0<b → a+b=c → a.Coprime b →
 c^100≤C*(radical (a*b*c))^101

theorem conditional_cubic_counterexample_restriction (habc : ABC101) :
 ∃K : ℕ, 0<K ∧ ∀n P : ℕ, 0<n → n%2=1 → sigma 1 n<2*n →
 ¬4∣sigma 1 n → 10^16*radical n*(reducedDenominator n)^3<n →
 P.Prime → P∣n → P^8≤K*n^3 := by
 obtain ⟨C,hC,habc⟩:=habc
 have habcAt : ABC101At C := by
  intro a b ha hb hc
  exact habc a b (a+b) ha hb rfl hc
 refine ⟨cubicConstant C,cubic_constant_positive C,?_⟩
 intro n P hn ho hdef h4 hf hP hPn
 have hf' : 10^16*(radical n*(reducedDenominator n)^3)<n := by simpa only [mul_assoc] using hf
 have hs : radical n*(reducedDenominator n)^3≤10^16*(radical n*(reducedDenominator n)^3) := by
  have hh := Nat.mul_le_mul_right (radical n*(reducedDenominator n)^3) (by norm_num : 1≤(10:ℕ)^16)
  simpa using hh
 exact deficient_prime_three_eighths C n P habcAt hC hn ho hdef h4 (hs.trans hf'.le) hP hPn
#print axioms conditional_cubic_counterexample_restriction
end MultiplierTransferCubic
