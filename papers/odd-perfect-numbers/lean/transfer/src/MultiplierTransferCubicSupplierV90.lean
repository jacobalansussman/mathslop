import MultiplierTransferCubicConnectionsV89

namespace MultiplierTransferCubic
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferCorollaries

theorem supplier_denominator_data (m P U D p a A d : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A) (hDm : D∣m)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) :
 ∃t e L ell : ℕ, t≤a ∧ 0<e ∧ U*A=e*d*L ∧ P+1=p^t*L ∧
 ell≤a ∧ p^ell≤D ∧ D≤p^ell*e := by
 let t:=(P+1).factorization p
 let L:=ordCompl[p] (P+1)
 have ht : t≤a := prime_multiplier_valuation_le p a d P hp hp3 hd hs
 obtain ⟨e,he,hbal⟩ := canonical_reduction_from_original m P U D p a A 1 d P
  hp hP hc hm (by simp) hs hb (by simpa [t] using ht)
 have heq : D*sigma 1 A=p^(a-t)*e := by simpa [t] using he
 have hepos : 0<e := by
  have hpos := Nat.mul_pos hD (sigma_pos 1 A hA.ne')
  rw [heq] at hpos
  by_contra hn
  have hz : e=0 := Nat.eq_zero_of_not_pos hn
  rw [hz,mul_zero] at hpos
  omega
 let ell := D.factorization p
 let D0 := ordCompl[p] D
 have hD0 : D=p^ell*D0 := (Nat.ordProj_mul_ordCompl_eq_self D p).symm
 have hD0dvd : D0∣D := by rw [hD0]; exact dvd_mul_left _ _
 have hdiv : D0∣p^(a-t)*e := by
  rw [←heq]
  exact dvd_mul_of_dvd_left hD0dvd _
 have hcop : D0.Coprime (p^(a-t)) := (Nat.coprime_ordCompl hp hD.ne').symm.pow_right _
 have hD0e : D0∣e := hcop.dvd_of_dvd_mul_left hdiv
 have hDe : D≤p^ell*e := by
  rw [hD0]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hepos hD0e)
 have hDle : p^ell≤D := Nat.le_of_dvd hD (Nat.ordProj_dvd D p)
 have hmpos : 0<m := by rw [hm]; exact Nat.mul_pos (pow_pos hp.pos _) hA
 have hval := (Nat.factorization_le_iff_dvd hD.ne' hmpos.ne').mpr hDm p
 have hz := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)
 rw [hm,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hA.ne'] at hval
 simp only [Finsupp.add_apply,Nat.factorization_pow_self hp,hz,add_zero] at hval
 refine ⟨t,e,L,ell,ht,hepos,?_,?_,hval,hDle,hDe⟩
 · simpa [L] using hbal
 · exact (Nat.ordProj_mul_ordCompl_eq_self (P+1) p).symm
#print axioms supplier_denominator_data

theorem original_small_cubic_bound (m P U D p a A d : ℕ)
 (hmpos : 0<m) (hP : P.Prime) (hp : p.Prime) (hp3 : 3≤p)
 (hA : 0<A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hPm : P.Coprime m) (hm : m=p^a*A) (hDm : D∣m)
 (ha : a=2 ∨ a=4 ∨ a=6)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (hdef : U≤2*D) (hf : radical (m*P)*D^3≤m*P) :
 P^8≤smallCubicConstant*(m*P)^3 := by
 obtain ⟨t,e,L,ell,ht,he,hbal,hPL,hell,hDpow,hDe⟩ :=
  supplier_denominator_data m P U D p a A d hp hp3 hP.ne_zero hA hD hd hc hm hDm hs hb
 have hT := reduced_cofactor_lower p a t d P L hp hp3 hd ht hs hPL
 have hsig := prime_power_sigma_upper p a hp hp3
 rw [hs] at hsig
 have hupper : d*P≤2*p^a := by omega
 have hsize : p^a≤d*P := by rw [←hs]; exact power_component_le_sigma p a hp
 have hPsize : P≤2*p^a := by nlinarith only [hupper,Nat.mul_le_mul_right P hd]
 have hw := reduced_weight_comparison m P U p a A e d (p^t) L hm hbal hPL hupper
 have hgap := supplier_denominator_gap (m*P) P U D p ell e d (p^t) (U*e*d^2)
  hU he hd rfl (by simpa only [mul_assoc] using hw) hdef hDe hT
 have ha0 : 0<a := by rcases ha with h|h|h <;> omega
 have hr := supplier_radical_identity m P p a A hP hp hA ha0 hc hPm hm
 have hfail := failure_supplier_linear m P p ell A D hr hDpow hf
 exact small_exponent_cubic_bound (m*P) P p a ell d hP.one_le hd ha hell hgap hsize hfail hPsize
#print axioms original_small_cubic_bound

theorem original_large_cubic_bound (C m P U D p a A d : ℕ)
 (habc : ABC101At C) (hC : 0<C)
 (hmpos : 0<m) (hP : P.Prime) (hp : p.Prime) (hp3 : 3≤p)
 (hA : 0<A) (hAs : IsSquare A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hPm : P.Coprime m) (hm : m=p^a*A) (ha : 8≤a)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (hdef : U≤2*D) (hf : radical (m*P)*D^3≤m*P) :
 P^8≤(2^69*(cubicABCConstant C)^3)^3*(m*P)^3 := by
 obtain ⟨Q,hQ,hAQ,hraw⟩ := original_cubic_abc_data C m P U D p a A d
  habc hp hp3 hP.ne_zero hU hD hA hAs hd hc hm hs hb hdef
 have hr := supplier_radical_identity m P p a A hP hp hA (by omega) hc hPm hm
 have hfail := failure_supplier_square m P p a A D Q hmpos hP.pos hm hr hAQ hf
 have hsig := prime_power_sigma_upper p a hp hp3
 rw [hs] at hsig
 have hPsize : P≤2*p^a := by nlinarith only [hsig,Nat.mul_le_mul_right P hd]
 have hB : 1≤cubicABCConstant C := Nat.mul_pos (pow_pos hC _) (pow_pos (by omega) _)
 exact large_exponent_cubic_bound (m*P) P p a D Q (cubicABCConstant C)
  hP.one_le hp.one_le hD hQ hB ha hPsize hraw hfail
#print axioms original_large_cubic_bound
end MultiplierTransferCubic
