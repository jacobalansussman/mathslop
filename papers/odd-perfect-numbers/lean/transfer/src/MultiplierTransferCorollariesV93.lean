import MultiplierTransferCubicCompleteV92

namespace MultiplierTransferCorollaries
open Nat Finset ArithmeticFunction
open MultiplierTransferGlobal MultiplierTransferRadical MultiplierTransferDivisorGrowth

theorem formal_rational_balance_iff (m x K : ℕ) (hm : 0<m) :
 2*(x:ℚ)*MultiplierTransfer.H m/((x:ℚ)+1)=(K:ℚ) ↔
 2*(sigma 0 m)*m*x=K*(x+1)*sigma 1 m := by
 have hs : (sigma 1 m:ℚ)≠0 := by exact_mod_cast (sigma_pos 1 m hm.ne').ne'
 have hx : (x:ℚ)+1≠0 := by positivity
 change 2*(x:ℚ)*(((m*sigma 0 m:ℕ):ℚ)/(sigma 1 m:ℚ))/((x:ℚ)+1)=(K:ℚ) ↔ _
 constructor
 · intro h
   field_simp [hs,hx] at h
   have hn : 2*x*(m*sigma 0 m)=sigma 1 m*(x+1)*K := by exact_mod_cast h
   nlinarith only [hn]
 · intro h
   have hq : (2:ℚ)*(x:ℚ)*((m:ℚ)*(sigma 0 m:ℚ))=(K:ℚ)*((sigma 1 m:ℚ)*((x:ℚ)+1)) := by
    have hn : 2*x*(m*sigma 0 m)=K*(sigma 1 m*(x+1)) := by nlinarith only [h]
    exact_mod_cast hn
   field_simp [hs,hx]
   simpa only [Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using hq
#print axioms formal_rational_balance_iff

theorem conditional_repeated_factor_epsilon_family (habc : MultiplierTransfer.ABC1001) :
 ∃B : ℕ, 0<B ∧ ∀m q K j : ℕ,
 0<m → m%2=1 → IsSquare m → q.Prime → q%2=1 → 0<K → 0<j →
 2*(q^(m.factorization q+1):ℚ)*MultiplierTransfer.H m/((q^(m.factorization q+1):ℚ)+1)=(K:ℚ) →
 m^(j-1)≤B^j*divisorGrowthConstant (44*j)*(repeatedShared m)^(22*j) := by
 obtain ⟨C,hC,habc⟩:=habc
 have hAt : ABC1001At C := by
  intro a b ha hb hc
  exact habc a b (a+b) ha hb rfl hc
 refine ⟨repeatedConstant C,repeated_constant_positive C,?_⟩
 intro m q K j hm ho hs hq hqo hK hj hf
 have hb := (formal_rational_balance_iff m (q^(m.factorization q+1)) K hm).mp
  (by simpa only [Nat.cast_pow] using hf)
 exact formal_direct_repeated_epsilon_family C m q K j hAt hm ho hs hq hqo hK hj hb
#print axioms conditional_repeated_factor_epsilon_family

theorem conditional_perfect_matched_repeated_bound (habc : MultiplierTransfer.ABC1001) :
 ∃B : ℕ, 0<B ∧ ∀m q : ℕ,
 0<m → m%2=1 → IsSquare m → q.Prime → q%2=1 →
 Nat.Perfect (m*q^(m.factorization q+1)) →
 m≤B*(repeatedShared m)^22 := by
 obtain ⟨C,hC,habc⟩:=habc
 have hAt : ABC1001At C := by
  intro a b ha hb hc
  exact habc a b (a+b) ha hb rfl hc
 refine ⟨repeatedConstant C,repeated_constant_positive C,?_⟩
 intro m q hm ho hs hq hqo hperfect
 let h:=m.factorization q
 let A:=ordCompl[q] m
 have he : q^h*A=m := Nat.ordProj_mul_ordCompl_eq_self m q
 have hsig : sigma 1 (m*q^(h+1))=(q^(h+1)+1)*sigma 1 m := by
  have hn : m*q^(h+1)=q^(2*h+1)*A := by rw [←he]; ring
  rw [hn]
  have hh := MultiplierTransfer.matched_sigma q h A hq (Nat.coprime_ordCompl hq hm.ne')
  rw [he] at hh
  simpa only [add_comm] using hh
 have hpos : 0<m*q^(h+1) := Nat.mul_pos hm (pow_pos hq.pos _)
 have hp := (MultiplierTransfer.perfect_sigma_iff _ hpos).mp hperfect
 rw [hsig] at hp
 exact perfect_direct_repeated_bound C m q hAt hm ho hs hq hqo (by nlinarith only [hp])
#print axioms conditional_perfect_matched_repeated_bound
end MultiplierTransferCorollaries

#print MultiplierTransfer.ABC1001
#print MultiplierTransferCubic.ABC101
#print MultiplierTransferCorollaries.conditional_repeated_factor_epsilon_family
#print MultiplierTransferCorollaries.conditional_perfect_matched_repeated_bound
#print MultiplierTransferCubic.conditional_cubic_counterexample_restriction
#print axioms MultiplierTransferGlobal.conditional_odd_perfect_five_sixteenths
#print axioms MultiplierTransferCubic.conditional_cubic_counterexample_restriction
