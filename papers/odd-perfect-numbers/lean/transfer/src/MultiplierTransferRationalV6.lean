import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Finset
namespace MultiplierTransfer
theorem mul_mod_four_two (a b : ℕ) (h : a*b%4=2) :
 (a%4=2 ∧ b%2=1) ∨ (a%2=1 ∧ b%4=2) := by
 have ha := Nat.mod_lt a (by decide : 0<4)
 have hb := Nat.mod_lt b (by decide : 0<4)
 have hm := Nat.mul_mod a b 4
 interval_cases hA : a%4 <;> interval_cases hB : b%4 <;> simp_all <;> omega

theorem odd_factors {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
 (h : (∏ i ∈ s, f i)%2=1) : ∀ i ∈ s, f i%2=1 := by
 intro i hi
 have hd : f i ∣ ∏ j ∈ s, f j := dvd_prod_of_mem f hi
 obtain ⟨k,hk⟩ := hd
 rw [hk, Nat.mul_mod] at h
 have hh := Nat.mod_lt (f i) (by decide : 0<2)
 interval_cases hI : f i%2 <;> simp_all

theorem product_classification {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
 (h : (∏ i ∈ s, f i)%4=2) :
 ∃ q ∈ s, f q%4=2 ∧ ∀ r ∈ s, r≠q → f r%2=1 := by
 induction s using Finset.induction_on with
 | empty => simp at h
 | @insert a s ha ih =>
   rw [prod_insert ha] at h
   rcases mul_mod_four_two _ _ h with h1 | h2
   · refine ⟨a, mem_insert_self _ _, h1.1, ?_⟩
     intro r hr hne
     exact odd_factors s f h1.2 r ((mem_insert.mp hr).resolve_left hne)
   · obtain ⟨q,hq,hq4,hrest⟩ := ih h2.2
     refine ⟨q, mem_insert_of_mem hq, hq4, ?_⟩
     intro r hr hne
     rcases mem_insert.mp hr with rfl | hrs
     · exact h2.1
     · exact hrest r hrs hne

theorem tau_classification (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃ q ∈ n.primeFactors, n.factorization q%4=1 ∧
 ∀ r ∈ n.primeFactors, r≠q → n.factorization r%2=0 := by
 rw [Nat.card_divisors hn] at ht
 obtain ⟨q,hq,he,hr⟩ := product_classification n.primeFactors (fun p => n.factorization p+1) ht
 refine ⟨q,hq,by omega,?_⟩
 intro r hm hne
 have := hr r hm hne
 omega
#print axioms tau_classification
theorem tau_unique (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃! q, q ∈ n.primeFactors ∧ n.factorization q%4=1 := by
 obtain ⟨q,hq,he,hr⟩ := tau_classification n hn ht
 refine ⟨q,⟨hq,he⟩,?_⟩
 intro r hh
 by_contra hne
 have := hr r hh.1 hne
 omega

theorem tau_representation (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃ q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 n=q^(2*h+1)*A := by
 obtain ⟨q,hq,he,hr⟩ := tau_classification n hn ht
 have hp := Nat.prime_of_mem_primeFactors hq
 let h := (n.factorization q-1)/2
 have hex : n.factorization q=2*h+1 := by dsimp [h]; omega
 have hh : Even h := by
   rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
   dsimp [h]
   omega
 refine ⟨q,h,ordCompl[q] n,hp,hh,?_,Nat.coprime_ordCompl hp hn,?_⟩
 · apply Nat.isSquare_iff_even_factorization.mpr
   intro r hpr
   rw [Nat.factorization_ordCompl]
   by_cases heq : r=q
   · subst r
     simp
   · rw [Finsupp.erase_ne heq]
     rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
     by_cases hm : r ∈ n.primeFactors
     · exact hr r hm heq
     · have hz : n.factorization r=0 := Finsupp.notMem_support_iff.mp hm
       simp [hz]
 · simpa only [hex] using (Nat.ordProj_mul_ordCompl_eq_self n q).symm
#print axioms tau_unique
#print axioms tau_representation
end MultiplierTransfer


open Finset ArithmeticFunction
namespace MultiplierTransfer
theorem geometric_double (q h : ℕ) :
 (∑ i ∈ range (2*h+2), q^i) =
 (1+q^(h+1)) * ∑ i ∈ range (h+1), q^i := by
 rw [show 2*h+2=(h+1)+(h+1) by omega, sum_range_add]
 simp only [pow_add]
 rw [← mul_sum]
 ring

theorem matched_sigma (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 sigma 1 (q^(2*h+1)*A) =
 (1+q^(h+1))*sigma 1 (q^h*A) := by
 rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq]
 rw [show 2*h+1+1=2*h+2 by omega, geometric_double]
 ring

theorem matched_tau (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 sigma 0 (q^(2*h+1)*A) = 2*sigma 0 (q^h*A) := by
 rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   sigma_zero_apply_prime_pow hq, sigma_zero_apply_prime_pow hq]
 ring

theorem matched_number (q h A : ℕ) :
 (q^h*A)*q^(h+1)=q^(2*h+1)*A := by
 rw [mul_right_comm, ← pow_add, show h+(h+1)=2*h+1 by omega]

#print axioms geometric_double
#print axioms matched_sigma
#print axioms matched_tau
#print axioms matched_number
def HarmonicDiv (n : ℕ) : Prop := sigma 1 n ∣ n * sigma 0 n

theorem matched_harmonic_iff (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 HarmonicDiv (q^(2*h+1)*A) ↔
 (1+q^(h+1))*sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*sigma 0 (q^h*A)) := by
 unfold HarmonicDiv
 rw [matched_sigma q h A hq hc, matched_tau q h A hq hc]
 have hn := matched_number q h A
 rw [← hn]
 congr 1 <;> ring

#print axioms matched_harmonic_iff
theorem normalized_formal_iff (A B G x d S T : ℕ)
 (hG : 0<G) (hS : S=G*B) (hT : T=G*A)
 (hd : 1+x=2*d) (hAB : A.Coprime B) (hdx : d.Coprime x) :
 (1+x)*S ∣ 2*x*T ↔ d ∣ A ∧ B ∣ x := by
 rw [hS, hT, hd]
 have he : 2*d*(G*B) = (2*G)*(d*B) := by ring
 have hf : 2*x*(G*A) = (2*G)*(x*A) := by ring
 rw [he, hf, Nat.mul_dvd_mul_iff_left (Nat.mul_pos (by decide) hG)]
 constructor
 · intro h
   have ha : d ∣ x*A := dvd_trans (dvd_mul_right d B) h
   have hb : B ∣ x*A := dvd_trans (dvd_mul_left B d) h
   exact ⟨hdx.dvd_mul_right.mp (by simpa [Nat.mul_comm] using ha), hAB.symm.dvd_mul_right.mp hb⟩
 · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
   use b*a
   ring
#print axioms normalized_formal_iff
end MultiplierTransfer
namespace MultiplierTransfer
theorem matched_coverage (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃ q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 n=q^(2*h+1)*A ∧
 (HarmonicDiv n ↔ (1+q^(h+1))*ArithmeticFunction.sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*ArithmeticFunction.sigma 0 (q^h*A))) := by
 obtain ⟨q,h,A,hp,hh,hA,hc,he⟩ := tau_representation n hn ht
 refine ⟨q,h,A,hp,hh,hA,hc,he,?_⟩
 rw [he]
 exact matched_harmonic_iff q h A hp hc
#print axioms matched_coverage
end MultiplierTransfer

namespace MultiplierTransfer
noncomputable def H (n : ℕ) : ℚ := (n*ArithmeticFunction.sigma 0 n : ℕ) / (ArithmeticFunction.sigma 1 n : ℚ)

theorem harmonic_rational_bridge (n : ℕ) (hn : n≠0) :
 (∃ z : ℤ, H n = z) ↔ HarmonicDiv n := by
 have hs := (ArithmeticFunction.sigma_pos 1 n hn).ne'
 have hd := Rat.den_div_natCast_eq_one_iff (n*ArithmeticFunction.sigma 0 n) (ArithmeticFunction.sigma 1 n) hs
 change (∃ z : ℤ, H n = z) ↔ _
 change (H n).den=1 ↔ HarmonicDiv n at hd
 constructor
 · rintro ⟨z,hz⟩
   apply hd.mp
   simp [hz]
 · intro h
   exact ⟨(H n).num, (Rat.den_eq_one_iff _).mp (hd.mpr h) |>.symm⟩

theorem perfect_sigma_iff (n : ℕ) (hn : 0<n) :
 Nat.Perfect n ↔ ArithmeticFunction.sigma 1 n=2*n := by
 rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn]
 simp only [ArithmeticFunction.sigma_one_apply]

#print axioms harmonic_rational_bridge
#print axioms perfect_sigma_iff
end MultiplierTransfer

namespace MultiplierTransfer
theorem rational_matched_existence (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 (∃ z : ℤ, H n=z) ↔
 ∃ q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 n=q^(2*h+1)*A ∧
 (1+q^(h+1))*ArithmeticFunction.sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*ArithmeticFunction.sigma 0 (q^h*A)) := by
 rw [harmonic_rational_bridge n hn]
 constructor
 · intro hh
   obtain ⟨q,h,A,hp,he,hA,hc,hnq,hiff⟩ := matched_coverage n hn ht
   exact ⟨q,h,A,hp,he,hA,hc,hnq,hiff.mp hh⟩
 · rintro ⟨q,h,A,hp,he,hA,hc,hnq,hdiv⟩
   rw [hnq]
   exact (matched_harmonic_iff q h A hp hc).mpr hdiv
#print axioms rational_matched_existence
end MultiplierTransfer
