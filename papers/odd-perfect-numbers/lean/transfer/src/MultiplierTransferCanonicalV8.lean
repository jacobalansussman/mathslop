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

open Finset
namespace MultiplierTransfer
theorem odd_pow_mod4 (q e : ℕ) (hq : q%2=1) :
 q^e%4 = if e%2=0 then 1 else q%4 := by
 induction e with
 | zero => simp
 | succ e ih =>
   rw [pow_succ, Nat.mul_mod, ih]
   have hq4 := Nat.mod_lt q (by decide : 0<4)
   have he2 := Nat.mod_lt e (by decide : 0<2)
   interval_cases hQ : q%4 <;> interval_cases hE : e%2 <;> simp_all <;> (try split_ifs at *) <;> omega

theorem odd_geom_mod4 (q e : ℕ) (hq : q%2=1) :
 (∑ i ∈ range (e+1), q^i)%4 =
 if q%4=1 then (e+1)%4 else if e%2=0 then 1 else 0 := by
 induction e with
 | zero => simp
 | succ e ih =>
   rw [sum_range_succ, Nat.add_mod, ih, odd_pow_mod4 q (e+1) hq]
   have hq4 := Nat.mod_lt q (by decide : 0<4)
   have he4 := Nat.mod_lt e (by decide : 0<4)
   interval_cases hQ : q%4 <;> interval_cases hE : e%4 <;> simp_all <;> (try split_ifs at *) <;> omega
#print axioms odd_pow_mod4
#print axioms odd_geom_mod4
end MultiplierTransfer
namespace MultiplierTransfer
theorem odd_primeFactor (n r : ℕ) (ho : n%2=1) (hr : r∈n.primeFactors) : r%2=1 := by
 have hd := Nat.dvd_of_mem_primeFactors hr
 by_contra hh
 have he : 2∣r := by omega
 have hn := dvd_trans he hd
 omega
theorem odd_perfect_euler_exponents (n : ℕ) (hn : 0<n) (ho : n%2=1) (hp : Nat.Perfect n) :
 ∃ q∈n.primeFactors, q%4=1 ∧ n.factorization q%4=1 ∧
 ∀ r∈n.primeFactors, r≠q → n.factorization r%2=0 := by
 have hs := (perfect_sigma_iff n hn).mp hp
 have hmod : ArithmeticFunction.sigma 1 n%4=2 := by omega
 rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne'] at hmod
 simp only [Nat.mul_one] at hmod
 obtain ⟨q,hq,hqg,hr⟩ := product_classification n.primeFactors
   (fun r => ∑ i∈Finset.range (n.factorization r+1), r^i) hmod
 have hqo := odd_primeFactor n q ho hq
 have hg := odd_geom_mod4 q (n.factorization q) hqo
 have hqe : q%4=1 ∧ n.factorization q%4=1 := by
   split_ifs at hg <;> omega
 refine ⟨q,hq,hqe.1,hqe.2,?_⟩
 intro r hrr hne
 have hrmod := hr r hrr hne
 have hrg := odd_geom_mod4 r (n.factorization r) (odd_primeFactor n r ho hrr)
 split_ifs at hrg <;> omega
#print axioms odd_perfect_euler_exponents
end MultiplierTransfer

namespace MultiplierTransfer
theorem product_odd_of_factors {α : Type*} [DecidableEq α] (s : Finset α) (f : α→ℕ)
 (h : ∀r∈s, f r%2=1) : (∏r∈s,f r)%2=1 := by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha, Nat.mul_mod, h a (by simp), ih (by intro r hr; exact h r (by simp [hr]))]
theorem product_two_mod4 {α : Type*} [DecidableEq α] (s : Finset α) (f : α→ℕ)
 (q : α) (hq : q∈s) (hqf : f q%4=2) (hr : ∀r∈s,r≠q→f r%2=1) :
 (∏r∈s,f r)%4=2 := by
 have ho : (∏r∈s.erase q,f r)%2=1 := product_odd_of_factors _ _ (by
   intro r hm
   exact hr r (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1)
 have heq : (∏r∈s.erase q,f r)*f q=∏r∈s,f r := Finset.prod_erase_mul _ _ hq
 rw [←heq, Nat.mul_mod, hqf]
 have hb := Nat.mod_lt (∏r∈s.erase q,f r) (by decide : 0<4)
 interval_cases hh : (∏r∈s.erase q,f r)%4 <;> simp_all <;> omega
theorem odd_perfect_tau (n : ℕ) (hn : 0<n) (ho : n%2=1) (hp : Nat.Perfect n) :
 n.divisors.card%4=2 := by
 obtain ⟨q,hq,hq4,he,hr⟩ := odd_perfect_euler_exponents n hn ho hp
 rw [Nat.card_divisors hn.ne']
 apply product_two_mod4 _ _ q hq
 · omega
 · intro r hm hne
   have := hr r hm hne
   omega
theorem odd_perfect_harmonic (n : ℕ) (hn : 0<n) (ho : n%2=1) (hp : Nat.Perfect n) :
 ∃z : ℤ, H n=z := by
 apply (harmonic_rational_bridge n hn.ne').mpr
 have ht := odd_perfect_tau n hn ho hp
 have he : n.divisors.card=2*(n.divisors.card/2) := by omega
 unfold HarmonicDiv
 rw [(perfect_sigma_iff n hn).mp hp, ArithmeticFunction.sigma_zero_apply, he]
 use n.divisors.card/2
 ring
theorem weakened_ore_no_odd_perfect
 (weak : ∀n : ℕ, 0<n → n%2=1 → n.divisors.card%4=2 → ¬∃z : ℤ,H n=z) :
 ∀n : ℕ, 0<n → n%2=1 → ¬Nat.Perfect n := by
 intro n hn ho hp
 exact weak n hn ho (odd_perfect_tau n hn ho hp) (odd_perfect_harmonic n hn ho hp)
#print axioms odd_perfect_tau
#print axioms odd_perfect_harmonic
#print axioms weakened_ore_no_odd_perfect
end MultiplierTransfer

namespace MultiplierTransfer
theorem square_tau_odd (A : ℕ) (hA : A≠0) (hs : IsSquare A) :
 A.divisors.card%2=1 := by
 rw [Nat.card_divisors hA]
 apply product_odd_of_factors
 intro r hr
 have he := Nat.isSquare_iff_even_factorization.mp hs r (Nat.prime_of_mem_primeFactors hr)
 rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at he
 omega
theorem matched_tau_mod4 (q h A : ℕ) (hq : q.Prime) (hh : Even h)
 (hA : A≠0) (hs : IsSquare A) (hc : q.Coprime A) :
 (q^(2*h+1)*A).divisors.card%4=2 := by
 rw [←ArithmeticFunction.sigma_zero_apply,
 ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
 ArithmeticFunction.sigma_zero_apply_prime_pow hq, ArithmeticFunction.sigma_zero_apply]
 have ht := square_tau_odd A hA hs
 obtain ⟨k,hk⟩ := hh
 have he : A.divisors.card=2*(A.divisors.card/2)+1 := by omega
 rw [hk,he]
 have hr : (2*(k+k)+1+1)*(2*(A.divisors.card/2)+1)=
 4*((k+k)*(A.divisors.card/2)+k+A.divisors.card/2)+2 := by ring
 rw [hr]
 omega
theorem global_matched_existence :
 (∃n : ℕ, 0<n ∧ n%2=1 ∧ n.divisors.card%4=2 ∧ ∃z : ℤ,H n=z) ↔
 ∃q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 0<q^(2*h+1)*A ∧ (q^(2*h+1)*A)%2=1 ∧
 (1+q^(h+1))*ArithmeticFunction.sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*ArithmeticFunction.sigma 0 (q^h*A)) := by
 constructor
 · rintro ⟨n,hn,ho,ht,hH⟩
   obtain ⟨q,h,A,hq,hh,hA,hc,he,hd⟩ := (rational_matched_existence n hn.ne' ht).mp hH
   exact ⟨q,h,A,hq,hh,hA,hc,he ▸ hn,he ▸ ho,hd⟩
 · rintro ⟨q,h,A,hq,hh,hA,hc,hn,ho,hd⟩
   have hAz : A≠0 := by intro hz; simp [hz] at hn
   refine ⟨q^(2*h+1)*A,hn,ho,matched_tau_mod4 q h A hq hh hAz hA hc,?_⟩
   apply (harmonic_rational_bridge _ hn.ne').mpr
   exact (matched_harmonic_iff q h A hq hc).mpr hd
#print axioms matched_tau_mod4
#print axioms global_matched_existence
end MultiplierTransfer

namespace MultiplierTransfer
theorem direct_matched_harmonic (m q : ℕ) (hm : m≠0) (hq : q.Prime) :
 HarmonicDiv (m*q^(m.factorization q+1)) ↔
 (1+q^(m.factorization q+1))*ArithmeticFunction.sigma 1 m ∣
 2*q^(m.factorization q+1)*(m*ArithmeticFunction.sigma 0 m) := by
 have he := Nat.ordProj_mul_ordCompl_eq_self m q
 have hn := matched_number q (m.factorization q) (ordCompl[q] m)
 rw [he] at hn
 have hi := matched_harmonic_iff q (m.factorization q) (ordCompl[q] m) hq (Nat.coprime_ordCompl hq hm)
 rw [←hn,he] at hi
 exact hi
theorem half_successor_coprime (x d : ℕ) (hd : 1+x=2*d) : d.Coprime x := by
 have h1 : Nat.gcd d x ∣ 1+x := by
   rw [hd]
   exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left d x) 2
 have hg : Nat.gcd d x ∣ 1 := by simpa using Nat.dvd_sub h1 (Nat.gcd_dvd_right d x)
 exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hg)
theorem canonical_formal_iff (S T x d : ℕ) (hS : 0<S) (hd : 1+x=2*d) :
 (1+x)*S ∣ 2*x*T ↔
 d ∣ T / Nat.gcd T S ∧ S / Nat.gcd T S ∣ x := by
 have hg := Nat.gcd_pos_of_pos_right T hS
 apply normalized_formal_iff _ _ (Nat.gcd T S) _ _ _ _ hg
 · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right T S)).symm
 · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left T S)).symm
 · exact hd
 · exact Nat.coprime_div_gcd_div_gcd hg
 · exact half_successor_coprime x d hd
theorem canonical_matched_criterion (m q x d : ℕ) (hm : m≠0) (hq : q.Prime)
 (hx : x=q^(m.factorization q+1)) (hd : 1+x=2*d) :
 (∃z : ℤ, H (m*x)=z) ↔
 d ∣ (m*ArithmeticFunction.sigma 0 m)/Nat.gcd (m*ArithmeticFunction.sigma 0 m) (ArithmeticFunction.sigma 1 m) ∧
 ArithmeticFunction.sigma 1 m/Nat.gcd (m*ArithmeticFunction.sigma 0 m) (ArithmeticFunction.sigma 1 m) ∣ x := by
 have hx0 : x≠0 := by rw [hx]; exact pow_ne_zero _ hq.ne_zero
 rw [harmonic_rational_bridge _ (mul_ne_zero hm hx0)]
 have hi := direct_matched_harmonic m q hm hq
 rw [←hx] at hi
 rw [hi]
 exact canonical_formal_iff _ _ _ _ (ArithmeticFunction.sigma_pos 1 m hm) hd
#print axioms direct_matched_harmonic
#print axioms canonical_formal_iff
#print axioms canonical_matched_criterion
end MultiplierTransfer

namespace MultiplierTransfer
theorem no_unit_square_matched (q d : ℕ) (hq : q.Prime) (hd : 1+q=2*d) :
 ¬∃z : ℤ,H (1*q)=z := by
 intro hh
 have hi := canonical_matched_criterion 1 q q d (by decide) hq (by simp) hd
 have hd1 : d∣1 := by simpa using (hi.mp hh).1
 have he := Nat.eq_one_of_dvd_one hd1
 have hq2 := hq.two_le
 omega

/-- Integer-power form of the precise fixed ABC input, exponent 1001/1000.
No proof of this hypothesis is asserted. -/
def ABC1001 : Prop :=
 ∃ C : ℕ, 0<C ∧ ∀ a b c : ℕ, 0<a → 0<b → a+b=c → a.Coprime b →
 c^1000 ≤ C*(∏p∈(a*b*c).primeFactors,p)^1001

/-- Remaining target, not a theorem. The balance and coprimality specify U/D
as the reduced fraction (x+1)*sigma(m)/(x*m). -/
def PrimeMultiplierTransferTarget : Prop :=
 ∃ C : ℕ, 0<C ∧ ∀ m x U D P : ℕ,
 0<m → m%2=1 → IsSquare m → x.Prime → x%2=1 →
 0<U → 0<D → U.Coprime D →
 U*(x*m)=D*((x+1)*ArithmeticFunction.sigma 1 m) →
 P.Prime → P∣m*x → U<P →
 P^16 ≤ C*((m*x)*U^2)^5
#print axioms no_unit_square_matched
end MultiplierTransfer
