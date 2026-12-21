import DenCertLocalAll
import DenCertPrimes
import DenCertTarget
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
namespace DenCert

theorem sigma_product_support {m : ℕ} (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ support) :
    ArithmeticFunction.sigma 1 m =
      ∏ p ∈ support, ArithmeticFunction.sigma 1 (p^m.factorization p) := by
  have hsig : ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p^m.factorization p) :=
    ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hm
  rw [hsig]
  apply Finset.prod_subset hS
  intro p _ hp
  have hz : m.factorization p=0 :=
    Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hz]


theorem global_admissible {m : ℕ} (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ support) (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m)
    {p : ℕ} (hp : p ∈ support) :
    admissible p (m.factorization p) = true := by
  have hs := support_properties hp
  have hdvd : ArithmeticFunction.sigma 1 (p^m.factorization p) ∣
      ArithmeticFunction.sigma 1 m := by
    rw [sigma_product_support hm hS]
    exact Finset.dvd_prod_of_mem (s:=support) (a:=p) (fun q => ArithmeticFunction.sigma 1 (q^m.factorization q)) hp
  have hnot : ¬4 ∣ sigmaPower p (m.factorization p) := by
    rw [sigmaPower_eq_sigma_prime_pow hs.1]
    exact fun h => hfour (dvd_trans h hdvd)
  have h := admissible_of_not_four_dvd p (m.factorization p)
    (Nat.odd_iff.mp hs.2.1) hnot
  simpa only [admissible, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h


theorem sigma_even_of_odd_exponent {p a : ℕ} (hp : p ∈ support)
    (ha : a%2 ≠ 0) : 2 ∣ ArithmeticFunction.sigma 1 (p^a) := by
  have hs := support_properties hp
  rw [←sigmaPower_eq_sigma_prime_pow hs.1]
  have h := sigma_mod_four p a (Nat.odd_iff.mp hs.2.1)
  rw [Nat.dvd_iff_mod_eq_zero]
  clear hp hs
  split_ifs at h <;> omega


theorem at_most_one_odd_exponent {m : ℕ} (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ support) (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m)
    {p q : ℕ} (hp : p ∈ support) (hq : q ∈ support)
    (hap : m.factorization p %2 ≠0) (haq : m.factorization q %2 ≠0) : p=q := by
  have hn : ¬4 ∣ ∏ p ∈ support, ArithmeticFunction.sigma 1 (p^m.factorization p) := by
    rw [←sigma_product_support hm hS]
    exact hfour
  exact at_most_one_even_factor support
    (fun p => ArithmeticFunction.sigma 1 (p^m.factorization p)) hn hp hq
    (sigma_even_of_odd_exponent hp hap) (sigma_even_of_odd_exponent hq haq)


theorem local_bound_support {p : ℕ} (hp : p ∈ support) (a : ℕ)
    (ha : admissible p a = true) :
    localActual support weight p a ≤ if a%2=0 then evenMax p else oddMax p := by
  obtain ⟨r,hr,rfl⟩ := support_exists hp
  exact local_all_exponents hr a ha


theorem actual_product_bound {m : ℕ} (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ support) (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) :
    (∏ p ∈ support, localActual support weight p (m.factorization p)) ≤ 10^16 := by
  let T := fun p => localActual support weight p (m.factorization p)
  have hE : ∀ p ∈ support, 0 ≤ evenMax p := by
    intro p hp
    exact le_trans (by norm_num) (support_properties hp).2.2.2.2.1
  have hT : ∀ p ∈ support, 0 ≤ T p := by
    intro p hp
    exact localActual_nonneg support weight p _
      (fun q hq => le_trans (by norm_num) (weight_ge_one hq))
      (le_trans (by norm_num) (weight_ge_one hp))
  have hlocal : ∀ p ∈ support,
      T p ≤ if m.factorization p%2=0 then evenMax p else oddMax p :=
    fun p hp => local_bound_support hp _ (global_admissible hm hS hfour hp)
  have hprod : (∏ p ∈ support, T p) ≤
      (∏ p ∈ support, evenMax p)*multiplier := by
    by_cases hex : ∃ j ∈ support, m.factorization j%2 ≠ 0
    · obtain ⟨j,hj,hodd⟩ := hex
      apply product_one_exception support evenMax T j multiplier hE hT semantic_product_bound.1
      intro p hp
      by_cases heq : p=j
      · subst p
        simp only [ite_true]
        have ht : T j ≤ oddMax j := by simpa only [ite_eq_right hodd] using hlocal j hj
        exact ht.trans (semantic_product_bound.2.1 j hj)
      · have heven : m.factorization p%2=0 := by
          by_contra hh
          exact heq (at_most_one_odd_exponent hm hS hfour hp hj hh hodd)
        simpa only [ite_eq_right heq, ite_eq_left heven, mul_one] using hlocal p hp
    · have heven : ∀ p ∈ support, m.factorization p%2=0 := by
        intro p hp
        by_contra hh
        exact hex ⟨p,hp,hh⟩
      calc
        (∏ p ∈ support, T p) ≤ ∏ p ∈ support, evenMax p :=
          Finset.prod_le_prod₀ hT (fun p hp => by simpa only [ite_eq_left (heven p hp)] using hlocal p hp)
        _ ≤ (∏ p ∈ support, evenMax p)*multiplier :=
          le_mul_of_one_le_right (Finset.prod_nonneg hE) semantic_product_bound.1
  exact hprod.trans semantic_product_bound.2.2


theorem restricted_support {m : ℕ} (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ support) (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) :
    m ≤ 10^16 * m.primeFactors.prod id *
      (m/Nat.gcd m (ArithmeticFunction.sigma 1 m))^3 := by
  exact restricted_from_actual_product hm support hS weight
    (fun p hp => weight_ge_one hp)
    (fun p hp => (support_properties (hS hp)).2.2.2.1)
    (actual_product_bound hm hS hfour)


theorem restricted_claim : RestrictedClaim := by
  intro m hm hodd hprime hfour
  apply restricted_support hm.ne' _ hfour
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hle := hprime p hp
  have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hmem : p ∈ (List.range 1001).filter (fun q => decide (q.Prime ∧ q%2=1)) := by
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le hle,hpp,Nat.odd_iff.mp hpo⟩
  rw [←prime_support_verified] at hmem
  exact List.mem_toFinset.mpr hmem


/-- Page 3, with no deficiency hypothesis and no exponent bound. -/
theorem page3_verified (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (hprimes : ∀ p ∈ m.primeFactors, p ≤ 1000)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) :
    m ≤ 10^16 * m.primeFactors.prod id *
      (m / Nat.gcd m (ArithmeticFunction.sigma 1 m))^3 :=
  restricted_claim m hm hodd hprimes hfour

#check page3_verified
#print axioms page3_verified

#print axioms restricted_claim
end DenCert

