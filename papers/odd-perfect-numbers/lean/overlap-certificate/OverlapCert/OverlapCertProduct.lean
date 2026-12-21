import OverlapCertCanonical
open scoped BigOperators
namespace OverlapCert
theorem sigma_product_support {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) :
    ArithmeticFunction.sigma 1 m =
      ∏ p ∈ S,ArithmeticFunction.sigma 1 (p^m.factorization p) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hm]
  apply Finset.prod_subset hS
  intro p _ hp
  have hz : m.factorization p=0 :=
    Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hz]

theorem global_admissible {c : Cert} (hk : CanonicalOK c) {m : ℕ} (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ support c) (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m)
    {p : ℕ} (hp : p ∈ support c) :
    admissible p (m.factorization p)=true := by
  have hs := hk.2.1 p hp
  have hdvd : ArithmeticFunction.sigma 1 (p^m.factorization p) ∣
      ArithmeticFunction.sigma 1 m := by
    rw [sigma_product_support hm (support c) hS]
    exact Finset.dvd_prod_of_mem (fun q => ArithmeticFunction.sigma 1 (q^m.factorization q)) hp
  have hnot : ¬4 ∣ DenCert.sigmaPower p (m.factorization p) := by
    rw [DenCert.sigmaPower_eq_sigma_prime_pow hs.1]
    exact fun h => hfour (dvd_trans h hdvd)
  have hh := DenCert.admissible_of_not_four_dvd p (m.factorization p)
    (Nat.odd_iff.mp hs.2.1) hnot
  simpa only [admissible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using hh

theorem sigma_even_of_odd_exponent {c : Cert} (hk : CanonicalOK c)
    {p a : ℕ} (hp : p ∈ support c) (ha : a%2 ≠ 0) :
    2 ∣ ArithmeticFunction.sigma 1 (p^a) := by
  have hs := hk.2.1 p hp
  rw [←DenCert.sigmaPower_eq_sigma_prime_pow hs.1]
  have h := DenCert.sigma_mod_four p a (Nat.odd_iff.mp hs.2.1)
  rw [Nat.dvd_iff_mod_eq_zero]
  split_ifs at h <;> omega

theorem at_most_one_odd_exponent {c : Cert} (hk : CanonicalOK c)
    {m : ℕ} (hm : m ≠ 0) (hS : m.primeFactors ⊆ support c)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m)
    {p q : ℕ} (hp : p ∈ support c) (hq : q ∈ support c)
    (hap : m.factorization p%2 ≠ 0) (haq : m.factorization q%2 ≠ 0) : p=q := by
  have hn : ¬4 ∣ ∏ p ∈ support c,ArithmeticFunction.sigma 1 (p^m.factorization p) := by
    rw [←sigma_product_support hm (support c) hS]
    exact hfour
  exact DenCert.at_most_one_even_factor (support c)
    (fun p => ArithmeticFunction.sigma 1 (p^m.factorization p)) hn hp hq
    (sigma_even_of_odd_exponent hk hp hap) (sigma_even_of_odd_exponent hk hq haq)

theorem localFactor_nonneg {c : Cert} (hk : CanonicalOK c)
    {p : ℕ} (hp : p ∈ support c) (a : ℕ) : 0 ≤ localFactor c p a := by
  have hw (q : ℕ) (hq : q ∈ support c) : 0 ≤ W c q := by
    linarith [(hk.2.1 q hq).2.2.1]
  have hz (q : ℕ) (hq : q ∈ support c) : 0 ≤ zProd (support c) (Zpair c) q := by
    exact Finset.prod_nonneg (fun r hr => by linarith [(hk.2.1 q hq).2.2.2.2.2.2.2 r hr])
  have hzp (q r : ℕ) (hq : q ∈ support c) (hr : r ∈ support c) :
      0 ≤ Zpair c q r := by linarith [(hk.2.1 q hq).2.2.2.2.2.2.2 r hr]
  unfold localFactor
  apply div_nonneg
  · apply mul_nonneg
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (pow_nonneg (hz p hp) _)
    · apply Finset.prod_nonneg
      intro q hq
      exact div_nonneg
        (mul_nonneg (pow_nonneg (hw q hq) _) (pow_nonneg (hz q hq) _))
        (pow_nonneg (hzp q p hq hp) _)
  · exact mul_nonneg (pow_nonneg (hw p hp) _)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) _)) _)

theorem actual_product_bound {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hB : c.B=4 ∨ c.B=5)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {m : ℕ} (hm : m ≠ 0) (hS : m.primeFactors ⊆ support c)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) :
    (∏ p ∈ support c,localFactor c p (m.factorization p)) ≤ aggregate c := by
  let T := fun p => localFactor c p (m.factorization p)
  have hE : ∀ p ∈ support c,0 ≤ E c p := by
    intro p hp
    linarith [(hk.2.1 p hp).2.2.2.1]
  have hT : ∀ p ∈ support c,0 ≤ T p := fun p hp => localFactor_nonneg hk hp _
  have hlocal : ∀ p ∈ support c,
      T p ≤ if m.factorization p%2=0 then E c p else O c p :=
    fun p hp => local_bound hc hk hf hB hrows hp _ (global_admissible hk hm hS hfour hp)
  change (∏ p ∈ support c,T p) ≤ (∏ p ∈ support c,E c p)*multiplier c
  by_cases hex : ∃ j ∈ support c,m.factorization j%2 ≠ 0
  · obtain ⟨j,hj,hodd⟩ := hex
    apply DenCert.product_one_exception (support c) (E c) T j (multiplier c) hE hT hk.2.2.1
    intro p hp
    by_cases heq : p=j
    · subst p
      simp only [ite_true]
      have ht : T j ≤ O c j := by simpa only [ite_eq_right hodd] using hlocal j hj
      exact ht.trans (hk.2.2.2.1 j hj)
    · have heven : m.factorization p%2=0 := by
        by_contra hh
        exact heq (at_most_one_odd_exponent hk hm hS hfour hp hj hh hodd)
      simpa only [ite_eq_right heq,ite_eq_left heven,mul_one] using hlocal p hp
  · have heven : ∀ p ∈ support c,m.factorization p%2=0 := by
      intro p hp
      by_contra hh
      exact hex ⟨p,hp,hh⟩
    calc
      _ ≤ ∏ p ∈ support c,E c p :=
        Finset.prod_le_prod₀ hT (fun p hp => by simpa only [ite_eq_left (heven p hp)] using hlocal p hp)
      _ ≤ _ := le_mul_of_one_le_right (Finset.prod_nonneg hE) hk.2.2.1

#print axioms actual_product_bound
end OverlapCert
