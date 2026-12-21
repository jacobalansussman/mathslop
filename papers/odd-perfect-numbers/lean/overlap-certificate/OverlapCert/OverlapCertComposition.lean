import OverlapCertProduct
import OverlapCertSplit
open scoped BigOperators
namespace OverlapCert
def I (m : ℕ) : ℚ := (ArithmeticFunction.sigma 1 m:ℚ)/(m:ℚ)
def R (m : ℕ) : ℕ := m.primeFactors.prod id
def D (m : ℕ) : ℕ := denom m (ArithmeticFunction.sigma 1 m)

theorem prime_product_support {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) :
    m=∏ p ∈ S,p^m.factorization p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  apply Finset.prod_subset hS
  intro p _ hp
  have hz : m.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hz]

theorem sigma_factorization_support {c : Cert} (hk : CanonicalOK c)
    {m : ℕ} (hm : m ≠ 0) (hS : m.primeFactors ⊆ support c) (q : ℕ) :
    (ArithmeticFunction.sigma 1 m).factorization q =
      ∑ p ∈ support c,(ArithmeticFunction.sigma 1 (p^m.factorization p)).factorization q := by
  rw [sigma_product_support hm (support c) hS,Nat.factorization_prod_apply]
  intro p hp
  exact (ArithmeticFunction.sigma_pos _ _ (pow_ne_zero _ (hk.2.1 p hp).1.ne_zero)).ne'

theorem denominator_product_support {m : ℕ} (hm : m ≠ 0)
    (S : Finset ℕ) (hS : m.primeFactors ⊆ S) :
    D m=∏ p ∈ S,p^(m.factorization p-(ArithmeticFunction.sigma 1 m).factorization p) := by
  change DenCert.denom m (ArithmeticFunction.sigma 1 m) = _
  rw [DenCert.denom_product (s:=ArithmeticFunction.sigma 1 m) hm (ArithmeticFunction.sigma_pos 1 m hm).ne']
  apply Finset.prod_subset hS
  intro p _ hp
  have hz : m.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hz]

theorem abundancy_product_support {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) :
    (∏ p ∈ S,(ArithmeticFunction.sigma 1 (p^m.factorization p):ℚ)/(p:ℚ)^m.factorization p)=I m := by
  have hs : (ArithmeticFunction.sigma 1 m:ℚ)=
      ∏ p ∈ S,(ArithmeticFunction.sigma 1 (p^m.factorization p):ℚ) := by
    exact_mod_cast sigma_product_support hm S hS
  have hn : (m:ℚ)=∏ p ∈ S,(p:ℚ)^m.factorization p := by
    exact_mod_cast prime_product_support hm S hS
  rw [Finset.prod_div_distrib,←hs,←hn]
  rfl

theorem localCore_eq_localFactor {c : Cert} (hk : CanonicalOK c)
    (m : ℕ) {p : ℕ} (hp : p ∈ support c) :
    localCore (support c) m.factorization
      (fun q r => (ArithmeticFunction.sigma 1 (r^m.factorization r)).factorization q)
      (W c) (Zpair c) p =
    localFactor c p (m.factorization p) *
      ((ArithmeticFunction.sigma 1 (p^m.factorization p):ℚ)/(p:ℚ)^m.factorization p)^c.h := by
  have hwp : W c p ≠ 0 := by have hh := (hk.2.1 p hp).2.2.1; linarith
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (hk.2.1 p hp).1.ne_zero
  have hs0 : (ArithmeticFunction.sigma 1 (p^m.factorization p):ℚ) ≠ 0 := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (hk.2.1 p hp).1.ne_zero)).ne'
  unfold localCore localFactor
  field_simp

theorem core_product_actual {c : Cert} (hk : CanonicalOK c)
    {m : ℕ} (hm : m ≠ 0) (hS : m.primeFactors ⊆ support c) :
    (∏ p ∈ support c,localCore (support c) m.factorization
      (fun q r => (ArithmeticFunction.sigma 1 (r^m.factorization r)).factorization q) (W c) (Zpair c) p) =
    (∏ p ∈ support c,localFactor c p (m.factorization p))*(I m)^c.h := by
  calc
    _ = ∏ p ∈ support c,localFactor c p (m.factorization p) *
      ((ArithmeticFunction.sigma 1 (p^m.factorization p):ℚ)/(p:ℚ)^m.factorization p)^c.h :=
      Finset.prod_congr rfl (fun p hp => localCore_eq_localFactor hk m hp)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow,abundancy_product_support hm (support c) hS]

theorem radical_pos (m : ℕ) : 0 < R m := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

theorem repetition_support {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) :
    (m:ℚ)/(R m:ℚ)=∏ p ∈ S,(p:ℚ)^(m.factorization p-1) := by
  have he : (m:ℚ)=(R m:ℚ)*(∏ p ∈ S,(p:ℚ)^(m.factorization p-1)) := by
    have hh := DenCert.radical_repetition hm
    have hp : (∏ p ∈ m.primeFactors,p^(m.factorization p-1)) =
        ∏ p ∈ S,p^(m.factorization p-1) := by
      apply Finset.prod_subset hS
      intro p _ hp
      have hz : m.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
      simp [hz]
    rw [hp] at hh
    exact_mod_cast hh
  apply (div_eq_iff (by exact_mod_cast (radical_pos m).ne')).2
  simpa [mul_comm] using he

/-- The complete small-prime estimate, assuming the finite certificate predicates. -/
theorem small_prime_estimate {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hB : c.B=4 ∨ c.B=5)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {m : ℕ} (hm : m ≠ 0) (hS : m.primeFactors ⊆ support c)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) :
    ((m:ℚ)/(R m:ℚ))^2 ≤ aggregate c*(I m)^c.h*(D m:ℚ)^c.B := by
  have hg := global_charging (support c) m.factorization
    (fun q r => (ArithmeticFunction.sigma 1 (r^m.factorization r)).factorization q)
    (W c) (Zpair c) c.B
    (fun q hq => (hk.2.1 q hq).2.2.1)
    (fun q hq r hr => (hk.2.1 q hq).2.2.2.2.2.2.2 r hr)
    (fun q hq => (hk.2.1 q hq).2.2.2.2.2.1)
    (fun q hq => (hk.2.1 q hq).2.2.2.2.2.2.1)
  simp_rw [←sigma_factorization_support hk hm hS] at hg
  have hd : (D m:ℚ)=∏ p ∈ support c,
      (p:ℚ)^(m.factorization p-(ArithmeticFunction.sigma 1 m).factorization p) := by
    exact_mod_cast denominator_product_support hm (support c) hS
  rw [←hd,core_product_actual hk hm hS] at hg
  have hN : ((m:ℚ)/(R m:ℚ))^2 =
      ∏ p ∈ support c,(p:ℚ)^(2*(m.factorization p-1)) := by
    rw [repetition_support hm (support c) hS,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [←pow_mul,Nat.mul_comm (m.factorization p-1)]
  rw [←hN] at hg
  have hb := actual_product_bound hc hk hf hB hrows hm hS hfour
  calc
    _ ≤ (D m:ℚ)^c.B*((∏ p ∈ support c,localFactor c p (m.factorization p))*(I m)^c.h) := hg
    _ ≤ (D m:ℚ)^c.B*(aggregate c*(I m)^c.h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right hb
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    _ = _ := by ring

#print axioms small_prime_estimate
end OverlapCert
