import DenCertGlobal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
open scoped BigOperators
namespace DenCert

def localActual (S : Finset ℕ) (w : ℕ → ℚ) (p a : ℕ) : ℚ :=
  (p:ℚ)^(a-1) *
    (∏ q ∈ S, w q ^ (ArithmeticFunction.sigma 1 (p^a)).factorization q) / w p^a

theorem sigma_factorization_sum {m : ℕ} (hm : m ≠ 0) (q : ℕ) :
    (ArithmeticFunction.sigma 1 m).factorization q =
      ∑ p ∈ m.primeFactors,
        (ArithmeticFunction.sigma 1 (p^m.factorization p)).factorization q := by
  have hsig : ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p^m.factorization p) := by
    exact ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hm
  rw [hsig, Nat.factorization_prod_apply]
  intro p hp
  apply (ArithmeticFunction.sigma_pos _ _ _).ne'
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem actual_product_eq_diagonal {m : ℕ} (hm : m ≠ 0) (w : ℕ → ℚ) :
    (∏ p ∈ m.primeFactors, localActual m.primeFactors w p (m.factorization p)) =
      diagonal m (ArithmeticFunction.sigma 1 m) w := by
  simp only [localActual, diagonal, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  congr 2
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro q _
  rw [Finset.prod_pow_eq_pow_sum, sigma_factorization_sum hm]

theorem localActual_zero (S : Finset ℕ) (w : ℕ → ℚ) (p : ℕ) :
    localActual S w p 0 = 1 := by
  simp [localActual]

theorem localActual_nonneg (S : Finset ℕ) (w : ℕ → ℚ) (p a : ℕ)
    (hw : ∀ q ∈ S, 0 ≤ w q) (hwp : 0 ≤ w p) :
    0 ≤ localActual S w p a := by
  apply div_nonneg
  · apply mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _)
    exact Finset.prod_nonneg (fun q hq => pow_nonneg (hw q hq) _)
  · exact pow_nonneg hwp _

theorem localActual_mono (S T : Finset ℕ) (hST : S ⊆ T)
    (w : ℕ → ℚ) (p a : ℕ) (hw : ∀ q ∈ T, 1 ≤ w q) (hwp : 0 ≤ w p) :
    localActual S w p a ≤ localActual T w p a := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg hwp _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg p) _)
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hST
  · intro q hq
    exact pow_nonneg (by linarith [hw q (hST hq)]) _
  · intro q hq _
    exact one_le_pow₀ (hw q hq)

theorem actual_product_support {m : ℕ} (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) (w : ℕ → ℚ) :
    (∏ p ∈ m.primeFactors, localActual S w p (m.factorization p)) =
      ∏ p ∈ S, localActual S w p (m.factorization p) := by
  apply Finset.prod_subset hS
  intro p _ hp
  have hz : m.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa using hp)
  rw [hz, localActual_zero]

theorem global_actual_bound {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) (w : ℕ → ℚ)
    (hw : ∀ q ∈ S, 1 ≤ w q)
    (hwp : ∀ p ∈ m.primeFactors, w p ≤ (p:ℚ)^3) :
    (m:ℚ) ≤ (m.primeFactors.prod id : ℕ) *
      (denom m (ArithmeticFunction.sigma 1 m) : ℚ)^3 *
      ∏ p ∈ S, localActual S w p (m.factorization p) := by
  have hs : ArithmeticFunction.sigma 1 m ≠ 0 :=
    (ArithmeticFunction.sigma_pos _ _ hm).ne'
  have hd := global_diagonal_bound hm hs w (fun p hp => hw p (hS hp)) hwp
  have he := actual_product_eq_diagonal hm w
  rw [← he] at hd
  apply hd.trans
  apply mul_le_mul_of_nonneg_left
  · rw [← actual_product_support S hS w]
    apply Finset.prod_le_prod₀
    · intro p hp
      exact localActual_nonneg _ _ _ _
        (fun q hq => by linarith [hw q (hS hq)]) (by linarith [hw p (hS hp)])
    · intro p hp
      exact localActual_mono _ _ hS _ _ _ hw (by linarith [hw p (hS hp)])
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem restricted_from_actual_product {m : ℕ} (hm : m ≠ 0)
    (S : Finset ℕ) (hS : m.primeFactors ⊆ S) (w : ℕ → ℚ)
    (hw : ∀ q ∈ S, 1 ≤ w q)
    (hwp : ∀ p ∈ m.primeFactors, w p ≤ (p:ℚ)^3)
    (hprod : (∏ p ∈ S, localActual S w p (m.factorization p)) ≤ 10^16) :
    m ≤ 10^16 * m.primeFactors.prod id *
      (m / Nat.gcd m (ArithmeticFunction.sigma 1 m))^3 := by
  have h := global_actual_bound hm S hS w hw hwp
  have hn : (m:ℚ) ≤
      (m.primeFactors.prod id : ℕ) * (denom m (ArithmeticFunction.sigma 1 m) : ℚ)^3 * 10^16 :=
    h.trans (mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)))
  have hn' : (m:ℚ) ≤
      10^16 * (m.primeFactors.prod id : ℕ) * (denom m (ArithmeticFunction.sigma 1 m) : ℚ)^3 := by
    nlinarith only [hn]
  exact_mod_cast hn'

#print axioms global_actual_bound
#print axioms restricted_from_actual_product
end DenCert

