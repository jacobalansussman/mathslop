import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace DenCert

/-- A product with at most one exceptional local factor pays the exceptional
multiplier only once. -/
theorem product_one_exception {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (E T : ι → ℚ) (j : ι) (M : ℚ)
    (hE : ∀ i ∈ s, 0 ≤ E i) (hT : ∀ i ∈ s, 0 ≤ T i)
    (hM : 1 ≤ M)
    (hlocal : ∀ i ∈ s, T i ≤ E i * (if i=j then M else 1)) :
    (∏ i ∈ s, T i) ≤ (∏ i ∈ s, E i) * M := by
  calc
    (∏ i ∈ s, T i) ≤ ∏ i ∈ s, E i * (if i=j then M else 1) :=
      Finset.prod_le_prod₀ hT hlocal
    _ = (∏ i ∈ s, E i) * (if j ∈ s then M else 1) := by
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
    _ ≤ (∏ i ∈ s, E i) * M := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg hE)
      split_ifs <;> linarith

#print axioms product_one_exception
end DenCert

