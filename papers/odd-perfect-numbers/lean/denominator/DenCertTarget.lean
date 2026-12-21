import DenCertCombined
import DenCertBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
open scoped ArithmeticFunction
namespace DenCert

/-- Exact target requested for page 3. This file defines it; it does not prove it. -/
def RestrictedClaim : Prop :=
  ∀ m : ℕ, 0 < m → Odd m →
    (∀ p ∈ m.primeFactors, p ≤ 1000) →
    ¬4 ∣ ArithmeticFunction.sigma 1 m →
    m ≤ 10^16 * (m.primeFactors.prod id) *
      (m / Nat.gcd m (ArithmeticFunction.sigma 1 m))^3

/-- Proof of the generic finite/tail split; its local estimates are explicit
hypotheses and are not supplied for the actual divisor-sum factors here. -/
theorem finite_and_tail (T : ℕ → ℚ) (A : ℕ) (E : ℚ)
    (hE : 1 ≤ E) (hfinite : ∀ a, a < A → T a ≤ E)
    (htail : ∀ a, A ≤ a → T a ≤ 1) : ∀ a, T a ≤ E := by
  intro a
  by_cases h : a < A
  · exact hfinite a h
  · exact (htail a (by omega)).trans hE

#print axioms finite_and_tail
end DenCert

