import AllScales
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped BigOperators
open ArithmeticFunction

namespace OPN

/-- An odd prime r can occur in at most v_r(N) distinct local divisor sums.
The support of N is explicit, so a source is counted at most once. -/
theorem divisor_sum_support_budget {N r : ℕ}
    (hN : N ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2)
    (hperfect : ArithmeticFunction.sigma 1 N = 2 * N) :
    (N.primeFactors.filter (fun p =>
      r ∣ ∑ k ∈ Finset.range (N.factorization p + 1), p ^ k)).card ≤
      N.factorization r := by
  let f (p : ℕ) := ∑ k ∈ Finset.range (N.factorization p + 1), p ^ k
  let s := N.primeFactors.filter (fun p => r ∣ f p)
  have h1 : r ^ s.card ∣ ∏ p ∈ s, f p := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have h2 : (∏ p ∈ s, f p) ∣ ∏ p ∈ N.primeFactors, f p :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h3 : (∏ p ∈ N.primeFactors, f p) = 2 * N := by
    rw [← hperfect, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hN]
    simp [f]
  have h4 := dvd_trans h1 (h3 ▸ h2)
  have h5 := (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hN)).mp h4
  have hzero : (2 : ℕ).factorization r = 0 := by
    simp [Nat.prime_two.factorization, hr2]
  rw [Nat.factorization_mul (by decide) hN] at h5
  simpa [hzero, s, f] using h5

#print axioms divisor_sum_support_budget
end OPN

