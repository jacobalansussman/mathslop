import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Omega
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
end MultiplierTransfer
