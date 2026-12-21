import DenCertParity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
open scoped BigOperators
namespace DenCert

theorem sigmaPower_eq_sum (p a : ℕ) :
    sigmaPower p a = ∑ i ∈ Finset.range (a+1), p^i := by
  induction a with
  | zero => simp [sigmaPower]
  | succ a ih =>
    rw [sigmaPower, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [pow_succ, Finset.mul_sum, mul_comm, add_comm]

theorem sigmaPower_eq_sigma_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigmaPower p a = ArithmeticFunction.sigma 1 (p^a) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simpa using sigmaPower_eq_sum p a

theorem at_most_one_even_factor {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (hn : ¬4 ∣ ∏ k ∈ s, f k)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hfi : 2 ∣ f i) (hfj : 2 ∣ f j) : i = j := by
  by_contra hne
  have hsub : ({i,j} : Finset ι) ⊆ s := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have hd := Finset.prod_dvd_prod_of_subset ({i,j} : Finset ι) s f hsub
  have hf : 4 ∣ f i * f j := by
    simpa using Nat.mul_dvd_mul hfi hfj
  apply hn
  apply dvd_trans hf
  simpa [Finset.prod_pair hne] using hd

#print axioms sigmaPower_eq_sigma_prime_pow
#print axioms at_most_one_even_factor
end DenCert

