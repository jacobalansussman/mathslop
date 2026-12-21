import RestrictedDenominator
import RestrictedRoots
import RestrictedNumerical

namespace OPNTable

theorem restricted_sieve_input_from_sources
    {N q : ℕ} (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (hq : q ∈ N.primeFactors) (hodd : ¬ 2 ∣ N)
    (he : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 2 ∨ N.factorization p = 4)
    (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    (hmin : ∀ p ∈ N.primeFactors, OPN.cutoffY ≤ (p:ℝ)) :
    OPN.RestrictedSieveInput N (fun j t => ((OPN.restrictedPrimes N q j t).card:ℝ)) := by
  constructor
  intro j hj t ht
  have hj' : j=3 ∨ j=5 := by simpa using hj
  let u := Real.exp (-2)*Real.sqrt t
  let full := OPN.sieveSum (fullWeight j) ⌊u⌋₊
  let modif := OPN.sieveSum (actualWeight j q) ⌊u⌋₊
  have hfull := full_denominator hj' hRR ht
  have hretain := actual_sieve_retention proved_root_counts hj'
    (Nat.prime_of_mem_primeFactors hq) (hmin q hq) ht
  have hpos : 0 < full := by
    have hs := OPN.restricted_sieve_shape_pos ht hj'
    have hK : 0 < (if j=3 then (128175/10000:ℝ) else 21715/1000) := by split_ifs <;> norm_num
    exact (div_pos hs hK).trans_le hfull
  have hL : (if t < Real.exp (2*(241/5)+4) then 0 else ((j-1:ℕ):ℝ)/10^15) < 1 := by
    rcases hj' with rfl | rfl <;> split_ifs <;> norm_num
  have hmpos : 0 < modif := (mul_pos (sub_pos.mpr hL) hpos).trans_le hretain
  have hc := OPN.restricted_count_from_large_sieve hN hperf he hodd hj' hmin ht rfl
    hLS (fun _ hr _ => actual_card_lt proved_root_counts hj' hr) hmpos
  exact ⟨full,modif,hfull,hretain,hc⟩

/-- The restricted 48.2 bound, conditional only on the two explicitly stated
external results: the Ramaré–Rumely estimates and the large sieve. -/
theorem restricted_least_prime_482
    (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (hq : q ∈ N.primeFactors) (hodd : ¬ 2 ∣ N)
    (he : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 2 ∨ N.factorization p = 4) :
    ∃ p ∈ N.primeFactors, (p:ℝ) < Real.exp (241/5) := by
  apply restricted_bound_from_published_sieve hN hperf hq he
  intro hmin
  exact restricted_sieve_input_from_sources hN hperf hq hodd he hRR hLS hmin

#print axioms restricted_least_prime_482
end OPNTable
