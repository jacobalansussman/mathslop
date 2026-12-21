import FactorProof
import FiniteSound

namespace OPNTable
theorem rounded_weights_from_checked_factors (j : ℕ) (hj : j = 3 ∨ j = 5)
    (w : ℕ → ℕ) (h1 : w 1 ≤ D)
    (hstep : ∀ n, 1 < n → n ≤ X → w n =
      if factorAt n ∣ n/factorAt n then 0
      else localCount j (factorAt n) * w (n/factorAt n) /
        (factorAt n-localCount j (factorAt n))) :
    ∀ n, 0 < n → n ≤ X →
      (w n : ℝ) ≤ (D : ℝ)*OPN.squarefreeWeight
        (fun p => (localCount j p : ℝ)/((p:ℝ)-(localCount j p:ℝ))) n :=
  OPN.weight_table_sound D w (localCount j) factorAt X h1
    (fun _ h₁ h₂ => factorAt_prime_dvd h₁ h₂)
    (fun _ hp => localCount_lt hj hp) hstep

#print axioms rounded_weights_from_checked_factors
end OPNTable
