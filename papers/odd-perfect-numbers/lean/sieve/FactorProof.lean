import TableCertificate

namespace OPNTable

def factorAt (n : ℕ) : ℕ :=
  let f := least[n]!
  if f == 0 then n else f

def verifiedFactors : Bool :=
  (List.range (X+1)).all (fun n =>
    if 1 < n then decide ((factorAt n).Prime ∧ factorAt n ∣ n) else true)

theorem verifiedFactors_sound (h : verifiedFactors = true) :
    ∀ n, 1 < n → n ≤ X → (factorAt n).Prime ∧ factorAt n ∣ n := by
  intro n h₁ h₂
  have hh := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  simpa [h₁] using hh

#print axioms verifiedFactors_sound

end OPNTable

namespace OPNTable
theorem checked_factors : verifiedFactors = true := by
  native_decide
#print axioms checked_factors
end OPNTable

namespace OPNTable
theorem factorAt_prime_dvd {n : ℕ} (h₁ : 1 < n) (h₂ : n ≤ X) :
    (factorAt n).Prime ∧ factorAt n ∣ n :=
  verifiedFactors_sound checked_factors n h₁ h₂

def localCount (j p : ℕ) : ℕ := if p ≤ 1 then 0 else if p = j then 2 else if p % j = 1 then j else 1

theorem localCount_lt {j p : ℕ} (hj : j = 3 ∨ j = 5) (hp : p.Prime) :
    localCount j p < p := by
  have hmin := hp.two_le
  rcases hj with rfl | rfl <;> unfold localCount <;> split_ifs <;> omega

#print axioms factorAt_prime_dvd
#print axioms localCount_lt
end OPNTable
