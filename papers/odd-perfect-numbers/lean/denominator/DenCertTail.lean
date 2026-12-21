import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DenCert

/-- Integer form of the decreasing cubic/exponential envelope. -/
theorem cubic_step (a : ℕ) (ha : 4 ≤ a) :
    (a + 2)^3 ≤ 2 * (a + 1)^3 := by
  have h : 0 ≤ (a - 4 : ℕ) := Nat.zero_le _
  have he : a = (a - 4) + 4 := by omega
  rw [he]
  have hx : 2 * (a - 4 + 4 + 1)^3 = (a - 4 + 4 + 2)^3 + ((a-4)^3 + 12*(a-4)^2 + 42*(a-4) + 34) := by ring
  omega

/-- Once checked at A≥4, the tail inequality holds at every larger exponent. -/
theorem cutoff_sound (K p A : ℕ) (hA : 4 ≤ A)
    (hcut : K * (A + 1)^3 ≤ p * 2^A) :
    ∀ a, A ≤ a → K * (a + 1)^3 ≤ p * 2^a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact hcut
  | succ a ha ih =>
    calc
      K * (a + 1 + 1)^3 ≤ K * (2 * (a + 1)^3) :=
        Nat.mul_le_mul_left K (cubic_step a (by omega))
      _ = 2 * (K * (a + 1)^3) := by ring
      _ ≤ 2 * (p * 2^a) := Nat.mul_le_mul_left 2 ih
      _ = p * 2^(a+1) := by ring

#print axioms cutoff_sound
end DenCert

