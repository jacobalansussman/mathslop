/- Preparation only: NOT compiled in this task. No kernel-verification claim.
   Run with Lean/mathlib v4.37.1 in an isolated directory.
   This file does not prove the new transfer theorem from ABC. -/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MultiplierTransfer

/-- Algebraic core of the square criterion.
    Application still needs odd-square harmonic numerator/denominator reduction,
    d=(x+1)/2, and the separate matched-prime-power bijection. -/
theorem square_divisibility_core (A B x d : ℕ)
    (hAB : A.Coprime B) (hdx : d.Coprime x) :
    d * B ∣ x * A ↔ d ∣ A ∧ B ∣ x := by
  constructor
  · intro h
    have hd : d ∣ x * A := dvd_trans (dvd_mul_right d B) h
    have hB : B ∣ x * A := dvd_trans (dvd_mul_left B d) h
    exact ⟨hdx.dvd_mul_right.mp (by simpa [Nat.mul_comm] using hd),
      hAB.symm.dvd_mul_right.mp hB⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    use b * a
    ring

/-- Logical direction only; coverage is an explicit hypothesis, not proved here. -/
theorem weakened_ore_implies_no_perfect {α : Type*}
    (perfect odd harmonic restricted : α → Prop)
    (coverage : ∀ n, perfect n → odd n ∧ harmonic n ∧ restricted n)
    (weakOre : ∀ n, odd n → harmonic n → ¬ restricted n) :
    ∀ n, ¬ perfect n := by
  intro n hp
  obtain ⟨ho, hh, hr⟩ := coverage n hp
  exact weakOre n ho hh hr

/-- Transfer-to-perfect exponent arithmetic only.  The transfer estimate itself
    and the identification U=2 are hypotheses. -/
theorem perfect_power_consequence (P N C : ℚ)
    (transfer : P ^ 16 ≤ C * (N * 2 ^ 2) ^ 5) :
    P ^ 16 ≤ (1024 * C) * N ^ 5 := by
  convert transfer using 1 <;> ring

theorem endpoint_abc_101 :
    (40 / 47 : ℚ) - 10 / 101 > 3 / 4 := by norm_num
theorem endpoint_abc_1001 :
    (48 / 59 : ℚ) - 10 / 1001 > 4 / 5 := by norm_num
theorem endpoint_general :
    (24 / 31 : ℚ) - 10 / 101 > 2 / 3 := by norm_num
theorem endpoint_cubic :
    (3 : ℚ) - 5 / 16 - 27 / 1616 > 8 / 3 := by norm_num
theorem exponent_accounting :
    (1 : ℚ) / (3 + 1 / 5) = 5 / 16 ∧
    (1 : ℚ) / (2 + 1 / 5) = 5 / 11 ∧
    (1 : ℚ) - 5 / 11 - 1 / 2 = 1 / 22 := by norm_num

#print axioms square_divisibility_core
#print axioms weakened_ore_implies_no_perfect
#print axioms perfect_power_consequence
#print axioms endpoint_abc_101
#print axioms endpoint_abc_1001
#print axioms endpoint_general
#print axioms endpoint_cubic
#print axioms exponent_accounting
end MultiplierTransfer
