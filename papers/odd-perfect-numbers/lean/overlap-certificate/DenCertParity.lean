import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace DenCert
def sigmaPower (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => p*sigmaPower p a+1

theorem sigma_mod_four (p a : ℕ) (hp : p % 2 = 1) :
    sigmaPower p a % 4 =
    if p % 4 = 1 then (a+1)%4 else if a%2=0 then 1 else 0 := by
  induction a with
  | zero => simp [sigmaPower]
  | succ a ih =>
    rw [sigmaPower, Nat.add_mod, Nat.mul_mod, ih]
    have h : p%4=1 ∨ p%4=3 := by omega
    rcases h with h | h
    · simp only [h, ↓reduceIte, one_mul]
      omega
    · simp only [h, show ¬(3:ℕ)=1 by omega, ↓reduceIte]
      split_ifs <;> omega

theorem admissible_of_not_four_dvd (p a : ℕ) (hp : p%2=1)
    (h : ¬4 ∣ sigmaPower p a) :
    a%2=0 ∨ (p%4=1 ∧ a%4=1) := by
  have hm := sigma_mod_four p a hp
  have hn : sigmaPower p a %4 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h
  split_ifs at hm <;> omega

#print axioms admissible_of_not_four_dvd
end DenCert

