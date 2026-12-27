module
public import Mathlib
@[expose] public section

/-! Statement for a proposed research-paper mission. This is a goal file only.
The proof of the final declaration is OPEN. It is outside the Std project. -/
namespace IngletonMission
open scoped BigOperators
noncomputable section

variable {n : ℕ} {α β γ : Type}

/-- Entropy of Y on a finite sample space, computed by averaging
the surprisal of its fibre over input atoms. Null atoms contribute zero. -/
def entropy [DecidableEq α] (p : Fin n → ℝ) (Y : Fin n → α) : ℝ :=
  -(∑ i : Fin n, p i * Real.log (∑ j : Fin n, if Y j = Y i then p j else 0))

def pair (X : Fin n → α) (Y : Fin n → β) (i : Fin n) : α × β := (X i, Y i)

def mutual [DecidableEq α] [DecidableEq β]
    (p : Fin n → ℝ) (X : Fin n → α) (Y : Fin n → β) : ℝ :=
  entropy p X + entropy p Y - entropy p (pair X Y)

def conditional [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (p : Fin n → ℝ) (X : Fin n → α) (Y : Fin n → β) (Z : Fin n → γ) : ℝ :=
  entropy p (pair X Z) + entropy p (pair Y Z) - entropy p Z -
    entropy p (pair (pair X Y) Z)

def violation (p : Fin n → ℝ) (A B C D : Fin n → ℕ) : ℝ :=
  mutual p A B - conditional p A B C - conditional p A B D - mutual p C D

def inputBudget (p : Fin n → ℝ) (A B C D : Fin n → ℕ) : ℝ :=
  conditional p C (pair A B) D + conditional p D (pair A B) C

/-- The paper's full universal inequality, with no symmetry,
determinism, independence, support, or positive-entropy assumption. -/
theorem dependentInputBound (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmass : ∑ i, p i = 1) (A B C D : Fin n → ℕ) :
    209086518172743861009326103218 * violation p A B C D ≤
      30692449667663623017577378043 * inputBudget p A B C D := by
  sorry

end
end IngletonMission
