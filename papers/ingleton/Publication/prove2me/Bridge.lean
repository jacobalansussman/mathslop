module
public import FiniteEntropy
public import Solution
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section

/-! Applications of the scalar comparison to finite probability spaces.
The experiment assumptions below still need a proof from the entropy model. -/

namespace IngletonMission
noncomputable section
variable {n : ℕ}

theorem copies_real (d : ℝ) (j : ℕ) : Ingleton.copies d j = (j : ℝ) * d := by
  induction j with
  | zero => simp [Ingleton.copies]
  | succ i ih =>
    rw [Ingleton.copies, ih, Nat.cast_succ, add_mul, one_mul]

theorem arch_real (d M : ℝ) (hd : 0 < d) : ∃ j : ℕ, M < Ingleton.copies d j := by
  obtain ⟨j,hj⟩ := exists_nat_gt (M/d)
  exact ⟨j, by rw [copies_real]; exact (div_lt_iff₀ hd).mp hj⟩

/-- A specific sequence with the comparison, bounded potential and transfer
implies the stronger inequality for the given law. The parameters Q and m
refer to the reduced experiment and the original mutual information. -/
theorem input_bound_from_stages (p : Fin n → ℝ) (A B C D : Fin n → ℕ)
    (Q loss : ℝ) (hQ : Q = inputBudget p A B C D + mutualInfo p C D)
    (hL : 0 ≤ loss) (X : ℕ → Ingleton.Stage ℝ)
    (bounded : ∃ M : ℝ, ∀ j : ℕ, Ingleton.incoming (X (j+1)) ≤ M)
    (transfer : ∀ j : ℕ, Ingleton.Transfer (mutualInfo p C D) (X j) (X (j+1)))
    (stages : ∀ j : ℕ, Ingleton.PairBound Q (mutualInfo p C D)
      (violation p A B C D) loss (X 0) (X (j+1))) :
    209086518172743861009326103218 * violation p A B C D ≤
      30692449667663623017577378043 * inputBudget p A B C D := by
  have h := Ingleton.closure Q _ _ loss hL X arch_real bounded transfer stages
  rwa [hQ, add_sub_cancel_right] at h

/-- Nonpositive violations need no auxiliary variables or normalization. -/
theorem nonpositive_case (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B C D : Fin n → ℕ) (hv : violation p A B C D ≤ 0) :
    209086518172743861009326103218 * violation p A B C D ≤
      30692449667663623017577378043 * inputBudget p A B C D := by
  linarith [budget_nonneg p hp A B C D]

/-- Normalized statement for the actual finite variables, conditional on
a sequence with the scalar hypotheses. -/
theorem score_from_stages (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmass : ∑ i, p i = 1) (A B C D : Fin n → ℕ) (hj : 0 < joint p A B C D)
    (Q loss : ℝ) (hQ : Q = inputBudget p A B C D + mutualInfo p C D)
    (hL : 0 ≤ loss) (X : ℕ → Ingleton.Stage ℝ)
    (bounded : ∃ M : ℝ, ∀ j : ℕ, Ingleton.incoming (X (j+1)) ≤ M)
    (transfer : ∀ j : ℕ, Ingleton.Transfer (mutualInfo p C D) (X j) (X (j+1)))
    (stages : ∀ j : ℕ, Ingleton.PairBound Q (mutualInfo p C D)
      (violation p A B C D) loss (X 0) (X (j+1))) :
    violation p A B C D / joint p A B C D ≤
      (30692449667663623017577378043 : ℝ) / 209086518172743861009326103218 :=
  normalize_bound p hp hmass A B C D hj
    (input_bound_from_stages p A B C D Q loss hQ hL X bounded transfer stages)

end
end IngletonMission
