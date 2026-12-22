import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset

/-! The reference proposition is deliberately isolated from the proof imports.
Check this definition against arXiv:0901.0055v3, Theorem 3.6 and Conjecture 3.8. -/
open Finset
open scoped Pointwise
universe u v

def Reference38 : Prop :=
  ∀ (I : Type u) (G : Type v) [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (B : I → Finset G) (C : Finset (Finset I)) (w : Finset I → ℝ),
    A.Nonempty → (∀ i, (B i).Nonempty) →
    (∀ S ∈ C, 0 ≤ w S) → (∀ i : I, 1 ≤ ∑ S ∈ C with i ∈ S, w S) →
    ∃ Y : Finset G, Y.Nonempty ∧ Y ⊆ A ∧
      ((Y + ∑ i : I, B i).card : ℝ) / (Y.card : ℝ) ≤
        ∏ S ∈ C, (((A + ∑ i ∈ S, B i).card : ℝ) / (A.card : ℝ)) ^ w S
