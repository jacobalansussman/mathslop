import EntropyCover.Theorem

/-! Public statement using a specified finite family and its fractional covering.
There are no project-specific definitions in the theorem's type. -/
open Finset
open scoped Pointwise
namespace EntropyCover

theorem conjecture38 {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (B : ι → Finset G)
    (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (C : Finset (Finset ι)) (w : Finset ι → ℝ)
    (nonneg : ∀ S ∈ C, 0 ≤ w S)
    (cover : ∀ i, 1 ≤ ∑ S ∈ C with i ∈ S, w S) :
    ∃ Y ⊆ A, Y.Nonempty ∧
      ((Y + ∑ i, B i).card : ℝ) / Y.card ≤
        ∏ S ∈ C, (((A + ∑ i ∈ S, B i).card : ℝ) / A.card) ^ w S := by
  classical
  obtain ⟨Y,hy,ny,h⟩ := plunnecke ha hb
  let v := fun S => if S ∈ C then w S else 0
  have hv : Covers v := by
    constructor
    · intro S
      unfold v
      split_ifs with e
      · exact nonneg S e
      · exact le_rfl
    intro i
    refine (cover i).trans (le_of_eq ?_)
    rw [sum_filter]
    symm
    refine Eq.trans (sum_subset (s₁ := C) (s₂ := univ) (subset_univ _)
      (by intro S _ he; simp [v,he])).symm ?_
    exact sum_congr rfl (fun S hs => by by_cases e : i ∈ S <;> simp [e,v,hs])
  refine ⟨Y,hy,ny,(h v hv).trans (le_of_eq ?_)⟩
  refine Eq.trans (prod_subset (s₁ := C) (s₂ := univ)
    (f := fun S => (((A + ∑ i ∈ S, B i).card : ℝ) / A.card) ^ v S)
    (subset_univ _) (by intro S _ he; simp [v,he])).symm ?_
  exact prod_congr rfl (fun S hs => by simp [v,hs])

end EntropyCover
