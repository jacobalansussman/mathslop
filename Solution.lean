module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

public section

/-!
# Two orders of contraction in finite dimension

The maps below describe the intermediate spaces after choosing bases at
the spectator sites. No six-party tensor inequality is assumed or asserted.
-/

namespace SchmidtRoutes

open Module

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  [FiniteDimensional K V]

/-- Exact loss of rank when the second map is applied to the image of the first. -/
theorem loss (X : U →ₗ[K] V) (Z : V →ₗ[K] W) :
    finrank K (LinearMap.range (Z.comp X)) +
      finrank K ↥(LinearMap.range X ⊓ LinearMap.ker Z) =
    finrank K (LinearMap.range X) := by
  let S := LinearMap.range X
  let g := Z.comp S.subtype
  have hr : LinearMap.range g = LinearMap.range (Z.comp X) := by
    ext w
    constructor
    · rintro ⟨⟨v, x, hx⟩, rfl⟩
      exact ⟨x, show Z (X x) = Z v by rw [hx]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨X x, x, rfl⟩, rfl⟩
  have hk : (LinearMap.ker g).map S.subtype = S ⊓ LinearMap.ker Z := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hv, hz⟩
      exact ⟨⟨v, hv⟩, hz, rfl⟩
  change finrank K (LinearMap.range (Z.comp X)) +
    finrank K ↥(S ⊓ LinearMap.ker Z) = finrank K S
  rw [← hr, ← hk, Submodule.finrank_map_subtype_eq]
  exact g.finrank_range_add_finrank_ker

/-- Disjoint pairs of transversal ranks control the minimum of the four
local ratios. Here a,b,c,d are in cyclic order and n^6 is the product
threshold in the equal-site, full AD case. -/
theorem sharpBound (n a b c d : ℕ) (h : n ^ 6 ≤ a * b * c * d) :
    n ^ 3 ≤ a * b ∨ n ^ 3 ≤ c * d := by
  by_contra! hbad
  have hs := Nat.mul_lt_mul_of_lt_of_lt hbad.1 hbad.2
  rw [show n ^ 3 * n ^ 3 = n ^ 6 by ring,
      show a * b * (c * d) = a * b * c * d by ring] at hs
  exact (not_lt_of_ge h) hs

end SchmidtRoutes
