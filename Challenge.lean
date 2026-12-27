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
  sorry

/-- Disjoint pairs of transversal ranks control the minimum of the four
local ratios. Here a,b,c,d are in cyclic order and n^6 is the product
threshold in the equal-site, full AD case. -/
theorem sharpBound (n a b c d : ℕ) (h : n ^ 6 ≤ a * b * c * d) :
    n ^ 3 ≤ a * b ∨ n ^ 3 ≤ c * d := by
  sorry

end SchmidtRoutes
