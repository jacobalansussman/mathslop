module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring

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

/-- Exact loss of rank when the second map is applied to the image of the first. -/
theorem loss [FiniteDimensional K V] (X : U →ₗ[K] V) (Z : V →ₗ[K] W) :
    finrank K (LinearMap.range (Z.comp X)) +
      finrank K ↥(LinearMap.range X ⊓ LinearMap.ker Z) =
    finrank K (LinearMap.range X) := by
  sorry

/-- Apply one linear map independently at every spectator index. -/
@[expose] def copies (ι : Type*) (Z : V →ₗ[K] W) : (ι → V) →ₗ[K] (ι → W) where
  toFun x i := Z (x i)
  map_add' x y := by funext i; exact map_add Z (x i) (y i)
  map_smul' a x := by funext i; exact map_smul Z a (x i)


/-- Nullity scales by the number of copies. -/
theorem kernelCopies [FiniteDimensional K V] (ι : Type*) [Fintype ι] (Z : V →ₗ[K] W) :
    finrank K (LinearMap.ker (copies ι Z)) =
      Fintype.card ι * finrank K (LinearMap.ker Z) := by
  sorry

/-- The rank lost in the second order of composition, weighted by the
first spectator size, is bounded by the defect in the first order times
the second spectator size. No surjectivity or genericity is required. -/
theorem twoOrders [FiniteDimensional K V] {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup Y] [Module K Y]
    (Z : V →ₗ[K] W) (A : U →ₗ[K] (ι → V)) (B : Y →ₗ[K] (κ → V)) :
    Fintype.card ι * (finrank K (LinearMap.range B) -
      finrank K (LinearMap.range ((copies κ Z).comp B))) ≤
    Fintype.card κ * (Fintype.card ι * finrank K V -
      finrank K (LinearMap.range ((copies ι Z).comp A))) := by
  sorry

/-- At full intermediate rank the other ordered composition loses no rank. -/
theorem saturation [FiniteDimensional K V] {ι κ Y : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [AddCommGroup Y] [Module K Y]
    (Z : V →ₗ[K] W) (A : U →ₗ[K] (ι → V)) (B : Y →ₗ[K] (κ → V))
    (h : finrank K (LinearMap.range ((copies ι Z).comp A)) =
        Fintype.card ι * finrank K V) :
    finrank K (LinearMap.range ((copies κ Z).comp B)) =
      finrank K (LinearMap.range B) := by
  sorry

/-- Apply X independently on a family indexed by F, then change coordinates
so the next map can use a different spectator. This is the rank before Z. -/
theorem reshapedRank {F E L : Type*} [Fintype F] [Fintype E]
    [AddCommGroup L] [Module K L] [FiniteDimensional K U]
    (X : U →ₗ[K] L) (σ : (F → L) ≃ₗ[K] (E → V)) :
    finrank K (LinearMap.range (σ.toLinearMap.comp (copies F X))) =
      Fintype.card F * finrank K (LinearMap.range X) := by
  sorry

/-- A quantitative bound for two factorizations sharing Z.  The left
composition has spectator I.  The right composition swaps F for E via σ.
This is the unnormalized form, so no positivity hypotheses are needed. -/
theorem routeBound [FiniteDimensional K V] {I F E L Y : Type*} [Fintype I] [Fintype F] [Fintype E]
    [AddCommGroup L] [Module K L] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K U] (X : U →ₗ[K] L)
    (σ : (F → L) ≃ₗ[K] (E → V)) (Z : V →ₗ[K] W) (A : Y →ₗ[K] (I → V)) :
    Fintype.card I * (Fintype.card F * finrank K (LinearMap.range X) -
      finrank K (LinearMap.range ((copies E Z).comp
        (σ.toLinearMap.comp (copies F X))))) ≤
    Fintype.card E * (Fintype.card I * finrank K V -
      finrank K (LinearMap.range ((copies I Z).comp A))) := by
  sorry

/-- In the full-intermediate case the alternate rank equals the
spectator multiplicity times the rank before copying and reshaping. -/
theorem oneMinimum [FiniteDimensional K V] {I F E L Y : Type*} [Fintype I] [Nonempty I] [Fintype F] [Fintype E]
    [AddCommGroup L] [Module K L] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K U] (X : U →ₗ[K] L)
    (σ : (F → L) ≃ₗ[K] (E → V)) (Z : V →ₗ[K] W) (A : Y →ₗ[K] (I → V))
    (h : finrank K (LinearMap.range ((copies I Z).comp A)) =
        Fintype.card I * finrank K V) :
    finrank K (LinearMap.range ((copies E Z).comp
      (σ.toLinearMap.comp (copies F X)))) =
      Fintype.card F * finrank K (LinearMap.range X) := by
  sorry

/-- Disjoint pairs of transversal ranks control the minimum of the four
local ratios. Here a,b,c,d are in cyclic order and n^6 is the product
threshold in the equal-site, full AD case. -/
theorem sharpBound (n a b c d : ℕ) (h : n ^ 6 ≤ a * b * c * d) :
    n ^ 3 ≤ a * b ∨ n ^ 3 ≤ c * d := by
  sorry

end SchmidtRoutes
