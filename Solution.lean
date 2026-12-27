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

/-- Apply one linear map independently at every spectator index. -/
@[expose] def copies (ι : Type*) (Z : V →ₗ[K] W) : (ι → V) →ₗ[K] (ι → W) where
  toFun x i := Z (x i)
  map_add' x y := by funext i; exact map_add Z (x i) (y i)
  map_smul' a x := by funext i; exact map_smul Z a (x i)


/-- Nullity scales by the number of copies. -/
theorem kernelCopies (ι : Type*) [Fintype ι] (Z : V →ₗ[K] W) :
    finrank K (LinearMap.ker (copies ι Z)) =
      Fintype.card ι * finrank K (LinearMap.ker Z) := by
  let e : (LinearMap.ker (copies ι Z)) ≃ₗ[K] (ι → LinearMap.ker Z) :=
    { toFun := fun x i => ⟨x.val i, congrFun (LinearMap.mem_ker.mp x.property) i⟩
      invFun := fun x => ⟨fun i => (x i).val, LinearMap.mem_ker.mpr (by
        funext i
        exact LinearMap.mem_ker.mp (x i).property)⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

/-- The rank lost in the second order of composition, weighted by the
first spectator size, is bounded by the defect in the first order times
the second spectator size. No surjectivity or genericity is required. -/
theorem twoOrders {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup Y] [Module K Y]
    (Z : V →ₗ[K] W) (A : U →ₗ[K] (ι → V)) (B : Y →ₗ[K] (κ → V)) :
    Fintype.card ι * (finrank K (LinearMap.range B) -
      finrank K (LinearMap.range ((copies κ Z).comp B))) ≤
    Fintype.card κ * (Fintype.card ι * finrank K V -
      finrank K (LinearMap.range ((copies ι Z).comp A))) := by
  have hB := loss B (copies κ Z)
  have hsub :
      finrank K ↥(LinearMap.range B ⊓ LinearMap.ker (copies κ Z)) ≤
        finrank K (LinearMap.ker (copies κ Z)) :=
    Submodule.finrank_mono inf_le_right
  rw [kernelCopies] at hsub
  have hsmall : finrank K (LinearMap.range B) -
      finrank K (LinearMap.range ((copies κ Z).comp B)) ≤
      Fintype.card κ * finrank K (LinearMap.ker Z) := by omega
  have hmono : LinearMap.range ((copies ι Z).comp A) ≤ LinearMap.range (copies ι Z) := by
    rintro w ⟨x, rfl⟩
    exact ⟨A x, rfl⟩
  have hr := Submodule.finrank_mono hmono
  have he := (copies ι Z).finrank_range_add_finrank_ker
  rw [kernelCopies, Module.finrank_pi_fintype] at he
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at he
  have hbig : Fintype.card ι * finrank K (LinearMap.ker Z) ≤
      Fintype.card ι * finrank K V -
      finrank K (LinearMap.range ((copies ι Z).comp A)) := by omega
  refine (Nat.mul_le_mul_left _ hsmall).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hbig

/-- At full intermediate rank the other ordered composition loses no rank. -/
theorem saturation {ι κ Y : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [AddCommGroup Y] [Module K Y]
    (Z : V →ₗ[K] W) (A : U →ₗ[K] (ι → V)) (B : Y →ₗ[K] (κ → V))
    (h : finrank K (LinearMap.range ((copies ι Z).comp A)) =
        Fintype.card ι * finrank K V) :
    finrank K (LinearMap.range ((copies κ Z).comp B)) =
      finrank K (LinearMap.range B) := by
  have ht := twoOrders Z A B
  rw [h, Nat.sub_self, Nat.mul_zero] at ht
  have hz := Nat.eq_zero_of_le_zero ht
  have hz' := (Nat.mul_eq_zero.mp hz).resolve_left (ne_of_gt Fintype.card_pos)
  have hb := loss B (copies κ Z)
  omega

/-- Disjoint pairs of transversal ranks control the minimum of the four
local ratios. Here a,b,c,d are in cyclic order and n^6 is the product
threshold in the equal-site, full AD case. -/
theorem sharpBound (n a b c d : ℕ) (h : n ^ 6 ≤ a * b * c * d) :
    n ^ 3 ≤ a * b ∨ n ^ 3 ≤ c * d := by
  by_cases ha : n ^ 3 ≤ a * b
  · exact Or.inl ha
  right
  by_contra hb
  have hs := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge ha) (Nat.lt_of_not_ge hb)
  rw [show n ^ 3 * n ^ 3 = n ^ 6 by ring,
      show a * b * (c * d) = a * b * c * d by ring] at hs
  exact (not_lt_of_ge h) hs

end SchmidtRoutes
