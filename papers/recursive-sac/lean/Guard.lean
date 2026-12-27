import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs

/-! Two derived guards give a quotient map in the correct direction.
    Only four universal properties at the SAME top are needed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2
open CategoryTheory CategoryTheory.Limits
namespace SACPlus
variable {Y C : Type*} [AddCommGroup Y] [Preorder Y] [IsOrderedAddMonoid Y]
  [Category* C] [Abelian C]
variable {R : ChDiagram Y C} {D : Y} {ps : List (Cut Y)} {g : Cut Y}

/-- Only the indicated top needs to present the quotient. -/
structure Presents (R : ChDiagram Y C) (D : Y) (ps : List (Cut Y)) where
  π : cohom R 0 ⟶ cohom (KSlot R ps) 0
  top : QSlot.IsProjection (cohom R 0) ps (π.app D)

theorem guardedFactor (pr : Presents R D ps) (hg : IsGuard R ps g)
    {A : C} {f : (cohom R 0).obj D ⟶ A} (hf : QSlot.Kills (cohom R 0) ps f) :
    QSlot.inc (cohom R 0) g D ≫ f = 0 := by
  obtain ⟨k, hk⟩ := pr.top.factors f hf
  have hz : QSlot.inc (cohom (KSlot R ps) 0) g D = 0 := by
    let j : D - g.val ⟶ D := homOfLE (sub_le_self _ g.2)
    have e : j = homOfLE (show D - g.val ≤ D - g.val + g.val from
        le_add_of_nonneg_right g.2) ≫ eqToHom (sub_add_cancel D g.val) :=
      Subsingleton.elim _ _
    change (cohom (KSlot R ps) 0).map j = 0
    rw [e, Functor.map_comp, hg _ _, zero_comp]
  rw [← hk, ← Category.assoc, QSlot.inc, pr.π.naturality]
  change (pr.π.app (D - g.val) ≫ QSlot.inc (cohom (KSlot R ps) 0) g D) ≫ k = 0
  rw [hz, comp_zero, zero_comp]

theorem guardEpi {a d c p : Cut Y}
    (pa : Presents R D [a,d]) (pc : Presents R D [g,c])
    (src : Presents R D [a,d,p]) (dst : Presents R D [c,a,d])
    (hg : IsGuard R [a,d] g) (hp : IsGuard R [g,c] p) :
    ∃ k : (cohom (KSlot R [a,d,p]) 0).obj D ⟶ (cohom (KSlot R [c,a,d]) 0).obj D,
      src.π.app D ≫ k = dst.π.app D ∧ Epi k := by
  have ad : QSlot.Kills (cohom R 0) [a,d] (dst.π.app D) :=
    fun x hx => dst.top.kills x (List.mem_cons_of_mem _ hx)
  have gc : QSlot.Kills (cohom R 0) [g,c] (dst.π.app D) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact guardedFactor pa hg ad
    · exact dst.top.kills _ List.mem_cons_self
  have allcuts : QSlot.Kills (cohom R 0) [a,d,p] (dst.π.app D) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact dst.top.kills _ (by simp)
    · exact dst.top.kills _ (by simp)
    · exact guardedFactor pc hp gc
  obtain ⟨k, hk⟩ := src.top.factors _ allcuts
  refine ⟨k, hk, ?_⟩
  have : Epi (src.π.app D ≫ k) := hk.symm ▸ dst.top.epi
  exact epi_of_epi (src.π.app D) k

end SACPlus
