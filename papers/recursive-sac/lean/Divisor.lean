import Assemble
set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus

open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "X" => Twist (Fin 3) Pole Seam

theorem chartAll (V : X) :
    chart V.pole (V.seam 0 1) (V.seam 1 2) (V.seam 0 2) = V := by
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  apply Twist.ext
  · simp [chart]
  apply SeamTuple.ext
  funext i j
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    simp [chart,SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm]

def common (F : Level) (V : X) : Prop :=
  (V.seam 0 1).AtLevel F ∧ (V.seam 1 2).AtLevel F ∧ (V.seam 0 2).AtLevel F

theorem commonExists (V : X) : ∃ F, common F V := by
  obtain ⟨F,h₁,h₂⟩ := (V.seam 0 1).common_level (V.seam 1 2)
  obtain ⟨K,h₃⟩ := (V.seam 0 2).level
  exact ⟨F ⊔ K,h₁.mono le_sup_left,h₂.mono le_sup_left,h₃.mono le_sup_right⟩

/-- The ordered trace is independent of the finite common level. -/
theorem traceAt (L : PacketLaws) {V : X} {F : Level} (h : common F V) :
    pathTrace L (V.seam 0 1) (V.seam 1 2) (V.seam 0 2) =
      orderedSum F (V.seam 0 1).toProfile (V.seam 1 2).toProfile (V.seam 0 2).toProfile :=
  traceIdentity L h.1 h.2.1 h.2.2 (Seam.bv _) (Seam.bv _)

variable [Nulls Seam] [SeamSite Seam] [ParentEdges Seam] [RREnergy Seam]
variable {C : Type*} [Category* C] [Abelian C]
variable {R : ChDiagram (Twist (Fin 3) Pole Seam) C} {D : LocalLen C} {l : ℝ}

theorem allTwists (L : PacketLaws) (H : CostLaws) (B : PadLaws)
    (parent : ∀ s : Seam, s.Compact → toParent s)
    (frame : IsFrame (0 : Fin 3 → ℝ) 0 FrameRule R)
    (work : D.WorksOn R) (agrees : (D.slotStat R).Agrees Finset.univ [] l)
    (V : X) :
    (D.slotStat R).euler [] V = l * value (pathTrace L) V := by
  have h := assemble L H parent frame work agrees V.pole B (V.seam 0 1) (V.seam 1 2) (V.seam 0 2)
  rw [← onChart, chartAll] at h
  exact h

end SACPlus
