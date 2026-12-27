import Arithmetic
import SignWitness
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lower
set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus

open CategoryTheory BSD.P2.Synthetic
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] Preorder.smallCategory

theorem scaling : Scaling where
  pos := fun _ h => h.energy_pos
  scale := Profile.energy_smul
  diag := Profile.cross_self
  lin := fun h k => h.cross_smul_right k

/-- For a signed divisor, all three stored forward seams are nonnegative,
    compact and of the same energy. Negating the divisor switches convention. -/
def EqualTest (E : ℝ) (V : Divisor (Fin 3)) : Prop :=
  V.width = 0 ∧ AtEnergy E (V.seam 0 1) ∧ AtEnergy E (V.seam 1 2) ∧ AtEnergy E (V.seam 0 2)

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {R : ChDiagram (Divisor (Fin 3)) (Ind C)} {l E : ℝ}

theorem zeroWidths (s : Stat R l) (V : Divisor (Fin 3)) (h : V.width = 0) :
    euler R V = l * (-pathTrace packets (V.seam 0 1) (V.seam 1 2) (V.seam 0 2)) := by
  rw [arithmeticTriangle s, h, traceApply]
  simp

theorem opposite (s : Stat R l) (V : Divisor (Fin 3)) :
    euler R (-V) = -euler R V := by
  have applyT (D : Divisor (Fin 3)) : euler R D = l * value (pathTrace packets) D :=
    arithmeticTriangle s D
  rw [applyT, applyT]
  simp only [value,Twist.width_neg,Pi.neg_apply,Twist.seam_neg,SeamTuple.neg_apply,
    Seam.rrEnergy_eq,Seam.toProfile_neg,Profile.energy_neg,map_neg,AddMonoidHom.neg_apply]
  ring

/-- The widths and all three energies may be held fixed while the Euler
    characteristic takes all three signs. -/
theorem equalEnergySigns (s : Stat R l) (hl : 0 < l) (hE : 0 < E) :
    (∃ V, EqualTest E V ∧ euler R V < 0) ∧
    (∃ V, EqualTest E V ∧ euler R V = 0) ∧
    (∃ V, EqualTest E V ∧ 0 < euler R V) := by
  obtain ⟨a,u,v,w,ha,hu,hv,hw,tu,tv,tw⟩ := signWitness scaling packets padding hE
  have ok (c : Seam) (hc : AtEnergy E c) : EqualTest E (balanced a a c) := by
    obtain ⟨x,y,z⟩ := balanced_edges a a c
    rw [EqualTest,x,y,z]
    exact ⟨balanced_width _ _ _,ha,ha,hc⟩
  have calcAt (c : Seam) : euler R (balanced a a c) = l * (-pathTrace packets a a c) := by
    obtain ⟨x,y,z⟩ := balanced_edges a a c
    rw [zeroWidths s _ (balanced_width _ _ _), x, y, z]
  refine ⟨⟨_,ok u hu,?_⟩,⟨_,ok w hw,?_⟩,⟨_,ok v hv,?_⟩⟩
  · rw [calcAt]; exact mul_neg_of_pos_of_neg hl (neg_neg_of_pos tu)
  · rw [calcAt,tw,neg_zero,mul_zero]
  · rw [calcAt]; exact mul_pos hl (neg_pos.mpr tv)

end SACPlus
