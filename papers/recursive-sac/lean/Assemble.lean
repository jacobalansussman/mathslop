import UniformMesh
import Cancellation

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus

open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "X" => Twist (Fin 3) Pole Seam

def Estimate (Z : Seam → Seam → Seam → ℝ) (l ε : ℝ) (c a d : Seam) : Prop :=
  ∀ x y z, box Z x y z a d c ≤ l * (ε * mass a * mass d)

variable (Z : Seam → Seam → Seam → ℝ) (l ε : ℝ) (c : Seam)

def firstPath (d : Seam) : AddSubmonoid Seam where
  carrier := {a | Estimate Z l ε c a d}
  zero_mem' := by
    intro x y z
    simp [box,rect]
  add_mem' := by
    intro i j hi hj x y z
    have hu := hi x y z
    have hv := hj (x+i) y z
    simp only [box,rect,← add_assoc,map_add] at hu hv ⊢
    linarith only [hu,hv]

def secondPath (a : Seam) : AddSubmonoid Seam where
  carrier := {d | Estimate Z l ε c a d}
  zero_mem' := by
    intro x y z
    simp [box,rect]
  add_mem' := by
    intro i j hi hj x y z
    have hu := hi x y z
    have hv := hj x (y+i) z
    simp only [box,rect,← add_assoc,map_add] at hu hv ⊢
    linarith only [hu,hv]

variable {l ε c} {a d : Seam}
variable [Nulls Seam] [SeamSite Seam] [ParentEdges Seam] [RREnergy Seam]
variable {C : Type*} [Category* C] [Abelian C]
variable {R : ChDiagram (Twist (Fin 3) Pole Seam) C} {D : LocalLen C}
variable (L : PacketLaws) (H : CostLaws)
    (parent : ∀ s : Seam, s.Compact → toParent s)
    (frame : IsFrame (0 : Fin 3 → ℝ) 0 FrameRule R)
    (work : D.WorksOn R) (agrees : (D.slotStat R).Agrees Finset.univ [] l)
    (p : Fin 3 → Pole)
include H parent frame work agrees

set_option maxHeartbeats 1200000 in
theorem estimate (ha : Right a) (hd : Right d) (hc : Left c) (he : 0 < ε) :
    Estimate (residue (D.slotStat R) l (pathTrace L) p) l ε c a d := by
  obtain ⟨K,ka,kd⟩ := a.common_level d
  obtain ⟨J,jc⟩ := c.level
  let F := K ⊔ J
  have pa : a.Phase F := ⟨ha.1,ha.2.1,ka.mono le_sup_left,a.bv⟩
  have pd : d.Phase F := ⟨hd.1,hd.2.1,kd.mono le_sup_left,d.bv⟩
  obtain ⟨t,ht,price⟩ := uniformMesh L H ha hd hc (F := F) (jc.mono le_sup_right) he
  let V := residue (D.slotStat R) l (pathTrace L) p
  refine chop pa ht (firstPath V l ε c d) (fun i hi u hu ua => ?_)
  refine chop pd ht (secondPath V l ε c u) (fun j hj v hv vd => ?_)
  intro x y z
  obtain ⟨g,r,eg,tr,sep,cost,pr⟩ := price _ hi _ hj _ _ hu hv ua vd
  let A : Cut Seam := ⟨u,hu.phase.nonneg⟩
  let B : Cut Seam := ⟨v,hv.phase.nonneg⟩
  let E : Cut Seam := ⟨c,hc.1⟩
  have marks : Marks A B E g r :=
    .ofTests (parent u hu.phase.compact) (parent v hv.phase.compact)
      hu.phase.compact.transpose hv.phase.compact eg hc.2.1 tr sep cost
  obtain ⟨q,mv,cl⟩ := liftCell pinWidth frame work p x y z marks
  exact tilesLE agrees (.leaf x y z A B E g r q mv cl pr)

theorem separated (ha : Right a) (hd : Right d) (hc : Left c) (x y z : Seam) :
    box (residue (D.slotStat R) l (pathTrace L) p) x y z a d c ≤ 0 := by
  have lim : Tendsto (fun δ : ℝ => l * (δ * mass a * mass d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const
      (mass a)).mul_const (mass d)).const_mul l
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact estimate L H parent frame work agrees p ha hd hc hδ x y z

theorem assemble (B : PadLaws) (x y z : Seam) :
    (D.slotStat R).euler [] (chart p x y z) =
      l * model (mass (p 0)) (mass (p 1)) (mass (p 2)) (pathTrace L) x y z := by
  have edges := boundary pinWidth (pathTrace L) p
  have bd : Boundary (Thin (pathTrace L)) (residue (D.slotStat R) l (pathTrace L) p) := ⟨
    fun i j t ht => envelopeLimit agrees (edges t ht i j).1,
    fun i j t ht => envelopeLimit agrees (edges t ht i j).2.1,
    fun i j t ht => envelopeLimit agrees (edges t ht i j).2.2⟩
  rw [← onChart]
  apply sub_eq_zero.mp
  apply complete bd (raisesRight L B) (raisesRight L B) (raisesLeft L B)
    (lowers_of_neg (raisesLeft L B) (fun _ h => h.neg)) _ x y z
  intro i j k a d c ha hd hc
  exact separated L H parent frame work agrees p ha hd hc i j k

end SACPlus
