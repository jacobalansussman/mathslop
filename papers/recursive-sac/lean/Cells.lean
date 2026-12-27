import Widen

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology
namespace SACPlus
variable {P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
  [IsOrderedAddMonoid S] [IsOrderedAddMonoid P]
local notation "T" => Twist (Fin 3) P S

open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]
variable [Apart S] [Nulls S] [SeamSite S] [Apart P]
variable {R : ChDiagram (Twist (Fin 3) P S) C} {L : LocalLen C}

variable [ParentEdges S] [Edges S] [Triangles S] [GuardSite P S]

structure Marks (a d c g : Cut S) (r : Cut P) : Prop where
  pa : toParent a.val
  pd : toParent d.val
  first : FrameRule (seamCut (0:Fin 3) 1 a : Cut T) (seamCut 1 2 d) (seamCut 0 2 g)
  last : FrameRule (seamCut (0:Fin 3) 2 g : Cut T) (seamCut 0 2 c) (unaryCut 2 r)

omit [Apart P] [Mass P ℝ] [Mass S ℝ] [Nulls S] [SeamSite S]
  [IsOrderedAddMonoid S] [IsOrderedAddMonoid P] in
theorem Marks.ofTests {a d c g : Cut S} {r : Cut P}
    (pa : toParent a.val) (pd : toParent d.val)
    (ea : edge (revCut a).val) (ed : edge d.val) (eg : edge g.val) (ec : edge c.val)
    (tri : Triangles.triangle (revCut a).val d.val g.val)
    (sep : apart g.val c.val) (cost : costEdges g.val c.val r.val) :
    Marks a d c g r := by
  refine ⟨pa,pd,?_,.costEdges (by decide) eg ec sep cost⟩
  rw [← seamCut_rev]
  exact .triangle (by decide) (by decide) (by decide) ea ed eg tri

theorem liftCell (hp : CanPin P) (hf : IsFrame (0 : Fin 3 → ℝ) 0 FrameRule R)
    (hw : L.WorksOn R) (p : Fin 3 → P) (x y z : S)
    {a d c g : Cut S} {r : Cut P} (m : Marks a d c g r) :
    ∃ q : Fin 3 → P, (∀ i j k : S, Moves (chart p i j k) (chart q i j k)) ∧
      Cell (L.slotStat R) R a d c g r (chart q (x+a.val) (y+d.val) (z+c.val)) := by
  let D := chart p (x+a.val) (y+d.val) (z+c.val)
  let A : Cut T := seamCut 0 1 a
  let B : Cut T := seamCut 1 2 d
  let K : Cut T := seamCut 0 2 c
  let G : Cut T := seamCut 0 2 g
  let H : Cut T := unaryCut 2 r
  choose u hu using fun n : ℕ => hp (n : ℝ) (Nat.cast_nonneg n)
  obtain ⟨n,hn,hg,hc⟩ := ((upperEventually hf D [A,B,H] u hu).and
    ((upperEventually hf D [G,K] u hu).and (upperEventually hf D [K,A,B] u hu))).exists
  refine ⟨p + fun _ => (u n).val, changePoles p (u n), ?_⟩
  have eq : chart (p + fun _ => (u n).val) (x+a.val) (y+d.val) (z+c.val) =
      D + Twist.rectangle (fun _ => (u n).val) := by
    simp only [D,chart,Twist.rectangle_add]
    abel
  rw [eq]
  exact ⟨m.pa, m.pd, hf.guard m.first, hf.guard m.last,
    hc.drop.presents, hg.presents, hn.presents, hc.presents,
    lengthEpi hw, pathAt (hf.pair m.first) hc.drop L, pathAt (hf.pair m.first) hc.below L⟩

end SACPlus
