import Guard
import Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2
namespace SACPlus
variable {P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
  [IsOrderedAddMonoid S] [Apart S] [RREnergy S] [ParentEdges S]
  [IsOrderedAddMonoid P]
local notation "T" => Twist (Fin 3) P S
variable {b : SlotStat (Twist (Fin 3) P S)} {l : ℝ}
/-- The last vertex is the root. Slot order is from the first leaf to the pin. -/
theorem pinned (h : b.Agrees Finset.univ [] l)
    (a d : Cut S) (ha : toParent a.val) (hd : toParent d.val)
    (p : Cut P) (D : T) :
    b.At [seamCut 0 1 a, seamCut 1 2 d, unaryCut 2 p] D 0
      (l * mass p.val * mass d.val * mass a.val) := by
  have u := h.root (i := 2) (by decide) p
  have v := u.leaf (i := 1) (j := 2) (by decide) (by decide) d hd
  have w := v.leaf (i := 0) (j := 1) (by decide) (by decide) a ha
  rw [show (((Finset.univ : Finset (Fin 3)).erase 2).erase 1).erase 0 = ∅ by decide] at w
  exact w.at_empty D

theorem deleteLast (h : b.Agrees Finset.univ [] l) (p : Cut P) (D : T) :
    b.euler [] D - b.euler [] (D - (unaryCut 2 p).val) =
      l * mass p.val * (D.width 0 * D.width 1 - rrEnergy (D.seam 0 1)) := by
  have u := h.root (i := 2) (by decide) p
  rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} by decide] at u
  rw [← h.isLES.euler_cons]
  exact u.rr_pair (by decide) D

/-- The two complementary inertia tests; even and odd signs are opposite. -/
theorem oddEven (h : b.Agrees Finset.univ [] l) (U V : T)
    (lu : (-U).BigOn (({2} : Finset (Fin 3)) : Set (Fin 3)) 0) (ru : U.BigOn (({0,1} : Finset (Fin 3)) : Set (Fin 3)) 0)
    (lv : (-V).BigOn (({0,1} : Finset (Fin 3)) : Set (Fin 3)) 0) (rv : V.BigOn (({2} : Finset (Fin 3)) : Set (Fin 3)) 0) :
    b.euler [] U ≤ 0 ∧ 0 ≤ b.euler [] V := by
  have u := h.isLES.nonneg_of_at
    (h.at_euler (D := U) (u := {2}) (v := {0,1}) (by decide) (by decide) lu ru (by decide))
  have v := h.isLES.nonneg_of_at
    (h.at_euler (D := V) (u := {0,1}) (v := {2}) (by decide) (by decide) lv rv (by decide))
  constructor
  · simpa using u
  · simpa [show ({0,1} : Finset (Fin 3)).card = 2 by decide] using v

/-- Numerical consequence of the long exact sequence for the closing cut. -/
theorem closeLE {Y : Type*} [AddCommGroup Y] [Preorder Y] [IsOrderedAddMonoid Y]
    {s : SlotStat Y} (h : s.IsLES) (ps : List (Cut Y)) (c : Cut Y) (D : Y)
    (hi : s.At ps D 0 (s.euler ps D))
    (lo : s.At ps (D - c.val) 0 (s.euler ps (D - c.val))) :
    s.euler (c :: ps) D ≤ s.betti (c :: ps) D 0 := by
  have g := (h.cons c ps D).mid 0
  rw [h.euler_cons, ← hi.betti, ← lo.betti]
  exact sub_le_iff_le_add'.mpr g


open CategoryTheory
variable {C : Type*} [Category* C] [Abelian C]

/-- A witness to a cell is a pair of guards, four top quotient presentations,
    the path concentrations and monotonicity of length for this comparison.
    The witnesses carry no assumed inequality for Euler characteristics. -/
def Cell (b : SlotStat (Twist (Fin 3) P S)) (R : ChDiagram T C) (a d c g : Cut S)
    (p : Cut P) (D : T) : Prop :=
    let A : Cut T := seamCut 0 1 a
    let B : Cut T := seamCut 1 2 d
    let K : Cut T := seamCut 0 2 c
    let G : Cut T := seamCut 0 2 g
    let H : Cut T := unaryCut 2 p
    toParent a.val ∧ toParent d.val ∧
    IsGuard R [A,B] G ∧ IsGuard R [G,K] H ∧
    Nonempty (Presents R D [A,B]) ∧ Nonempty (Presents R D [G,K]) ∧
    Nonempty (Presents R D [A,B,H]) ∧ Nonempty (Presents R D [K,A,B]) ∧
    (∀ k : (cohom (KSlot R [A,B,H]) 0).obj D ⟶ (cohom (KSlot R [K,A,B]) 0).obj D,
      Epi k → b.betti [K,A,B] D 0 ≤ b.betti [A,B,H] D 0) ∧
    b.At [A,B] D 0 (b.euler [A,B] D) ∧
    b.At [A,B] (D - K.val) 0 (b.euler [A,B] (D - K.val))

theorem cellLE (h : b.Agrees Finset.univ [] l) {R : ChDiagram T C}
    {a d c g : Cut S} {p : Cut P} {D : T} (w : Cell b R a d c g p D) :
    b.euler [seamCut 0 2 c, seamCut 0 1 a, seamCut 1 2 d] D ≤
      l * (mass p.val * mass d.val * mass a.val) := by
  rcases w with ⟨ha,hd,hg,hp,⟨pa⟩,⟨pc⟩,⟨src⟩,⟨dst⟩,hm,hi,lo⟩
  obtain ⟨k, _, hk⟩ := guardEpi pa pc src dst hg hp
  have he := hm k hk
  rw [(pinned h a d ha hd p D).betti] at he
  refine (closeLE h.isLES _ _ D hi lo).trans (he.trans ?_)
  exact le_of_eq (by ring)

end SACPlus
