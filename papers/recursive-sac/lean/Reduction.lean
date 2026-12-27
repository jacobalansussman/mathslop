import SlotComparison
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

open Filter Topology CategoryTheory
variable {C : Type*} [Category* C] [Abelian C]

/-- The three unadjusted widths are constants while varying the seams.
    T₃ is the spectral trilinear form, given here only by its additive laws. -/
def model (u v w : ℝ) (T₃ : S →+ S →+ S →+ ℝ) (x y z : S) : ℝ :=
  let i := u + mass x + mass z
  let j := v + mass (rev x) + mass y
  let k := w + mass (rev y) + mass (rev z)
  i*j*k - rrEnergy x*k - rrEnergy y*i - rrEnergy z*j - T₃ x y z

def price (T₃ : S →+ S →+ S →+ ℝ) (a d c : S) : ℝ :=
  mass a * mass d * mass (rev c) + mass (rev a) * mass (rev d) * mass c - T₃ a d c

set_option maxHeartbeats 1500000 in
omit [IsOrderedAddMonoid S] [Apart S] [ParentEdges S] in
theorem polarize (u v w : ℝ) (T₃ : S →+ S →+ S →+ ℝ) (x y z a d c : S) :
    box (model u v w T₃) x y z a d c = price T₃ a d c := by
  simp only [box, rect, model, price, map_add, AddMonoidHom.add_apply]
  ring

omit [PartialOrder S] [SeamFlip S] [Nulls S] [Mass S ℝ] [IsOrderedAddMonoid S]
    [Apart S] [RREnergy S] [ParentEdges S] in
theorem box_sub (f m : S → S → S → ℝ) (l : ℝ) (x y z a d c : S) :
    box (fun i j k => f i j k - l*m i j k) x y z a d c =
    box f x y z a d c - l*box m x y z a d c := by
  unfold box rect
  ring

def chart (p : Fin 3 → P) (x y z : S) : T :=
  Twist.rectangle p + Twist.pair 0 1 x + Twist.pair 1 2 y + Twist.pair 0 2 z

def value (T₃ : S →+ S →+ S →+ ℝ) (D : T) : ℝ :=
  D.width 0 * D.width 1 * D.width 2 - rrEnergy (D.seam 0 1) * D.width 2 -
    rrEnergy (D.seam 1 2) * D.width 0 - rrEnergy (D.seam 0 2) * D.width 1 -
    T₃ (D.seam 0 1) (D.seam 1 2) (D.seam 0 2)

omit [IsOrderedAddMonoid S] [Apart S] [ParentEdges S] [IsOrderedAddMonoid P] in
theorem onChart (p : Fin 3 → P) (T₃ : S →+ S →+ S →+ ℝ) (x y z : S) :
    value T₃ (chart p x y z) = model (mass (p 0)) (mass (p 1)) (mass (p 2)) T₃ x y z := by
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  simp [value, chart, model, SeamTuple.pair_apply, n01, n02, n12, n01.symm, n02.symm, n12.symm]

def err (b : SlotStat (Twist (Fin 3) P S)) (l : ℝ) (T₃ : S →+ S →+ S →+ ℝ) (D : T) :=
  b.euler [] D - l * value T₃ D

set_option maxHeartbeats 1300000 in
theorem unary (h : b.Agrees Finset.univ [] l) (T₃ : S →+ S →+ S →+ ℝ) (D : T)
    (i : Fin 3) (p : Cut P) :
    err b l T₃ D = err b l T₃ (D - Twist.unary i p.val) := by
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  have m := h.root (i := i) (by simp) p
  have he := h.isLES.euler_cons (unaryCut i p) [] D
  change _ = b.euler [] D - b.euler [] (D - Twist.unary i p.val) at he
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
  rcases hcases with rfl|rfl|rfl
  · rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} by decide] at m
    rw [m.rr_pair n12] at he
    simp only [err, value]
    simp [n01.symm,n02.symm]
    linarith only [he]
  · rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} by decide] at m
    rw [m.rr_pair n02] at he
    simp only [err, value]
    simp [n01,n12.symm]
    linarith only [he]
  · rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} by decide] at m
    rw [m.rr_pair n01] at he
    simp only [err, value]
    simp [n02,n12]
    linarith only [he]

def Moves (D E : T) : Prop :=
  Relation.EqvGen (fun X Y : T => ∃ (i : Fin 3) (p : Cut P), Y = X - Twist.unary i p.val) D E

theorem invariant (h : b.Agrees Finset.univ [] l) (T₃ : S →+ S →+ S →+ ℝ)
    {D E : T} (m : Moves D E) : err b l T₃ D = err b l T₃ E := by
  induction m with
  | rel x y hxy =>
    obtain ⟨i,p,rfl⟩ := hxy
    exact unary h T₃ x i p
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hi hj => exact hi.trans hj

end SACPlus
