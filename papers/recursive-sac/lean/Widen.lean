import Boundary
import QuotientAtTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rule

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

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Apart P] [Apart S] [SeamSite S]
  [Nulls S] [Mass S ℝ] [Mass P ℝ] in
theorem changePoles (p : Fin 3 → P) (r : Cut P) (x y z : S) :
    Moves (chart p x y z) (chart (p + fun _ => r.val) x y z) := by
  have addOne (X : T) (i : Fin 3) : Moves X (X + Twist.unary i r.val) :=
    .symm _ _ (.rel _ _ ⟨i,r, by simp⟩)
  let W : Fin 3 → Fin 3 → P := fun i j => @ite P (j=i) (Classical.propDecidable _) r.val 0
  have eq : (fun _ : Fin 3 => r.val) = W 0 + W 1 + W 2 := by
    funext i
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> simp [W]
  have g : Moves (chart p x y z)
      (chart p x y z + Twist.unary 0 r.val + Twist.unary 1 r.val + Twist.unary 2 r.val) :=
    .trans _ _ _ (addOne _ 0) (.trans _ _ _ (addOne _ 1) (addOne _ 2))
  convert g using 1
  rw [eq]
  simp only [chart,Twist.rectangle_add,Twist.unary]
  unfold W
  abel

theorem upperEventually {G : Rules T} (hf : IsFrame (0 : Fin 3 → ℝ) 0 G R)
    (D : T) (ps : List (Cut T)) (u : ℕ → Cut P) (hu : ∀ n, mass (u n).val = n) :
    ∀ᶠ n in atTop, Upper R ps (D + Twist.rectangle (fun _ => (u n).val)) := by
  induction ps generalizing D with
  | nil =>
    obtain ⟨w,_,hw⟩ := D.exists_wideWith_gain (0 : Fin 3 → ℝ)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop w)] with n hn
    intro qs hq
    have e : qs = [] := by simpa using hq
    subst qs
    have h := hw (Twist.rectangle (fun _ => (u n).val)) (Twist.Null.rectangle _)
      (fun i => by simpa [hu] using hn)
    simpa using (hf.toInertia.inZero h).2
  | cons a ps ih =>
    filter_upwards [ih D, ih (D - a.val)] with n hn hl
    intro qs hq
    cases hq with
    | cons _ sub => exact hn _ sub
    | cons_cons _ sub =>
      simpa only [List.sum_cons, Nonneg.coe_add, sub_add_eq_sub_sub, add_sub_right_comm]
        using hl _ sub

omit [SeamSite S] [Apart P] [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ] in
theorem pathAt {a d : Cut T} {D : T}
    (expected : Expected R [a,d]) (corners : Upper R [a,d] D) (L : LocalLen C) :
    (L.slotStat R).At [a,d] D 0 ((L.slotStat R).euler [a,d] D) := by
  suffices g : (L.slotStat R).At [a,d] D 0
      ((-1:ℝ)^(0:ℤ) * (L.slotStat R).euler [a,d] D) by simpa using g
  apply SlotStat.at_of_concentrated
  intro k hk
  apply L.zero
  rcases lt_or_gt_of_ne hk with hl|hu
  · have := expected.ge D
    exact CochainComplex.isZero_of_isGE _ 0 _ hl
  · have := corners.slot
    exact CochainComplex.isZero_of_isLE _ 0 _ hu

end SACPlus
