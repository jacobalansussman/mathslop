import Triangle

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology
namespace SACPlus
variable {P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
  [IsOrderedAddMonoid S] [IsOrderedAddMonoid P]
local notation "T" => Twist (Fin 3) P S

/-- Every nonnegative real length can be placed on one axis. -/
def CanPin (P : Type*) [AddCommGroup P] [PartialOrder P] [Mass P ℝ] : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ p : Cut P, mass p.val = r

omit [IsOrderedAddMonoid S] [IsOrderedAddMonoid P] in
theorem moveOne (hp : CanPin P) (D : T) (i : Fin 3) (w : ℝ) :
    ∃ V : T, Moves D V ∧ V.seam = D.seam ∧ V.width i = w ∧
      ∀ j, j ≠ i → V.width j = D.width j := by
  rcases le_total w (D.width i) with h|h
  · obtain ⟨p, he⟩ := hp _ (sub_nonneg.mpr h)
    refine ⟨D - Twist.unary i p.val, .rel _ _ ⟨i,p,rfl⟩, by simp, ?_, ?_⟩
    · simp [he]
    · intro j hj
      simp [hj]
  · obtain ⟨p, he⟩ := hp _ (sub_nonneg.mpr h)
    refine ⟨D + Twist.unary i p.val, .symm _ _ (.rel _ _ ⟨i,p,by simp⟩), by simp, ?_, ?_⟩
    · simp [he]
    · intro j hj
      simp [hj]

omit [IsOrderedAddMonoid S] [IsOrderedAddMonoid P] in
theorem recenter (hp : CanPin P) (D : T) (w : Fin 3 → ℝ) :
    ∃ U : T, Moves D U ∧ U.seam = D.seam ∧ U.width = w := by
  obtain ⟨A,hA,sA,eA,_⟩ := moveOne hp D 0 (w 0)
  obtain ⟨B,hB,sB,eB,fB⟩ := moveOne hp A 1 (w 1)
  obtain ⟨U,hU,sU,eU,fU⟩ := moveOne hp B 2 (w 2)
  refine ⟨U, .trans _ _ _ hA (.trans _ _ _ hB hU), sU.trans (sB.trans sA), ?_⟩
  funext j
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) j with rfl|rfl|rfl
  · rw [fU 0 (by decide), fB 0 (by decide), eA]
  · rw [fU 1 (by decide), eB]
  · exact eU

variable [Apart S] [Nulls S] [SeamSite S]

/- Adapted from OpenAI, BSD/P2/Synthetic/Stats.lean, bigOn_pair (Apache 2.0).
   Generalized from arithmetic seams to arbitrary SeamSite. -/
omit [IsOrderedAddMonoid P] in
theorem pairBig {D : T} {i j : Fin 3} (ij : i ≠ j) {a b : ℝ}
    (u : Allowance (D.seam i j) a b) (ha : a ≤ D.width i) (hb : b ≤ D.width j) :
    D.BigOn {i,j} 0 := by
  classical
  let c (k l : Fin 3) := if k = l then 0 else if k = i then a else b
  rw [Twist.bigOn_iff]
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · simp [c,ij,ij.symm,u]
    simpa using u.rev
  · exact fun _ _ => ((Set.finite_singleton _).insert _).inter_of_left _
  · rw [show ({i,j} : Set (Fin 3)) = (({i,j} : Finset (Fin 3)) : Set (Fin 3)) by simp]
    simp only [SeamTuple.due_finset]
    simp [c,ij,ij.symm,ha,hb]

end SACPlus
