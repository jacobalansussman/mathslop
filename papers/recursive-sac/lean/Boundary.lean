import Recenter

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology
namespace SACPlus
variable {P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
  [IsOrderedAddMonoid S] [IsOrderedAddMonoid P]
local notation "T" => Twist (Fin 3) P S

variable [Apart S] [Nulls S] [SeamSite S] [RREnergy S]

/-- Observable smallness on one side. No slot, Euler or width-test hypothesis. -/
def Thin (T₃ : S →+ S →+ S →+ ℝ) (f : ℕ → S) : Prop :=
  (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n, ∃ a b : ℝ, Allowance (f n) a b ∧ a ≤ e n ∧ b ≤ e n) ∧
  ∀ x y : S, Tendsto (fun n => T₃ (f n) x y) atTop (𝓝 0) ∧
    Tendsto (fun n => T₃ x (f n) y) atTop (𝓝 0) ∧ Tendsto (fun n => T₃ x y (f n)) atTop (𝓝 0)

omit [SeamSite S] [IsOrderedAddMonoid S] [RREnergy S] in
theorem Thin.neg {T₃ : S →+ S →+ S →+ ℝ} {f : ℕ → S} (h : Thin T₃ f) :
    Thin T₃ (fun n => -f n) := by
  obtain ⟨⟨e,he,ha⟩,ht⟩ := h
  refine ⟨⟨e,he,fun n => ?_⟩,fun x y => ?_⟩
  · obtain ⟨a,b,h,le,le'⟩ := ha n
    exact ⟨a,b,h.neg,le,le'⟩
  · obtain ⟨l,m,r⟩ := ht x y
    exact ⟨by simpa using l.neg, by simpa using m.neg, by simpa using r.neg⟩

omit [IsOrderedAddMonoid P] in
theorem fromPair (hp : CanPin P) (T₃ : S →+ S →+ S →+ ℝ)
    (X : ℕ → T) (i j k : Fin 3) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (e : ℕ → ℝ)
    (cost : ∀ n, ∃ a b : ℝ, Allowance ((X n).seam i j) a b ∧ a ≤ e n ∧ b ≤ e n)
    (lim : ∀ (s : ℝ) (U : ℕ → T), (∀ n, (U n).seam = (X n).seam) →
      (∀ n t, (U n).width t = if t = k then 0 else s * e n) →
      Tendsto (fun n => value T₃ (U n)) atTop (𝓝 0)) :
    Envelope T₃ X := by
  choose U hm hu hw using fun (s : ℝ) (n : ℕ) =>
    recenter hp (X n) (fun t => if t = k then 0 else s * e n)
  have widths (s : ℝ) (n : ℕ) (t : Fin 3) :
      (U s n).width t = if t = k then 0 else s * e n := congrFun (hw s n) t
  refine ⟨{k},{i,j},U 1,U (-1),by simp,by simp [ij],fun n => ?_,
    lim 1 _ (hu 1) (widths 1), lim (-1) _ (hu (-1)) (widths (-1))⟩
  obtain ⟨a,b,h,ha,hb⟩ := cost n
  simp only [Finset.coe_singleton,Finset.coe_insert]
  refine ⟨by simp [hw], pairBig ij (a := a) (b := b) ?_ ?_ ?_,
    pairBig ij (a := a) (b := b) ?_ ?_ ?_, by simp [hw],hm 1 n,hm (-1) n⟩
  · rw [hu]; exact h
  · simpa [hw,ki.symm] using ha
  · simpa [hw,kj.symm] using hb
  · simpa [hu] using h.neg
  · simpa [hw,ki.symm] using ha
  · simpa [hw,kj.symm] using hb

omit [IsOrderedAddMonoid P] in
theorem boundary (hp : CanPin P) (T₃ : S →+ S →+ S →+ ℝ) (p : Fin 3 → P) :
    BoundaryData T₃ p (Thin T₃) := by
  intro f hf x y
  obtain ⟨⟨e,he,ha⟩,ht⟩ := hf
  obtain ⟨hl,hm,hr⟩ := ht x y
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  have aa (s : ℝ) (u v : S) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
      Tendsto (fun n => 0 - rrEnergy u * (s * e n) - rrEnergy v * (s * e n) - b n)
        atTop (𝓝 0) := by
    have hs := (tendsto_const_nhds (x := s)).mul he
    have h0 := (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
    simpa using ((h0.sub ((tendsto_const_nhds (x := rrEnergy u)).mul hs)).sub
      ((tendsto_const_nhds (x := rrEnergy v)).mul hs)).sub hb
  refine ⟨fromPair hp T₃ _ 0 1 2 n01 n02.symm n12.symm e ?_ ?_,
    fromPair hp T₃ _ 1 2 0 n12 n01 n02 e ?_ ?_, fromPair hp T₃ _ 0 2 1 n02 n01.symm n12 e ?_ ?_⟩
  · intro n
    simpa [chart, SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm] using ha n
  · intro s U hu hw
    simpa [value,hu,hw,chart,SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm,
      sub_eq_add_neg, add_assoc] using aa s x y hl
  · intro n
    simpa [chart, SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm] using ha n
  · intro s U hu hw
    simpa [value,hu,hw,chart,SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm,
      sub_eq_add_neg, add_assoc] using aa s x y hm
  · intro n
    simpa [chart, SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm] using ha n
  · intro s U hu hw
    simpa [value,hu,hw,chart,SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm,
      sub_eq_add_neg, add_assoc] using aa s x y hr

end SACPlus
