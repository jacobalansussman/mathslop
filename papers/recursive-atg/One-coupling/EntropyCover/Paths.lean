import EntropyCover.Maximum
import EntropyCover.Cover

/-! The space of legal paths is the Cartesian product of the given sets.
At a fixed partial sum any prefix can be joined to any compatible suffix. -/
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace EntropyCover
variable {ι G : Type*} [AddCommGroup G] {A : Finset G} {B : ι → Finset G}

abbrev Path (A : Finset G) (B : ι → Finset G) := ↥A × (∀ i, ↥(B i))

def val (s : Finset ι) (x : Path A B) : G := x.1.val + ∑ i ∈ s, (x.2 i).val

def front (s : Finset ι) (x : Path A B) : G × (ι → G) :=
  (x.1.val, fun i => if i ∈ s then (x.2 i).val else 0)

def back (s : Finset ι) (x : Path A B) : G × (ι → G) :=
  (val s x, fun i => if i ∈ s then 0 else (x.2 i).val)

theorem past {s t : Finset ι} (st : t ⊆ s) : Det (front (A := A) (B := B) s) (val t) := by
  intro x y e
  have ef : x.1.val = y.1.val := congrArg Prod.fst e
  unfold val
  rw [ef]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simpa only [front, if_pos (st hi)] using congrFun (congrArg Prod.snd e) i

theorem future {s t : Finset ι} (st : s ⊆ t) : Det (back (A := A) (B := B) s) (val t) := by
  intro x y e
  have ef : val s x = val s y := congrArg Prod.fst e
  have split : ∀ z : Path A B, val t z = val s z + ∑ i ∈ t \ s, (z.2 i).val := by
    intro z
    unfold val
    rw [add_assoc z.1.val, add_comm (∑ i ∈ s, (z.2 i).val), sum_sdiff st]
  rw [split,split,ef]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simpa only [back, if_neg (mem_sdiff.mp hi).2] using congrFun (congrArg Prod.snd e) i

theorem splice (s : Finset ι) :
    Rectangle (front (A := A) (B := B) s) (back s) (val s) := by
  constructor
  · intro x y l r
    refine Prod.ext (Subtype.ext (congrArg Prod.fst l)) ?_
    funext i
    apply Subtype.ext
    by_cases hi : i ∈ s
    · simpa only [front, if_pos hi] using congrFun (congrArg Prod.snd l) i
    · simpa only [back, if_neg hi] using congrFun (congrArg Prod.snd r) i
  · intro x y e
    let z : Path A B := (x.1, fun i => if i ∈ s then x.2 i else y.2 i)
    have l : front s z = front s x := by
      refine Prod.ext rfl ?_
      funext i
      by_cases hi : i ∈ s <;> simp [front, z, hi]
    refine ⟨z,l, Prod.ext ((past (Subset.refl s) l).trans e) ?_⟩
    funext i
    by_cases hi : i ∈ s <;> simp [back, z, hi]

variable [Fintype ι]

/-- The inputs and the terminal sum, each as an individual observable. -/
def inputs : (Bool ⊕ ι) → Path A B → G
  | Sum.inl false => val ∅
  | Sum.inl true => val univ
  | Sum.inr i => fun x => (x.2 i).val

theorem factors (s : Finset ι) (k : Bool ⊕ ι) :
    Det (front (A := A) (B := B) s) (inputs k) ∨ Det (back (A := A) (B := B) s) (inputs k) := by
  rcases k with (_|_)|i
  · exact Or.inl (past (empty_subset _))
  · exact Or.inr (future (subset_univ _))
  · by_cases hi : i ∈ s
    · left
      intro x y e
      simpa only [front, inputs, if_pos hi] using congrFun (congrArg Prod.snd e) i
    · right
      intro x y e
      simpa only [back, inputs, if_neg hi] using congrFun (congrArg Prod.snd e) i

theorem simultaneous {p : Path A B → ℝ} (hp : Law p)
    (hm : Maximal p inputs) :
    SubMod (fun s => H p (val s)) := by
  intro s t
  have sq : ∀ x : Path A B, val (s ∩ t) x + val (s ∪ t) x = val s x + val t x := by
    intro x
    have e := sum_union_inter (s₁ := s) (s₂ := t) (f := fun i => (x.2 i).val)
    unfold val
    rw [add_add_add_comm, add_comm (∑ i ∈ s ∩ t, (x.2 i).val), e]
    abel
  refine diamond hp sq ?_ ?_
  · intro j jw jp jv mk
    exact cut_bound hp hm (past (Subset.refl s)) (future (Subset.refl s))
      (splice s) (factors s)
      (past inter_subset_left) (future subset_union_left) jw jp jv mk
  · intro j jw jq jv mk
    exact cut_bound hp hm (past (Subset.refl t)) (future (Subset.refl t))
      (splice t) (factors t)
      (past inter_subset_right) (future subset_union_right) jw jq jv mk

/-- A single maximizer preserves the start, each increment and the final
sum separately. It works simultaneously for every pair of subsets. -/
theorem simultaneous_law {p : Path A B → ℝ} (hp : Law p) :
    ∃ q : Path A B → ℝ, Law q ∧ mass q (val ∅) = mass p (val ∅) ∧
      mass q (val univ) = mass p (val univ) ∧
      (∀ i, mass q (fun x => (x.2 i).val) = mass p (fun x => (x.2 i).val)) ∧
      SubMod (fun s => H q (val s)) := by
  obtain ⟨q,hq,eq,hm⟩ := maximize hp inputs
  exact ⟨q,hq,eq (.inl false),eq (.inl true),fun i => eq (.inr i),simultaneous hq hm⟩

theorem partial_entropy {p : Path A B → ℝ} (hp : Law p) :
    ∃ q : Path A B → ℝ, Law q ∧ H q (val ∅) = H p (val ∅) ∧
      H q (val univ) = H p (val univ) ∧ SubMod (fun s => H q (val s)) := by
  obtain ⟨q,hq,hx,hu,_,sm⟩ := simultaneous_law hp
  exact ⟨q,hq,H_transfer hx,H_transfer hu,sm⟩

end EntropyCover
