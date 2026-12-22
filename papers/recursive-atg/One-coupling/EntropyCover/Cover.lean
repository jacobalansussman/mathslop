import EntropyCover.Finite

/-! A possibly nonmonotone submodular function and a monotone majorant
give a bound for arbitrary real fractional covers, including excess weights. -/
noncomputable section
open Finset
open scoped Classical
namespace EntropyCover
variable {ι : Type*}

def SubMod (h : Finset ι → ℝ) :=
  ∀ s t, h (s ∩ t) + h (s ∪ t) ≤ h s + h t

theorem chain {h : Finset ι → ℝ} (sm : SubMod h) (E : Finset ι) :
    ∃ a : ι → ℝ, ∑ i ∈ E, a i = h E - h ∅ ∧
      ∀ s ⊆ E, ∑ i ∈ s, a i ≤ h s - h ∅ := by
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,fun s hs => by simp [subset_empty.mp hs]⟩
  | @insert i E hi ih =>
    obtain ⟨a,ea,ha⟩ := ih
    let b := fun j => if j = i then h (insert i E) - h E else a j
    have e : ∀ s : Finset ι, i ∉ s → ∑ j ∈ s, b j = ∑ j ∈ s, a j := by
      intro s hs
      refine sum_congr rfl fun j hj => ?_
      exact if_neg (fun (eq : j = i) => hs (eq ▸ hj))
    refine ⟨b, ?_, ?_⟩
    · rw [sum_insert hi,e E hi,ea]
      simp [b]
    intro s hs
    by_cases his : i ∈ s
    · have sub : s.erase i ⊆ E := by
        intro x hx
        have h1 := mem_erase.mp hx
        exact (mem_insert.mp (hs h1.2)).resolve_left h1.1
      have hu : s ∪ E = insert i E := by
        ext x
        simp only [mem_union, mem_insert]
        exact ⟨fun h1 => h1.elim (fun hx => mem_insert.mp (hs hx)) Or.inr,
          fun h1 => h1.elim (fun eq => Or.inl (eq.symm ▸ his)) Or.inr⟩
      have he : s ∩ E = s.erase i := by
        ext x
        simp only [mem_inter, mem_erase]
        exact ⟨fun h1 => ⟨fun eq => hi (eq ▸ h1.2), h1.1⟩,
          fun h1 => ⟨h1.2,sub (mem_erase.mpr h1)⟩⟩
      have m := sm s E
      rw [hu,he] at m
      rw [← add_sum_erase s b his, e _ (notMem_erase i s),
        show b i = h (insert i E) - h E from if_pos rfl]
      linarith only [m,ha _ sub]
    · rw [e s his]
      exact ha s (fun j hj => (mem_insert.mp (hs hj)).resolve_left (fun eq => his (eq ▸ hj)))

variable [Fintype ι]

def Covers (w : Finset ι → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ ∀ i, 1 ≤ ∑ s : Finset ι, if i ∈ s then w s else 0

theorem fractional {h r w : Finset ι → ℝ} (sm : SubMod h)
    (major : ∀ s, h s - h ∅ ≤ r s) (mono : Monotone r) (hw : Covers w) :
    h univ - h ∅ ≤ ∑ s, w s * r s := by
  obtain ⟨a,ea,ha⟩ := chain sm univ
  let p := fun i => max (a i) 0
  have pos : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have cap : ∀ s, ∑ i ∈ s, p i ≤ r s := by
    intro s
    let t := s.filter (fun i => 0 < a i)
    have eq : ∑ i ∈ s, p i = ∑ i ∈ t, a i := by
      unfold t
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold p
      split_ifs with e
      · exact max_eq_left e.le
      · exact max_eq_right (le_of_not_gt e)
    rw [eq]
    exact (ha t (subset_univ _)).trans ((major t).trans (mono (filter_subset _ _)))
  calc
    _ = ∑ i, a i := ea.symm
    _ ≤ ∑ i, p i := sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ i, ∑ s : Finset ι, if i ∈ s then w s * p i else 0 := by
      refine sum_le_sum fun i _ => ?_
      have e := mul_le_mul_of_nonneg_right (hw.2 i) (pos i)
      simpa only [one_mul, sum_mul, ite_mul, zero_mul] using e
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun s _ => ?_
      have eq : (∑ i, if i ∈ s then w s * p i else 0) = w s * ∑ i ∈ s, p i := by
        rw [← sum_filter, mul_sum]
        simp
      rw [eq]
      exact mul_le_mul_of_nonneg_left (cap s) (hw.1 s)

end EntropyCover
