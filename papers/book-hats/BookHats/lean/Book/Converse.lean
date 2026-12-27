import Book.Classification

/-! Intrinsic form of the cube and layer criterion. The equality of
views says that every layer point projects into the base. -/
namespace Book
open Finset
variable {d : ℕ} {P : Family (d+1)}

def Pattern (P : Family (d+1)) : Prop :=
  ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ proper (rest P i b) ∧
    b ∈ supp (rest P i b) ∧ b ∉ supp (layer P i b) ∧
    views P i = views (rest P i b) i ∧ (layer P i b).card = M d ∧ bad (layer P i b)

theorem full_cost (hf : Full P) : P.card = (d+1)^(d+1) ∧ cost P ≤ P.card := by
  have hs : P.card = (d+1)^(d+1) := by
    calc
      P.card = (Fintype.piFinset (axis P)).card := congrArg Finset.card hf.1
      _ = _ := by simp [Fintype.card_piFinset,hf.2]
  refine ⟨hs,?_⟩
  have h (i : Fin (d+1)) : (P.image (hide i)).card ≤ (d+1)^d := by
    let B (j : Fin (d+1)) := if j = i then ({0} : Finset ℕ) else axis P j
    have sub : P.image (hide i) ⊆ Fintype.piFinset B := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply Fintype.mem_piFinset.mpr
      intro j
      by_cases he : j = i
      · simp [B,hide,he]
      · simpa [B,hide,he,axis] using mem_image_of_mem (fun y => y j) hx
    refine (card_le_card sub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)]
    have hh : ∀ j ∈ univ.erase i, (B j).card = d+1 := fun j hj => by
      simp [B, (mem_erase.mp hj).1,hf.2]
    rw [prod_eq_pow_card hh]
    simp [B]
  unfold cost
  rw [hs,pow_succ,mul_comm]
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by simp)

theorem assemble (h : Pattern P) :
    proper P ∧ bad P ∧ P.card = M (d+1) ∧ (supp P).card = (d+1)^2 := by
  obtain ⟨i,b,_,hf,hp,hr,hn,hv,hm,hb⟩ := h
  have lift (x) (hx : x ∈ P) : ∃ y ∈ rest P i b, ∀ j, j ≠ i → y j = x j := by
    have hz : hide i x ∈ views P i := mem_image_of_mem _ hx
    rw [hv] at hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hz
    exact ⟨y,hy,fun j hj => by simpa [hide,hj] using congrFun e j⟩
  have sub : supp P ⊆ supp (rest P i b) := by
    intro a ha
    obtain ⟨x,hx,j,rfl⟩ := mem_supp.mp ha
    by_cases he : x j = b
    · exact he.symm ▸ hr
    by_cases hj : j = i
    · subst j; exact mem_supp.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,i,rfl⟩
    obtain ⟨y,hy,e⟩ := lift x hx
    exact mem_supp.mpr ⟨y,hy,j,e _ hj⟩
  have hs : supp P = supp (rest P i b) := Subset.antisymm sub (supp_mono (filter_subset _ _))
  have ⟨hsize,hcost⟩ := full_cost hf
  have hc := cut_exact P i b
  rw [hv] at hc
  have h1 := split_card P i b
  have h2 := layer_card P i b
  unfold bad at hb
  refine ⟨?_,by unfold bad; omega,by rw [M]; omega,hs ▸ full_colors hp hf⟩
  intro x hx
  by_cases hb' : x i = b
  · obtain ⟨y,hy,e⟩ := lift x hx
    have ho (j : Fin (d+1)) (hj : j ≠ i) : x j ≠ b := by
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
      intro eq
      exact hn (mem_supp.mpr ⟨drop i x,mem_image_of_mem _ (mem_filter.mpr ⟨hx,hb'⟩),t,eq⟩)
    intro j l eq
    by_cases hj : j = i
    · subst j; exact (by_contra fun hl => ho l (Ne.symm hl) (eq.symm.trans hb'))
    by_cases hl : l = i
    · subst l; exact (ho j hj (eq.trans hb')).elim
    exact hp y hy ((e _ hj).trans (eq.trans (e _ hl).symm))
  · exact hp _ (mem_filter.mpr ⟨hx,hb'⟩)

theorem pattern_not_box (h : Pattern P) : P ≠ Fintype.piFinset (axis P) := by
  have hp := (assemble h).1
  obtain ⟨j,c,hc',_,_,hin,_⟩ := h
  intro he
  obtain ⟨z,hz,l,hl⟩ := mem_supp.mp hin
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  have hne : l ≠ j := by rintro rfl; exact hn hl
  let w : Row (d+1) := fun a => if a = j then c else z a
  have hw : w ∈ P := by
    rw [he]
    apply Fintype.mem_piFinset.mpr
    intro a
    by_cases ha : a = j
    · simpa [w,ha] using hc'
    · simpa [w,ha,axis] using mem_image_of_mem (fun x => x a) hz
  apply hne
  apply hp w hw
  simp [w,hne,hl]
end Book

namespace Book
open Finset
variable {d : ℕ} {P : Family (d+1)}
def Optimal (P : Family (d+1)) : Prop :=
  proper P ∧ bad P ∧ P.card + (supp P).card ≤ C (d+1)

theorem pattern_optimal (h : Pattern P) : Optimal P := by
  have ⟨hp,hb,hm,hs⟩ := assemble h
  exact ⟨hp,hb,by rw [hm,hs,C]⟩

theorem iff_three (P : Family 3) : Optimal P ↔ Pattern P := by
  refine ⟨?_,pattern_optimal⟩
  rintro ⟨hp,hb,hs⟩
  obtain ⟨_,_,_,i,b,hi,hf,hc,hb',hv,hl,ht,_⟩ := sharp_three hp hb hs
  exact ⟨i,b,hi,hf,fun x hx => hp x (mem_filter.mp hx).1,hc,hb',hv,hl,ht⟩
end Book
