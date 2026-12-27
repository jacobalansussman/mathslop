import Book.Base
open Finset
namespace Book
variable {k d : ℕ}

def axis (P : Family k) (i : Fin k) := P.image fun x => x i
def part (P : Family k) (i : Fin k) (b : ℕ) := P.filter fun x => x i = b
def rest (P : Family k) (i : Fin k) (b : ℕ) := P.filter fun x => x i ≠ b
def views (P : Family k) (i : Fin k) := P.image (hide i)
def Critical (P : Family k) := bad P ∧ ∀ Q ⊆ P, Q.card < P.card → ¬ bad Q

theorem critical_sub {P : Family k} (hb : bad P) :
    ∃ Q ⊆ P, Critical Q := by
  classical
  let B := P.powerset.filter bad
  obtain ⟨Q,hQ,h⟩ := B.exists_min_image Finset.card
    ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl P),hb⟩⟩
  obtain ⟨hs,hb'⟩ := mem_filter.mp hQ
  have sub := mem_powerset.mp hs
  exact ⟨Q,sub,hb',fun R hr hn hb'' => (not_le.mpr hn)
    (h R (mem_filter.mpr ⟨mem_powerset.mpr (hr.trans sub),hb''⟩))⟩

theorem part_sum (P : Family k) (i : Fin k) :
    ∑ b ∈ axis P i, (part P i b).card = P.card := by
  unfold part
  rw [sum_card_fiberwise_eq_card_filter P (axis P i) (fun x => x i)]
  rw [filter_true_of_mem (fun x hx => mem_image_of_mem (fun y => y i) hx)]

theorem split_card (P : Family k) (i : Fin k) (b : ℕ) :
    (part P i b).card + (rest P i b).card = P.card :=
  filter_card_add_filter_neg_card_eq_card (s := P) (fun x => x i = b)

theorem part_pos {P : Family k} {i : Fin k} {b : ℕ} (hb : b ∈ axis P i) :
    0 < (part P i b).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem view_inj (P : Family k) (i : Fin k) (b : ℕ) :
    (views (part P i b) i).card = (part P i b).card :=
  card_image_of_injOn fun _ hx _ hy h =>
    eq_of_hide h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem part_le (P : Family k) (i : Fin k) (b : ℕ) :
    (part P i b).card ≤ (views P i).card := by
  rw [← view_inj P i b]
  exact card_le_card (image_mono _ (filter_subset _ _))

theorem views_other (P : Family k) (i j : Fin k) (b : ℕ) (hne : j ≠ i) :
    views (part P i b) j = part (views P j) i b := by
  ext z
  simp only [part, views,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩, by simpa [hide,Ne.symm hne] using h⟩
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,by simpa [hide,Ne.symm hne] using h⟩,rfl⟩

theorem views_rest (P : Family k) (i j : Fin k) (b : ℕ) (hne : j ≠ i) :
    views (rest P i b) j = rest (views P j) i b := by
  ext z
  simp only [rest, views,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩, by simpa [hide,Ne.symm hne] using h⟩
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,by simpa [hide,Ne.symm hne] using h⟩,rfl⟩

abbrev I (d : ℕ) := Fin (d+1)
def drop (i : I d) (x : Row (d+1)) : Row d := fun j => x (i.succAbove j)
def layer (P : Family (d+1)) (i : I d) (b : ℕ) := (part P i b).image (drop i)

theorem drop_inj {i : I d} {x y : Row (d+1)} (h : drop i x = drop i y)
    (he : x i = y i) : x = y := by
  funext j
  by_cases hj : j = i
  · rwa [hj]
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrFun h t

theorem layer_card (P : Family (d+1)) (i : I d) (b : ℕ) :
    (layer P i b).card = (part P i b).card :=
  card_image_of_injOn fun _ hx _ hy h =>
    drop_inj h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem layer_view (P : Family (d+1)) (i : I d) (b : ℕ) (j : Fin d) :
    (views (layer P i b) j).card = (part (views P (i.succAbove j)) i b).card := by
  have eq : ∀ x : Row (d+1), hide j (drop i x) = drop i (hide (i.succAbove j) x) := by
    intro x
    funext t
    simp [drop,hide]
  have h : views (layer P i b) j =
      layer (views P (i.succAbove j)) i b := by
    rw [views,layer,layer,← views_other P _ _ _ (i.succAbove_ne j)]
    simp only [views,image_image,Function.comp_def,eq]
  rw [h,layer_card]

theorem slice_cost (P : Family (d+1)) (i : I d) :
    cost P = (views P i).card + ∑ b ∈ axis P i, cost (layer P i b) := by
  change (∑ j, (views P j).card) = _ + ∑ b ∈ axis P i, ∑ j, (views (layer P i b) j).card
  rw [Fin.sum_univ_succAbove _ i, sum_comm (s := axis P i)]
  congr 1
  apply sum_congr rfl
  intro j _
  have eq : axis (views P (i.succAbove j)) i = axis P i := by
    simp [axis,views,image_image,Function.comp_def,hide,Ne.symm (i.succAbove_ne j)]
  simp_rw [layer_view]
  rw [← eq,part_sum]

theorem cut_exact (P : Family (d+1)) (i : I d) (b : ℕ) :
    cost (layer P i b) + cost (rest P i b) + (views P i).card =
    cost P + (views (rest P i b) i).card := by
  change (∑ j, (views (layer P i b) j).card) +
    (∑ j, (views (rest P i b) j).card) + _ = (∑ j, (views P j).card) + _
  rw [Fin.sum_univ_succAbove (fun j => (views (rest P i b) j).card) i,
      Fin.sum_univ_succAbove (fun j => (views P j).card) i]
  have he : (∑ j, (views (layer P i b) j).card) +
      (∑ j, (views (rest P i b) (i.succAbove j)).card) =
      ∑ j, (views P (i.succAbove j)).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [layer_view,views_rest P _ _ _ (i.succAbove_ne j),split_card]
  omega

theorem cut (P : Family (d+1)) (i : I d) (b : ℕ) :
    cost (layer P i b) + cost (rest P i b) ≤ cost P := by
  have h := cut_exact P i b
  have h' : (views (rest P i b) i).card ≤ (views P i).card :=
    card_le_card (image_mono _ (filter_subset _ _))
  omega

theorem layer_bad {P : Family (d+1)} (hp : Critical P) {i : I d} {b : ℕ}
    (hb : b ∈ axis P i) : bad (layer P i b) := by
  have hc := split_card P i b
  have ht := part_pos hb
  have hr := hp.2 (rest P i b) (filter_subset _ _) (by omega)
  have h := (cut P i b).trans_lt hp.1
  unfold bad at *
  rw [layer_card]
  omega

theorem alternate {P : Family k} (hp : Critical P) {x : Row k} (hx : x ∈ P) (i : Fin k) :
    ∃ y ∈ P, hide i y = hide i x ∧ y i ≠ x i := by
  classical
  by_contra! h
  let s : Slot k := (i,hide i x)
  have hs : s ∈ slots P := mem_biUnion.mpr ⟨x,hx,mem_sight.mpr rfl⟩
  have sub : slots (P.erase x) ⊆ (slots P).erase s := by
    intro t ht
    obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp ht
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨?_,mem_biUnion.mpr ⟨z,hz,hz'⟩⟩
    rintro rfl
    have hh : hide i x = hide i z := mem_sight.mp hz'
    exact hne (eq_of_hide hh.symm (h z hz hh.symm))
  have hh := card_le_card sub
  have hl := card_erase_add_one hs
  rw [slots_card] at hh hl
  have hi := card_erase_add_one hx
  have hm := hp.2 (P.erase x) (erase_subset _ _) (by omega)
  have hb := hp.1
  unfold bad at *
  omega

end Book
