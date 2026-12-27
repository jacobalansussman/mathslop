import Book.SharpThree
namespace Book
open Finset

theorem minimal_three {P : Family 3} (hb : bad P) : 33 ≤ P.card := by
  obtain ⟨Q,hq,hc⟩ := critical_sub hb
  exact (ordinary_three hc).trans (card_le_card hq)

theorem shape33 {P : Family 3} (hb : bad P) (hm : P.card = 33) :
    ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ views P i = views (rest P i b) i ∧
      (layer P i b).card = 6 ∧ bad (layer P i b) ∧ Nested 2 (layer P i b) := by
  have hc : Critical P := ⟨hb,fun _ _ h hn => (not_le.mpr (h.trans_eq hm)) (minimal_three hn)⟩
  obtain ⟨i,b,ht⟩ := some_tiny (P := P) (by omega)
  have hsmall := ht.2
  have hs := split_card P i b
  have hcost := cut P i b
  have hlb := layer_bad hc ht.1
  have ⟨h5,h6⟩ := plane_min hlb
  have hsq := planar (layer P i b)
  have hly := layer_card P i b
  have hR := cube_cost (rest P i b) (by omega)
  have hh := cut_exact P i b
  have hi : views (rest P i b) i ⊆ views P i := image_mono _ (filter_subset _ _)
  have hv := card_le_card hi
  unfold bad at hb
  have hcf : cost (layer P i b) = 5 := by omega
  rw [hcf] at hsq
  have he : (layer P i b).card = 6 := by omega
  exact ⟨i,b,ht.1,cube_three _ (by omega) (by omega),
    (eq_of_subset_of_card_le hi (by omega)).symm,he,hlb,plane_box _ he hlb⟩

theorem sharp_three {P : Family 3} (hp : proper P) (hb : bad P)
    (hc : P.card + (supp P).card ≤ 42) :
    P.card = 33 ∧ (supp P).card = 9 ∧ Nested 3 P ∧
    ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ b ∈ supp (rest P i b) ∧
      b ∉ supp (layer P i b) ∧ views P i = views (rest P i b) i ∧
      (layer P i b).card = 6 ∧ bad (layer P i b) ∧ Nested 2 (layer P i b) := by
  obtain ⟨Q,hq,hcrit⟩ := critical_sub hb
  have hq' : proper Q := fun x hx => hp x (hq hx)
  have h1 := card_le_card hq
  have h2 := card_le_card (supp_mono hq)
  have h3 := three_colors hq' hcrit (by change _ ≤ 42; omega)
  have hl := minimal_three hb
  have hm : P.card = 33 := by omega
  obtain ⟨i,b,hi,hf,hv,he,hlb,hn⟩ := shape33 hb hm
  have sub : rest P i b ⊆ P := filter_subset _ _
  have heq := full_colors (fun x hx => hp x (sub hx)) hf
  have he' : supp (rest P i b) = supp P := eq_of_subset_of_card_le (supp_mono sub) (by omega)
  refine ⟨hm,by omega,⟨i,b,hi,hf,hv,he,hlb,hn⟩,i,b,hi,hf,?_,?_,hv,he,hlb,hn⟩
  · obtain ⟨x,hx,hix⟩ := mem_image.mp hi
    rw [he']
    exact mem_supp.mpr ⟨x,hx,i,hix⟩
  · intro ht
    obtain ⟨y,hy,j,hj⟩ := mem_supp.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    exact i.succAbove_ne j (hp x hx (hj.trans hix.symm))

theorem no_box_three {P : Family 3} (hp : proper P) (hb : bad P)
    (hc : P.card + (supp P).card ≤ 42) : P ≠ Fintype.piFinset (axis P) := by
  obtain ⟨_,_,_,j,c,hc',_,hin,_,_,_,_,_⟩ := sharp_three hp hb hc
  intro he
  obtain ⟨z,hz,l,hl⟩ := mem_supp.mp hin
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  have hne : l ≠ j := by rintro rfl; exact hn hl
  let w : Row 3 := fun a => if a = j then c else z a
  have hw : w ∈ P := by
    rw [he]
    apply Fintype.mem_piFinset.mpr
    intro a
    by_cases h : a = j
    · simpa [w,h] using hc'
    · simpa [w,h,axis] using mem_image_of_mem (fun x => x a) hz
  apply hne
  apply hp w hw
  simp [w,hne,hl]
end Book
