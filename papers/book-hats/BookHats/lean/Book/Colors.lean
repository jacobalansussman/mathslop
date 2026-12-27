import Book.Slice
open Finset
namespace Book
variable {k : ℕ}

theorem colors_min {P : Family k} (hp : proper P) (hb : bad P) :
    2*k ≤ (supp P).card := by
  by_contra! hs
  have h (i : Fin k) : P.card ≤ (views P i).card * k := by
    let f := hide i
    let D := views P i
    have hv (z : Row k) (hz : z ∈ D) :
        (P.filter fun x => f x = z).card ≤ k := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      let E := (univ.erase i).image x
      have he : E ⊆ supp P := by
        intro b h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact mem_supp.mpr ⟨x,hx,j,rfl⟩
      have hc : E.card = k-1 := by
        simp [E,card_image_of_injective _ (hp x hx)]
      have hh := card_sdiff_add_card_eq_card he
      have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
      refine le_trans (b := (supp P \ E).card)
        (card_le_card_of_injOn (fun y => y i) ?_ ?_) (by omega)
      · intro y hy
        obtain ⟨hy,heq⟩ := mem_filter.mp hy
        apply mem_sdiff.mpr
        refine ⟨mem_supp.mpr ⟨y,hy,i,rfl⟩,?_⟩
        intro hm
        obtain ⟨j,hj,hj'⟩ := mem_image.mp hm
        have hne := (mem_erase.mp hj).1
        have hxy : y j = x j := by simpa [f,hide,hne] using congrFun heq j
        exact hne (hp y hy (hxy.trans hj'))
      · intro y hy z hz heq
        exact eq_of_hide ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) heq
    have ht := sum_le_card_nsmul D (fun z => (P.filter fun x => f x = z).card) k hv
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (s := P) (p := fun x => f x ∈ D) (fun x hx => mem_image_of_mem f hx),
      smul_eq_mul] at ht
    exact ht
  have hsum := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sum_mul,mul_comm k] at hsum
  change P.card*k ≤ cost P*k at hsum
  exact (not_lt.mpr hsum) (Nat.mul_lt_mul_of_pos_right hb (by omega))

def heavy (P : Family k) (i : Fin k) :=
  (axis P i).filter fun b =>
    ((axis P i).card-1) * (views P i).card < (axis P i).card * (part P i b).card

theorem dominates {P : Family k} (hp : proper P) {i j : Fin k} (hne : j ≠ i)
    {b : ℕ} (hb : b ∈ heavy P i) : (part P j b).card < (part P i b).card := by
  let V := views P i
  let W := views (part P i b) i
  let D := (V \ W) ×ˢ (axis P i).erase b
  obtain ⟨hc,ht⟩ := mem_filter.mp hb
  have hm : (part P j b).card ≤ D.card := by
    refine card_le_card_of_injOn (fun x => (hide i x, x i)) ?_ ?_
    · intro x hx
      obtain ⟨hx,hj⟩ := mem_filter.mp hx
      apply mem_product.mpr
      refine ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ hx,?_⟩,mem_erase.mpr
        ⟨fun hi => hne (hp x hx (hj.trans hi.symm)),mem_image_of_mem (fun z => z i) hx⟩⟩
      intro hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      obtain ⟨hy,hi⟩ := mem_filter.mp hy
      have hxy : y j = x j := by simpa [hide,hne] using congrFun he j
      exact hne (hp y hy (hxy.trans (hj.trans hi.symm)))
    · intro x _ y _ h
      exact eq_of_hide (i := i) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hs : W ⊆ V := image_mono _ (filter_subset _ _)
  have he := card_sdiff_add_card_eq_card hs
  rw [show W.card = _ from view_inj P i b] at he
  change (V \ W).card + (part P i b).card = (views P i).card at he
  rw [show D = _ from rfl, card_product, card_erase_of_mem hc] at hm
  have hpos := card_pos.mpr (show (axis P i).Nonempty from ⟨b,hc⟩)
  have hsub := Nat.sub_add_cancel hpos
  nlinarith [congrArg (fun t => t * (part P i b).card) hsub,
    congrArg (fun t => ((axis P i).card-1)*t) he]

theorem majority {P : Family k} (hp : proper P) (a : ℕ)
    (h : ∀ i, a ≤ (heavy P i).card) : k*a ≤ (supp P).card := by
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) (heavy P) := by
    intro i _ j _ hij
    exact disjoint_left.mpr (fun _ hi hj =>
      (not_lt.mpr (dominates hp hij hj).le) (dominates hp hij.symm hi))
  have hs : univ.biUnion (heavy P) ⊆ supp P := by
    intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact mem_supp.mpr ⟨x,hx,i,rfl⟩
  have hh := card_le_card hs
  rw [card_biUnion hd] at hh
  exact le_trans (by simpa using (sum_le_sum (s := univ) (fun i _ => h i))) hh

end Book
