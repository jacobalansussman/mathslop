import Book.Colors
open Finset
namespace Book
variable {k : ℕ}

def Tiny (P : Family k) (i : Fin k) (b : ℕ) : Prop :=
  b ∈ axis P i ∧ (k+1)*(part P i b).card ≤ P.card

theorem grid_subset (P : Family k) : P ⊆ Fintype.piFinset (axis P) :=
  fun _ hx => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun y => y i) hx

theorem some_tiny {P : Family k} (h : k^k < P.card) :
    ∃ i b, Tiny P i b := by
  have ha : ∃ i, k < (axis P i).card := by
    by_contra! hc
    have hh := card_le_card (grid_subset P)
    rw [Fintype.card_piFinset] at hh
    exact (not_le.mpr h) (hh.trans (by simpa using prod_le_pow_card univ (fun i => (axis P i).card) k (fun i _ => hc i)))
  obtain ⟨i,hi⟩ := ha
  by_contra! hh
  have hi' : (axis P i).Nonempty := card_pos.mp (by omega)
  have ht := sum_lt_sum_of_nonempty hi' (f := fun _ => P.card)
    (g := fun b => (k+1)*(part P i b).card)
    (fun b hb => lt_of_not_ge (fun hl => hh i b ⟨hb,hl⟩))
  rw [sum_const, smul_eq_mul, ← mul_sum, part_sum] at ht
  exact (not_le.mpr ht) (Nat.mul_le_mul_right _ hi)

theorem leftover_axes {P : Family k} {i : Fin k} {b : ℕ}
    (unique : ∀ j c, Tiny P j c → j = i ∧ c = b) (j : Fin k) :
    (axis (rest P i b) j).card ≤ k := by
  by_contra! hl
  let A := axis (rest P i b) j
  have hsub : A ⊆ axis P j := image_mono _ (filter_subset _ _)
  have hv (c : ℕ) (hc : c ∈ A) : P.card < (k+1)*(part P j c).card := by
    by_contra! hle
    obtain ⟨rfl,rfl⟩ := unique j c ⟨hsub hc,hle⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hx).2 rfl
  have hn : A.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt hl)
  have hh := sum_lt_sum_of_nonempty hn (f := fun _ => P.card)
    (g := fun c => (k+1)*(part P j c).card) hv
  rw [sum_const,smul_eq_mul,← mul_sum] at hh
  have h := sum_le_sum_of_subset_of_nonneg (f := fun c => (part P j c).card)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [part_sum] at h
  exact (not_le.mpr hh) (Nat.mul_le_mul hl h)

theorem overlap {P : Family k} (hc : Critical P) (i j : Fin k) (a b : ℕ)
    (hne : ¬ (i = j ∧ a = b)) :
    (part P j b).card ≤ 2*(part (rest P i a) j b).card := by
  let A := part (part P j b) i a
  let B := part (rest P i a) j b
  have hAB : A.card ≤ B.card := by
    rw [← view_inj (part P j b) i a]
    refine le_trans (b := (views B i).card) (card_le_card ?_) card_image_le
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    have hij : j ≠ i := by
      rintro rfl
      exact hne ⟨rfl,hi.symm.trans hj⟩
    obtain ⟨y,hy,he,hn⟩ := alternate hc hx i
    have hxy : y j = x j := by simpa [hide,hij] using congrFun he j
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,by rwa [← hi]⟩,hxy.trans hj⟩,he⟩
  have hre : rest (part P j b) i a = B := by
    ext x
    simp [B,rest,part,and_comm,and_left_comm]
  have hh := split_card (part P j b) i a
  rw [hre] at hh
  change A.card + B.card = _ at hh
  change _ ≤ 2*B.card
  omega

theorem dense_full {P : Family k} (hk : 2 ≤ k)
    (ha : ∀ i, (axis P i).card ≤ k) (hd : k^k < P.card + k^(k-2)) :
    ∀ i, (axis P i).card = k := by
  intro i
  apply le_antisymm (ha i)
  by_contra! hl
  have hm := card_le_card (grid_subset P)
  rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)] at hm
  have he := prod_le_pow_card (univ.erase i) (fun j => (axis P j).card) k (fun j _ => ha j)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at he
  have h := hm.trans (Nat.mul_le_mul he (show (axis P i).card ≤ k-1 by omega))
  have h1 : k^k = k^(k-1)*k := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have h2 : k^(k-2) ≤ k^(k-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have heq := congrArg (k^(k-1) * ·) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  simp only [Nat.mul_add,mul_one] at heq
  omega

theorem dense_disjoint {P : Family k} (hp : proper P)
    (ha : ∀ i, (axis P i).card = k) (hd : k^k < P.card + k^(k-2)) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) (axis P) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro b hi hj
  let D (l : Fin k) : Finset ℕ := if l = i ∨ l = j then {b} else axis P l
  let B := Fintype.piFinset D
  have hs : B ⊆ Fintype.piFinset (axis P) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro l
    have hh := Fintype.mem_piFinset.mp hx l
    by_cases he : l = i ∨ l = j
    · have h : x l = b := by simpa [D,he] using hh
      rw [h]
      rcases he with rfl|rfl <;> assumption
    · simpa [D,he] using hh
  have hh : Disjoint P B := by
    apply disjoint_left.mpr
    intro x hx hb
    have hi' : x i = b := by simpa [D] using Fintype.mem_piFinset.mp hb i
    have hj' : x j = b := by simpa [D] using Fintype.mem_piFinset.mp hb j
    exact hij (hp x hx (hi'.trans hj'.symm))
  have hB : B.card = k^(k-2) := by
    have hji : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
    rw [show B = _ from rfl,Fintype.card_piFinset,← prod_erase_mul _ _ (mem_univ i),
        ← prod_erase_mul _ _ hji]
    have he (l : Fin k) (hl : l ∈ (univ.erase i).erase j) : (D l).card = k := by
      obtain ⟨hlj,hli⟩ := mem_erase.mp hl
      simp [D,hlj,(mem_erase.mp hli).1,ha]
    rw [prod_eq_pow_card he,card_erase_of_mem hji,card_erase_of_mem (mem_univ i)]
    simp [D,Nat.sub_sub]
  have h := card_le_card (union_subset (grid_subset P) hs)
  rw [card_union_of_disjoint hh,hB,Fintype.card_piFinset] at h
  simp [ha] at h
  omega

theorem dense_colors {P : Family k} (hk : 2 ≤ k) (hp : proper P)
    (ha : ∀ i, (axis P i).card ≤ k) (hd : k^k < P.card + k^(k-2)) :
    k^2 ≤ (supp P).card := by
  have hf := dense_full hk ha hd
  have h : univ.biUnion (axis P) ⊆ supp P := by
    intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_supp.mpr ⟨x,hx,i,rfl⟩
  have hh := card_le_card h
  rw [card_biUnion (dense_disjoint hp hf hd)] at hh
  simpa [hf,pow_two] using hh

end Book
