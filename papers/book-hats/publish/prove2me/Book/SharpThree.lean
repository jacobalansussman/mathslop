import Book.Rigidity
open Finset
namespace Book

/-- Independently of any projection theorem, the least projection sum
on 25, 26 or 27 triples is at least 27. -/
theorem near_cube (P : Family 3) (hm : 25 ≤ P.card) (hp : cost P ≤ 27) (i : Fin 3) :
    9 ≤ (views P i).card ∨ (cost P = 27 ∧ P.card < 27) := by
  by_cases h : 9 ≤ (views P i).card
  · exact Or.inl h
  right
  let p := (views P i).card
  let a := axis P i
  let t (b : ℕ) := (part P i b).card
  let c (b : ℕ) := cost (layer P i b)
  have h1 : ∀ b ∈ a, t b ≤ p ∧ 4*t b ≤ c b*c b := by
    intro b _
    refine ⟨part_le _ _ _,?_⟩
    simpa [layer_card,t,c] using planar (layer P i b)
  have aux (u v : ℕ) (hline : ∀ x y : ℕ, x ≤ p → 4*x ≤ y*y → u*x ≤ v*y) :
      u*P.card + v*p ≤ v*cost P := by
    have hh := sum_le_sum (s := a) (fun b hb =>
      hline (t b) (c b) (h1 b hb).1 (h1 b hb).2)
    rw [← mul_sum,← mul_sum,show a.sum t = P.card from part_sum P i] at hh
    have eq : cost P = p + a.sum c := slice_cost _ _
    rw [eq,mul_add,add_comm (v*p)]
    exact Nat.add_le_add_right hh _
  have hp8 : p ≤ 8 := Nat.le_of_not_gt h
  by_cases h8 : p = 8
  · have := aux 3 4 (by
      intro x y hx hxy
      by_cases hy : 6 ≤ y
      · omega
      have : y ≤ 5 := by omega
      interval_cases y <;> omega)
    omega
  by_cases h6 : 6 ≤ p
  · have := aux 5 6 (by
      intro x y hx hxy
      by_cases hy : 6 ≤ y
      · omega
      have : y ≤ 5 := by omega
      interval_cases y <;> omega)
    omega
  by_cases h3 : 3 ≤ p
  · have := aux 1 1 (by
      intro x y hx hxy
      by_cases hy : 5 ≤ y
      · omega
      have : y ≤ 4 := by omega
      interval_cases y <;> omega)
    omega
  have := aux 3 2 (by
    intro x y hx hxy
    by_cases hy : 3 ≤ y
    · omega
    have : y ≤ 2 := by omega
    interval_cases y <;> omega)
  omega

theorem cube_cost (P : Family 3) (hm : 25 ≤ P.card) : 27 ≤ cost P := by
  by_contra! h
  have aux (i : Fin 3) : 9 ≤ (views P i).card :=
    (near_cube P hm h.le i).resolve_right (by omega)
  have hh := sum_le_sum (s := univ) (fun i _ => aux i)
  change (∑ _i : Fin 3, 9) ≤ cost P at hh
  simp at hh
  omega

theorem cube_three (P : Family 3) (hm : P.card = 27) (hc : cost P ≤ 27) :
    Full P := by
  have aux (i : Fin 3) : 9 ≤ (views P i).card :=
    (near_cube P (by omega) hc i).resolve_right (by omega)
  have he (i : Fin 3) : (views P i).card = 9 := by
    by_contra! he
    have h := sum_lt_sum (s := univ) (f := fun _ => 9) (g := fun j => (views P j).card)
      (fun j _ => aux j) ⟨i,mem_univ _,lt_of_le_of_ne (aux i) (Ne.symm he)⟩
    change (∑ _i : Fin 3, 9) < cost P at h
    simp at h
    omega
  have ha (i : Fin 3) : (axis P i).card = 3 := by
    let t (b : ℕ) := (part P i b).card
    let c (b : ℕ) := cost (layer P i b)
    have h (b : ℕ) (hb : b ∈ axis P i) : 2*t b ≤ 3*c b ∧ (t b < 9 → 2*t b < 3*c b) := by
      have ht : t b ≤ 9 := (part_le _ _ _).trans_eq (he i)
      have ht' : 0 < t b := part_pos hb
      have hv : 4*t b ≤ c b*c b := by simpa [t,c,layer_card] using planar (layer P i b)
      by_cases hy : 6 ≤ c b
      · omega
      have hl : c b ≤ 5 := by omega
      generalize c b = z at *
      interval_cases z <;> omega
    have ht (b : ℕ) (hb : b ∈ axis P i) : t b = 9 := by
      have hh : t b ≤ 9 := (part_le _ _ _).trans_eq (he i)
      by_contra! hne
      have hu := sum_lt_sum (s := axis P i) (f := fun z => 2*t z) (g := fun z => 3*c z)
        (fun z hz => (h z hz).1) ⟨b,hb,(h b hb).2 (by omega)⟩
      rw [← mul_sum,← mul_sum,show (axis P i).sum t = P.card from part_sum P i] at hu
      have eq : cost P = (views P i).card + (axis P i).sum c := slice_cost P i
      rw [he] at eq
      change 2*P.card < 3*(axis P i).sum c at hu
      omega
    have hs : (axis P i).sum t = P.card := part_sum P i
    rw [sum_const_nat ht] at hs
    omega
  exact ⟨eq_of_subset_of_card_le (grid_subset P) (by simp [Fintype.card_piFinset,ha,hm]),ha⟩

theorem plane_box (P : Family 2) (hm : P.card = 6) (hb : bad P) : Nested 2 P := by
  have h1 : (axis P 0).card + (axis P 1).card ≤ 5 := by
    have ha : ∀ i j : Fin 2, i ≠ j → (axis P i).card ≤ (views P j).card := by
      intro i j hij
      apply card_le_card_of_surjOn (fun x => x i)
      intro b h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨hide j x,mem_image_of_mem _ hx,by simp [hide,hij]⟩
    have hc : (views P 0).card + (views P 1).card < 6 := by
      simpa [bad,cost,views,Fin.sum_univ_two,hm] using hb
    have := ha 0 1 (by decide)
    have := ha 1 0 (by decide)
    omega
  have h2 := card_le_card (grid_subset P)
  rw [Fintype.card_piFinset,Fin.prod_univ_two,hm] at h2
  have hl : (axis P 0).card * (axis P 1).card = 6 ∧
      ((axis P 0).card = 3 ∨ (axis P 1).card = 3) := by
    generalize (axis P 0).card = a at *
    have : a ≤ 5 := by omega
    interval_cases a <;> omega
  have he := eq_of_subset_of_card_le (grid_subset P)
    (by rw [Fintype.card_piFinset,Fin.prod_univ_two,hm,hl.1])
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, (axis P i).card = 3 := by
    rcases hl.2 with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have ho (j : Fin 2) (hj : j ≠ i) : (axis P j).card = 2 := by
    have eq : (axis P i).card * (axis P j).card = 6 := by
      have hh : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hl.1
      · rw [mul_comm]; exact hl.1
    rw [hi] at eq
    omega
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < (axis P i).card by omega)
  have ht : ∀ z ∈ axis P i, (part P i z).card ≥ 2 := by
    intro z hz
    let j := i.succAbove (0 : Fin 1)
    have hj : j ≠ i := i.succAbove_ne _
    refine (ho j hj).symm.le.trans ?_
    apply card_le_card_of_surjOn (fun x => x j)
    intro c hc
    let x : Row 2 := fun t => if t = i then z else c
    refine ⟨x,mem_filter.mpr ⟨?_,by simp [x]⟩,by simp [x,hj]⟩
    rw [he]
    apply Fintype.mem_piFinset.mpr
    intro t
    by_cases hit : t = i
    · simpa [x,hit] using hz
    · have hjt : t = j := by omega
      simpa [x,hit,hjt,hj] using hc
  have hb2 : (part P i b).card = 2 := by
    by_contra! hh
    have hlt := sum_lt_sum (s := axis P i) (f := fun _ => 2)
      (g := fun z => (part P i z).card) ht ⟨b,hb',by change 2 < (part P i b).card; have := ht b hb'; omega⟩
    rw [part_sum,sum_const,smul_eq_mul,hi,hm] at hlt
    omega
  have hs := split_card P i b
  have hr : (rest P i b).card = 4 := by omega
  have ha (j : Fin 2) : (axis (rest P i b) j).card ≤ 2 := by
    by_cases hj : j = i
    · subst j
      have hh : axis (rest P i b) i ⊆ (axis P i).erase b := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨hx,hn⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨hn,mem_image_of_mem (fun x => x i) hx⟩
      exact (card_le_card hh).trans (by rw [card_erase_of_mem hb',hi])
    · exact le_trans (card_le_card (image_mono _ (filter_subset _ _))) (ho j hj).le
  have hf := dense_full (by decide) ha (by rw [hr]; decide)
  have hsub : views (rest P i b) i ⊆ views P i := image_mono _ (filter_subset _ _)
  have hne : ∃ a ∈ axis P i, a ≠ b := by
    by_contra! h
    have he' : (axis P i).card ≤ 1 := card_le_one.mpr fun a ha c hc => (h a ha).trans (h c hc).symm
    omega
  obtain ⟨a,ha',hab⟩ := hne
  have hv : views P i = views (rest P i b) i := by
    apply Subset.antisymm _ hsub
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    let y : Row 2 := fun j => if j = i then a else x j
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨?_,by simp [y,hab]⟩,?_⟩
    · rw [he]
      apply Fintype.mem_piFinset.mpr
      intro j
      by_cases hji : j = i
      · simpa [y,hji] using ha'
      · simpa [y,hji,axis] using mem_image_of_mem (fun x => x j) hx
    · funext j; by_cases hji : j = i <;> simp [hide,y,hji]
  have hly : (layer P i b).card = 2 := (layer_card _ _ _).trans hb2
  refine ⟨i,b,hb',⟨eq_of_subset_of_card_le (grid_subset _) (by
    simp [Fintype.card_piFinset,hf,hr]),hf⟩,hv,hly,?_,hly⟩
  change cost (layer P i b) < (layer P i b).card
  rw [hly,cost,Fin.sum_univ_one]
  have hh : ((layer P i b).image (hide 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    funext j
    simp [hide,Subsingleton.elim j (0 : Fin 1)]
  omega

end Book
