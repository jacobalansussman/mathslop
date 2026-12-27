import Book.Reduction

/-! Equality decomposes a minimum ordinary obstruction into a closed cube
and a lower-dimensional minimum. The numerical strictness and extremal
projection theorem appear as separate parameters. -/
namespace Book
open Finset
variable {k d : ℕ}

def Full (P : Family k) : Prop := P = Fintype.piFinset (axis P) ∧ ∀ i, (axis P i).card = k

def Nested : (d : ℕ) → Family d → Prop
  | 0, P => P.card = 1
  | 1, P => P.card = 2
  | d+2, P => ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧
      views P i = views (rest P i b) i ∧
      (layer P i b).card = M (d+1) ∧ bad (layer P i b) ∧ Nested (d+1) (layer P i b)

structure RigidityInputs (F : ℕ → ℕ → ℕ) : Prop where
  ordinary : ∀ d, 1 ≤ d → Ordinary d (F d)
  closedCube : ∀ k, 2 ≤ k → ∀ P : Family k, P.card = k^k → cost P = P.card → Full P
  strict : ∀ d, 1 ≤ d → ∀ t, Light d (F d) (F (d+1)) (M (d+1)) t → t = M d

theorem minimum_critical {f : ℕ → ℕ} (lo : Ordinary k f) {P : Family k} (hb : bad P)
    (hm : P.card = M k) : Critical P :=
  ⟨hb,fun Q _ hn hq => (not_le.mpr (hm ▸ hn : Q.card < M k)) (lo.first Q hq)⟩

theorem exact_deficit {P : Family k} (hp : Critical P) : cost P + 1 = P.card := by
  obtain ⟨x,hx⟩ := bad_nonempty hp.1
  have h := card_erase_add_one hx
  have hn := hp.2 (P.erase x) (erase_subset _ _) (by omega)
  have hb := hp.1
  have hsub : cost (P.erase x) ≤ cost P :=
    sum_le_sum (fun i _ => card_le_card (image_mono _ (erase_subset _ _)))
  unfold bad at *
  omega

theorem forced_layer {F : ℕ → ℕ → ℕ} (H : RigidityInputs F) (hd : 1 ≤ d)
    {P : Family (d+1)} (hb : bad P) (hm : P.card = M (d+1)) :
    ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ views P i = views (rest P i b) i ∧
      (layer P i b).card = M d ∧ bad (layer P i b) := by
  have h1 := H.ordinary d hd
  have h2 := H.ordinary (d+1) (by omega)
  have hc := minimum_critical h2 hb hm
  obtain ⟨i,b,ht⟩ := some_tiny (P := P) (by rw [hm]; exact M_gt _ (by omega))
  have hl : Light d (F d) (F (d+1)) P.card (part P i b).card :=
    ⟨pos_test h1 h2 hc ht.1,ht.2⟩
  rw [hm] at hl
  have he := H.strict d hd _ hl
  have hm' : (layer P i b).card = M d := (layer_card _ _ _).trans he
  have hlb := layer_bad hc ht.1
  have hcl := exact_deficit (minimum_critical h1 hlb hm')
  have hcp := exact_deficit hc
  have hsum := split_card P i b
  have hh := cut_exact P i b
  have hi : views (rest P i b) i ⊆ views P i := image_mono _ (filter_subset _ _)
  have hh' := card_le_card hi
  have hM : M (d+1) = (d+1)^(d+1) + M d := rfl
  have hR : (rest P i b).card = (d+1)^(d+1) := by omega
  have hnr : ¬ bad (rest P i b) := fun h =>
    (not_le.mpr (hR.trans_lt (M_gt _ (by omega)))) (h2.first _ h)
  unfold bad at hnr
  exact ⟨i,b,ht.1,H.closedCube _ (by omega) _ hR (by omega),
    (eq_of_subset_of_card_le hi (by omega)).symm,hm',hlb⟩

theorem ordinary_shape {F : ℕ → ℕ → ℕ} (H : RigidityInputs F)
    (k : ℕ) (hk : 1 ≤ k) (P : Family k) (hb : bad P) (hm : P.card = M k) :
    Nested k P := by
  induction k with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact hm
    | succ n =>
      obtain ⟨i,b,hi,hf,hv,hl,hlb⟩ := forced_layer H (by omega) hb hm
      exact ⟨i,b,hi,hf,hv,hl,hlb,ih (by omega) _ hlb hl⟩

theorem full_colors {P : Family k} (hp : proper P) (hf : Full P) :
    (supp P).card = k^2 := by
  have hu : univ.biUnion (axis P) = supp P := by
    ext b
    simp only [axis,mem_biUnion,mem_univ,true_and,mem_image,mem_supp]
    constructor
    · rintro ⟨i,x,hx,e⟩; exact ⟨x,hx,i,e⟩
    · rintro ⟨x,hx,i,e⟩; exact ⟨i,x,hx,e⟩
  have hs : P.card = k^k := by
    calc
      P.card = (Fintype.piFinset (axis P)).card := congrArg Finset.card hf.1
      _ = _ := by simp [Fintype.card_piFinset,hf.2]
  have hpos : 0 < k^(k-2) := by
    by_cases hk : k = 0
    · simp [hk]
    · positivity
  have hD := dense_disjoint hp hf.2 (by omega)
  rw [← hu,card_biUnion hD]
  simp [hf.2,pow_two]

theorem proper_shape (H : Inputs) (E : RigidityInputs H.F) (hk : 3 ≤ d+1)
    {P : Family (d+1)} (hp : proper P) (hb : bad P) (hs : P.card + (supp P).card ≤ C (d+1)) :
    Nested (d+1) P ∧
    ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ b ∈ supp (rest P i b) ∧
      b ∉ supp (layer P i b) ∧ views P i = views (rest P i b) i ∧
      (layer P i b).card = M d ∧ bad (layer P i b) ∧ Nested d (layer P i b) := by
  have ⟨hm,hc⟩ := extremal H hk hp hb hs
  obtain ⟨i,b,hi,hf,hv,hl,hlb⟩ := forced_layer E (by omega) hb hm
  have sub : rest P i b ⊆ P := filter_subset _ _
  have he := full_colors (fun x hx => hp x (sub hx)) hf
  have he' : supp (rest P i b) = supp P := eq_of_subset_of_card_le (supp_mono sub) (by omega)
  refine ⟨ordinary_shape E _ (by omega) _ hb hm,i,b,hi,hf,?_,?_,hv,hl,hlb,
    ordinary_shape E _ (by omega) _ hlb hl⟩
  · obtain ⟨x,hx,hix⟩ := mem_image.mp hi
    rw [he']
    exact mem_supp.mpr ⟨x,hx,i,hix⟩
  · intro ht
    obtain ⟨y,hy,j,hj⟩ := mem_supp.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    exact i.succAbove_ne j (hp x hx (hj.trans hix.symm))

end Book
