import Book.Uniform
import Book.Converse
/-! Equality from the two numerical faces alone. No finite tests occur
in this module. -/
namespace Book.Iso
open Finset
variable {d u : ℕ} {P : Family (d+1)}

theorem loss (d : ℕ) (hd : 1 ≤ d) (hu : u ≤ (d+1)^d) :
    u + (d+1) * ((d+1)^(d+1)-u) ≤ (d+1)*proj (d+1) ((d+1)^(d+1)-u) := by
  let v := (d+1)^d
  let K := (d+1)^(d+1)
  have h0 : v ≤ K := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : u ≤ v := hu
  have h2 := ratio (cube_closed d (b:=d+1) (by omega)) (t:=v-u) (Nat.sub_le _ _)
  have h3 : d*(v-u) ≤ (d+1)*proj d (v-u) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (d+1)^d)
    have h4 := Nat.mul_le_mul_left (d+1) h2
    have h5 := congrArg (fun z => (v-u)*z) (sphere d (by omega : 0 < d+1))
    linarith only [h4,h5]
  have h6 := back d (by omega : 2 ≤ d+1) hu
  rw [cube_proj _ (by omega)] at h6
  have h7 := sphere d (by omega : 0 < d+1)
  have h8 : K-u+u=K := Nat.sub_add_cancel (h1.trans h0)
  have h9 : v-u+u=v := Nat.sub_add_cancel h1
  change u+(d+1)*(K-u) ≤ (d+1)*proj (d+1) (K-u)
  change proj (d+1) (K-u)+proj d v = K+proj d (v-u) at h6
  change (d+1)*proj d v = d*v at h7
  linarith only [congrArg (fun z => (d+1)*z) h6, h7, h3,
    congrArg (fun z => (d+1)*z) h8,congrArg (fun z => d*z) h9]

theorem separated (hd : 3 ≤ d) (hu : M d ≤ 2*u) (hu' : u ≤ M d) :
    M (d+1) ≤ proj d (M d) + proj d u + proj (d+1) (M (d+1)-M d-u) := by
  have hh : 2*(d+1) < M d := by
    have h0 : d^2 ≤ d^d := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 := M_gt d (by omega)
    nlinarith
  have huv := hu'.trans (room d)
  have hpow := huv.trans (Nat.pow_le_pow_right (n:=d+1) (by omega) (Nat.le_succ d))
  have hg : (d+1)^(d+1)-u+2 ≤ proj (d+1) ((d+1)^(d+1)-u) := by
    by_contra! h
    have h0 := Nat.mul_le_mul_left (d+1) (show proj (d+1) ((d+1)^(d+1)-u) ≤ (d+1)^(d+1)-u+1 by omega)
    rw [mul_add,mul_one] at h0
    have h1 := loss d (by omega) huv
    omega
  have h1 := M_cost d
  have h2 : u ≤ proj d u + 1 := by
    rcases hu'.eq_or_lt with rfl|h
    · omega
    · have := minimum d u h;omega
  rw [M,Nat.add_sub_cancel]
  omega

theorem layer_exact (hd : 3 ≤ d) (hb : bad P) (hm : P.card = M (d+1)) :
    ∃ i b, b ∈ axis P i ∧ Full (rest P i b) ∧ views P i = views (rest P i b) i ∧
      (layer P i b).card = M d ∧ bad (layer P i b) := by
  have lo := ordinary d (by omega)
  have hi := ordinary (d+1) (by omega)
  have hc := minimum_critical hi hb hm
  obtain ⟨i,b,ht⟩ := some_tiny (P := P) (by rw [hm]; exact M_gt _ (by omega))
  have all_eq (j) (a) (ha : Tiny P j a) : (part P j a).card=M d := by
    apply strict _ (by omega)
    rw [← hm]
    exact ⟨pos_test lo hi hc ha.1,ha.2⟩
  have he := all_eq i b ht
  have hu : ∀ j a, Tiny P j a → j=i ∧ a=b := by
    intro j a ha
    by_contra h
    have hv := overlap hc i j b a (fun e => h ⟨e.1.symm,e.2.symm⟩)
    have hu' : (part (rest P i b) j a).card ≤ (part P j a).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,e⟩
    rw [all_eq _ _ ha] at hv hu'
    have hs := split_card P i b
    have hs' := split_card (rest P i b) j a
    have hx := separated hd hv hu'
    rw [show M (d+1)-M d-(part (rest P i b) j a).card =
      (rest (rest P i b) j a).card by omega] at hx
    have h1 := lo.lower (layer P i b)
    have h2 := lo.lower (layer (rest P i b) j a)
    have h3 := hi.lower (rest (rest P i b) j a)
    rw [layer_card,he] at h1
    rw [layer_card] at h2
    have h4 := cut (rest P i b) j a
    have h5 := (cut P i b).trans_lt hc.1
    omega
  have hm' : (layer P i b).card = M d := (layer_card _ _ _).trans he
  have hlb := layer_bad hc ht.1
  have hcl := exact_deficit (minimum_critical lo hlb hm')
  have hcp := exact_deficit hc
  have hsum := split_card P i b
  have hh := cut_exact P i b
  have hsub : views (rest P i b) i ⊆ views P i := image_mono _ (filter_subset _ _)
  have hh' := card_le_card hsub
  have hM : M (d+1) = (d+1)^(d+1) + M d := rfl
  have hR : (rest P i b).card = (d+1)^(d+1) := by omega
  have hnr : ¬ bad (rest P i b) := fun h =>
    (not_le.mpr (hR.trans_lt (M_gt _ (by omega)))) (hi.first _ h)
  unfold bad at hnr
  have hf := dense_full (by omega) (leftover_axes hu)
    (by rw [hR]; exact Nat.lt_add_of_pos_right (by positivity))
  have hfull : Full (rest P i b) := by
    refine ⟨eq_of_subset_of_card_le (grid_subset _) ?_,hf⟩
    simp [Fintype.card_piFinset,hf,hR]
  exact ⟨i,b,ht.1,hfull,(eq_of_subset_of_card_le hsub (by omega)).symm,hm',hlb⟩

theorem nested (k : ℕ) (hk : 2 ≤ k) (T : Family k) (hb : bad T) (hm : T.card = M k) :
    Nested k T := by
  induction k with
  | zero => omega
  | succ d ih =>
    by_cases hd : d=1
    · subst d;exact plane_box _ hm hb
    by_cases h3 : d=2
    · subst d
      obtain ⟨i,b,hi,hf,hv,hl,hlb,hn⟩ := shape33 hb hm
      exact ⟨i,b,hi,hf,hv,hl,hlb,hn⟩
    obtain ⟨i,b,hi,hf,hv,hl,hlb⟩ := layer_exact (by omega) hb hm
    obtain _|d := d
    · omega
    · exact ⟨i,b,hi,hf,hv,hl,hlb,ih (by omega) _ hlb hl⟩

theorem pattern_of_size (hk : 3 ≤ d+1) (h : Optimal P) (hm : P.card = M (d+1)) : Pattern P := by
  by_cases hd : d = 2
  · subst d;exact (iff_three _).mp h
  obtain ⟨hp,hb,hs⟩ := h
  obtain ⟨i,b,hi,hf,hv,hl,hlb⟩ := layer_exact (by omega) hb hm
  have sub : rest P i b ⊆ P := filter_subset _ _
  have hpr : proper (rest P i b) := fun x hx => hp x (sub hx)
  have he := full_colors hpr hf
  unfold C at hs
  have he' : supp (rest P i b) = supp P := eq_of_subset_of_card_le (supp_mono sub) (by omega)
  refine ⟨i,b,hi,hf,hpr,?_,?_,hv,hl,hlb⟩
  · obtain ⟨x,hx,hix⟩ := mem_image.mp hi
    rw [he']
    exact mem_supp.mpr ⟨x,hx,i,hix⟩
  · intro ht
    obtain ⟨y,hy,j,hj⟩ := mem_supp.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    exact i.succAbove_ne j (hp x hx (hj.trans hix.symm))

theorem high_minima (hk : 7 ≤ d+1) (hp : proper P) (hb : bad P)
    (hs : P.card+(supp P).card ≤ C (d+1)) :
    P.card = M (d+1) ∧ (supp P).card = (d+1)^2 := by
  obtain ⟨Q,hq,hc⟩ := critical_sub hb
  have h1 := card_le_card hq
  have h2 := card_le_card (supp_mono hq)
  have hm := (ordinary _ (by omega : 1 ≤ d+1)).first _ hc.1
  have hsize : Q.card+(supp Q).card ≤ C (d+1) := by omega
  have hpq : proper Q := fun x hx => hp x (hq hx)
  have hr : InRange (d+1) Q.card := ⟨hm,by have := colors_min hpq hc.1;omega⟩
  have hh := large_colors (d:=d) (by omega) (ordinary _ (by omega)) (ordinary _ (by omega))
    (budget_of_frames (frame d (by omega))) hpq hc hr
  unfold C at hs
  omega

end Book.Iso

namespace Book
theorem value_ge_seven (k : ℕ) (hk : 7 ≤ k) : Eventual k (C k) := by
  cases k with
  | zero => omega
  | succ d => exact finite_game (by omega) (Iso.high_minima hk)

theorem shape_ge_seven {d : ℕ} (hk : 7 ≤ d+1) (P : Family (d+1)) :
    Optimal P ↔ Pattern P :=
  ⟨fun h => Iso.pattern_of_size (by omega) h (Iso.high_minima hk h.1 h.2.1 h.2.2).1,
    pattern_optimal⟩
end Book
