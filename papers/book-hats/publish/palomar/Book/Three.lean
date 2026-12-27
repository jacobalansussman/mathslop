import Mathlib.Tactic.Zify
import Book.Colors
import Book.Build
open Finset
namespace Book

theorem planar (P : Family 2) : 4*P.card ≤ cost P * cost P := by
  let A := views P 0
  let B := views P 1
  have hm : P.card ≤ (A ×ˢ B).card := by
    refine card_le_card_of_injOn (fun x => (hide 0 x, hide 1 x)) ?_ ?_
    · exact fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    · intro x _ y _ h
      apply eq_of_hide (i := 0) (congrArg Prod.fst h)
      have e : hide 1 x = hide 1 y := congrArg Prod.snd h
      simpa [hide] using congrFun e 0
  rw [card_product] at hm
  have he : cost P = A.card + B.card := by simp [cost,Fin.sum_univ_two,A,B,views]
  rw [he]
  zify at hm ⊢
  nlinarith [sq_nonneg ((A.card : ℤ)-B.card)]

theorem plane_min {P : Family 2} (h : bad P) : 5 ≤ cost P ∧ 6 ≤ P.card := by
  have hh := planar P
  unfold bad at h
  by_contra! hn
  have h4 : cost P ≤ 4 := by omega
  nlinarith

/-- An affine lower bound for every possible planar slice up to size r. -/
def Line (d r a : ℕ) : Prop := ∀ t c : ℕ, t ≤ r → 5 ≤ c → 4*t ≤ c*c → t+a ≤ d*c+36

theorem line_of_table {d r a : ℕ} (h : r+a ≤ d*11+36)
    (h5 : min r 6+a ≤ d*5+36) (h6 : min r 9+a ≤ d*6+36)
    (h7 : min r 12+a ≤ d*7+36) (h8 : min r 16+a ≤ d*8+36)
    (h9 : min r 20+a ≤ d*9+36) (h10 : min r 25+a ≤ d*10+36) : Line d r a := by
  intro t c ht hc he
  by_cases hh : 11 ≤ c
  · exact le_trans (Nat.add_le_add_right ht _) (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left d hh) _))
  have : c ≤ 10 := by omega
  interval_cases c <;> omega

/-- Dual certificate. Large parts get the weaker of the two affine estimates. -/
def Cert (m l p u : ℕ) : Prop :=
  ∃ d a v r : ℕ, 1 ≤ d ∧ a ≤ v ∧ Line d p a ∧
    (∀ t : ℕ, l*t ≤ (l-1)*p → t ≤ r) ∧ Line d r v ∧
    d*(m-1) + 36*l + (v-a)*u < d*p + (m-1) + 1 + v*l

theorem from_cert {P : Family 3} (h : Critical P) (i : Fin 3) {m u : ℕ}
    (hm : P.card ≤ m)
    (hc : Cert m (axis P i).card (views P i).card u) : u < (heavy P i).card := by
  by_contra! hn
  rcases hc with ⟨d,a,v,r,hd,hav,h1,h2,h3,h4⟩
  let S := axis P i
  let t (b : ℕ) := (part P i b).card
  let f (b : ℕ) := cost (layer P i b)
  let G (b : ℕ) := (S.card-1)*(views P i).card < S.card*t b
  have hb : (views P i).card + ∑ b ∈ S, f b < P.card := (slice_cost P i).symm.trans_lt h.1
  have ht : ∑ b ∈ S, t b = P.card := part_sum P i
  have he : ∀ b ∈ S, t b + v ≤ d*f b + 36 + (if G b then (v-a) else 0) := by
    intro b hb
    have h5 := (plane_min (layer_bad h hb)).1
    have hsq := planar (layer P i b)
    rw [layer_card] at hsq
    by_cases hg : G b
    · have hL := h1 (t b) (f b) (part_le _ _ _) h5 hsq
      rw [if_pos hg]
      omega
    · rw [if_neg hg,Nat.add_zero]
      exact h3 (t b) (f b) (h2 _ (le_of_not_gt hg)) h5 hsq
  have hsum := sum_le_sum he
  rw [sum_add_distrib,ht,sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
      ← mul_sum,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at hsum
  have hhu : (S.filter G).card ≤ u := hn
  have hu := Nat.mul_le_mul_right (v-a) hhu
  have hh := Nat.mul_le_mul_left d hb
  have hmp : 1 ≤ P.card := by omega
  change d*(m-1) + 36*S.card + (v-a)*u <
    d*(views P i).card + (m-1) + 1 + v*S.card at h4
  have hp : m-1+1 = m := by omega
  nlinarith [Nat.mul_le_mul_left d (show (views P i).card + ∑ b ∈ S, f b + 1 ≤ P.card from hb),
    Nat.mul_le_mul_left d hp.le, Nat.mul_le_mul_left d hp.ge,
    Nat.mul_le_mul_right (m-P.card) hd, Nat.sub_add_cancel hm,
    congrArg (d * ·) (Nat.sub_add_cancel hm)]

set_option maxHeartbeats 3000000 in
-- start of generated certificate table
theorem smCases (m l p u : ℕ) (hl : 2 ≤ l) (hp : 6 ≤ p)
    (hv : p+5*l < m) (h : (m = 32 ∧ u = l) ∨ (m = 36 ∧ u = 2)) :
    Cert m l p u := by
  have hh : l ≤ 5 := by omega
  rcases h with ⟨rfl,hu⟩ | ⟨rfl,hu⟩ <;> subst u
  · interval_cases l
    · by_cases hh0 : p ≤ 10
      · refine ⟨1,33,36,5,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 13
      · refine ⟨1,31,35,6,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh2 : p ≤ 15
      · refine ⟨1,29,35,7,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨3,43,45,10,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
    · by_cases hh0 : p ≤ 8
      · refine ⟨1,34,36,5,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 10
      · refine ⟨1,33,35,6,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh2 : p ≤ 11
      · refine ⟨2,39,40,7,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh3 : p ≤ 15
      · refine ⟨3,45,45,10,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨2,36,39,10,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
    · by_cases hh0 : p ≤ 7
      · refine ⟨1,35,36,5,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 8
      · refine ⟨1,34,35,6,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨3,45,45,8,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
    · refine ⟨1,35,37,4,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
  · interval_cases l
    · by_cases hh0 : p ≤ 10
      · refine ⟨1,33,36,5,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 13
      · refine ⟨1,31,35,6,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh2 : p ≤ 15
      · refine ⟨1,29,35,7,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh3 : p ≤ 17
      · refine ⟨1,28,34,8,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh4 : p ≤ 19
      · refine ⟨3,44,45,9,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨3,41,45,12,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
    · by_cases hh0 : p ≤ 8
      · refine ⟨1,34,36,5,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 11
      · refine ⟨1,32,35,7,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh2 : p ≤ 13
      · refine ⟨1,31,34,8,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh3 : p ≤ 14
      · refine ⟨2,38,39,9,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh4 : p ≤ 19
      · refine ⟨3,44,45,12,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨2,34,38,13,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
    · by_cases hh0 : p ≤ 8
      · refine ⟨1,34,35,6,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 10
      · refine ⟨1,33,35,7,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh2 : p ≤ 11
      · refine ⟨2,39,40,8,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨3,45,45,11,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega
    · by_cases hh0 : p ≤ 7
      · refine ⟨1,35,36,5,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      by_cases hh1 : p ≤ 8
      · refine ⟨1,34,35,6,by decide,by decide,?_,?_,?_,?_⟩
        · apply line_of_table <;> omega
        · intro t ht; omega
        · apply line_of_table <;> decide
        · omega
      refine ⟨2,39,40,8,by decide,by decide,?_,?_,?_,?_⟩
      · apply line_of_table <;> omega
      · intro t ht; omega
      · apply line_of_table <;> decide
      · omega

theorem basic_3 {P : Family 3} (hc : Critical P) (i : Fin 3) :
    2 ≤ (axis P i).card ∧ 6 ≤ (views P i).card ∧
    (views P i).card + 5 * (axis P i).card < P.card := by
  have hb := (slice_cost P i).symm.trans_lt hc.1
  have h : ∀ b ∈ axis P i, 5 ≤ cost (layer P i b) ∧ 6 ≤ (part P i b).card := by
    intro b h
    have H := plane_min (layer_bad hc h)
    rwa [layer_card] at H
  have hx := sum_le_sum (fun b hb => (h b hb).1)
  rw [sum_const,smul_eq_mul,mul_comm] at hx
  have hd := sum_le_sum (s := axis P i) (fun b _ => part_le P i b)
  rw [part_sum,sum_const,smul_eq_mul] at hd
  have hl : 2 ≤ (axis P i).card := by
    by_contra! hh
    have ht := Nat.mul_le_mul_right (views P i).card (show (axis P i).card ≤ 1 by omega)
    omega
  obtain ⟨x,hx'⟩ := bad_nonempty hc.1
  exact ⟨hl,((h (x i) (mem_image_of_mem (fun y => y i) hx')).2).trans (part_le _ _ _), by omega⟩

theorem ordinary_three {P : Family 3} (h : Critical P) : 33 ≤ P.card := by
  by_contra! hm
  have ⟨hl,hp,hv⟩ := basic_3 h 0
  have ht := from_cert h 0 (show P.card ≤ 32 by omega)
    (smCases _ _ _ _ hl hp (by omega) (Or.inl ⟨rfl,rfl⟩))
  exact (not_lt.mpr (card_le_card (filter_subset _ _))) ht

theorem exact_three {P : Family 3} (hp : proper P) (hb : bad P) :
    C 3 ≤ P.card + (supp P).card := by
  obtain ⟨Q,hs,hc⟩ := critical_sub hb
  have hq : proper Q := fun x hx => hp x (hs hx)
  have hm := ordinary_three hc
  have hn := colors_min hq hc.1
  have h1 := card_le_card hs
  have h2 := card_le_card (supp_mono hs)
  change 42 ≤ _
  by_cases hu : Q.card ≤ 36
  · have hi : ∀ i, 3 ≤ (heavy Q i).card := by
      intro i
      have ⟨hl,hp',hv⟩ := basic_3 hc i
      exact from_cert hc i hu (smCases _ _ _ _ hl hp' (by omega) (Or.inr ⟨rfl,rfl⟩))
    have hh := majority hq 3 hi
    omega
  · omega

theorem three : Eventual 3 42 := by
  obtain ⟨N,h⟩ := win_eventually (k := 3) (q := 42) (fun _ => exact_three)
  exact ⟨N,fun n hn => ⟨h n hn,fun _ ht => upper (by decide) ht n⟩⟩

end Book
