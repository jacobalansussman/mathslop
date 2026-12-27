import Book.Knapsack
namespace Book
open Finset
variable {d : ℕ}

theorem tab_get (d N t : ℕ) (h : t ≤ N) : DP.atN (tab d N) t = proj d t := by
  rw [DP.atN,Array.getD_eq_getD_getElem?,tab,List.getElem?_toArray,
    List.getElem?_map,List.getElem?_range (show t < N+1 by omega)]
  rfl

def LowerTo (d n : ℕ) : Prop := ∀ P : Family d, P.card ≤ n → proj d P.card ≤ cost P

theorem lowerTo_one (n : ℕ) : LowerTo 1 n := by
  intro P _
  by_cases h : P.card = 0
  · simp [proj,h]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have h1 : 0 < (P.image (hide 0)).card := card_pos.mpr ⟨_,mem_image_of_mem _ hx⟩
  simpa [cost,proj,h,Fin.sum_univ_one] using h1

theorem lowerTo_succ {n : ℕ} (ih : LowerTo d n) (hc : stepCheck d n = true) :
    LowerTo (d+1) n := by
  intro P hP
  by_cases he : P.card = 0
  · rw [he]
    cases d <;> simp [proj]
  let i : Fin (d+1) := 0
  let A := axis P i
  let w (b : ℕ) := (part P i b).card
  let p := (views P i).card
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  have hp : 0 < p := card_pos.mpr ⟨_,mem_image_of_mem (hide i) hx⟩
  have hp' : p ≤ P.card := card_image_le
  have hw : ∀ b ∈ A, 0 < w b ∧ w b ≤ p := fun b hb => ⟨part_pos hb,part_le P i b⟩
  have heq : (∑ b ∈ A, w b) = P.card := part_sum _ _
  have h1 := DP.run_bound (tab d n) (tab (d+1) n) n p A w hw (heq.le.trans hP)
  rw [heq] at h1
  have h2 := DP.run_valid (f := tab d n) (g := tab (d+1) n) (n := n)
    (j := n) hc hp (hp'.trans hP) hp' hP
  rw [tab_get _ _ _ hP] at h2
  rw [slice_cost P i]
  refine h2.trans (Nat.add_le_add_left (h1.trans ?_) _)
  apply sum_le_sum
  intro b _
  have hly : (layer P i b).card = w b := layer_card _ _ _
  have hw' : w b ≤ n := (part_le P i b).trans (hp'.trans hP)
  rw [tab_get _ _ _ hw',← hly]
  exact ih _ (hly.le.trans hw')

def clipped (d t : ℕ) := if t ≤ limit then proj d t else 0

theorem local_ordinary (h : LowerTo d limit) (hm : minimumCheck d = true)
    (he : M d ≤ limit) : Ordinary d (clipped d) := by
  constructor
  · intro P
    unfold clipped
    split
    · exact h P ‹_›
    · omega
  · intro P hb
    by_contra! ht
    have hw := every_get (p := fun t => decide (t ≤ proj d t)) (a := 0) (b := M d-1)
      hm (Nat.zero_le P.card) (by omega)
    exact (not_le.mpr hb) ((of_decide_eq_true hw).trans (h P (by omega)))

theorem unclip {d m t : ℕ} (hm : m ≤ limit)
    (h : Possible d (clipped d) (clipped (d+1)) m t) :
    Possible d (proj d) (proj (d+1)) m t := by
  have ht := h.2.1.trans hm
  have hu : m-t ≤ limit := by omega
  simpa only [Possible,clipped,if_pos ht,if_pos hu] using h

theorem clip_four (h : FourTable (proj 3) (proj 4)) : FourTable (clipped 3) (clipped 4) := by
  intro m p A t hr hs ht hp
  have hm : m ≤ limit := (Nat.le_add_right m 8).trans
    (hr.2.trans (by decide : C 4 ≤ limit))
  have hx : ∀ b ∈ A, proj 3 (t b) = clipped 3 (t b) := fun b hb =>
    (if_pos ((ht b hb).1.2.1.trans hm)).symm
  apply h _ _ _ _ hr hs (fun b hb => ⟨unclip hm (ht b hb).1, (ht b hb).2⟩)
  rwa [sum_congr rfl hx]

theorem clip_budget (he : C (d+1) ≤ limit+2*(d+1))
    (h : Budget d (proj d) (proj (d+1))) : Budget d (clipped d) (clipped (d+1)) := by
  have hl : ∀ m, InRange (d+1) m → m ≤ limit := fun m hr =>
    Nat.le_of_add_le_add_right (hr.2.trans he)
  constructor
  · intro m t hr ht
    exact h.one _ _ hr ⟨unclip (hl _ hr) ht.1,ht.2⟩
  · intro m t v u hr ht hv h1 h2 h3
    have hm := hl _ hr
    have h4 := h.pair _ _ _ _ hr ⟨unclip hm ht.1,ht.2⟩
      ⟨unclip hm hv.1,hv.2⟩ h1 h2 h3
    simp only [clipped,if_pos (show t ≤ limit by omega),if_pos (show u ≤ limit by omega),
      if_pos (show m-t-u ≤ limit by omega)]
    exact h4

theorem finite_extremal {k : ℕ} (o : Ordinary k (clipped k))
    (hc : ∀ Q : Family k, proper Q → Critical Q → InRange k Q.card →
      Q.card + (supp Q).card ≤ C k → k^2 ≤ (supp Q).card)
    {P : Family k} (hp : proper P) (hb : bad P) (hs : P.card + (supp P).card ≤ C k) :
    P.card = M k ∧ (supp P).card = k^2 := by
  obtain ⟨Q,hq,hcrit⟩ := critical_sub hb
  have hq' : proper Q := fun _ hx => hp _ (hq hx)
  have h1 := card_le_card hq
  have h2 := card_le_card (supp_mono hq)
  have hmin := colors_min hq' hcrit.1
  have hm := o.first Q hcrit.1
  have hh := hc Q hq' hcrit ⟨hm,by omega⟩ (by omega)
  unfold C at hs
  omega

theorem finite_game {k : ℕ} (hk : 3 ≤ k)
    (he : ∀ {P : Family k}, proper P → bad P → P.card + (supp P).card ≤ C k →
      P.card = M k ∧ (supp P).card = k^2) : Eventual k (C k) := by
  have h : ∀ P : Family k, proper P → bad P → C k ≤ P.card + (supp P).card := by
    intro P hp hb
    by_contra! hh
    obtain ⟨ha,hs⟩ := he hp hb hh.le
    unfold C at hh
    omega
  obtain ⟨N,hn⟩ := win_eventually h
  exact ⟨N,fun n hN => ⟨hn n hN,fun _ hq => upper hk hq n⟩⟩

end Book
