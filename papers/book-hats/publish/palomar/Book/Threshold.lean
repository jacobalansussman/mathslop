import Book.Transpose

namespace Book.Iso
open Finset
variable {d b n t x : ℕ}

/-- A balanced box gives a linear bound for every smaller cardinality. -/
theorem ratio (hc : Closed d b) (ht : t ≤ b) :
    t*proj d b ≤ b*proj d t := by
  have hb : 0 < b := by
    obtain ⟨a,j,h,_,rfl⟩ := hc
    exact Vpos d h j
  obtain ⟨h,r,hr,_,he,hl⟩ := gather (s:=range b) (f:=fun _ => t) (w:=0) hc hb
    (fun _ _ => ht)
  simp only [min_eq_left ht,sum_const,card_range,smul_eq_mul] at he hl
  rw [mul_comm b t] at he
  rcases lt_trichotomy h t with hh|hh|hh
  · have h' := Nat.mul_le_mul_right b (show h+1 ≤ t by omega)
    rw [Nat.succ_mul] at h'
    have ht' : t ≤ h+1 := Nat.le_of_mul_le_mul_right (by rw [Nat.succ_mul];omega) hb
    rw [show t=h+1 by omega, Nat.succ_mul] at he
    have he' : r=b := by omega
    rw [he'] at hl
    calc
      t * proj d b = (h+1)*proj d b := by rw [show t=h+1 by omega]
      _ ≤ _ := by rw [Nat.succ_mul];exact hl
  · rw [hh] at hl; omega
  · have h' := Nat.mul_lt_mul_of_pos_right hh hb
    omega

theorem cube_closed (d : ℕ) (hb : 0 < b) : Closed d (b^d) := ⟨b,0,hb,by omega,by simp⟩

theorem sphere (d : ℕ) (hb : 0 < b) : b * proj d (b^d) = d*b^d := by
  have h := area_id hb (Nat.zero_le d)
  rw [← box_eq hb (Nat.zero_le d),Vzero] at h
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b+1)
  linear_combination h

theorem cube_proj (d : ℕ) (hd : 0 < d) : proj d (d^d) = d^d :=
  Nat.eq_of_mul_eq_mul_left hd (sphere d hd)

theorem room (n : ℕ) : M n ≤ (n+1)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (Vrange (show 0 < n+1 by omega) (show 1 ≤ n+1 by omega)).2
    rw [Vhi,Vzero] at h
    rw [Nat.succ_mul (n+1)] at h
    rw [M,pow_succ' (n+1)]
    omega

theorem room_strict (n : ℕ) (hn : 2 ≤ n) : M n < (n+1)^n := by
  obtain _|n := n
  · omega
  have h := Vstep (show 1 < n+1 by omega) (b:=n+1) (by omega)
  have hh := h.trans_le (Vrange (by omega) (show 1+1 ≤ n+1 by omega)).2
  rw [Vhi,Vzero,Nat.succ_mul (n+1)] at hh
  rw [M,pow_succ' (n+1)]
  exact lt_of_le_of_lt (Nat.add_le_add_left (room n) _) hh

theorem forward (d : ℕ) (hx : x ≤ (d+1)^d) :
    proj (d+1) ((d+1)^(d+1)+x) = (d+1)^(d+1)+proj d x := by
  have h := eq_at (b:=d+1) (by omega) (Nat.zero_le d)
    (t:=(d+1)*(d+1)^d+x) (by rw [Vzero];omega)
    (by rw [Vzero,Nat.succ_mul (d+1)];omega)
  rw [Vzero,Nat.add_sub_cancel_left,← pow_succ',cube_proj _ (by omega)] at h
  exact h

theorem minimum (d : ℕ) : ∀ t < M d, t ≤ proj d t := by
  induction d with
  | zero =>
    intro t ht
    rw [M] at ht
    omega
  | succ d ih =>
    intro t ht
    by_cases h : t ≤ (d+1)^(d+1)
    · have h1 := ratio (cube_closed (d+1) (by omega)) h
      rw [cube_proj _ (by omega),mul_comm] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [M,hx] at ht
    have hl : x < M d := by omega
    rw [hx,forward d (hl.le.trans (room d))]
    exact Nat.add_le_add_left (ih x hl) _

theorem M_cost (d : ℕ) : proj d (M d) + 1 = M d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [M,forward d (room d)];omega

theorem ordinary (d : ℕ) (hd : 1 ≤ d) : Ordinary d (proj d) := by
  refine ⟨projection d hd,?_⟩
  intro P hp
  by_contra! ht
  exact (not_le.mpr hp) ((minimum d _ ht).trans (projection d hd P))

end Book.Iso
