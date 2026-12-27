import Book.Projection

/-! Balanced boxes and the recurrence at *both* endpoints. -/
namespace Book
namespace Iso
open Finset
abbrev V := boxVolume
def area (d b j : ℕ) := j*(V d b j / (b+1)) + (d-j)*(V d b j / b)
def Closed (d t : ℕ) := ∃ b j, 0 < b ∧ j ≤ d ∧ t = V d b j

variable {d b j t r p : ℕ}
@[simp] theorem empty (d : ℕ) : proj d 0 = 0 := by
  match d with
  | 0 | 1 | _+2 => simp [proj]

@[simp] theorem Vzero (d b : ℕ) : V d b 0 = b^d := by simp [V,boxVolume]
@[simp] theorem Vlast (d b : ℕ) : V d b d = (b+1)^d := by simp [V,boxVolume]
theorem Vpos (d : ℕ) (hb : 0 < b) (j : ℕ) : 0 < V d b j := by
  unfold V boxVolume; positivity
theorem Vlo (h : j ≤ d) : V (d+1) b j = b*V d b j := by
  unfold V boxVolume
  rw [show d+1-j=d-j+1 by omega,pow_succ]; ring
theorem Vhi (d b j : ℕ) : V (d+1) b (j+1) = (b+1)*V d b j := by
  unfold V boxVolume
  rw [Nat.add_sub_add_right,pow_succ]; ring
theorem Vstep (h : j < d) (hb : 0 < b) : V d b j < V d b (j+1) := by
  cases d with
  | zero => omega
  | succ n =>
    rw [Vlo (show j ≤ n by omega), Vhi]
    nlinarith [Vpos n hb j]
theorem Vmono (hb : 0 < b) {l : ℕ} (h : j ≤ l) (hl : l ≤ d) : V d b j ≤ V d b l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => exact (ih (by omega)).trans (Vstep (by omega) hb).le

theorem Vrange (hb : 0 < b) (h : j ≤ d) : b^d ≤ V d b j ∧ V d b j ≤ (b+1)^d :=
  ⟨by simpa using Vmono hb (Nat.zero_le j) h,by simpa using Vmono hb h le_rfl⟩

theorem area_id (hb : 0 < b) (h : j ≤ d) :
    b*(b+1)*area d b j + j*V d b j = d*(b+1)*V d b j := by
  have h1 : (b+1)*(j*(V d b j/(b+1))) = j*V d b j := by
    rcases j with _|j
    · simp
    cases d with
    | zero => omega
    | succ n =>
      rw [Vhi,Nat.mul_div_cancel_left _ (by omega)]
      ring
  have h2 : b*((d-j)*(V d b j/b)) = (d-j)*V d b j := by
    rcases h.eq_or_lt with h|h
    · simp [h]
    cases d with
    | zero => omega
    | succ n =>
      rw [Vlo (show j ≤ n by omega),Nat.mul_div_cancel_left _ hb]
      ring
  unfold area
  have hh := congrArg (fun x => (b+1)*x*V d b j) (Nat.sub_add_cancel h)
  linear_combination b*h1+(b+1)*h2+hh

theorem area_lo (hb : 0 < b) (h : j ≤ d) :
    area (d+1) b j = V d b j + b*area d b j := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b*(b+1))
  have ha := area_id hb (show j ≤ d+1 by omega)
  rw [Vlo h] at ha
  linear_combination ha - b*area_id hb h

theorem area_hi (hb : 0 < b) (h : j ≤ d) :
    area (d+1) b (j+1) = V d b j + (b+1)*area d b j := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b*(b+1))
  have ha := area_id hb (show j+1 ≤ d+1 by omega)
  rw [Vhi] at ha
  linear_combination ha - (b+1)*area_id hb h

theorem root_ok {n a : ℕ} (ha : a ≤ b) (hn : b ≤ n+a)
    (h : b^d ≤ t) (h' : t < (b+1)^d) : rootLoop d t n a = b := by
  induction n generalizing a with
  | zero => simp [rootLoop]; omega
  | succ n ih =>
    rw [rootLoop]
    rcases ha.eq_or_lt with rfl|hlt
    · rw [if_neg (not_le.mpr h')]
    · rw [if_pos ((Nat.pow_le_pow_left hlt d).trans h)]
      exact ih hlt (by omega)

theorem box_ok {n a : ℕ} (hb : 0 < b) (hj : j < d) (ha : a ≤ j) (hn : j ≤ n+a)
    (h : V d b j ≤ t) (h' : t < V d b (j+1)) : boxLoop d t b n a = j := by
  induction n generalizing a with
  | zero => simp [boxLoop]; omega
  | succ n ih =>
    rw [boxLoop]
    rcases ha.eq_or_lt with rfl|hlt
    · rw [if_neg (not_le.mpr h')]
    · rw [if_pos ((Vmono hb hlt hj.le).trans h)]
      exact ih hlt (by omega)

theorem inside (hb : 0 < b) (hj : j ≤ d) (hl : V (d+1) b j ≤ t)
    (hr : t < V (d+1) b (j+1)) :
    proj (d+1) t = area (d+1) b j + proj d (t - V (d+1) b j) := by
  have ht := (Vpos _ hb _).trans_le hl
  have h := (Vrange hb (show j ≤ d+1 by omega)).1.trans hl
  have h' := hr.trans_le (Vrange hb (show j+1 ≤ d+1 by omega)).2
  have hb' := (Nat.le_self_pow (show d+1 ≠ 0 by omega) b).trans h
  have hr' := root_ok (show 1 ≤ b by omega) (show b ≤ t+1 by omega) h h'
  have hl' := box_ok (n:=d+1) hb (show j < d+1 by omega) (Nat.zero_le j) (by omega) hl hr
  cases d with
  | zero =>
    have hj' : j = 0 := by omega
    rw [hj']
    simp [proj,area,ht.ne',Nat.div_self hb]
  | succ d =>
    simp only [proj, if_neg ht.ne',hr',hl', area, V]


theorem box_eq (hb : 0 < b) (hj : j ≤ d) :
    proj d (V d b j) = area d b j := by
  cases d with
  | zero => simp [show j = 0 by omega,proj,area]
  | succ n =>
    by_cases h : j = n+1
    · subst j
      have ha := inside (b:=b+1) (by omega) (Nat.zero_le n) le_rfl
        (Vstep (show 0 < n+1 by omega) (by omega))
      rw [Vlast,← Vzero (n+1) (b+1),ha]
      simp [area]
    · rw [inside hb (show j ≤ n by omega) le_rfl (Vstep (by omega) hb)]
      simp

theorem step (hb : 0 < b) (hj : j ≤ d) (hr : r ≤ V d b j) :
    proj (d+1) (b*V d b j + r) = V d b j + b*proj d (V d b j) + proj d r := by
  rcases hr.eq_or_lt with hr|hr
  · rw [hr,← Nat.succ_mul,← Vhi, box_eq hb (by omega), area_hi hb hj,box_eq hb hj]
    ring
  · rw [inside hb hj (by rw [Vlo hj];omega) (by rw [Vhi,Nat.succ_mul];omega),
      Vlo hj,Nat.add_sub_cancel_left,area_lo hb hj,box_eq hb hj]

theorem next (d : ℕ) (ht : 0 < t) : ∃ b j, 0 < b ∧ j ≤ d ∧ b * V d b j ≤ t ∧
    t < (b+1) * V d b j := by
  let b := Nat.findGreatest (fun i => i^(d+1) ≤ t) t
  have h1 : 1 ≤ b := Nat.le_findGreatest ht (by simpa using ht)
  have h2 : b^(d+1) ≤ t := Nat.findGreatest_spec (P:=fun i => i^(d+1) ≤ t) ht (by simpa using ht)
  have h3 : t < (b+1)^(d+1) := by
    by_contra! hh
    have hle : b+1 ≤ t := (Nat.le_self_pow (by omega : d+1 ≠ 0) _).trans hh
    have : b+1 ≤ b := Nat.le_findGreatest hle hh
    omega
  let j := Nat.findGreatest (fun i => V (d+1) b i ≤ t) (d+1)
  have hj : j ≤ d+1 := Nat.findGreatest_le _
  have h4 : V (d+1) b j ≤ t := Nat.findGreatest_spec (P:=fun i => V (d+1) b i ≤ t) (Nat.zero_le (d+1)) (by simpa using h2)
  have h5 : j ≤ d := by
    by_contra! hn
    rw [show j = d+1 by omega, Vlast] at h4
    omega
  refine ⟨b,j,h1,h5,by rwa [← Vlo h5],?_⟩
  rw [← Vhi]
  by_contra! hh
  have : j+1 ≤ j := Nat.le_findGreatest (Nat.succ_le_succ h5) hh
  omega

theorem prev (d : ℕ) (ht : 1 < t) : ∃ b j, 0 < b ∧ j ≤ d ∧ b * V d b j < t ∧
    t ≤ (b+1) * V d b j := by
  obtain ⟨b,j,hb,hj,hl,hr⟩ := next d (t:=t-1) (by omega)
  exact ⟨b,j,hb,hj,by omega,by omega⟩

theorem eq_at (hb : 0 < b) (hj : j ≤ d) (hl : b*V d b j ≤ t)
    (hr : t ≤ (b+1)*V d b j) :
    proj (d+1) t = proj (d+1) (b*V d b j) + proj d (t-b*V d b j) := by
  have h := step hb hj (r:=t-b*V d b j) (by rw [Nat.succ_mul] at hr;omega)
  rw [Nat.add_sub_of_le hl] at h
  have z := step hb hj (Nat.zero_le _)
  simp only [Nat.add_zero,empty] at z
  rw [z]; exact h

theorem order {a i : ℕ} (ha : 0 < a) (hi : i ≤ d) (hb : 0 < b) (hj : j ≤ d)
    (h : a*V d a i < (b+1)*V d b j) : a ≤ b ∧ V d a i ≤ V d b j := by
  have hle : a ≤ b := by
    by_contra! hs
    have h0 := (Vrange hb hj).2.trans ((Nat.pow_le_pow_left hs d).trans (Vrange ha hi).1)
    exact (not_le.mpr h) (Nat.mul_le_mul hs h0)
  refine ⟨hle,?_⟩
  rcases hle.eq_or_lt with rfl|hl
  · apply Vmono ha _ hj
    by_contra! hji
    rw [← Vlo hi,← Vhi] at h
    exact (not_le.mpr h) (Vmono ha hji (by omega))
  · exact (Vrange ha hi).2.trans ((Nat.pow_le_pow_left hl d).trans (Vrange hb hj).1)

theorem cross (hb : 0 < b) (hj : j ≤ d) (hp : Closed (d+1) p)
    (hl : b*V d b j < p) : (b+1)*V d b j ≤ p := by
  obtain ⟨a,i,ha,hi,rfl⟩ := hp
  by_contra! hs
  rw [← Vlo hj] at hl
  rw [← Vhi] at hs
  rcases lt_trichotomy a b with h|rfl|h
  · exact (not_le.mpr hl) ((Vrange ha hi).2.trans ((Nat.pow_le_pow_left h _).trans
      (Vrange hb (show j ≤ d+1 by omega)).1))
  · by_cases h : i ≤ j
    · exact (not_le.mpr hl) (Vmono hb h (by omega))
    · exact (not_le.mpr hs) (Vmono hb (by omega) hi)
  · exact (not_le.mpr hs) ((Vrange hb (show j+1 ≤ d+1 by omega)).2.trans
      ((Nat.pow_le_pow_left h _).trans (Vrange ha hi).1))
end Iso
end Book
