import Book.Boxes
/-! Numerical transfer for two layers, after Lev and Rudnev, Lemma 1.
Moving mass toward the next balanced box never increases the cost. -/
namespace Book.Iso
open Finset
variable {d a b i j p x y t : ℕ}

def Spread (d : ℕ) := ∀ {p x y : ℕ}, Closed d p → x ≤ p → y ≤ p → p ≤ x+y →
  proj d p + proj d (x+y-p) ≤ proj d x + proj d y
def Sub (d : ℕ) := ∀ x y : ℕ, proj d (x+y) ≤ proj d x + proj d y
def StrictSub (d : ℕ) := ∀ x y : ℕ, 0 < x → 0 < y → proj d (x+y) < proj d x + proj d y

theorem weak (h : StrictSub d) : Sub d := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  exact (h x y (by omega) (by omega)).le

@[simp] theorem singleton (d : ℕ) : proj d 1 = d := by
  simpa [area] using box_eq (b:=1) (by decide) (Nat.zero_le d)

theorem taller (h : Sub d) (ht : 0 < t) : proj d t < proj (d+1) t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases e : t = 1
    · simp [e]
    obtain ⟨b,j,hb,hj,hl,hr⟩ := prev d (show 1 < t by omega)
    have hh := ih _ hl (Nat.mul_pos hb (Vpos _ hb _))
    have hs := h (b*V d b j) (t-b*V d b j)
    rw [Nat.add_sub_of_le hl.le] at hs
    rw [eq_at hb hj hl.le hr]
    omega

theorem shift (hs : Sub d) (he : Spread d) (hxy : x ≤ y) (hx : 1 < x)
    (hcap : Closed (d+1) p) (hy : y < p) (hsize : p ≤ x+y) :
    ∃ u v, u < x ∧ y < v ∧ v ≤ p ∧ x+y = u+v ∧
      proj (d+1) u + proj (d+1) v ≤ proj (d+1) x + proj (d+1) y ∧
      (v = p → ∀ B, Closed (d+1) B → u < B → x ≤ B) := by
  obtain ⟨a,i,ha,hi,h1,h2⟩ := prev d hx
  obtain ⟨b,j,hb,hj,h3,h4⟩ := next d (show 0 < y by omega)
  have h5 := cross hb hj hcap (h3.trans_lt hy)
  have h6 := (order ha hi hb hj (h1.trans (hxy.trans_lt h4))).2
  have ll := eq_at ha hi h1.le h2
  have rr := eq_at hb hj h3 h4.le
  rw [Nat.succ_mul] at h2 h4 h5
  by_cases h : x-a*V d a i ≤ b*V d b j+V d b j-y
  · refine ⟨a*V d a i,y+(x-a*V d a i),h1,by omega,by omega,by omega,?_,?_⟩
    · have hz := eq_at hb hj (t:=y+(x-a*V d a i)) (by omega) (by rw [Nat.succ_mul];omega)
      rw [show y+(x-a*V d a i)-b*V d b j = y-b*V d b j+(x-a*V d a i) by omega] at hz
      have := hs (y-b*V d b j) (x-a*V d a i)
      omega
    · intro _ B hB hlt
      have := cross ha hi hB hlt
      rw [Nat.succ_mul] at this
      omega
  · let u := x-(b*V d b j+V d b j-y)
    refine ⟨u,b*V d b j+V d b j,by unfold u;omega,h4,h5,by unfold u;omega,?_,?_⟩
    · have hl' := eq_at ha hi (t:=u) (by unfold u;omega) (by rw [Nat.succ_mul];unfold u;omega)
      have hr' := step hb hj le_rfl
      have hz := step hb hj (Nat.zero_le _)
      simp only [Nat.add_zero,empty] at hz
      have ht := he (p:=V d b j) (x:=x-a*V d a i) (y:=y-b*V d b j)
        ⟨b,j,hb,hj,rfl⟩ (by omega) (by omega) (by omega)
      rw [show x-a*V d a i+(y-b*V d b j)-V d b j = u-a*V d a i by unfold u;omega] at ht
      omega
    · intro _ B hB hlt
      have := cross ha hi hB (by unfold u at hlt;omega)
      rw [Nat.succ_mul] at this
      omega

theorem spread_succ (hs : Sub d) (he : Spread d) : Spread (d+1) := by
  suffices hh : ∀ x y, x ≤ y → ∀ p, Closed (d+1) p → y ≤ p → p ≤ x+y →
      proj (d+1) p + proj (d+1) (x+y-p) ≤ proj (d+1) x + proj (d+1) y by
    intro p x y h hx hy hl
    rcases le_total x y with hxy|hxy
    · exact hh x y hxy p h hy hl
    · rw [Nat.add_comm x y, Nat.add_comm (proj _ x)]
      exact hh y x hxy p h hx (by omega)
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hxy p hp hy h
    rcases hy.eq_or_lt with rfl|hy
    · simp [add_comm]
    by_cases hx : 1 < x
    · obtain ⟨u,v,hu,hv,hp',e,hh,_⟩ := shift hs he hxy hx hp hy h
      rw [e]
      exact (ih u hu v (by omega) p hp hp' (by omega)).trans hh
    have hx' : x=1 := by omega
    subst x
    obtain ⟨a,i,ha,hi,h1,h2⟩ := next d (show 0 < y by omega)
    have ht := cross ha hi hp (h1.trans_lt hy)
    have hl := eq_at ha hi h1 h2.le
    have hr := eq_at ha hi (t:=p) (by omega) (by omega)
    have hs' := hs (y-a*V d a i) 1
    rw [show y-a*V d a i+1 = p-a*V d a i by omega,singleton] at hs'
    rw [show 1+y-p = 0 by omega,empty,singleton];omega

theorem sub_succ (hs : Sub d) (he : Spread (d+1)) : StrictSub (d+1) := by
  suffices hh : ∀ x y, 0 < x → x ≤ y →
      proj (d+1) (x+y) < proj (d+1) x + proj (d+1) y by
    intro x y hx hy
    rcases le_total x y with hxy|hxy
    · exact hh x y hx hxy
    · rw [Nat.add_comm x y,Nat.add_comm (proj _ x)]; exact hh y x hy hxy
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx hxy
    obtain ⟨a,i,ha,hi,h1,h2⟩ := next d (show 0 < y by omega)
    by_cases h : x+y ≤ (a+1)*V d a i
    · rw [eq_at ha hi (t:=x+y) (by omega) h,eq_at ha hi h1 h2.le,
        show x+y-a*V d a i=x+(y-a*V d a i) by omega]
      have := hs x (y-a*V d a i)
      have := taller hs hx
      omega
    · have hc : Closed (d+1) ((a+1)*V d a i) := ⟨a,i+1,ha,by omega,(Vhi _ _ _).symm⟩
      have hh := he hc (hxy.trans h2.le) h2.le (by omega)
      have hm := ih (x+y-(a+1)*V d a i) (by omega) ((a+1)*V d a i) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hm
      omega

theorem laws (d : ℕ) : Spread d ∧ Sub d := by
  induction d with
  | zero =>
    constructor
    · intro p x y _ _ _ _;simp [proj]
    · intro x y;simp [proj]
  | succ d ih =>
    have he : Spread (d+1) := spread_succ ih.2 ih.1
    exact ⟨he,weak (sub_succ ih.2 he)⟩

theorem spread (d : ℕ) : Spread d := (laws d).1
theorem sub (d : ℕ) : Sub d := (laws d).2
theorem strictSub (d : ℕ) : StrictSub (d+1) := sub_succ (sub d) (spread (d+1))
end Book.Iso
