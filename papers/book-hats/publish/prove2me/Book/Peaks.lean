import Book.Exact

/-! Short certificates that bound every deficit on an initial interval. -/
namespace Book.Iso
variable {d b j t q r u : ℕ}

def Peak (d t q : ℕ) := ∀ x ≤ t, x ≤ proj d x + q

theorem peak_zero (h : t < M d) : Peak d t 0 :=
  fun _ hx => minimum d _ (hx.trans_lt h)

theorem peak_box (b j u r : ℕ) (hb : 0 < b) (hj : j ≤ d)
    (ht : t = V (d+1) b j + u) (hu : u ≤ V d b j)
    (hq : V (d+1) b j + r ≤ area (d+1) b j + q) (hs : Peak d u r) :
    Peak (d+1) t q := by
  let B := V (d+1) b j
  have hc : Closed (d+1) B := ⟨b,j,hb,by omega,rfl⟩
  have hp : 0 < B := Vpos _ hb _
  rw [← box_eq hb (by omega)] at hq
  change B+r ≤ proj (d+1) B+q at hq
  change t=B+u at ht
  intro x hx
  rcases le_total x B with h|h
  · refine Nat.le_of_mul_le_mul_left ?_ hp
    rw [mul_add]
    have h0 := ratio hc h
    have h1 := Nat.mul_le_mul_left x (show B ≤ proj (d+1) B+q by omega)
    have h2 := Nat.mul_le_mul_right q h
    linarith only [h0,h1,h2]
  · have hh := hs (x-B) (by omega)
    have he := eq_at hb hj (t:=x) (by rw [← Vlo hj];exact h) (by
      rw [Nat.succ_mul,← Vlo hj]; change x ≤ B+V d b j;omega)
    rw [← Vlo hj] at he
    change proj (d+1) x = proj (d+1) B + proj d (x-B) at he
    omega

theorem on_tail (hd : 1 ≤ d) (hu : u ≤ (d+1)^d)
    (h : Peak d t q) (hut : u ≤ t) :
    (d+1)^(d+1)-(d+1)^d+u+(d+1)^(d-1) ≤
    proj (d+1) ((d+1)^(d+1)-(d+1)^d+u) + q := by
  have hc : proj d ((d+1)^d) + (d+1)^(d-1) = (d+1)^d := by
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < d+1) ?_
    rw [mul_add, sphere d (by omega),← pow_succ' (d+1) (d-1), Nat.sub_add_cancel hd,
      Nat.succ_mul d ((d+1)^d)]
  have hpow : (d+1)^d ≤ (d+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h0 := back d (by omega : 2 ≤ d+1) (g:=(d+1)^d-u) (by omega)
  rw [cube_proj _ (by omega),Nat.sub_sub_self hu,show (d+1)^(d+1)-((d+1)^d-u)=
    (d+1)^(d+1)-(d+1)^d+u by omega] at h0
  have h1 := h _ hut
  omega

theorem interval_excludes (hd : 1 ≤ d) {a m x : ℕ} (h1 : Peak d t q)
    (h2 : Peak d a r) (hle : q+r ≤ (d+1)^(d-1))
    (hx : x ≤ t) (ha : (d+1)^(d+1)-(d+1)^d ≤ m-x)
    (hb : m-x ≤ (d+1)^(d+1)-(d+1)^d+a)
    (hc : m-x ≤ (d+1)^(d+1)) (hm : x ≤ m)
    (h : proj d x + proj (d+1) (m-x) < m) : False := by
  have hp : (d+1)^d ≤ (d+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  let w := m-x-((d+1)^(d+1)-(d+1)^d)
  have ht := on_tail hd (u:=w) (by unfold w;omega) h2 (by unfold w;omega)
  rw [show (d+1)^(d+1)-(d+1)^d+w=m-x by unfold w;omega] at ht
  have := h1 _ hx
  omega
end Book.Iso
