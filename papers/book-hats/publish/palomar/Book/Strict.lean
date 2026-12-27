import Book.Threshold

/-! Strictness by descending through the last transferred face.
The numerical argument needs no real powers or logarithms. -/
namespace Book.Iso
variable {d k x y g p : ℕ}

theorem back (d : ℕ) (hk : 2 ≤ k) (hg : g ≤ k^d) :
    proj (d+1) (k^(d+1)-g) + proj d (k^d) =
    proj (d+1) (k^(d+1)) + proj d (k^d-g) := by
  obtain _|b := k
  · omega
  have h1 := step (show 0 < b by omega) (d:=d) le_rfl
    (r:=(b+1)^d-g) (by rw [Vlast];omega)
  have h2 := step (show 0 < b by omega) (d:=d) (j:=d) le_rfl le_rfl
  rw [Vlast] at h1 h2
  rw [pow_succ',Nat.succ_mul,show b*(b+1)^d+(b+1)^d-g=b*(b+1)^d+((b+1)^d-g) by omega]
  omega

def Sharp (d k : ℕ) := ∀ x y, x < k^d → y < k^d → x+y=k^d+M d →
    proj d (k^d) + proj d (M d) < proj d x + proj d y

theorem by_last (hk : 2 ≤ k)
    (endCase : ∀ x y, x ≤ y → y < k^(d+1) → x+y=k^(d+1)+M (d+1) →
      (∀ B, Closed (d+1) B → M (d+1) < B → x ≤ B) →
      proj (d+1) (k^(d+1)) + proj (d+1) (M (d+1)) <
        proj (d+1) x + proj (d+1) y) : Sharp (d+1) k := by
  suffices h : ∀ x y, x ≤ y → y < k^(d+1) → x+y=k^(d+1)+M (d+1) →
      proj (d+1) (k^(d+1)) + proj (d+1) (M (d+1)) <
        proj (d+1) x + proj (d+1) y by
    intro x y hx hy he
    rcases le_total x y with hl|hl
    · exact h x y hl hy he
    · rw [add_comm (proj _ x)]
      exact h y x hl hx (by omega)
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hxy hy he
    have hm : 0 < M (d+1) := by rw [M];positivity
    obtain ⟨u,v,hu,hv,hp,heq,hcost,ht⟩ :=
      shift (sub d) (spread d) hxy (by omega) (cube_closed _ (by omega)) hy (by omega)
    rcases hp.eq_or_lt with h|h
    · have he' : u = M (d+1) := by omega
      exact endCase x y hxy hy he (by rw [← he'];exact ht h)
    · exact lt_of_lt_of_le (ih u hu v (by omega) h (by omega)) hcost

theorem sharp_two (hk : 3 ≤ k) : Sharp 2 k := by
  apply by_last (by omega)
  intro x y hxy hy he hc
  have hl := hc 9 (cube_closed 2 (b:=3) (by decide)) (by decide)
  change y < k^2 at hy
  change x+y=k^2+6 at he
  let g := k^2-y
  have hg : 0 < g := by unfold g;omega
  have hx : x=6+g := by unfold g;omega
  have hkg : g < k := by
    by_contra! h
    have hk' : k=3 := by omega
    rw [hk'] at he hy
    omega
  have h1 := step (d:=1) (j:=1) (b:=2) (by decide) le_rfl (r:=g)
    (by change g ≤ 3;omega)
  have h2 := back 1 (show 2 ≤ k by omega) (g:=g) (by simp;omega)
  rw [show k^2-g = y by unfold g;omega,pow_one] at h2
  change proj 2 y + proj 1 k = proj 2 (k^2) + proj 1 (k-g) at h2
  have h3 : proj 1 g = 1 := by simp [proj,hg.ne']
  have h4 : proj 1 (k-g) = 1 := by simp [proj,show k-g ≠ 0 by omega]
  have h5 : proj 1 k = 1 := by simp [proj,show k ≠ 0 by omega]
  change proj 2 (6+g) = 3+2*1+proj 1 g at h1
  change proj 2 (k^2) + 5 < proj 2 x + proj 2 y
  rw [hx];omega

theorem sharp_step (hd : 2 ≤ d) (hk : d+1 < k) (ih : Sharp d k) : Sharp (d+1) k := by
  apply by_last (by omega)
  intro x y _ hy he hc
  let g := k^(d+1)-y
  have hg : 0 < g := by unfold g;omega
  have hx : x=M (d+1)+g := by unfold g;omega
  have hB : Closed (d+1) ((d+1)^(d+1)+(d+1)^d) := by
    refine ⟨d+1,1,by omega,by omega,?_⟩
    rw [Vhi,Vzero,Nat.succ_mul (d+1),pow_succ' (d+1)]
  have hb := hc _ hB (by rw [M]; exact Nat.add_lt_add_left (room_strict d hd) _)
  rw [M] at hx
  have ht : M d+g ≤ (d+1)^d := by omega
  have hw := ht.trans_lt (Nat.pow_lt_pow_left hk (by omega : d ≠ 0))
  have hs := ih (M d+g) (k^d-g) hw (by omega) (by omega)
  have h1 := back d (show 2 ≤ k by omega) (g:=g) (by omega)
  rw [show k^(d+1)-g = y by unfold g;omega] at h1
  rw [hx,add_assoc ((d+1)^(d+1)),forward d ht, M,forward d (room d)]
  omega

theorem sharp (d : ℕ) (hd : 2 ≤ d) (hk : d < k) : Sharp d k := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d=1
    · subst d;exact sharp_two hk
    exact sharp_step (by omega) hk (ih (by omega) (by omega))

theorem strict (d : ℕ) (hd : 2 ≤ d) (t : ℕ)
    (ht : Light d (proj d) (proj (d+1)) (M (d+1)) t) : t = M d := by
  obtain ⟨⟨hl,_,hc⟩,hs⟩ := ht
  by_contra! he
  rw [M] at hs hc
  have hv : t < (d+1)^d := by
    rw [pow_succ'] at hs
    have := room_strict d hd
    by_contra! hu
    have := Nat.mul_le_mul_left (d+1) hu
    nlinarith
  let g := t-M d
  have h := sharp d hd (k:=d+1) (by omega) t ((d+1)^d-g) hv (by unfold g;omega)
    (by unfold g;omega)
  have h' := back d (k:=d+1) (by omega) (g:=g) (by unfold g;omega)
  rw [cube_proj _ (by omega)] at h'
  have hm := M_cost d
  have hpow : (d+1)^d ≤ (d+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show (d+1)^(d+1)+M d-t=(d+1)^(d+1)-g by unfold g;omega] at hc
  omega

end Book.Iso
