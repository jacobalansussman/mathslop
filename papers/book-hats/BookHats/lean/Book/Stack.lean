import Book.Fill
/-! The projection recurrence for arbitrary stacks of layers.
The induction is arithmetic, with no choice of a coordinate order on tuples. -/
namespace Book.Iso
open Finset
variable {d b j p B h r m c : ℕ} {α : Type} {s : Finset α} {f : α → ℕ}

def Stack (d : ℕ) : Prop :=
  ∀ {α : Type} (s : Finset α) (f : α → ℕ) (p : ℕ), (∀ i ∈ s, f i ≤ p) →
    proj (d+1) (∑ i ∈ s, f i) ≤ p + ∑ i ∈ s, proj d (f i)

def Short (d p : ℕ) : Prop :=
  ∀ {α : Type} (s : Finset α) (f : α → ℕ), (∀ i ∈ s, f i ≤ p) →
    (∀ a : ℕ, p ≤ a^d → (∑ i ∈ s, f i) ≤ a*p) →
    proj (d+1) (∑ i ∈ s, f i) ≤ p + ∑ i ∈ s, proj d (f i)

theorem repeat_le (d B n : ℕ) : proj d (n*B) ≤ n*proj d B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (sub d _ _).trans (Nat.add_le_add_right ih _)

theorem gather (hc : Closed d B) (hb : 0 < B) {w : ℕ} (hf : ∀ i ∈ s, f i ≤ B+w) :
    ∃ h r, r ≤ B ∧ (∑ i ∈ s, (f i-B)) ≤ h*w ∧
      (∑ i ∈ s, min (f i) B) = h*B+r ∧
      h*proj d B + proj d r ≤ ∑ i ∈ s, proj d (min (f i) B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by omega,by simp,by simp,by simp⟩
  | @insert i s hn ih =>
    obtain ⟨n,r,hr,h1,h2,h3⟩ := ih (fun a ha => hf a (mem_insert_of_mem ha))
    have hi := hf i (mem_insert_self _ _)
    simp only [sum_insert hn,h2]
    by_cases hl : B ≤ f i
    · rw [min_eq_right hl]
      refine ⟨n+1,r,hr,?_,?_,?_⟩ <;> simp only [Nat.succ_mul] <;> omega
    rw [min_eq_left (by omega : f i ≤ B)]
    by_cases h : f i + r ≤ B
    · have := sub d (f i) r
      exact ⟨n,f i+r,h,by omega,by omega,by omega⟩
    · have := spread d hc (show f i ≤ B by omega) hr (by omega)
      refine ⟨n+1,f i+r-B,by omega,?_,?_,?_⟩ <;> simp only [Nat.succ_mul] <;> omega

theorem normalize (hc : Closed d B) {w e : ℕ} (he : e ≤ h*w) (hw : b*w = B)
    (hr : r ≤ B) :
    ∃ l z, l ≤ b+1 ∧ (l ≤ b → z ≤ B) ∧ h*B+r+e = l*B+z ∧
      l*proj d B + proj d z ≤ h*proj d B + proj d r + proj d e := by
  by_cases hh : h ≤ b
  · have he' : e ≤ B := he.trans ((Nat.mul_le_mul_right w hh).trans_eq hw)
    by_cases hl : r+e ≤ B
    · have := sub d r e
      exact ⟨h,r+e,by omega,fun _ => hl,by omega,by omega⟩
    · have := spread d hc hr he' (by omega)
      refine ⟨h+1,r+e-B,by omega,by omega,?_,?_⟩ <;> rw [Nat.succ_mul] <;> omega
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ h by omega)
    rw [ha,Nat.add_mul (b+1) a B,Nat.add_mul (b+1) a (proj d B)]
    have := repeat_le d B a
    have := sub d (a*B) r
    have := sub d (a*B+r) e
    exact ⟨b+1,a*B+r+e,le_rfl,by omega,by omega,by omega⟩

theorem compress (ih : Stack d) (hb : 0 < b) (hj : j ≤ d)
    (hp : b*V d b j ≤ p) (hp' : p ≤ (b+1)*V d b j) (hf : ∀ i ∈ s, f i ≤ p) :
    let B := b*V d b j
    ∃ l z, l ≤ b+1 ∧ (l ≤ b → z ≤ B) ∧ (∑ i ∈ s, f i) = l*B+z ∧
      B + l*proj (d+1) B + proj (d+1) z ≤ p + ∑ i ∈ s, proj (d+1) (f i) := by
  let B := b*V d b j
  have hc : Closed (d+1) B := ⟨b,j,hb,by omega,(Vlo hj).symm⟩
  have hp0 : 0 < B := Nat.mul_pos hb (Vpos _ hb _)
  rw [Nat.succ_mul] at hp'
  have hw (i) (hi : i ∈ s) : f i ≤ B + V d b j := (hf i hi).trans hp'
  obtain ⟨h,r,hr,he,hm,hh⟩ := gather hc hp0 hw
  obtain ⟨l,z,hl,hz,heq,hcost⟩ := normalize hc he (b:=b) rfl hr
  have h1 := ih s (fun i => f i-B) (p-B) (fun i hi => Nat.sub_le_sub_right (hf i hi) _)
  dsimp only at h1
  have h2 : (∑ i ∈ s, min (f i) B) + (∑ i ∈ s, (f i-B)) = ∑ i ∈ s, f i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by omega
  have h3 : (∑ i ∈ s, proj (d+1) (min (f i) B)) + (∑ i ∈ s, proj d (f i-B)) =
      ∑ i ∈ s, proj (d+1) (f i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rcases le_total (f i) B with h|h
    · simp [min_eq_left h,Nat.sub_eq_zero_of_le h]
    rw [min_eq_right h]
    exact (eq_at hb hj h ((hf i hi).trans (by rw [Nat.succ_mul];exact hp'))).symm
  have hp1 : B ≤ p := hp
  change ∃ l z, l ≤ b+1 ∧ (l ≤ b → z ≤ B) ∧ (∑ i ∈ s, f i) = l*B+z ∧
      B + l*proj (d+1) B + proj (d+1) z ≤ p + ∑ i ∈ s, proj (d+1) (f i)
  exact ⟨l,z,hl,hz,by omega,by omega⟩

theorem short (ih : Stack d) (p : ℕ) : Short (d+1) p := by
  induction p using Nat.strong_induction_on with
  | h p ip =>
    intro α s f hf height
    by_cases hsmall : p ≤ 1
    · have hm := height 1 (by simpa using hsmall)
      rw [one_mul] at hm
      have he : (∑ i ∈ s, proj (d+1) (f i)) = (∑ i ∈ s, f i)*(d+1) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        have hi' := (hf i hi).trans hsmall
        rcases Nat.eq_zero_or_pos (f i) with h|h
        · simp [h]
        simp [show f i = 1 by omega]
      rw [he]
      rcases Nat.eq_zero_or_pos (∑ i ∈ s, f i) with h|h
      · simp [h]
      rw [show (∑ i ∈ s, f i)=1 by omega,singleton,one_mul];omega
    obtain ⟨b,j,hb,hj,hp,hp'⟩ := prev d (show 1 < p by omega)
    let B := b*V d b j
    have hpB : B < p := hp
    obtain ⟨l,z,hl,hz,hm,hc⟩ := compress ih hb hj hp.le hp' hf
    change (∑ i ∈ s, f i) = l*B+z at hm
    rw [hm]
    apply le_trans _ hc
    by_cases hu : l = b+1
    · subst l
      have hcap := height (b+1) (hp'.trans (by
        rw [pow_succ']
        exact Nat.mul_le_mul_left (b+1) (Vrange hb hj).2))
      have hz' : z ≤ V (d+1) b (j+1) := by
        rw [hm] at hcap
        have h := hcap.trans (Nat.mul_le_mul_left (b+1) hp')
        rw [Vhi]
        unfold B at h
        nlinarith
      have h := step hb (show j+1 ≤ d+1 by omega) hz'
      rw [show (b+1)*B=b*V (d+1) b (j+1) by rw [Vhi]; unfold B;ring,h,
        box_eq hb (by omega),area_hi hb hj]
      have he := box_eq hb (show j ≤ d+1 by omega)
      rw [Vlo hj,area_lo hb hj] at he
      rw [he,Vhi]
      exact le_of_eq (by ring)
    have hz' := hz (by omega)
    by_cases hl' : l=b
    · subst l
      have h := step hb (show j ≤ d+1 by omega) (r:=z) (by rw [Vlo hj];exact hz')
      rw [Vlo hj] at h
      exact h.le
    have hh : b^ (d+1) ≤ B := by rw [pow_succ'];exact Nat.mul_le_mul_left b (Vrange hb hj).1
    have hzB : z ≤ B := hz'
    let g : Fin (l+1) → ℕ := Fin.cases z (fun _ => B)
    have hsum : (∑ i, g i) = l*B+z := by simp [g,Fin.sum_univ_succ,add_comm]
    have hcost : (∑ i, proj (d+1) (g i)) = l*proj (d+1) B+proj (d+1) z := by
      simp [g,Fin.sum_univ_succ,add_comm]
    have h := ip B hpB univ g (by
      intro i _;cases i using Fin.cases <;> simp [g,hzB]) (by
      intro a ha
      have hab : b ≤ a := le_of_not_gt fun h => (not_le.mpr
        (Nat.pow_lt_pow_left h (by omega : d+1 ≠ 0))) (hh.trans ha)
      rw [hsum]
      have := Nat.mul_le_mul_right B (show l+1 ≤ a by omega)
      rw [Nat.succ_mul] at this
      omega)
    rw [hsum,hcost,← add_assoc] at h
    exact h
end Book.Iso
