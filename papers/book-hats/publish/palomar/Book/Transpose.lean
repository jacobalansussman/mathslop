import Book.Stack

namespace Book.Iso
open Finset
variable {d p n : ℕ} {α : Type} {s : Finset α} {f : α → ℕ}

theorem profile (hp : 0 < p) (d : ℕ) :
    ∃ (n : ℕ) (g : Fin n → ℕ), (∑ j, g j) = p ∧ (∀ a : ℕ, p ≤ a^(d+1) → n ≤ a) ∧
      ∀ t ≤ p, ∃ (v : Fin n → ℕ) (u : ℕ), (∀ j, v j ≤ u) ∧
        (∀ j, v j ≤ g j) ∧ (∑ j, v j) = t ∧ u + ∑ j, proj d (v j) ≤ proj (d+1) t := by
  by_cases hh : p = 1
  · subst p
    refine ⟨1,fun _ => 1,by simp,?_,?_⟩
    · intro a ha
      by_contra! e
      simp [show a = 0 by omega] at ha
    · intro t ht
      refine ⟨fun _ => t,t,fun _ => le_rfl,fun _ => ht,by simp,?_⟩
      interval_cases t <;> simp; omega
  obtain ⟨b,j,hb,hj,hl,hr⟩ := prev d (show 1 < p by omega)
  let r := p-b*V d b j
  have hr' : r ≤ V d b j := by unfold r; rw [Nat.succ_mul] at hr;omega
  refine ⟨b+1,Fin.cases r (fun _ => V d b j),?_,?_,?_⟩
  · simp [Fin.sum_univ_succ];unfold r;omega
  · intro a ha
    by_contra! e
    have h := Nat.pow_le_pow_left (show a ≤ b by omega) (d+1)
    rw [pow_succ' b] at h
    exact (not_le.mpr hl) ((ha.trans h).trans (Nat.mul_le_mul_left b (Vrange hb hj).1))
  · intro t ht
    exact split_for hb hj hr' (by unfold r;omega)

theorem stack_succ (ih : Stack d) : Stack (d+1) := by
  intro α s f p hf
  by_cases h : ∀ a : ℕ, p ≤ a^(d+1) → (∑ i ∈ s, f i) ≤ a*p
  · exact short ih p s f hf h
  push Not at h
  obtain ⟨a,ha,hm⟩ := h
  have hp : 0 < p := by
    by_contra! he
    have hz := sum_eq_zero (s:=s) (f:=f) fun i hi => Nat.eq_zero_of_le_zero ((hf i hi).trans he)
    omega
  obtain ⟨n,g,hg,hmin,hprof⟩ := profile hp d
  have hn := hmin a ha
  choose v u h1 h2 h3 h4 using fun i => hprof (min (f i) p) (min_le_right _ _)
  let w (j : Fin n) := ∑ i ∈ s, v i j
  let q := ∑ i ∈ s, u i
  have hw (j : Fin n) (_ : j ∈ univ) : w j ≤ q :=
    sum_le_sum (fun i _ => h1 i j)
  have he : (∑ j, w j) = ∑ i ∈ s, f i := by
    unfold w
    rw [sum_comm]
    exact sum_congr rfl fun i hi => (h3 i).trans (min_eq_left (hf i hi))
  have hq : (∑ j, w j) ≤ n*q := by
    simpa using sum_le_sum hw
  have hpq : p < q := by
    by_contra! h
    rw [he] at hq
    exact (not_le.mpr hm) (hq.trans (Nat.mul_le_mul hn h))
  have hc := short ih q univ w hw (by
    intro c hc
    exact hq.trans (Nat.mul_le_mul_right _ (hmin c (hpq.le.trans hc))))
  have hl (j : Fin n) (_ : j ∈ univ) :
      proj (d+1) (w j) ≤ g j + ∑ i ∈ s, proj d (v i j) :=
    ih s (fun i => v i j) _ (fun i _ => h2 i j)
  have hl' := sum_le_sum hl
  rw [sum_add_distrib,hg,sum_comm (s:=univ) (t:=s)] at hl'
  have ht : (∑ i ∈ s, (u i + ∑ j, proj d (v i j))) ≤ ∑ i ∈ s, proj (d+1) (f i) := by
    apply sum_le_sum
    intro i hi
    simpa only [min_eq_left (hf i hi)] using h4 i
  rw [sum_add_distrib] at ht
  rw [he] at hc
  unfold q at hc
  omega

theorem allStacks (d : ℕ) : Stack d := by
  induction d with
  | zero =>
    intro α s f p hf
    by_cases hp : p = 0
    · subst p
      have hz := sum_eq_zero (s:=s) (f:=f) fun i hi => Nat.eq_zero_of_le_zero (hf i hi)
      simp [hz]
    simp [proj];split <;> omega
  | succ d ih => exact stack_succ ih

/-- The sum of projection sizes is at least the cube-order number. -/
theorem projection (k : ℕ) (hk : 1 ≤ k) (P : Family k) : proj k P.card ≤ cost P := by
  induction k with
  | zero => omega
  | succ d ih =>
    by_cases hd : d = 0
    · subst d; exact lowerTo_one P.card P le_rfl
    let i : I d := 0
    have h := allStacks d (axis P i) (fun b => (part P i b).card) (views P i).card
      (fun b _ => part_le P i b)
    dsimp only at h
    rw [part_sum] at h
    rw [slice_cost P i]
    apply h.trans
    refine Nat.add_le_add_left (sum_le_sum ?_) _
    intro b _
    simpa only [layer_card] using ih (by omega) (layer P i b)
end Book.Iso
