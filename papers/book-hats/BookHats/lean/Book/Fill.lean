import Book.Exchange
/-! Slicing a numerical initial segment. The layers have a common
rectangular cap. Transposition will only need their sizes. -/
namespace Book.Iso
open Finset
variable {d b j t p q h r : ℕ}

def Fits (d h q t : ℕ) : Prop :=
  ∃ (v : Fin h → ℕ) (u : ℕ), (∀ i, v i ≤ u) ∧ u ≤ q ∧ (∑ i, v i) = t ∧
    u + ∑ i, proj d (v i) ≤ proj (d+1) t

theorem Fits.widen (hf : Fits d h q t) (hq : q ≤ p) : Fits d h p t := by
  obtain ⟨v,u,ha,hb,hc,hd⟩ := hf
  exact ⟨v,u,ha,hb.trans hq,hc,hd⟩

theorem Fits.pad (hf : Fits d h q t) : Fits d (h+1) q t := by
  obtain ⟨v,u,ha,hb,hc,hd⟩ := hf
  refine ⟨Fin.cases 0 v,u,?_,hb,?_,?_⟩
  · intro i; cases i using Fin.cases <;> simp [ha]
  · simpa [Fin.sum_univ_succ] using hc
  · simpa [Fin.sum_univ_succ] using hd

theorem fits_top (hb : 0 < b) (hj : j ≤ d) (hr : r ≤ V d b j) :
    Fits d (b+1) (V d b j) (b*V d b j+r) := by
  refine ⟨Fin.cases r (fun _ => V d b j),V d b j,?_,le_rfl,?_,?_⟩
  · intro i; cases i using Fin.cases <;> simp [hr]
  · simp [Fin.sum_univ_succ,add_comm]
  · rw [step hb hj hr]
    simp [Fin.sum_univ_succ];omega

theorem fill_first (_hb : 0 < b) (ht : t ≤ b) : Fits 0 b 1 t := by
  refine ⟨fun i => if i.val < t then 1 else 0, if t = 0 then 0 else 1,?_,?_,?_,?_⟩
  · intro i; dsimp; split_ifs <;> omega
  · split <;> omega
  · rw [← sum_filter, sum_const, smul_eq_mul,mul_one]
    have h : (univ.filter fun i : Fin b => i.val < t).image Fin.val = range t := by
      ext x
      simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
      exact ⟨by rintro ⟨i,hi,rfl⟩;exact hi,fun hx => ⟨⟨x,by omega⟩,hx,rfl⟩⟩
    rw [← card_image_of_injective _ Fin.val_injective,h,card_range]
  · simp [proj]

theorem fill (d : ℕ) : ∀ b j t, 0 < b → j ≤ d → t ≤ b*V d b j → Fits d b (V d b j) t := by
  induction d with
  | zero =>
    intro b j t hb hj ht
    simp [show j=0 by omega] at ht ⊢
    exact fill_first hb ht
  | succ d ih =>
    intro b
    induction b with
    | zero => intro j t hb;omega
    | succ b ib =>
      intro j
      induction j with
      | zero =>
        intro t hb hj ht
        simp only [Vzero] at ht ⊢
        by_cases h : b = 0
        · subst b
          simp only [zero_add,one_pow,mul_one] at ht ⊢
          refine ⟨fun _ => t,t,fun _ => le_rfl,ht,by simp,?_⟩
          interval_cases t <;> simp; omega
        have hw := ib (d+1) t (by omega) le_rfl
        rw [Vlast] at hw
        by_cases hlow : t ≤ b*(b+1)^(d+1)
        · exact (hw hlow).pad
        have f := fits_top (d:=d+1) (b:=b) (by omega) le_rfl
          (r:=t-b*(b+1)^(d+1)) (by rw [Vlast];rw [Nat.succ_mul] at ht;omega)
        rw [Vlast,Nat.add_sub_of_le (by omega)] at f
        exact f
      | succ j ij =>
        intro t hb hj ht
        have hj' : j ≤ d := by omega
        by_cases he : t ≤ (b+1)*V (d+1) (b+1) j
        · exact (ij _ hb (by omega) he).widen (Vstep hj hb).le
        let q := V d (b+1) j
        have hlo : V (d+1) (b+1) j = (b+1)*q := Vlo hj'
        have hhi : V (d+1) (b+1) (j+1) = (b+1+1)*q := Vhi _ _ _
        let r := t - (b+1)*V (d+1) (b+1) j
        have hr : r ≤ (b+1)*q := by
          unfold r
          rw [hlo];rw [hhi, Nat.succ_mul (b+1),mul_add] at ht
          omega
        obtain ⟨v,u,hv,hu,hs,hc⟩ := ih (b+1) j r hb hj' hr
        let z := V (d+1) (b+1) j
        have ht' : t = (b+1)*z+r := by unfold z r;omega
        have hz : z = (b+1)*q := hlo
        refine ⟨fun i => z+v i,z+u,fun i => Nat.add_le_add_left (hv i) _,?_,?_,?_⟩
        · rw [hhi,Nat.succ_mul (b+1)]; change u ≤ q at hu;omega
        · rw [sum_add_distrib,hs];simp [ht']
        · have e (i) : proj (d+1) (z+v i) = proj (d+1) z + proj d (v i) := by
            have h := step hb hj' ((hv i).trans hu)
            have h' := step hb hj' (Nat.zero_le _)
            simp only [empty,Nat.add_zero] at h'
            rw [hz]
            unfold q;rw [h,h']
          rw [ht',show proj (d+1+1) ((b+1)*z+r) =
            z+(b+1)*proj (d+1) z+proj (d+1) r from
            step hb (show j ≤ d+1 by omega) (by rw [hlo];exact hr)]
          simp_rw [e]
          rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
          omega

theorem split_for (hb : 0 < b) (hj : j ≤ d) (hr : r ≤ V d b j)
    (ht : t ≤ b*V d b j + r) :
    ∃ (v : Fin (b+1) → ℕ) (u : ℕ), (∀ i, v i ≤ u) ∧
      (∀ i, v i ≤ Fin.cases r (fun _ => V d b j) i) ∧
      (∑ i, v i) = t ∧ u + ∑ i, proj d (v i) ≤ proj (d+1) t := by
  by_cases hl : t ≤ b*V d b j
  · obtain ⟨v,u,hv,hu,hs,hc⟩ := fill d b j t hb hj hl
    refine ⟨Fin.cases 0 v,u,?_,?_,?_,?_⟩
    · intro i;cases i using Fin.cases <;> simp [hv]
    · intro i;cases i using Fin.cases
      · simp
      · simpa using (hv _).trans hu
    · simpa [Fin.sum_univ_succ] using hs
    · simpa [Fin.sum_univ_succ] using hc
  · let a := t-b*V d b j
    have ha : a ≤ r := by unfold a;omega
    have he := ha.trans hr
    refine ⟨Fin.cases a (fun _ => V d b j),V d b j,?_,?_,?_,?_⟩
    · intro i;cases i using Fin.cases <;> simp [he]
    · intro i;cases i using Fin.cases <;> simp [ha]
    · simp [Fin.sum_univ_succ];unfold a;omega
    · have e := step hb hj he
      rw [show b*V d b j+a=t by unfold a;omega] at e
      rw [e];simp [Fin.sum_univ_succ];omega
end Book.Iso
