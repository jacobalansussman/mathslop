import Book.FourLines

/-! Twenty-nine pairs of affine bounds replace the enumeration of
partitions. Each pair covers an interval of the number of views. -/
namespace Book.Iso
open Finset

def Dual (m l p n : ℕ) : Prop :=
  ∃ flag lo hi D a v : ℕ, lineTest flag lo hi l D a v = true ∧ a ≤ v ∧ p ≤ hi ∧
    (lo ≤ 33 ∨ lo+(l-1)*p ≤ m) ∧ (flag = 0 → m ≤ 293) ∧
    60*m + 20000*l + n*(v-a) < D*m + l*v + 60*(p+1)

set_option maxHeartbeats 2000000 in
theorem supply {m l p n : ℕ} (hm : 289 ≤ m) (hm' : m ≤ 297)
    (h1 : m ≤ l*p) (h2 : p + l*32 < m) (h3 : n ≤ l)
    (h4 : n < (if m ≤ 293 then 4 else 3)) : Dual m l p n := by
  have hl : 2 ≤ l := by
    by_contra! he
    have := Nat.mul_le_mul_right p (show l ≤ 1 by omega)
    rw [one_mul] at this
    omega
  have hl' : l ≤ 8 := by
    by_contra! he
    have e : l = 9 := by omega
    subst l; omega
  split at h4
  · interval_cases l
    · refine ⟨_,_,_,_,_,_,cert0_2_145,?_⟩
      omega
    · by_cases h97 : p ≤ 97
      · refine ⟨_,_,_,_,_,_,cert0_3_97,?_⟩
        omega
      by_cases h98 : p ≤ 98
      · refine ⟨_,_,_,_,_,_,cert0_3_98,?_⟩
        omega
      by_cases h101 : p ≤ 101
      · refine ⟨_,_,_,_,_,_,cert0_3_99,?_⟩
        omega
      by_cases h122 : p ≤ 122
      · refine ⟨_,_,_,_,_,_,cert0_3_102,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert0_3_123,?_⟩
      omega
    · by_cases h82 : p ≤ 82
      · refine ⟨_,_,_,_,_,_,cert0_4_73,?_⟩
        omega
      by_cases h95 : p ≤ 95
      · refine ⟨_,_,_,_,_,_,cert0_4_83,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert0_4_96,?_⟩
      omega
    · by_cases h71 : p ≤ 71
      · refine ⟨_,_,_,_,_,_,cert0_5_58,?_⟩
        omega
      by_cases h118 : p ≤ 118
      · refine ⟨_,_,_,_,_,_,cert0_5_72,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert0_5_119,?_⟩
      omega
    · by_cases h61 : p ≤ 61
      · refine ⟨_,_,_,_,_,_,cert0_6_49,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert0_6_62,?_⟩
      omega
    · refine ⟨_,_,_,_,_,_,cert0_7_42,?_⟩
      omega
    · omega
  · interval_cases l
    · refine ⟨_,_,_,_,_,_,cert1_2_147,?_⟩
      omega
    · by_cases h111 : p ≤ 111
      · refine ⟨_,_,_,_,_,_,cert1_3_98,?_⟩
        omega
      by_cases h173 : p ≤ 173
      · refine ⟨_,_,_,_,_,_,cert1_3_112,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert1_3_174,?_⟩
      omega
    · by_cases h83 : p ≤ 83
      · refine ⟨_,_,_,_,_,_,cert1_4_74,?_⟩
        omega
      by_cases h95 : p ≤ 95
      · refine ⟨_,_,_,_,_,_,cert1_4_84,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert1_4_96,?_⟩
      omega
    · by_cases h69 : p ≤ 69
      · refine ⟨_,_,_,_,_,_,cert1_5_59,?_⟩
        omega
      by_cases h95 : p ≤ 95
      · refine ⟨_,_,_,_,_,_,cert1_5_70,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert1_5_96,?_⟩
      omega
    · by_cases h57 : p ≤ 57
      · refine ⟨_,_,_,_,_,_,cert1_6_49,?_⟩
        omega
      refine ⟨_,_,_,_,_,_,cert1_6_58,?_⟩
      omega
    · refine ⟨_,_,_,_,_,_,cert1_7_42,?_⟩
      omega
    · refine ⟨_,_,_,_,_,_,cert1_8_37,?_⟩
      omega

theorem four_table : FourTable (proj 3) (proj 4) := by
  intro m p A t hr ht hs hp
  obtain ⟨hm,hc⟩ := hr
  change 289 ≤ m at hm
  change m+8 ≤ 305 at hc
  have hmin (b) (hb : b ∈ A) : 33 ≤ t b := (hs b hb).1.1
  have hsum : m ≤ A.card*p := by
    have h := sum_le_sum (s:=A) (fun b hb => (hs b hb).2)
    rwa [ht,sum_const,smul_eq_mul] at h
  have hcost : p+A.card*32 < m := by
    have h : ∀ b ∈ A, 32 ≤ proj 3 (t b) := by
      intro b hb
      have hl := (hs b hb).1.2.1
      exact of_decide_eq_true (every_get floor3 (hmin b hb) (by omega))
    have hh := sum_le_sum h
    rw [sum_const,smul_eq_mul] at hh
    omega
  let G := fun b => (A.card-1)*p < A.card*t b
  let n := (A.filter G).card
  by_contra! hn
  obtain ⟨flag,lo,hi,D,a,v,htest,hav,phi,hl,hf,he⟩ :=
    supply (n:=n) hm (by omega) hsum hcost (card_filter_le _ _) hn
  have hline : ∀ b ∈ A, D*t b+v ≤ 60*proj 3 (t b)+20000+(if G b then v-a else 0) := by
    intro b hb
    have hbp := (hs b hb).2
    have hlo : lo ≤ t b := by
      rcases hl with h|h
      · exact h.trans (hmin _ hb)
      have h1 := sum_erase_add _ t hb
      have h2 := sum_le_sum (s:=A.erase b) (fun i hi => (hs i (mem_erase.mp hi).2).2)
      rw [sum_const,smul_eq_mul,card_erase_of_mem hb] at h2
      omega
    have h := of_decide_eq_true (every_get htest hlo (hbp.trans phi))
    rcases h with ⟨he,h39,h61⟩|⟨ha,hv⟩
    · have hgap := of_decide_eq_true (every_get (every_get gap4 hm (hf he)) h39 h61)
      exact ((not_le.mpr (hs b hb).1.2.2) hgap).elim
    by_cases hg : G b
    · rw [if_pos hg];omega
    · rw [if_neg hg,Nat.add_zero]
      exact hv ((le_of_not_gt hg).trans (Nat.mul_le_mul_left _ phi))
  have h := sum_le_sum hline
  rw [sum_add_distrib,← mul_sum,ht,sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    ← mul_sum,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at h
  unfold n at he
  dsimp only [G] at he h
  omega
end Book.Iso
