import RestrictedCounting
import FactorProof

namespace OPNTable

/-- Local root enumeration, i.e. the cyclic-group count stated in the draft.
The special prime retaining only the zero class is proved separately. -/
def RootCountsInput : Prop :=
  ∀ (j q r : ℕ), (j=3 ∨ j=5) → r.Prime → r ≠ q →
    (OPN.badResidues j q r).card = localCount j r

theorem special_bad_card (j q : ℕ) (hq : q.Prime) : (OPN.badResidues j q q).card = 1 := by
  classical
  have h : OPN.badResidues j q q = {0} := by
    ext n
    simp [OPN.badResidues,hq.pos]
  rw [h,Finset.card_singleton]

noncomputable def actualWeight (j q r : ℕ) : ℝ :=
  ((OPN.badResidues j q r).card:ℝ)/((r:ℝ)-(OPN.badResidues j q r).card)

noncomputable def fullWeight (j r : ℕ) : ℝ :=
  (localCount j r:ℝ)/((r:ℝ)-(localCount j r:ℝ))

theorem actual_card_lt (roots : RootCountsInput) {j q r : ℕ}
    (hj : j=3 ∨ j=5) (hr : r.Prime) : (OPN.badResidues j q r).card < r := by
  by_cases h : r=q
  · subst r
    rw [special_bad_card _ _ hr]
    exact hr.one_lt
  · rw [roots j q r hj hr h]
    exact localCount_lt hj hr

theorem sieveSum_congr_primes {u : ℕ} {a b : ℕ → ℝ}
    (h : ∀ r : ℕ, r.Prime → r ≤ u → a r = b r) :
    OPN.sieveSum a u = OPN.sieveSum b u := by
  classical
  unfold OPN.sieveSum
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hn
  simp only [OPN.squarefreeWeight, if_pos hs]
  apply Finset.prod_congr rfl
  intro r hr
  apply h r (Nat.prime_of_mem_primeFactors hr)
  exact (Nat.le_of_dvd (Finset.mem_Icc.mp hi).1 (Nat.dvd_of_mem_primeFactors hr)).trans
    (Finset.mem_Icc.mp hi).2

theorem fullWeight_nonneg {j : ℕ} (hj : j=3 ∨ j=5) (p : ℕ) :
    0 ≤ fullWeight j p := by
  apply div_nonneg (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  have hh : localCount j p ≤ p := by
    rcases hj with rfl | rfl <;> unfold localCount <;> split_ifs <;> omega
  exact_mod_cast hh

theorem actual_sieve_retention (roots : RootCountsInput) {j q : ℕ} (hj : j=3 ∨ j=5)
    (hq : q.Prime) (hqmin : Real.exp (241/5) ≤ (q:ℝ))
    {t : ℝ} (ht : Real.exp (241/5) ≤ t) :
    let u := Real.exp (-2)*Real.sqrt t
    let L := if t < Real.exp (2*(241/5)+4) then 0 else ((j-1:ℕ):ℝ)/10^15
    (1-L)*OPN.sieveSum (fullWeight j) ⌊u⌋₊ ≤
      OPN.sieveSum (actualWeight j q) ⌊u⌋₊ := by
  dsimp only
  let u := Real.exp (-2)*Real.sqrt t
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  by_cases hsmall : t < Real.exp (2*(241/5)+4)
  · rw [if_pos hsmall,sub_zero,one_mul]
    have hh : u < q := (OPN.no_special_loss_before ht0 hsmall).trans_le hqmin
    apply (sieveSum_congr_primes ?_).le
    intro r hr hru
    have hneq : r ≠ q := by
      intro h
      subst r
      exact (not_le_of_gt hh) ((Nat.le_floor_iff hu0).mp hru)
    simp [actualWeight,fullWeight,roots j q r hj hr hneq]
  · rw [if_neg hsmall]
    let w : ℝ := 1/((q:ℝ)-1)
    have hbig := OPN.exp482_ge_ten16.trans hqmin
    have hqj : j < q := by
      have h : (j:ℝ) < q := by rcases hj with rfl | rfl <;> norm_num at hbig ⊢ <;> linarith
      exact_mod_cast h
    have hq1 : (1:ℝ)<q := by exact_mod_cast hq.one_lt
    have hjq : (j:ℝ)<q := by exact_mod_cast hqj
    have hlocal : localCount j q = j ∨ localCount j q = 1 := by
      have hn : ¬q ≤ 1 := by omega
      unfold localCount
      rw [if_neg hn,if_neg hqj.ne']
      split_ifs <;> simp
    have hw : 0 ≤ w := by unfold w; positivity
    have hm : w ≤ fullWeight j q := by
      unfold fullWeight
      rcases hlocal with h | h
      · rw [h]
        have hj' : (1:ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
        calc
          w ≤ 1/((q:ℝ)-j) := div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hjq) (by linarith)
          _ ≤ (j:ℝ)/((q:ℝ)-j) := div_le_div_of_nonneg_right hj' (by linarith)
      · rw [h,Nat.cast_one]
    have hsame : OPN.sieveSum (Function.update (fullWeight j) q w) ⌊u⌋₊ =
        OPN.sieveSum (actualWeight j q) ⌊u⌋₊ := by
      apply sieveSum_congr_primes
      intro r hr _
      by_cases h : r=q
      · subst r
        simp [actualWeight,special_bad_card _ _ hq,w]
      · simp [Function.update_of_ne h,actualWeight,fullWeight,roots j q r hj hr h]
    have hretain := OPN.sieve_weight_update (fullWeight j) (fullWeight_nonneg hj)
      hq ⌊u⌋₊ w hw hm
    rw [hsame] at hretain
    apply le_trans _ hretain
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun n _ =>
      OPN.squarefreeWeight_nonneg _ (fullWeight_nonneg hj) n)
    have hjcast : ((j-1:ℕ):ℝ) = (j:ℝ)-1 := by rcases hj with rfl | rfl <;> norm_num
    rw [hjcast]
    unfold fullWeight
    rcases hlocal with h | h
    · rw [h]
      change _ ≤ (1+1/((q:ℝ)-1))/(1+(j:ℝ)/((q:ℝ)-j))
      rw [OPN.special_loss_exact hjq hq1]
      apply sub_le_sub_left
      exact OPN.special_loss_bound hbig (by rcases hj with rfl | rfl <;> norm_num)
    · rw [h,Nat.cast_one]
      change _ ≤ (1+w)/(1+w)
      rw [div_self (by linarith)]
      have h : 0 ≤ ((j:ℝ)-1)/10^15 := by rcases hj with rfl | rfl <;> norm_num
      linarith

#print axioms actual_sieve_retention
end OPNTable
