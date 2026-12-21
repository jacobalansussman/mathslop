import BroadStep

namespace OPN

theorem rootSum_mul_length (p j k : ℕ) :
    rootSum (j*k) p = rootSum j p * rootSum k (p^j) := by
  unfold rootSum
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,mul_add,← ih]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add,pow_mul]
    exact mul_comm _ _

theorem rootSum_dvd_of_dvd (p : ℕ) {j k : ℕ} (hj : j ∣ k) :
    rootSum j p ∣ rootSum k p := by
  obtain ⟨l,rfl⟩ := hj
  rw [rootSum_mul_length]
  exact dvd_mul_right _ _

theorem rootSum_odd {p j : ℕ} (hp : p%2=1) (hj : j%2=1) :
    ¬ 2 ∣ rootSum j p := by
  have h : ∀ n : ℕ, rootSum n p % 2 = n % 2 := by
    intro n
    induction n with
    | zero => simp [rootSum]
    | succ n ih =>
      unfold rootSum at *
      rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
      omega
  rw [Nat.dvd_iff_mod_eq_zero,h,hj]
  decide

theorem rootSum_dvd_perfect {N p j : ℕ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (hp : p ∈ N.primeFactors) (hodd : ¬ 2 ∣ N)
    (hjodd : j%2=1) (hj : j ∣ N.factorization p+1) :
    rootSum j p ∣ N := by
  have hs := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) hN
  rw [hperf] at hs
  simp only [Nat.mul_one] at hs
  have hd : rootSum (N.factorization p+1) p ∣ 2*N := by
    rw [hs]
    exact Finset.dvd_prod_of_mem (fun i : ℕ => ∑ k ∈ Finset.range (N.factorization i+1), i^k) hp
  have hpodd : p%2=1 := by
    have hpp : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hc : (rootSum j p).Coprime 2 := Nat.coprime_comm.mp
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (rootSum_odd hpodd hjodd))
  exact hc.dvd_of_dvd_mul_left ((rootSum_dvd_of_dvd p hj).trans hd)

theorem broad_diagonal_zero {N p j : ℕ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (hp : p ∈ N.primeFactors) (hodd : ¬ 2 ∣ N)
    (hj : j=3 ∨ j=5) (hjN : ¬ j ∣ N)
    (hexp : j ∣ N.factorization p+1) : p%j ≠ 1 := by
  intro hm
  have hr : j ∣ rootSum j p := by
    rw [Nat.dvd_iff_mod_eq_zero,← rootSum_mod,hm]
    simp [rootSum]
  exact hjN (hr.trans (rootSum_dvd_perfect hN hperf hp hodd
    (by rcases hj with rfl | rfl <;> decide) hexp))

#print axioms rootSum_dvd_perfect
#print axioms broad_diagonal_zero
end OPN

namespace OPN

theorem sieveSum_le_weights {a b : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p ≤ b p) (u : ℕ) : sieveSum a u ≤ sieveSum b u := by
  classical
  unfold sieveSum
  apply Finset.sum_le_sum
  intro n hn
  have hs := (Finset.mem_filter.mp hn).2
  simp only [squarefreeWeight,if_pos hs]
  exact Finset.prod_le_prod₀ (fun p _ => ha p) (fun p _ => hab p)

theorem sieveOmit_le_sum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (p u : ℕ) :
    sieveOmit a p u ≤ sieveSum a u := by
  classical
  unfold sieveOmit sieveSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2.1⟩
  · exact fun n _ _ => squarefreeWeight_nonneg a ha n

theorem sieve_update_loss (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) {p : ℕ}
    (hp : p.Prime) (u : ℕ) (w : ℝ) (hw : w ≤ a p) :
    sieveSum a u - sieveSum (Function.update a p w) u ≤
      (a p - w)*sieveSum a (u/p) := by
  rw [sieve_split a hp u,sieve_split (Function.update a p w) hp u,
    sieveOmit_update,sieveOmit_update,Function.update_self]
  have h := mul_le_mul_of_nonneg_left (sieveOmit_le_sum ha p (u/p)) (sub_nonneg.mpr hw)
  linarith only [h]

/-- The broad sieve charges each local decrease once against the full
denominator at the corresponding shorter scale. -/
theorem sieve_many_updates_loss (a w : ℕ → ℝ) (R : Finset ℕ) (u : ℕ)
    (hR : ∀ p ∈ R, p.Prime)
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ a p) :
    sieveSum a u - sieveSum (fun p => if p ∈ R then w p else a p) u ≤
      ∑ p ∈ R,(a p-w p)*sieveSum a (u/p) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hpR ih =>
    let c := fun q => if q ∈ R then w q else a q
    have hc : ∀ q, 0 ≤ c q := by
      intro q
      unfold c
      split_ifs
      · exact (hw q).1
      · exact (hw q).1.trans (hw q).2
    have hc' : ∀ q, c q ≤ a q := by intro q; unfold c; split_ifs <;> first | exact (hw q).2 | exact le_rfl
    have hp := hR p (Finset.mem_insert_self _ _)
    have hcp : c p = a p := by simp [c,hpR]
    have hup : (fun q => if q ∈ insert p R then w q else a q) =
        Function.update c p (w p) := by
      funext q
      by_cases h : q=p
      · subst q
        simp
      · simp [c,h,Function.update_of_ne]
    have h1 := ih (fun q hq => hR q (Finset.mem_insert_of_mem hq))
    have h2 := sieve_update_loss c hc hp u (w p) (by rw [hcp]; exact (hw p).2)
    have h3 := mul_le_mul_of_nonneg_left (sieveSum_le_weights hc hc' (u/p))
      (sub_nonneg.mpr (hw p).2)
    rw [hup,Finset.sum_insert hpR]
    rw [hcp] at h2
    change sieveSum a u - sieveSum c u ≤ _ at h1
    linarith only [h1,h2,h3]

#print axioms sieve_many_updates_loss
end OPN
