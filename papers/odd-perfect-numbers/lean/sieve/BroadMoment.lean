import BroadRound
open Set
namespace OPN

noncomputable def upperPrimeWeightLog (a : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, a p*Real.log (p:ℝ)

theorem sieve_moment_upper (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ)) ≤
    ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, (a p * Real.log (p:ℝ)) * sieveSum a (u/p) := by
  rw [sieve_moment_by_prime]
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left (sieveOmit_le_sum ha p (u/p))
  exact mul_nonneg (ha p) (Real.log_nonneg (by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1))

theorem sieve_moment_upper_reindexed (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ)) ≤
    ∑ n ∈ (Finset.Icc 1 u).filter Squarefree,
      squarefreeWeight a n * upperPrimeWeightLog a (u/n) := by
  classical
  let S := (Finset.Icc 1 u).filter Squarefree
  let R := (Finset.Icc 1 u).filter Nat.Prime
  let l := fun p : ℕ => a p*Real.log (p:ℝ)
  have hn (n : ℕ) : (Finset.Icc 1 (u/n)).filter Nat.Prime = R.filter (fun p => p ≤ u/n) := by
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans (Nat.div_le_self u n)⟩,h3⟩,h2⟩
    · rintro ⟨⟨⟨h1,_⟩,h3⟩,h2⟩
      exact ⟨⟨h1,h2⟩,h3⟩
  have hp (p : ℕ) : (Finset.Icc 1 (u/p)).filter Squarefree = S.filter (fun n => n ≤ u/p) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans (Nat.div_le_self u p)⟩,h3⟩,h2⟩
    · rintro ⟨⟨⟨h1,_⟩,h3⟩,h2⟩
      exact ⟨⟨h1,h2⟩,h3⟩
  apply le_trans (sieve_moment_upper a ha u)
  apply le_of_eq
  symm
  change (∑ n ∈ S, squarefreeWeight a n * upperPrimeWeightLog a (u/n)) =
    ∑ p ∈ R, l p * sieveSum a (u/p)
  simp only [upperPrimeWeightLog, sieveSum, hn, hp, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp'
  apply Finset.sum_congr rfl
  intro n hn'
  have hP : 0 < p := (Finset.mem_filter.mp hp').2.pos
  have hN : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).1
  have he : p ≤ u/n ↔ n ≤ u/p := by
    rw [Nat.le_div_iff_mul_le hN, Nat.le_div_iff_mul_le hP, mul_comm p n]
  simp only [he, mul_ite, mul_zero]
  split_ifs
  · change squarefreeWeight a n * l p = l p * squarefreeWeight a n
    exact mul_comm _ _
  · rfl


theorem upper_moment_to_primitive {ι : Type*} (s : Finset ι) (τ w : ι → ℝ)
    {x d : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (B : ℝ → ℝ) (hB : ∀ z ≥ 0, B z ≤ d*z+1)
    (hm : (∑ i ∈ s, if τ i ≤ x then w i*τ i else 0) ≤
      ∑ i ∈ s, if τ i ≤ x then w i*B (x-τ i) else 0) :
    (x-1)*weightSum s τ w x ≤ (1+d)*weightPrimitive s τ w x := by
  have h1 : (∑ i ∈ s, if τ i ≤ x then w i*B (x-τ i) else 0) ≤
      d*weightPrimitive s τ w x+weightSum s τ w x := by
    unfold weightPrimitive weightSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : τ i ≤ x
    · simp only [h, if_true, max_eq_left (sub_nonneg.mpr h)]
      have hh := mul_le_mul_of_nonneg_left (hB _ (by linarith : 0 ≤ x-τ i)) (hw i hi)
      nlinarith only [hh]
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have h2 : x*weightSum s τ w x-weightPrimitive s τ w x =
      ∑ i ∈ s, if τ i ≤ x then w i*τ i else 0 := by
    unfold weightSum weightPrimitive
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : τ i ≤ x
    · simp only [h,if_true,max_eq_left (sub_nonneg.mpr h)]
      ring
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  rw [← h2] at hm
  linarith only [hm,h1]

#print axioms sieve_moment_upper_reindexed
#print axioms upper_moment_to_primitive
end OPN

namespace OPN
theorem upper_moment_at (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (U : ℕ) {x : ℝ} (hU : ⌊Real.exp x⌋₊ ≤ U) {d : ℝ}
    (hB : ∀ z ≥ 0, upperPrimeWeightLog a ⌊Real.exp z⌋₊ ≤ d*z+1) :
    (x-1)*sieveSum a ⌊Real.exp x⌋₊ ≤
      (1+d)*weightPrimitive ((Finset.Icc 1 U).filter Squarefree)
        (fun n => Real.log (n:ℝ)) (squarefreeWeight a) x := by
  classical
  rw [← weightSum_log_squarefree a U hU]
  refine upper_moment_to_primitive _ _ _ (fun n _ => squarefreeWeight_nonneg a ha n)
    (fun z => upperPrimeWeightLog a ⌊Real.exp z⌋₊) hB ?_
  let u := ⌊Real.exp x⌋₊
  let S := (Finset.Icc 1 U).filter Squarefree
  have he : S.filter (fun n : ℕ => Real.log (n:ℝ) ≤ x) =
      (Finset.Icc 1 u).filter Squarefree := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,hs⟩,hl⟩
      have hn : (0:ℝ) < n := by exact_mod_cast h1
      have h : (n:ℝ) ≤ Real.exp x := by
        rw [← Real.log_le_log_iff hn (Real.exp_pos _),Real.log_exp]
        exact hl
      exact ⟨⟨h1,(Nat.le_floor_iff (Real.exp_pos x).le).mpr h⟩,hs⟩
    · rintro ⟨⟨h1,h2⟩,hs⟩
      have hn : (0:ℝ) < n := by exact_mod_cast h1
      refine ⟨⟨⟨h1,h2.trans hU⟩,hs⟩,?_⟩
      rw [← Real.log_exp x]
      exact Real.log_le_log hn ((Nat.le_floor_iff (Real.exp_pos x).le).mp h2)
  change (∑ i ∈ S, _) ≤ (∑ i ∈ S, _)
  rw [← Finset.sum_filter,← Finset.sum_filter,he]
  apply (sieve_moment_upper_reindexed a ha u).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hf : ⌊Real.exp (x - Real.log (n:ℝ))⌋₊ = u/n := by
    rw [Real.exp_sub,Real.exp_log hn']
    exact Nat.floor_div_natCast (Real.exp x) n
  rw [hf]

#print axioms upper_moment_at
end OPN
