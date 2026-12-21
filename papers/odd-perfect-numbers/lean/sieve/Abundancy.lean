import Density

open scoped BigOperators
open MeasureTheory Set
namespace OPN

theorem normalized_geom_le (p : ℝ) (hp : 1 < p) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), p^k) / p^n ≤ p/(p-1) := by
  have hpp : 0 < p := by linarith
  have hn : 0 < p^n := pow_pos hpp _
  have hm : 0 < p-1 := by linarith
  apply (div_le_div_iff₀ hn hm).2
  rw [geom_sum_mul, pow_succ]
  nlinarith

theorem perfect_log_abundancy {N : ℕ} (hn : N ≠ 0)
    (hperf : ArithmeticFunction.sigma 1 N = 2*N) :
    Real.log 2 ≤
      (∑ p ∈ N.primeFactors, (p : ℝ)⁻¹) +
      ∑ p ∈ N.primeFactors, 1 / ((p : ℝ)*((p : ℝ)-1)) := by
  let f (p : ℕ) : ℝ := (∑ k ∈ Finset.range (N.factorization p+1), (p : ℝ)^k) /
    (p : ℝ)^N.factorization p
  have hprime : ∀ p ∈ N.primeFactors, 1 < p :=
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod : (∏ p ∈ N.primeFactors, f p) = 2 := by
    unfold f
    rw [Finset.prod_div_distrib]
    have ha := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn
    rw [hperf] at ha
    have ha' : (∏ p ∈ N.primeFactors,
      ∑ k ∈ Finset.range (N.factorization p+1), (p : ℝ)^k) = 2 * (N : ℝ) := by
      exact_mod_cast (by simpa using ha.symm :
        (∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p+1), p^k) = 2*N)
    have hb : (∏ p ∈ N.primeFactors, (p : ℝ)^N.factorization p) = (N : ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
    rw [ha', hb, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
  have hpos : ∀ p ∈ N.primeFactors, 0 < f p := by
    intro p hp
    have hpr : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_of_lt (hprime p hp))
    unfold f
    apply div_pos _ (pow_pos hpr _)
    exact Finset.sum_pos (fun _ _ => pow_pos hpr _) ⟨0, by simp⟩
  have hh := log_abundancy_bound N.primeFactors f hprime hpos
    (fun p hp => normalized_geom_le p (by exact_mod_cast hprime p hp) _) hprod
  rwa [Finset.sum_add_distrib] at hh

#print axioms perfect_log_abundancy
theorem restricted_perfect_lt_exp482
    {N q : ℕ} (hn : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (hq : q ∈ N.primeFactors)
    (hexp : ∀ p ∈ N.primeFactors, p ≠ q →
      N.factorization p = 2 ∨ N.factorization p = 4)
    (env : ℕ → ℝ → ℝ)
    (henv : (∀ p ∈ N.primeFactors, Real.exp (241/5) ≤ (p : ℝ)) →
      ∀ j ∈ ({3,5} : Finset ℕ), IntegrableOn (env j) (Ioi (Real.exp (241/5))) ∧
      ∀ t ∈ Ioi (Real.exp (241/5)),
        (∑ p ∈ N.primeFactors.filter (fun p => p ≠ q ∧ N.factorization p = j-1),
          (Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹) t) ≤ env j t)
    (harea : (∫ t in Ioi (Real.exp (241/5)), env 3 t) +
      (∫ t in Ioi (Real.exp (241/5)), env 5 t) + (1 : ℝ)/10^8 ≤
        (692870222025058 : ℝ) / 10^15) :
    ∃ p ∈ N.primeFactors, (p : ℝ) < Real.exp (241/5) := by
  classical
  let s3 := N.primeFactors.filter (fun p => p ≠ q ∧ N.factorization p = 2)
  let s5 := N.primeFactors.filter (fun p => p ≠ q ∧ N.factorization p = 4)
  have hs : insert q (s3 ∪ s5) = N.primeFactors := by
    ext p
    simp only [s3,s5,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (rfl | h | h)
      · exact hq
      · exact h.1
      · exact h.1
    · intro hp
      by_cases he : p=q
      · exact Or.inl he
      · rcases hexp p hp he with h | h
        · exact Or.inr (Or.inl ⟨hp,he,h⟩)
        · exact Or.inr (Or.inr ⟨hp,he,h⟩)
  have hs' : q ∉ s3 ∪ s5 := by simp [s3,s5]
  have hd : Disjoint s3 s5 := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have ha := (Finset.mem_filter.mp hp).2.2
    have hb := (Finset.mem_filter.mp hp').2.2
    omega
  refine exp482_from_count_envelopes _ s3 s5 q hs hs' hd
    (perfect_log_abundancy hn hperf) (fun _ ht => exp482_small_terms ht) env ?_ harea
  intro hmin j hj
  have hj' : j=3 ∨ j=5 := by simpa using hj
  rcases hj' with rfl | rfl
  · simpa [s3] using henv hmin 3 hj
  · simpa [s5] using henv hmin 5 hj

#print axioms restricted_perfect_lt_exp482

end OPN

