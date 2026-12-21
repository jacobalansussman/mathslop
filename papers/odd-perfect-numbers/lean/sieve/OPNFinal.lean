import RestrictedExNumerics
import BroadEnd

namespace OPNTable

theorem exceptional_mass_4835
    (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hq : q∈N.primeFactors)
    (hmin : ∀ p∈N.primeFactors, Real.exp (967/20)≤(p:ℝ)) :
    (1/1000:ℝ) < ∑ p ∈ N.primeFactors.filter (fun p =>
      p≠q ∧ N.factorization p≠2 ∧ N.factorization p≠4), (p:ℝ)⁻¹ := by
  classical
  by_contra! h
  let E := N.primeFactors.filter (fun p => p≠q ∧ N.factorization p≠2 ∧ N.factorization p≠4)
  have hh (p : ℕ) (hp : p∈N.primeFactors) (hpe : p∉insert q E) :
      N.factorization p=2 ∨ N.factorization p=4 := by
    by_contra! he
    apply hpe
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,?_,he⟩))
    intro hq'
    exact hpe (Finset.mem_insert.mpr (Or.inl hq'))
  obtain ⟨p,hp,hp'⟩ := restricted_least_prime_4835 hRR hLS hN hperf ho hq
    (show E⊆N.primeFactors from Finset.filter_subset _ _) hh h
  exact hp'.not_ge (hmin p hp)

theorem exceptional_count_10quintillion
    (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hmin : ∀ p∈N.primeFactors, (10^22:ℕ)≤p) :
    (10^19:ℕ) < (N.primeFactors.filter (fun p =>
      p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1)).card := by
  apply OPN.count_from_reciprocals _ (fun p hp => hmin p (Finset.mem_filter.mp hp).1)
  apply NewBounds.least_prime_505_or_exceptional_mass hRR hLS hN hperf ho
  intro p hp
  have h : (10^22:ℝ)≤p := by exact_mod_cast hmin p hp
  apply le_trans _ h
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow]
  have h3 : (23/10:ℝ)≤Real.log 10 := by
    have hh := (logsMatch_sound checked_logs_match (n := 10) (by decide) (by decide)).1
    have hv : 2300000000000000≤(logs 10).1 := by native_decide
    have hv' : (2300000000000000:ℝ)≤((logs 10).1:ℝ) := by exact_mod_cast hv
    rw [show (D:ℝ)=1000000000000000 by norm_num [D]] at hh
    change ((logs 10).1:ℝ)≤1000000000000000*Real.log (10:ℝ) at hh
    linarith only [hh,hv']
  norm_num
  linarith only [h3]

#print axioms restricted_least_prime_482
#print axioms exceptional_mass_4835
#print axioms NewBounds.least_prime_505_or_exceptional_mass
#print axioms exceptional_count_10quintillion
end OPNTable
