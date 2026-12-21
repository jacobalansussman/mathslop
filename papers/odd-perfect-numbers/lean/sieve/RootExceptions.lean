import SieveGlue

namespace OPN

theorem bad_root_union_bound {N u : ℕ} (hn : N ≠ 0)
    (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 u)
    (hprime : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
    (hcapacity : ∀ r ∈ R, N.factorization r ≤ 4) :
    (R.biUnion fun r => N.primeFactors.filter (fun p =>
      r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k)).card ≤ 4*u := by
  classical
  calc
    _ ≤ ∑ r ∈ R, (N.primeFactors.filter (fun p =>
        r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ R, 4 := by
      apply Finset.sum_le_sum
      intro r hr
      exact (divisor_sum_support_budget hn (hprime r hr).1 (hprime r hr).2 hperf).trans
        (hcapacity r hr)
    _ ≤ 4*u := by
      have hc := Finset.card_le_card hR
      simp at hc
      simpa [mul_comm] using Nat.mul_le_mul_left 4 hc

#print axioms bad_root_union_bound
end OPN


namespace OPN
theorem restricted_receivers_capacity {N q r : ℕ} (hn : N ≠ 0)
    (hr : r.Prime) (hneq : r ≠ q)
    (he : ∀ p ∈ N.primeFactors, p ≠ q →
      N.factorization p = 2 ∨ N.factorization p = 4) :
    N.factorization r ≤ 4 := by
  by_cases h : r ∣ N
  · have hm : r ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,h,hn⟩
    rcases he r hm hneq with h2 | h4 <;> omega
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem restricted_bad_root_union_bound {N q u : ℕ} (hn : N ≠ 0)
    (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (he : ∀ p ∈ N.primeFactors, p ≠ q →
      N.factorization p = 2 ∨ N.factorization p = 4)
    (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 u)
    (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ q) :
    (R.biUnion fun r => N.primeFactors.filter (fun p =>
      r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k)).card ≤ 4*u :=
  bad_root_union_bound hn hperf R hR
    (fun r h => ⟨(hr r h).1,(hr r h).2.1⟩)
    (fun r h => restricted_receivers_capacity hn (hr r h).1 (hr r h).2.2 he)

#print axioms restricted_bad_root_union_bound
end OPN

namespace OPN
/-- The zero-class hits contribute at most u, in addition to the 4u root hits. -/
theorem restricted_total_exceptions {N q u : ℕ} (hn : N ≠ 0)
    (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (he : ∀ p ∈ N.primeFactors, p ≠ q →
      N.factorization p = 2 ∨ N.factorization p = 4)
    (R Z : Finset ℕ) (hR : R ⊆ Finset.Icc 1 u) (hZ : Z ⊆ Finset.Icc 1 u)
    (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ q) :
    (Z ∪ (R.biUnion fun r => N.primeFactors.filter (fun p =>
      r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k))).card ≤ 5*u := by
  have hz := Finset.card_le_card hZ
  simp at hz
  have hroot := restricted_bad_root_union_bound hn hperf he R hR hr
  exact (Finset.card_union_le _ _).trans (by omega)
#print axioms restricted_total_exceptions
end OPN

namespace OPN
theorem local_square_sum (p : ℕ) :
    (∑ k ∈ Finset.range 3, p^k) = 1+p+p^2 := by
  simp [Finset.sum_range_succ]
theorem local_fourth_sum (p : ℕ) :
    (∑ k ∈ Finset.range 5, p^k) = 1+p+p^2+p^3+p^4 := by
  simp [Finset.sum_range_succ]
end OPN
