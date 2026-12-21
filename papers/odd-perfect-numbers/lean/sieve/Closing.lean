import AllScales
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OPN

/-- The final numerical margin in the audited argument.
The first four hypotheses isolate the unformalised sieve and abundancy estimates.
The reciprocal estimate is expressed with its exact rational upper bound. -/
theorem close_from_reciprocal_estimate
    (smallExponent exceptional correction : ℝ)
    (hs : smallExponent ≤ (10051 / 10000 : ℝ) * (6882 / 10000) + 20 / (7 * 10^11))
    (he : exceptional ≤ (1 / 1000 : ℝ) + 1 / 10^22)
    (hc : correction ≤ (1 : ℝ) / (10^22 - 1))
    (ha : Real.log 2 ≤ smallExponent + exceptional + correction) : False := by
  have hlog := Real.log_two_gt_d9
  have margin : (10051 / 10000 : ℝ) * (6882 / 10000) + 20 / (7 * 10^11) +
      (1 / 1000 + 1 / 10^22) + 1 / (10^22 - 1) < 693 / 1000 := by norm_num
  linarith only [hs, he, hc, ha, hlog, margin]

/-- An exact integer-power certificate for the fractional-power tail.
Unlike a floating-point approximation, raising to a positive power is
order-reflecting on the nonnegative real numbers. -/
theorem tail_constant :
    (347 / 10 : ℝ) / ((99 / 100 : ℝ) * (53 : ℝ) ^ (99 / 100 : ℝ))
      < 6882 / 10000 := by
  have hbase : (0 : ℝ) ≤ 53 := by norm_num
  have hpow : (0 : ℝ) < (53 : ℝ) ^ (99 / 100 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hc : (0 : ℝ) < (99 / 100 : ℝ) * (53 : ℝ) ^ (99 / 100 : ℝ) := by positivity
  apply (div_lt_iff₀ hc).2
  have h : (347 / 10 : ℝ) / ((6882 / 10000) * (99 / 100)) <
      (53 : ℝ) ^ (99 / 100 : ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) hpow.le (by decide : (100 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast ((53 : ℝ) ^ (99 / 100 : ℝ)) 100, ← Real.rpow_mul hbase]
    norm_num [Real.rpow_natCast]
  have hh := (div_lt_iff₀ (by norm_num : (0 : ℝ) < (6882 / 10000) * (99 / 100))).mp h
  nlinarith only [hh]

#print axioms close_from_reciprocal_estimate
#print axioms tail_constant

/-- The draft's high-exponent count follows from its reciprocal-sum conclusion. -/
theorem count_from_reciprocals (s : Finset ℕ)
    (hp : ∀ p ∈ s, (10^22 : ℕ) ≤ p)
    (hs : (1 / 1000 : ℝ) < ∑ p ∈ s, (p : ℝ)⁻¹) :
    (10^19 : ℕ) < s.card := by
  have h : (∑ p ∈ s, (p : ℝ)⁻¹) ≤ (s.card : ℝ) * (10^22 : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _ ∈ s, (10^22 : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp'
        have hpr : (10^22 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp p hp'
        exact inv_anti₀ (by positivity) hpr
      _ = _ := by simp
  have hc : (10^19 : ℝ) < (s.card : ℝ) := by
    have hinv : (10^22 : ℝ)⁻¹ = 1 / 10000000000000000000000 := by norm_num
    rw [hinv] at h
    linarith only [h, hs]
  exact_mod_cast hc

#print axioms count_from_reciprocals

/-- Conditional restricted least-prime bound. The named hypotheses
expose the remaining bridge from the sieve and OPN abundancy to the closing
estimates. Here s contains all the prime factors of the candidate. -/
theorem least_prime_lt_of_estimates (s : Finset ℕ)
    (estimates : (∀ p ∈ s, (10^22 : ℕ) ≤ p) →
      ∃ smallExponent exceptional correction : ℝ,
        smallExponent ≤ (10051 / 10000 : ℝ) * (6882 / 10000) + 20 / (7 * 10^11) ∧
        exceptional ≤ (1 / 1000 : ℝ) + 1 / 10^22 ∧
        correction ≤ (1 : ℝ) / (10^22 - 1) ∧
        Real.log 2 ≤ smallExponent + exceptional + correction) :
    ∃ p ∈ s, p < (10^22 : ℕ) := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := estimates h
  exact close_from_reciprocal_estimate a b c ha hb hc hd

#print axioms least_prime_lt_of_estimates

end OPN

