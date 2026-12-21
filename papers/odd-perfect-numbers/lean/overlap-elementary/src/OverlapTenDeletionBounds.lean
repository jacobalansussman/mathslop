import OverlapElementary
open OddPerfectDenominators
namespace OverlapElementary
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem ten_deletions_sharp {n : ℕ} (h : OPN n)
    (J : Finset ℕ) (hJ : J ⊆ n.primeFactors) (hcard : J.card=10)
    (success : ∀ p∈J, let m := n/p^n.factorization p
      m≤10^16*R m*(D m)^3)
    (luca : (R n:ℝ)<2*(n:ℝ)^((17:ℝ)/26)) :
    (n:ℝ)^3 < 2^234*(10^16)^260 := by
  have ht := ten_deletions_log h J hJ hcard success
  have hr := log_radical_bound h.1 luca
  have hb : 3*Real.log n<234*Real.log 2+4160*Real.log 10 := by linarith
  apply (Real.log_lt_log_iff (pow_pos (Nat.cast_pos.mpr h.1) 3)
    (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) 234) (pow_pos (pow_pos (by norm_num : (0:ℝ)<10) 16) 260))).mp
  simp [Real.log_mul,Real.log_pow]
  linarith only [hb]
#print axioms ten_deletions_sharp
end OverlapElementary
