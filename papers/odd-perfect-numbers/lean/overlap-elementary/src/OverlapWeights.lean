import OddPerfectConditional
open scoped BigOperators
open OddPerfectABC
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000


theorem log_prime_factorization {n : ℕ} (hn : n ≠ 0) :
    (∑ q ∈ n.primeFactors, (n.factorization q:ℝ)*Real.log q) = Real.log n := by
  have he := congrArg (fun z : ℕ => Real.log (z:ℝ))
    (Nat.prod_primeFactors_pow_factorization hn)
  rw [Nat.cast_prod, Real.log_prod] at he
  · simpa only [Nat.cast_pow, Real.log_pow] using he.symm
  · intro q hq
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero

/-- The one-weight local tests at exponent 160 already contradict w_p ≤ p^3.
No assertion about the proposed denominator inequality follows from this. -/
theorem original_weights_impossible (w : ℕ → ℝ)
    (hw : ∀ p : ℕ, p.Prime → ¬2 ∣ p → 1 ≤ w p ∧ w p ≤ (p:ℝ)^3)
    (localTest : ∀ p : ℕ, p.Prime → ¬2 ∣ p →
      (p:ℝ)^159 * (∏ q ∈ (g p 160).primeFactors, (w q)^((g p 160).factorization q))
        ≤ 10^16*(w p)^160) : False := by
  have supplier (p : ℕ) (hp : p.Prime) (ho : ¬2 ∣ p) (q : ℕ) (hq : q ∈ (g p 160).primeFactors) :
      q.Prime ∧ ¬2 ∣ q := by
    refine ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
    intro hd
    exact not_two_dvd_g_of_even ho (by decide : Even 160)
      (hd.trans (Nat.dvd_of_mem_primeFactors hq))
  have wp (p : ℕ) (hp : p.Prime) (ho : ¬2 ∣ p) : 0 < w p :=
    lt_of_lt_of_le (by norm_num) (hw p hp ho).1
  have logtest (p : ℕ) (hp : p.Prime) (ho : ¬2 ∣ p) :
      159*Real.log p + ∑ q ∈ (g p 160).primeFactors,
        ((g p 160).factorization q:ℝ)*Real.log (w q)
      ≤ 16*Real.log 10+160*Real.log (w p) := by
    have hpos : 0 < ∏ q ∈ (g p 160).primeFactors, (w q)^((g p 160).factorization q) :=
      Finset.prod_pos (fun q hq => pow_pos (wp q (supplier p hp ho q hq).1
        (supplier p hp ho q hq).2) _)
    have ht := Real.log_le_log
      (mul_pos (pow_pos (Nat.cast_pos.mpr hp.pos) _) hpos) (localTest p hp ho)
    rw [Real.log_mul (pow_pos (Nat.cast_pos.mpr hp.pos) _).ne' hpos.ne',
      Real.log_mul (by norm_num : (10:ℝ)^16 ≠ 0) (pow_pos (wp p hp ho) _).ne',
      Real.log_prod] at ht
    · simpa only [Real.log_pow, Nat.cast_ofNat] using ht
    · intro q hq
      exact (pow_pos (wp q (supplier p hp ho q hq).1 (supplier p hp ho q hq).2) _).ne'
  have logsum (p : ℕ) := log_prime_factorization (g_pos p 160).ne'
  have glower (p : ℕ) (hp : p.Prime) : 160*Real.log p ≤ Real.log (g p 160) := by
    have he := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) 160)
      (show (p:ℝ)^160 ≤ (g p 160:ℕ) by exact_mod_cast (g_gt hp.pos (by decide : 0<160)).le)
    simpa only [Real.log_pow, Nat.cast_ofNat] using he
  have constant (p : ℕ) (hp : p.Prime) (ho : ¬2 ∣ p) :
      16*Real.log 10 < 39*Real.log p := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hc : (10:ℝ)^16 < 3^39 := by norm_num
    have hh := Real.log_lt_log (by positivity : (0:ℝ)<10^16) hc
    have hh3 := Real.log_le_log (by norm_num : (0:ℝ)<3)
      (show (3:ℝ) ≤ p by exact_mod_cast hp3)
    simp only [Real.log_pow, Nat.cast_ofNat] at hh
    linarith
  have bootstrap : ∀ j : ℕ, ∀ p : ℕ, p.Prime → ¬2 ∣ p →
      3*(j:ℝ)*Real.log p ≤ 4*Real.log (w p) := by
    intro j
    induction j with
    | zero =>
      intro p hp ho
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (hw p hp ho).1)
    | succ j ih =>
      intro p hp ho
      have hs : 3*(j:ℝ) * Real.log (g p 160) ≤
          4 * ∑ q ∈ (g p 160).primeFactors,
            ((g p 160).factorization q:ℝ)*Real.log (w q) := by
        rw [← logsum p, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        have hi := ih q (supplier p hp ho q hq).1 (supplier p hp ho q hq).2
        have hh := mul_le_mul_of_nonneg_left hi
          (Nat.cast_nonneg ((g p 160).factorization q) : (0:ℝ) ≤ _)
        nlinarith only [hh]
      have hlow := mul_le_mul_of_nonneg_left (glower p hp)
        (show (0:ℝ) ≤ 3*(j:ℝ) by positivity)
      have ht := logtest p hp ho
      have hc := constant p hp ho
      push_cast
      nlinarith only [hs, hlow, ht, hc]
  have hb := bootstrap 4 3 (by decide) (by decide)
  have hs := logtest 3 (by decide) (by decide)
  have hu : Real.log (w 3) ≤ 3*Real.log 3 := by
    have ht := Real.log_le_log (wp 3 (by decide) (by decide)) (hw 3 (by decide) (by decide)).2
    simpa using ht
  have hb5 := bootstrap 5 3 (by decide) (by decide)
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  norm_num at hb hb5
  linarith only [hb5,hu,hp]

#print axioms original_weights_impossible
end OverlapElementary
