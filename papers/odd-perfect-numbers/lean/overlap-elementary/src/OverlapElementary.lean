import OddPerfectConditional
open scoped BigOperators
open ArithmeticFunction OddPerfectABC OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Only the ten selected deletions must satisfy the proposed inequality. -/
theorem ten_deletions_log {n : ℕ} (h : OPN n)
    (J : Finset ℕ) (hJ : J ⊆ n.primeFactors) (hcard : J.card = 10)
    (success : ∀ p ∈ J, let m := n / p^n.factorization p
      m ≤ 10^16 * R m * (D m)^3) :
    6*Real.log n ≤ 160*Real.log 10 + 9*Real.log (R n) := by
  let m := fun p => n / p^n.factorization p
  have hm p (hp : p ∈ n.primeFactors) := component_data h hp
  have hmpos p (hp : p ∈ n.primeFactors) : 0 < m p := (hm p hp).1
  have hD p (hp : p ∈ n.primeFactors) : 0 < D (m p) :=
    Nat.div_pos (Nat.le_of_dvd (hmpos p hp) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (hmpos p hp))
  have hp0 p (hp : p ∈ n.primeFactors) : (0:ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hp1 p (hp : p ∈ n.primeFactors) : (1:ℝ) ≤ p :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hlog p (hp : p ∈ n.primeFactors) :
      Real.log (m p) + (n.factorization p:ℝ)*Real.log p = Real.log n := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (hm p hp).2.2.2.2.1
    simp only [Nat.cast_mul, Nat.cast_pow] at he
    change Real.log ((p:ℝ)^n.factorization p * (m p:ℝ)) = Real.log n at he
    simpa [Real.log_mul, (hp0 p hp).ne', (Nat.cast_pos.mpr (hmpos p hp)).ne',
      Real.log_pow, add_comm] using he
  have hrad p (hp : p ∈ n.primeFactors) :
      Real.log (R (m p)) + Real.log p = Real.log (R n) := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (hm p hp).2.2.2.2.2
    simp only [Nat.cast_mul] at he
    change Real.log ((p:ℝ)*(R (m p):ℝ)) = Real.log (R n) at he
    simpa [Real.log_mul, (hp0 p hp).ne',
      (Nat.cast_pos.mpr (radical_pos (m p))).ne', add_comm] using he
  have hsx : (∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.log p) = Real.log n := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (Nat.prod_primeFactors_pow_factorization h.1.ne')
    rw [Nat.cast_prod, Real.log_prod] at he
    · simpa [Nat.cast_pow, Real.log_pow] using he.symm
    · intro p hp
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsr : (∑ p ∈ n.primeFactors, Real.log p) = Real.log (R n) := by
    unfold R
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact (hp0 p hp).ne'
  have hsd : (∑ p ∈ n.primeFactors, Real.log (D (m p))) = Real.log n := by
    have he := congrArg (fun z : ℕ => Real.log (z:ℝ)) (denominator_product h)
    rw [Nat.cast_prod, Real.log_prod] at he
    · exact he
    · intro p hp
      exact (Nat.cast_pos.mpr (hD p hp)).ne'
  have hexc : (∑ p ∈ J, ((n.factorization p:ℝ)-1)*Real.log p) ≤
      Real.log n - Real.log (R n) := by
    calc
      _ ≤ ∑ p ∈ n.primeFactors, ((n.factorization p:ℝ)-1)*Real.log p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hJ
        intro p hp _
        have ha := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd h.1.ne'
          (Nat.dvd_of_mem_primeFactors hp)
        exact mul_nonneg (by exact_mod_cast (show 0 ≤ (n.factorization p:ℤ)-1 by omega))
          (Real.log_nonneg (hp1 p hp))
      _ = _ := by simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib, hsx, hsr]
  have hden : (∑ p ∈ J, Real.log (D (m p))) ≤ Real.log n := by
    rw [← hsd]
    apply Finset.sum_le_sum_of_subset_of_nonneg hJ
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (hD p hp))
  have hlocal p (hp : p ∈ J) :
      Real.log n - Real.log (R n) ≤ 16*Real.log 10 +
        ((n.factorization p:ℝ)-1)*Real.log p + 3*Real.log (D (m p)) := by
    have hd := success p hp
    have hh := Real.log_le_log (Nat.cast_pos.mpr (hmpos p (hJ hp)))
      (show (m p:ℝ) ≤ 10^16 * R (m p) * (D (m p):ℝ)^3 by exact_mod_cast hd)
    simp [Real.log_mul, Real.log_pow,
      (by positivity : (10:ℝ)^16 ≠ 0),
      (Nat.cast_pos.mpr (radical_pos (m p))).ne',
      (Nat.cast_pos.mpr (hD p (hJ hp))).ne', Nat.cast_ofNat] at hh
    nlinarith [hlog p (hJ hp), hrad p (hJ hp)]
  have hi := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, hcard, Nat.cast_ofNat] at hi
  linarith

/-- External radical/lower bounds and existence of ten successes remain explicit. -/
theorem ten_deletions_impossible {n : ℕ} (h : OPN n)
    (J : Finset ℕ) (hJ : J ⊆ n.primeFactors) (hcard : J.card = 10)
    (success : ∀ p ∈ J, let m := n / p^n.factorization p
      m ≤ 10^16 * R m * (D m)^3)
    (luca : (R n:ℝ) < 2*(n:ℝ)^((17:ℝ)/26))
    (ochem : (10:ℕ)^1500 < n) : False := by
  have hb := numeric_log_bound (k:=10) (by norm_num) (log_radical_bound h.1 luca)
    (by norm_num; exact ten_deletions_log h J hJ hcard success)
  have hl := log_nat_pow_lower (b:=10) (k:=1500) (by decide) ochem
  have hh : 0 < Real.log 10 := Real.log_pos (by norm_num)
  norm_num at hl
  linarith

theorem block_threshold : (215443:ℕ)^3 < 10^16 := by norm_num
theorem obstruction_constant : (10:ℕ)^16 < 3^39 := by norm_num

#print axioms ten_deletions_log
#print axioms ten_deletions_impossible
#print axioms block_threshold
#print axioms obstruction_constant
end OverlapElementary
