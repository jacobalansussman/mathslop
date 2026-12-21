import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped BigOperators

namespace OPN

noncomputable section

def theta (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n

def weighted (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (n : ℝ)⁻¹ * c n

/-- Partial summation for the actual finite sums, with the left endpoint
excluded from the increment and included in the two cumulative sums. -/
theorem weighted_sub (c : ℕ → ℝ) {X t : ℝ} (hX : 0 < X) (hXt : X ≤ t) :
    weighted c t - weighted c X =
      X⁻¹ * (-theta c X) + t⁻¹ * theta c t +
        ∫ x in X..t, (x ^ 2)⁻¹ * theta c x := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc X t) : 0 < x := hX.trans_le hx.1
  have hdiff (x : ℝ) (hx : x ∈ Set.Icc X t) :
      DifferentiableAt ℝ (fun y : ℝ => y⁻¹) x :=
    (hasDerivAt_inv (hpos x hx).ne').differentiableAt
  have hd (x : ℝ) (hx : x ∈ Set.Icc X t) :
      deriv (fun y : ℝ => y⁻¹) x = -(x ^ 2)⁻¹ :=
    (hasDerivAt_inv (hpos x hx).ne').deriv
  have hc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc X t) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hpos x hx).ne')
  have he : IntegrableOn (fun x : ℝ => deriv (fun y : ℝ => y⁻¹) x) (Set.Icc X t) :=
    (hc.neg.integrableOn_compact isCompact_Icc).congr_fun
      (fun x hx => (hd x hx).symm) measurableSet_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul
    (f := fun x : ℝ => x⁻¹) c hX.le hXt hdiff he
  have hsplit : weighted c t - weighted c X =
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊t⌋₊, (n : ℝ)⁻¹ * c n := by
    unfold weighted
    have hdj : Disjoint (Finset.Icc 0 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊t⌋₊) := by
      rw [Finset.disjoint_left]
      intro n ha hb
      exact (not_lt_of_ge (Finset.mem_Icc.mp ha).2) (Finset.mem_Ioc.mp hb).1
    have hu : Finset.Icc 0 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊t⌋₊ =
        Finset.Icc 0 ⌊t⌋₊ := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      have hh := Nat.floor_le_floor hXt
      omega
    rw [← hu, Finset.sum_union hdj]
    ring
  rw [hsplit, hab]
  rw [← intervalIntegral.integral_of_le hXt]
  have hneg : (∫ x in X..t, deriv (fun y : ℝ => y⁻¹) x * theta c x) =
      -(∫ x in X..t, (x ^ 2)⁻¹ * theta c x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hXt] at hx
    change deriv (fun y : ℝ => y⁻¹) x * theta c x = -((x ^ 2)⁻¹ * theta c x)
    rw [hd x hx, neg_mul]
  change t⁻¹ * theta c t - X⁻¹ * theta c X -
    (∫ x in X..t, deriv (fun y : ℝ => y⁻¹) x * theta c x) = _
  rw [hneg]
  ring

/-- The cutoff-to-tail bridge. For the application, c(n) is rho(n) log(n)
on primes and zero otherwise, X = 4,000,000, delta = 1.99 and U = 2.01.
The prime estimates and the finite endpoint remain explicit hypotheses. -/
theorem weighted_tail (c : ℕ → ℝ) {X δ U b : ℝ} (hX : 0 < X)
    (hlow : ∀ x ≥ X, δ * x ≤ theta c x)
    (hhigh : theta c X ≤ U * X)
    (hcut : δ * Real.log X - b + (U - δ) ≤ weighted c X)
    {t : ℝ} (ht : X ≤ t) :
    δ * Real.log t - b ≤ weighted c t := by
  have ht0 : 0 < t := hX.trans_le ht
  have hp (x : ℝ) (hx : x ∈ Set.Icc X t) : 0 < x := hX.trans_le hx.1
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc X t) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hp x hx).ne')
  have hfi : IntervalIntegrable (fun x => (x ^ 2)⁻¹ * theta c x) volume X t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_mul_sum_Icc c hX.le (hcont.integrableOn_compact isCompact_Icc))
  have hgi : IntervalIntegrable (fun x : ℝ => δ * x⁻¹) volume X t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (hp x hx).ne'))
  have hInt := intervalIntegral.integral_mono_on ht hgi hfi (fun x hx => by
    have hz := hp x hx
    calc
      δ * x⁻¹ = (x ^ 2)⁻¹ * (δ*x) := by field_simp [hz.ne']
      _ ≤ (x ^ 2)⁻¹ * theta c x :=
        mul_le_mul_of_nonneg_left (hlow x hx.1) (by positivity))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hX ht0,
    Real.log_div ht0.ne' hX.ne'] at hInt
  have h1 : δ ≤ t⁻¹ * theta c t := by
    rw [inv_mul_eq_div, le_div_iff₀ ht0]
    exact hlow t ht
  have h2 : X⁻¹ * theta c X ≤ U := by
    rw [inv_mul_eq_div, div_le_iff₀ hX]
    exact hhigh
  have h := weighted_sub c hX ht
  rw [mul_neg] at h
  linarith only [h, hInt, h1, h2, hcut]

theorem weighted_all_scales (c : ℕ → ℝ) {X δ U b : ℝ} (hX : 0 < X)
    (hsmall : ∀ t : ℝ, 1 ≤ t → t ≤ X → δ * Real.log t - b ≤ weighted c t)
    (hlow : ∀ x ≥ X, δ * x ≤ theta c x)
    (hhigh : theta c X ≤ U * X)
    (hcut : δ * Real.log X - b + (U - δ) ≤ weighted c X)
    (t : ℝ) (ht : 1 ≤ t) :
    δ * Real.log t - b ≤ weighted c t := by
  by_cases hx : t ≤ X
  · exact hsmall t ht hx
  · exact weighted_tail c hX hlow hhigh hcut (le_of_not_ge hx)

#print axioms weighted_all_scales

end

end OPN
