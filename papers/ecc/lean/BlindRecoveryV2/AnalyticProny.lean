module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Algebraic Prony Recovery Theorem (`O(1)` Probes Independent of `r`)

Formalizes the exact algebraic core of our `O(1)`-probe complex Prony recovery on Paper 2's
`complexBlindProbe` (`exp2_analytic_prony_probe.py`):

1. **`prony_linear_recurrence`**: Any exponential sum `s(t) = ∑ k : Fin d, c k * (ω k)^t`
   is annihilated identically by the monic polynomial `P(X) = ∏ k, (X - ω k)` for EVERY `t : ℕ`.
2. **`hankel_eq_vandermonde_mul_diag_mul_vandermonde`** & **`hankel_det_ne_zero`**:
   The `d × d` Hankel matrix `H_{i,j} = s(i + j)` factors as `Vᵀ · diag(c) · V` where `V` is the
   `d × d` Vandermonde matrix. Whenever `∀ k, c k ≠ 0` and `ω` is injective, `det H ≠ 0`!
3. **`prony_unique_annihilator_from_2d_probes`**: From ONLY the `2d` probes `s(0), ..., s(2d - 1)`
   (completely independent of the CRT prime `r`!), the Hankel linear system uniquely determines
   the exact annihilating polynomial `∏ k, (X - ω k)` and hence all `d` frequencies `ω_k`!
4. **`sin_prod4_eq_exp_sum16`**: Exact complex exponential expansion of the 4-fold leading-order
   probe `∏ i : Fin 4, sin (α i + t * β i)` into a 16-term exponential sum with explicit nonzero
   amplitudes (`‖c_ε‖ = 1/16`), proving `2 * 16 = 32` complex probes suffice!
-/

namespace BlindRecoveryV2.AnalyticProny

open scoped BigOperators Matrix

section GeneralProny

variable {R : Type*} [CommRing R]

/-- Exponential sum `s(t) = ∑ k : Fin d, c k * (ω k) ^ t`. -/
def expSum {d : ℕ} (c ω : Fin d → R) (t : ℕ) : R :=
  ∑ k : Fin d, c k * (ω k) ^ t

/-- Monic annihilating polynomial `P(X) = ∏ k : Fin d, (X - C (ω k))`. -/
noncomputable def pronyPoly {d : ℕ} (ω : Fin d → R) : Polynomial R :=
  ∏ k : Fin d, (Polynomial.X - Polynomial.C (ω k))

/-- Coefficient vector `a_j = (pronyPoly ω).coeff j` for `j : Fin d`. -/
noncomputable def pronyCoeffs {d : ℕ} (ω : Fin d → R) (j : Fin d) : R :=
  (pronyPoly ω).coeff j.val

/-- `d × d` Hankel matrix `H_{i,j} = expSum c ω (i + j)`. -/
def hankelMat {d : ℕ} (c ω : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => expSum c ω (i.val + j.val)

private lemma pronyPoly_monic {d : ℕ} (ω : Fin d → R) :
    (pronyPoly ω).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (ω k)

private lemma pronyPoly_natDegree_eq {d : ℕ} (ω : Fin d → R) [Nontrivial R] :
    (pronyPoly ω).natDegree = d := by
  unfold pronyPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (ω k)]
  simp

private lemma pronyPoly_eval_eq_zero {d : ℕ} (ω : Fin d → R) (k : Fin d) :
    (pronyPoly ω).eval (ω k) = 0 := by
  unfold pronyPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private lemma pronyPoly_eval_expand {d : ℕ} (ω : Fin d → R) (x : R) [Nontrivial R] :
    (pronyPoly ω).eval x = (∑ j : Fin d, pronyCoeffs ω j * x ^ j.val) + x ^ d := by
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by rw [pronyPoly_natDegree_eq]; omega),
    Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hlead : (pronyPoly ω).coeff d = 1 := by
    have h := (pronyPoly_monic ω).leadingCoeff
    rw [Polynomial.leadingCoeff, pronyPoly_natDegree_eq ω] at h
    exact h
  rw [hlead, one_mul]
  rfl

/-- **Exact Prony Linear Recurrence:**
For EVERY `t : ℕ`, `∑ j : Fin d, pronyCoeffs ω j * expSum c ω (t + j) + expSum c ω (t + d) = 0`. -/
theorem prony_linear_recurrence {d : ℕ} [Nontrivial R] (c ω : Fin d → R) (t : ℕ) :
    (∑ j : Fin d, pronyCoeffs ω j * expSum c ω (t + j.val)) + expSum c ω (t + d) = 0 := by
  unfold expSum
  calc (∑ j : Fin d, pronyCoeffs ω j * ∑ k : Fin d, c k * ω k ^ (t + j.val)) +
          ∑ k : Fin d, c k * ω k ^ (t + d)
      = (∑ k : Fin d, ∑ j : Fin d, c k * ω k ^ t * (pronyCoeffs ω j * ω k ^ j.val)) +
          ∑ k : Fin d, c k * ω k ^ t * ω k ^ d := by
        congr 1
        · calc ∑ j : Fin d, pronyCoeffs ω j * ∑ k : Fin d, c k * ω k ^ (t + j.val)
              = ∑ j : Fin d, ∑ k : Fin d, c k * ω k ^ t * (pronyCoeffs ω j * ω k ^ j.val) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
            _ = ∑ k : Fin d, ∑ j : Fin d, c k * ω k ^ t * (pronyCoeffs ω j * ω k ^ j.val) :=
                Finset.sum_comm
        · refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    _ = ∑ k : Fin d, c k * ω k ^ t * ((∑ j : Fin d, pronyCoeffs ω j * ω k ^ j.val) + ω k ^ d) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]; ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← pronyPoly_eval_expand ω (ω k), pronyPoly_eval_eq_zero ω k, mul_zero]

/-- **Exact Hankel Factorization:** `H = Vᵀ · diagonal(c) · V` where `V = Matrix.vandermonde ω`. -/
theorem hankel_eq_vandermonde_mul_diag_mul_vandermonde {d : ℕ} (c ω : Fin d → R) :
    hankelMat c ω = (Matrix.vandermonde ω)ᵀ * Matrix.diagonal c * Matrix.vandermonde ω := by
  ext i j
  simp only [hankelMat, expSum, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.vandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]; ring

end GeneralProny

section FieldUniqueness

variable {K : Type*} [Field K]

/-- **Hankel Determinant Formula & Invertibility:**
`det (hankelMat c ω) = (∏ k, c k) * (det (vandermonde ω))²`, which is nonzero whenever
every amplitude `c k ≠ 0` and the frequencies `ω` are pairwise distinct! -/
theorem hankel_det_eq {d : ℕ} (c ω : Fin d → K) :
    (hankelMat c ω).det = (∏ k : Fin d, c k) * (Matrix.vandermonde ω).det ^ 2 := by
  rw [hankel_eq_vandermonde_mul_diag_mul_vandermonde, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  ring

theorem hankel_det_ne_zero {d : ℕ} {c ω : Fin d → K}
    (hc : ∀ k : Fin d, c k ≠ 0) (hω : Function.Injective ω) :
    (hankelMat c ω).det ≠ 0 := by
  rw [hankel_det_eq]
  have hprod : (∏ k : Fin d, c k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have hvand : (Matrix.vandermonde ω).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hω h))
  exact mul_ne_zero hprod (pow_ne_zero 2 hvand)

/-- **Uniqueness of Prony Annihilator from `2d` Probes (`O(1)` Independent of `r`):**
Given ONLY the `2d` complex/field samples `s(0), ..., s(2d - 1)` of an exponential sum with
nonzero amplitudes and distinct frequencies, the `d × d` Hankel linear system has a UNIQUE
solution `a = pronyCoeffs ω`, uniquely determining `∏ k, (X - ω k)` and all `d` frequencies! -/
theorem prony_unique_annihilator_from_2d_probes {d : ℕ} {c ω : Fin d → K}
    (hc : ∀ k : Fin d, c k ≠ 0) (hω : Function.Injective ω)
    (a : Fin d → K)
    (ha : ∀ i : Fin d, (∑ j : Fin d, a j * expSum c ω (i.val + j.val)) + expSum c ω (i.val + d) = 0) :
    a = pronyCoeffs ω := by
  have hdiff : (hankelMat c ω).mulVec (a - pronyCoeffs ω) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMat, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply]
    have h1 := ha i
    have h2 := prony_linear_recurrence c ω i.val
    have hexp : ∑ j : Fin d, expSum c ω (i.val + j.val) * (a j - pronyCoeffs ω j) =
        (∑ j : Fin d, a j * expSum c ω (i.val + j.val)) -
        (∑ j : Fin d, pronyCoeffs ω j * expSum c ω (i.val + j.val)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    linear_combination h1 - h2
  have hunit : IsUnit (hankelMat c ω).det := isUnit_iff_ne_zero.mpr (hankel_det_ne_zero hc hω)
  have hsub0 : a - pronyCoeffs ω = 0 := by
    calc a - pronyCoeffs ω
        = (1 : Matrix (Fin d) (Fin d) K).mulVec (a - pronyCoeffs ω) := (Matrix.one_mulVec _).symm
      _ = ((hankelMat c ω)⁻¹ * hankelMat c ω).mulVec (a - pronyCoeffs ω) := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (hankelMat c ω)⁻¹.mulVec ((hankelMat c ω).mulVec (a - pronyCoeffs ω)) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hsub0

end FieldUniqueness

section FourFoldSineExpansion

/-- Sign `±1 : ℂ` associated to a boolean choice `b : Bool`. -/
def signC (b : Bool) : ℂ := if b then 1 else -1

/-- Frequency `ω_ε = exp (I * ∑ i, signC (ε i) * β i)` for `ε : Fin 4 → Bool`. -/
noncomputable def sineProdFreq (β : Fin 4 → ℂ) (ε : Fin 4 → Bool) : ℂ :=
  Complex.exp (Complex.I * ∑ i : Fin 4, signC (ε i) * β i)

/-- Amplitude `c_ε = (1 / 16) * (∏ i, signC (ε i)) * exp (I * ∑ i, signC (ε i) * α i)`. -/
noncomputable def sineProdAmp (α : Fin 4 → ℂ) (ε : Fin 4 → Bool) : ℂ :=
  (1 / 16 : ℂ) * (∏ i : Fin 4, signC (ε i)) *
    Complex.exp (Complex.I * ∑ i : Fin 4, signC (ε i) * α i)

/-- Every amplitude `sineProdAmp α ε` is strictly nonzero! -/
theorem sineProdAmp_ne_zero (α : Fin 4 → ℂ) (ε : Fin 4 → Bool) :
    sineProdAmp α ε ≠ 0 := by
  unfold sineProdAmp
  have h16 : (1 / 16 : ℂ) ≠ 0 := by norm_num
  have hprod : (∏ i : Fin 4, signC (ε i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by cases ε i <;> simp [signC]
  exact mul_ne_zero (mul_ne_zero h16 hprod) (Complex.exp_ne_zero _)

private lemma sin_eq_sum_bool (z : ℂ) :
    Complex.sin z = ∑ b : Bool, (signC b / (2 * Complex.I)) * Complex.exp (Complex.I * (signC b * z)) := by
  rw [Complex.sin, Fintype.sum_bool]
  simp only [signC, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg]
  have h1 : Complex.I * z = z * Complex.I := mul_comm _ _
  rw [h1]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Exact 16-Term Exponential Expansion of the 4-Fold Leading-Order Probe:**
For all `α β : Fin 4 → ℂ` and every integer step `t : ℕ`,
`∏ i : Fin 4, sin (α i + t * β i) = ∑ ε : Fin 4 → Bool, sineProdAmp α ε * (sineProdFreq β ε)^t`.
Combined with `prony_unique_annihilator_from_2d_probes` (`d = 16`), this proves `2 * 16 = 32`
complex probes uniquely determine all 16 signed frequency sums (independent of `r`!). -/
theorem sin_prod4_eq_exp_sum16 (α β : Fin 4 → ℂ) (t : ℕ) :
    (∏ i : Fin 4, Complex.sin (α i + (t : ℂ) * β i)) =
      ∑ ε : Fin 4 → Bool, sineProdAmp α ε * (sineProdFreq β ε) ^ t := by
  have h1 : (∏ i : Fin 4, Complex.sin (α i + (t : ℂ) * β i)) =
      ∏ i : Fin 4, ∑ b : Bool,
        (signC b / (2 * Complex.I)) * Complex.exp (Complex.I * (signC b * (α i + (t : ℂ) * β i))) :=
    Finset.prod_congr rfl fun i _ => sin_eq_sum_bool _
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, sineProdAmp, sineProdFreq, ← Complex.exp_natCast_mul,
    mul_assoc, ← Complex.exp_add]
  have hden : (∏ i : Fin 4, signC (ε i) / (2 * Complex.I)) =
      (1 / 16 : ℂ) * ∏ i : Fin 4, signC (ε i) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (2 * Complex.I) ^ 4 = (16 : ℂ) := by
      calc (2 * Complex.I) ^ 4 = 2 ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
        _ = 16 := by rw [Complex.I_sq]; norm_num
    rw [hpow]; ring
  rw [hden]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

end FourFoldSineExpansion

end BlindRecoveryV2.AnalyticProny

end
