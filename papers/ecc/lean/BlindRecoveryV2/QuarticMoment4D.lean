module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree-4 Quartic Power-Sum `p₂(Z)`, `O(ℓ²)` CRT Bound, & Minimality of Degree 4

Upgrades Paper 2's degree-8 `O(ℓ⁴)` invariant `invPolyFMv` to the degree-4 quartic power-sum
`quarticMoment4D M = ∑ i : Fin 4, (m_i · Z)^4 ∈ ℤ[Z₀..Z₃]` (35 monomials instead of 660):
1. **`quadMoment4D_eq_ell_norm_sq`**: Degree 2 collapses identically to `ℓ * ∑ Z_j^2` (proving
   degree 4 is minimal among sign- and permutation-invariant polynomial moments of `M`).
2. **`blindQuarticMod_eq_map`**: `quarticMoment4D M mod r` is computable 100% blindly from any
   permuted, arbitrarily rescaled normals `w_i = c_i • (M_{σ(i)} mod r)`.
3. **`quarticMoment4D_coeff_bound`**: Every integer coefficient of `quarticMoment4D M` satisfies
   `|c_α| ≤ 64 * ℓ^2` (halving the CRT bit-length from `O(ℓ^4)` to `O(ℓ^2)`).
-/

namespace BlindRecoveryV2.QuarticMoment4D

open scoped BigOperators Matrix

section Definitions

/-- Linear form `∑ j, M i j * X_j` in `MvPolynomial (Fin 4) R`. -/
noncomputable def rowLinForm {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) :
    MvPolynomial (Fin 4) R :=
  ∑ j : Fin 4, MvPolynomial.C (M i j) * MvPolynomial.X j

/-- Degree-2 quadratic moment `p₁(Z) = ∑ i : Fin 4, (m_i · Z)^2`. -/
noncomputable def quadMoment4D (M : Matrix (Fin 4) (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  ∑ i : Fin 4, (rowLinForm M i) ^ 2

/-- Degree-4 quartic power-sum `p₂(Z) = ∑ i : Fin 4, (m_i · Z)^4 ∈ ℤ[Z₀, Z₁, Z₂, Z₃]`. -/
noncomputable def quarticMoment4D (M : Matrix (Fin 4) (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  ∑ i : Fin 4, (rowLinForm M i) ^ 4

/-- 100% blind mod-`r` quartic power-sum built from 4 unnormalized, unordered normals `w`. -/
noncomputable def blindQuarticMod (ℓ r : ℕ) (w : Fin 4 → (Fin 4 → ZMod r)) :
    MvPolynomial (Fin 4) (ZMod r) :=
  ∑ i : Fin 4,
    MvPolynomial.C (((ℓ : ZMod r) * (dotProduct (w i) (w i))⁻¹) ^ 2) *
      (∑ j : Fin 4, MvPolynomial.C (w i j) * MvPolynomial.X j) ^ 4

/-- 3rd-derivative tensor `T_{a,b,c}(z) = ∑ i : Fin 4, (m_i · z) * m_{i,a} * m_{i,b} * m_{i,c}`
over `ZMod ℓ` (directly readable from the monomial coefficients of `quarticMoment4D M mod ℓ`). -/
def d3Tensor4D {ℓ : ℕ} (M : Matrix (Fin 4) (Fin 4) ℤ) (z : Fin 4 → ZMod ℓ)
    (a b c : Fin 4) : ZMod ℓ :=
  ∑ i : Fin 4,
    (dotProduct (fun j => (M i j : ZMod ℓ)) z) *
      (M i a : ZMod ℓ) * (M i b : ZMod ℓ) * (M i c : ZMod ℓ)

/-- Isotropic plane generators `e₁, e₂, d₁, d₂` and `uVec, vVec` over `ZMod ℓ` (matching Paper 2). -/
def e₁ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![1, 0, a₀, b₀]
def e₂ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![0, 1, -b₀, a₀]
def d₁ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![(2 : ZMod ℓ)⁻¹, 0, -a₀ * (2 : ZMod ℓ)⁻¹, -b₀ * (2 : ZMod ℓ)⁻¹]
def d₂ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![0, (2 : ZMod ℓ)⁻¹, b₀ * (2 : ZMod ℓ)⁻¹, -a₀ * (2 : ZMod ℓ)⁻¹]
def uVec {ℓ : ℕ} (a₀ b₀ x : ZMod ℓ) : Fin 4 → ZMod ℓ := e₁ a₀ b₀ + x • d₂ a₀ b₀
def vVec {ℓ : ℕ} (a₀ b₀ x : ZMod ℓ) : Fin 4 → ZMod ℓ := e₂ a₀ b₀ - x • d₁ a₀ b₀

/-- The 2D isotropic plane `K_x = span{u(x), v(x)} ⊆ (ZMod ℓ)^4`. -/
def planeV {ℓ : ℕ} (a₀ b₀ x : ZMod ℓ) : Set (Fin 4 → ZMod ℓ) :=
  {z | ∃ s t : ZMod ℓ, z = s • uVec a₀ b₀ x + t • vVec a₀ b₀ x}

end Definitions

section MinimalityAndBlindness

/-- **Minimality of Degree 4**: For every orthogonal `M` (`Mᵀ * M = ℓ • 1`), the degree-2
moment `p₁(Z)` collapses identically to `ℓ * (Z₀² + Z₁² + Z₂² + Z₃²)`, independent of `M` and `x`. -/
theorem quadMoment4D_eq_ell_norm_sq {ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    quadMoment4D M = MvPolynomial.C (ℓ : ℤ) * ∑ j : Fin 4, (MvPolynomial.X j) ^ 2 := by
  have hentry : ∀ j k : Fin 4, ∑ i : Fin 4, M i j * M i k = if j = k then (ℓ : ℤ) else 0 := by
    intro j k
    have h := congrFun (congrFun hMtM j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using h
  unfold quadMoment4D rowLinForm
  calc ∑ i : Fin 4, (∑ j : Fin 4, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ 2
      = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          MvPolynomial.C (M i j * M i k) * (MvPolynomial.X j * MvPolynomial.X k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]; ring
    _ = ∑ j : Fin 4, ∑ k : Fin 4,
          MvPolynomial.C (∑ i : Fin 4, M i j * M i k) * (MvPolynomial.X j * MvPolynomial.X k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum, Finset.sum_mul]
    _ = MvPolynomial.C (ℓ : ℤ) * ∑ j : Fin 4, (MvPolynomial.X j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hentry, apply_ite MvPolynomial.C, map_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]

/-- **100% Blind Mod-`r` Computation**: `blindQuarticMod ℓ r w` equals `quarticMoment4D M mod r`
for ANY permutation `σ` and ANY nonzero rescalings `c_i` of the rows of `M mod r`. -/
theorem blindQuarticMod_eq_map {ℓ r : ℕ} [Fact r.Prime] (hrℓ : (ℓ : ZMod r) ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    {w : Fin 4 → (Fin 4 → ZMod r)} {σ : Equiv.Perm (Fin 4)} {c : Fin 4 → ZMod r}
    (hc : ∀ i, c i ≠ 0)
    (hw : ∀ i, w i = c i • (fun j => (M (σ i) j : ZMod r))) :
    blindQuarticMod ℓ r w = (quarticMoment4D M).map (Int.castRingHom (ZMod r)) := by
  unfold blindQuarticMod quarticMoment4D rowLinForm
  rw [map_sum]
  refine Fintype.sum_bijective σ σ.bijective _ _ fun i => ?_
  have hrow_sq : dotProduct (fun j => (M (σ i) j : ZMod r)) (fun j => (M (σ i) j : ZMod r)) = (ℓ : ZMod r) := by
    have h := congrFun (congrFun hMMt (σ i)) (σ i)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h
    have hcast := congrArg (Int.cast : ℤ → ZMod r) h
    simpa [dotProduct] using hcast
  have hw_sq : dotProduct (w i) (w i) = c i ^ 2 * (ℓ : ZMod r) := by
    rw [hw i, dotProduct_smul, smul_dotProduct, hrow_sq, smul_eq_mul, smul_eq_mul]; ring
  have hlin : ∑ j : Fin 4, MvPolynomial.C (w i j) * MvPolynomial.X j =
      MvPolynomial.C (c i) * ∑ j : Fin 4, MvPolynomial.C (M (σ i) j : ZMod r) * MvPolynomial.X j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : w i j = c i * (M (σ i) j : ZMod r) := by simpa using congrFun (hw i) j
    rw [hj, map_mul, mul_assoc]
  let S : MvPolynomial (Fin 4) (ZMod r) :=
    ∑ j : Fin 4, MvPolynomial.C (M (σ i) j : ZMod r) * MvPolynomial.X j
  have hcancel : ((ℓ : ZMod r) * (c i ^ 2 * (ℓ : ZMod r))⁻¹) ^ 2 * c i ^ 4 = 1 := by
    field_simp [hc i, hrℓ]
  have hstep : MvPolynomial.C (((ℓ : ZMod r) * (c i ^ 2 * (ℓ : ZMod r))⁻¹) ^ 2) *
      (MvPolynomial.C (c i) * S) ^ 4 = S ^ 4 := by
    rw [mul_pow (MvPolynomial.C (c i)) S 4, ← mul_assoc, ← map_pow, ← map_mul, hcancel, map_one, one_mul]
  rw [hw_sq, hlin]
  change MvPolynomial.C (((ℓ : ZMod r) * (c i ^ 2 * (ℓ : ZMod r))⁻¹) ^ 2) *
      (MvPolynomial.C (c i) * S) ^ 4 = _
  rw [hstep, map_pow, map_sum]
  refine congrArg (· ^ 4) (Finset.sum_congr rfl fun j _ => by simp)

end MinimalityAndBlindness

section CoefficientBound

private noncomputable def mvL1 (q : MvPolynomial (Fin 4) ℤ) : ℤ :=
  ∑ α ∈ q.support, |q.coeff α|

private lemma mvL1_nonneg (q : MvPolynomial (Fin 4) ℤ) : 0 ≤ mvL1 q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma coeff_abs_le_mvL1 (q : MvPolynomial (Fin 4) ℤ) (α : Fin 4 →₀ ℕ) :
    |q.coeff α| ≤ mvL1 q := by
  by_cases h : α ∈ q.support
  · exact Finset.single_le_sum (f := fun β => |q.coeff β|) (fun _ _ => abs_nonneg _) h
  · rw [MvPolynomial.notMem_support_iff.mp h, abs_zero]; exact mvL1_nonneg q

private lemma mvL1_add_le (p q : MvPolynomial (Fin 4) ℤ) : mvL1 (p + q) ≤ mvL1 p + mvL1 q := by
  classical
  calc mvL1 (p + q)
      ≤ ∑ α ∈ p.support ∪ q.support, |(p + q).coeff α| :=
        Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add fun _ _ _ => abs_nonneg _
    _ ≤ ∑ α ∈ p.support ∪ q.support, (|p.coeff α| + |q.coeff α|) :=
        Finset.sum_le_sum fun α _ => by
          rw [show (p + q).coeff α = p.coeff α + q.coeff α from by simp]; exact abs_add_le _ _
    _ = (∑ α ∈ p.support ∪ q.support, |p.coeff α|) + (∑ α ∈ p.support ∪ q.support, |q.coeff α|) :=
        Finset.sum_add_distrib
    _ = mvL1 p + mvL1 q := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun α _ hα => by
            rw [MvPolynomial.notMem_support_iff.mp hα, abs_zero]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun α _ hα => by
            rw [MvPolynomial.notMem_support_iff.mp hα, abs_zero]).symm

private lemma mvL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 4) ℤ) :
    mvL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvL1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvL1_add_le _ _).trans (add_le_add le_rfl ih)

private lemma mvL1_monomial (α : Fin 4 →₀ ℕ) (c : ℤ) : mvL1 (MvPolynomial.monomial α c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [mvL1]
  · simp [mvL1, MvPolynomial.support_monomial, hc]

private lemma mvL1_mul_le (p q : MvPolynomial (Fin 4) ℤ) : mvL1 (p * q) ≤ mvL1 p * mvL1 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  calc mvL1 (∑ α ∈ p.support, MvPolynomial.monomial α (p.coeff α) *
          ∑ β ∈ q.support, MvPolynomial.monomial β (q.coeff β))
      ≤ ∑ α ∈ p.support, mvL1 (MvPolynomial.monomial α (p.coeff α) *
          ∑ β ∈ q.support, MvPolynomial.monomial β (q.coeff β)) := mvL1_sum_le _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ q.support, |p.coeff α| * |q.coeff β| := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [Finset.mul_sum]
        refine (mvL1_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [MvPolynomial.monomial_mul_monomial, mvL1_monomial, abs_mul]
    _ = mvL1 p * mvL1 q := by simp only [mvL1, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm

private lemma mvL1_pow_le (p : MvPolynomial (Fin 4) ℤ) (k : ℕ) : mvL1 (p ^ k) ≤ (mvL1 p) ^ k := by
  induction k with
  | zero => simp [mvL1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (mvL1_nonneg p))

private lemma cauchy_schwarz_fin4_int (v : Fin 4 → ℤ) :
    (∑ j : Fin 4, |v j|) ^ 2 ≤ 4 * ∑ j : Fin 4, (v j) ^ 2 := by
  simp only [Fin.sum_univ_four]
  have h0 : 0 ≤ (|v 0| - |v 1|) ^ 2 + (|v 0| - |v 2|) ^ 2 + (|v 0| - |v 3|) ^ 2 +
      (|v 1| - |v 2|) ^ 2 + (|v 1| - |v 3|) ^ 2 + (|v 2| - |v 3|) ^ 2 := by positivity
  have hsq : ∀ j : Fin 4, |v j| ^ 2 = (v j) ^ 2 := fun j => sq_abs (v j)
  linarith only [h0, hsq 0, hsq 1, hsq 2, hsq 3]

/-- **Sharp `O(ℓ²)` CRT Coefficient Bound**: Every monomial coefficient of `quarticMoment4D M`
is bounded in absolute value by `64 * ℓ²` (two full powers of `ℓ` smaller than Paper 2's `(1 + 4ℓ)⁴`). -/
theorem quarticMoment4D_coeff_bound {ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) (α : Fin 4 →₀ ℕ) :
    |(quarticMoment4D M).coeff α| ≤ 64 * (ℓ : ℤ) ^ 2 := by
  have hrow_l1 : ∀ i : Fin 4, mvL1 (rowLinForm M i) ≤ ∑ j : Fin 4, |M i j| := fun i => by
    unfold rowLinForm
    refine (mvL1_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hmon : MvPolynomial.C (M i j) * MvPolynomial.X j =
        MvPolynomial.monomial (Finsupp.single j 1) (M i j) := by
      rw [MvPolynomial.C_mul_X_eq_monomial]
    rw [hmon, mvL1_monomial]
  have hrow_sq : ∀ i : Fin 4, ∑ j : Fin 4, (M i j) ^ 2 = (ℓ : ℤ) := fun i => by
    have h := congrFun (congrFun hMMt i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h
    simpa [sq] using h
  have hrow_pow4 : ∀ i : Fin 4, mvL1 ((rowLinForm M i) ^ 4) ≤ 16 * (ℓ : ℤ) ^ 2 := fun i => by
    have h1 : 0 ≤ mvL1 (rowLinForm M i) := mvL1_nonneg _
    have h2 : (mvL1 (rowLinForm M i)) ^ 2 ≤ 4 * (ℓ : ℤ) := by
      have hle : mvL1 (rowLinForm M i) ≤ ∑ j : Fin 4, |M i j| := hrow_l1 i
      have hsq1 : (mvL1 (rowLinForm M i)) ^ 2 ≤ (∑ j : Fin 4, |M i j|) ^ 2 :=
        pow_le_pow_left₀ h1 hle 2
      have hcs := cauchy_schwarz_fin4_int (fun j => M i j)
      rw [hrow_sq i] at hcs
      exact hsq1.trans hcs
    have h3 : (mvL1 (rowLinForm M i)) ^ 4 ≤ (4 * (ℓ : ℤ)) ^ 2 := by
      rw [show (mvL1 (rowLinForm M i)) ^ 4 = ((mvL1 (rowLinForm M i)) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) h2 2
    exact (mvL1_pow_le _ 4).trans (by linarith only [h3])
  refine (coeff_abs_le_mvL1 _ α).trans ?_
  unfold quarticMoment4D
  calc mvL1 (∑ i : Fin 4, (rowLinForm M i) ^ 4)
      ≤ ∑ i : Fin 4, mvL1 ((rowLinForm M i) ^ 4) := mvL1_sum_le _ _
    _ ≤ ∑ _i : Fin 4, (16 * (ℓ : ℤ) ^ 2) := Finset.sum_le_sum fun i _ => hrow_pow4 i
    _ = 64 * (ℓ : ℤ) ^ 2 := by simp; ring

end CoefficientBound

end BlindRecoveryV2.QuarticMoment4D

end
