module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact `S₂`-Symmetrization & Frobenius Equivariance of Characteristic-2 Semaev `f₃`

Formalizes the exact algebraic structure behind Target 3 (`target3_semaev_symmetrized_orbits.py`):
over any characteristic-2 Koblitz curve `E : y² + xy = x³ + a x² + b` (`b ∈ 𝔽₂`, so `b² = b`),
the third Semaev summation polynomial
`f₃(x₁, x₂, x₃) = x₁² x₂² + x₁² x₃² + x₂² x₃² + x₁ x₂ x₃ + b`
1. **`semaev_f3_char2_sym_factor`**: factors identically through the `S₂` elementary symmetric
   quotient `(e₁, e₂) = (x₁ + x₂, x₁ x₂)` as `e₁² x₃² + e₂ x₃ + e₂² + b`, and
2. **`semaev_f3_char2_frob_comm` & `semaev_f3_char2_zero_iff_frob`**: commutes identically
   with Frobenius squaring `x ↦ x²`, justifying the exact `S₂ × Gal(𝔽_{2ⁿ}/𝔽₂)` witness-orbit
   quotient whose empirical cut ranks still saturate at 94–100%.
-/

namespace PQCATG.SemaevSymmetrization

/-- Third Semaev summation polynomial over a characteristic-2 ordinary curve `y² + xy = x³ + ax² + b`. -/
def semaevF3Char2 {K : Type*} [CommRing K] (b x₁ x₂ x₃ : K) : K :=
  x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2 + x₁ * x₂ * x₃ + b

/-- Reduced `S₂`-symmetrized Semaev polynomial in `(e₁, e₂) = (x₁ + x₂, x₁ x₂)`. -/
def semaevF3Sym {K : Type*} [CommRing K] (b e₁ e₂ x₃ : K) : K :=
  e₁ ^ 2 * x₃ ^ 2 + e₂ * x₃ + e₂ ^ 2 + b

private lemma add_sq_char2 {K : Type*} [CommRing K] [CharP K 2] (u v : K) :
    (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
    _ = u ^ 2 + 0 * (u * v) + v ^ 2 := by rw [h2]
    _ = u ^ 2 + v ^ 2 := by ring

/-- **Exact `S₂` Elementary-Symmetric Factorization of Semaev `f₃` in Characteristic 2:**
`semaevF3Char2 b x₁ x₂ x₃ = semaevF3Sym b (x₁ + x₂) (x₁ * x₂) x₃` identically! -/
theorem semaev_f3_char2_sym_factor {K : Type*} [CommRing K] [CharP K 2] (b x₁ x₂ x₃ : K) :
    semaevF3Char2 b x₁ x₂ x₃ = semaevF3Sym b (x₁ + x₂) (x₁ * x₂) x₃ := by
  unfold semaevF3Char2 semaevF3Sym
  rw [add_sq_char2 x₁ x₂]
  ring

/-- **Exact Frobenius Equivariance of Koblitz Semaev `f₃` (`b² = b`):**
`semaevF3Char2 b (x₁²) (x₂²) (x₃²) = (semaevF3Char2 b x₁ x₂ x₃)²` identically! -/
theorem semaev_f3_char2_frob_comm {K : Type*} [CommRing K] [CharP K 2] {b : K} (hb : b ^ 2 = b)
    (x₁ x₂ x₃ : K) :
    semaevF3Char2 b (x₁ ^ 2) (x₂ ^ 2) (x₃ ^ 2) = (semaevF3Char2 b x₁ x₂ x₃) ^ 2 := by
  unfold semaevF3Char2
  rw [add_sq_char2, add_sq_char2, add_sq_char2, add_sq_char2, hb]
  ring

/-- **Zero-Locus Invariance Under `S₂ × Frobenius`:**
Over any characteristic-2 field with Koblitz constant `b² = b`, `(x₁², x₂², x₃²)` is a zero of
Semaev `f₃` IF AND ONLY IF `(x₁, x₂, x₃)` is a zero, and both depend only on `(x₁+x₂, x₁x₂)`. -/
theorem semaev_f3_char2_zero_iff_frob {K : Type*} [Field K] [CharP K 2] {b : K} (hb : b ^ 2 = b)
    (x₁ x₂ x₃ : K) :
    semaevF3Char2 b (x₁ ^ 2) (x₂ ^ 2) (x₃ ^ 2) = 0 ↔ semaevF3Char2 b x₁ x₂ x₃ = 0 := by
  rw [semaev_f3_char2_frob_comm hb, sq_eq_zero_iff]

end PQCATG.SemaevSymmetrization

end