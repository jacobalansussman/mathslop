module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bridge 12 (ECC Track 2): Kummer-Line `x`-Only Biquadratic Identities & 2-to-1 Fiber Rigidity

Formalizes the exact representation-theoretic geometry of the elliptic-curve Kummer line
`X(E) = E / {±1}` and derives the Montgomery 2-register differential ladder as the
minimal surviving residual-stream representation for `x`-only scalar multiplication:

1. **Exact Chord-and-Tangent Vieta Collinearity:**
   On any short Weierstrass curve `y² = x³ + ax + b`, the chord line `y = m(x - x₁) + y₁`
   through `(x₁, y₁)` and `(x₂, y₂)` intersects `E` at a unique third abscissa
   `x₃ = m² - x₁ - x₂`, satisfying the exact cubic factorization
   `(x³ + ax + b) - (m(x - x₁) + y₁)² = (x - x₁)(x - x₂)(x - x₃)`.
2. **Exact `y`-Free Kummer-Line Biquadratic Sum & Product Identities:**
   Both `x(P+Q) + x(P-Q)` and `x(P+Q) · x(P-Q)` depend *exclusively* on `(x₁, x₂)`
   (zero `y₁, y₂` dependence!).
3. **Exact 2-to-1 `x`-Only Addition Fiber Ambiguity (`x_+ ≠ x_-`):**
   For `char K ≠ 2` and `y₁, y₂ ≠ 0`, `x(P+Q) - x(P-Q) = -4 y₁ y₂ / (x₁ - x₂)² ≠ 0`,
   proving the exact 2-to-1 fiber obstruction (1-bit supplementary storage lower bound)
   resolved with zero extra coordinates by carrying `x(P - Q)` in Montgomery's ladder.
-/

namespace PQCATG.ECCKummerAndGroupLaw

/-- **Theorem 12.1 (Exact Chord-and-Tangent Vieta Collinearity Factorization):**
Over any commutative ring `R`, whenever `(x₁, y₁)` and `(x₂, y₂)` satisfy
`y₁² = x₁³ + a x₁ + b`, `y₂² = x₂³ + a x₂ + b`, and `y₂ - y₁ = m (x₂ - x₁)`,
setting `x₃ = m² - x₁ - x₂` yields the exact Bézout degree-3 factorization
`(x₂ - x₁) · ((x³ + ax + b) - (m(x - x₁) + y₁)²) = (x₂ - x₁) · (x - x₁)(x - x₂)(x - x₃)`. -/
theorem weierstrass_vieta_collinearity_exact
    {R : Type*} [CommRing R] (a b x1 y1 x2 y2 m x : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hm : y2 - y1 = m * (x2 - x1)) :
    (x2 - x1) * ((x ^ 3 + a * x + b) - (m * (x - x1) + y1) ^ 2) =
      (x2 - x1) * ((x - x1) * (x - x2) * (x - (m ^ 2 - x1 - x2))) := by
  have hy2 : y2 = y1 + m * (x2 - x1) := by linear_combination hm
  have hdiff :
      (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + a - 2 * m * y1 - m ^ 2 * (x2 - x1)) = 0 := by
    calc (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + a - 2 * m * y1 - m ^ 2 * (x2 - x1))
        = (x2 ^ 3 + a * x2 + b) - (x1 ^ 3 + a * x1 + b)
          - ((y1 + m * (x2 - x1)) ^ 2 - y1 ^ 2) := by ring
      _ = y2 ^ 2 - y1 ^ 2 - (y2 ^ 2 - y1 ^ 2) := by rw [← h2, ← h1, ← hy2]
      _ = 0 := by ring
  linear_combination (x - x1) * hdiff - (x2 - x1) * h1

/-- **Theorem 12.2 (Exact `y`-Free Kummer-Line Biquadratic Sum Identity):**
Over any field `K`, for any two points `(x₁, y₁)` and `(x₂, y₂)` on `y² = x³ + a x + b`
with `x₁ ≠ x₂`, the sum of `x(P + Q)` and `x(P - Q)` is a pure rational function of
`(x₁, x₂)` alone:
  `x(P + Q) + x(P - Q) = 2 ((x₁ + x₂)(x₁ x₂ + a) + 2 b) / (x₁ - x₂)²`. -/
theorem kummer_biquadratic_sum_identity
    {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 - x2 ≠ 0) :
    let xp := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    let xm := ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    xp + xm = 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) / (x1 - x2) ^ 2 := by
  intro xp xm
  have hsq : (x2 - x1) ^ 2 = (x1 - x2) ^ 2 := by ring
  have hne2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  dsimp only [xp, xm]
  rw [div_pow, div_pow, hsq]
  apply (eq_div_iff hne2).mpr
  calc (((y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) +
        ((-y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2)) * (x1 - x2) ^ 2
      = (y2 - y1) ^ 2 + (-y2 - y1) ^ 2 - 2 * (x1 + x2) * (x1 - x2) ^ 2 := by
          rw [add_mul, sub_mul, sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hne2,
              div_mul_cancel₀ _ hne2]
          ring
    _ = 2 * y1 ^ 2 + 2 * y2 ^ 2 - 2 * (x1 + x2) * (x1 - x2) ^ 2 := by ring
    _ = 2 * (x1 ^ 3 + a * x1 + b) + 2 * (x2 ^ 3 + a * x2 + b)
        - 2 * (x1 + x2) * (x1 - x2) ^ 2 := by rw [h1, h2]
    _ = 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) := by ring

/-- **Theorem 12.3 (Exact `y`-Free Kummer-Line Biquadratic Product Identity):**
Under the same hypotheses, the product `x(P + Q) · x(P - Q)` is ALSO a pure rational
function of `(x₁, x₂)` alone:
  `x(P + Q) · x(P - Q) = ((x₁ x₂ - a)² - 4 b (x₁ + x₂)) / (x₁ - x₂)²`. -/
theorem kummer_biquadratic_prod_identity
    {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 - x2 ≠ 0) :
    let xp := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    let xm := ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    xp * xm = ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) / (x1 - x2) ^ 2 := by
  intro xp xm
  have hsq : (x2 - x1) ^ 2 = (x1 - x2) ^ 2 := by ring
  have hne2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hne4 : (x1 - x2) ^ 4 ≠ 0 := pow_ne_zero 4 hne
  dsimp only [xp, xm]
  rw [div_pow, div_pow, hsq]
  have hnum :
      (((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) *
       ((-y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) =
      (x1 - x2) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) := by
    have hstep :
        (((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) *
         ((-y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) =
        (y2 ^ 2 - y1 ^ 2) ^ 2
        - 2 * (x1 + x2) * (x1 - x2) ^ 2 * (y1 ^ 2 + y2 ^ 2)
        + (x1 + x2) ^ 2 * (x1 - x2) ^ 4 := by ring
    rw [hstep, h1, h2]
    ring
  have hrew :
      ((y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) *
      ((-y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) =
      (((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) *
       ((-y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) / (x1 - x2) ^ 4 := by
    apply (eq_div_iff hne4).mpr
    have h4 : (x1 - x2) ^ 4 = (x1 - x2) ^ 2 * (x1 - x2) ^ 2 := by ring
    rw [h4]
    calc (((y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) *
          ((-y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2)) *
          ((x1 - x2) ^ 2 * (x1 - x2) ^ 2)
        = (((y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) * (x1 - x2) ^ 2) *
          (((-y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) * (x1 - x2) ^ 2) := by ring
      _ = ((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) *
          ((-y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) := by
            have hL : ((y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) * (x1 - x2) ^ 2 =
                (y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2 := by
              rw [sub_mul, sub_mul, div_mul_cancel₀ _ hne2]; ring
            have hR : ((-y2 - y1) ^ 2 / (x1 - x2) ^ 2 - x1 - x2) * (x1 - x2) ^ 2 =
                (-y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2 := by
              rw [sub_mul, sub_mul, div_mul_cancel₀ _ hne2]; ring
            rw [hL, hR]
  rw [hrew, hnum]
  have h4 : (x1 - x2) ^ 4 = (x1 - x2) ^ 2 * (x1 - x2) ^ 2 := by ring
  rw [h4, mul_div_mul_left _ _ hne2]

/-- **Theorem 12.4 (Exact 2-to-1 `x`-Only Addition Fiber Ambiguity):**
For `char K ≠ 2` and non-2-torsion points (`y₁ ≠ 0`, `y₂ ≠ 0`, `x₁ ≠ x₂`), the difference
`x(P + Q) - x(P - Q) = -4 y₁ y₂ / (x₁ - x₂)²` is strictly nonzero, proving that `(x₁, x₂)`
alone leaves an exact 2-element fiber `{x(P+Q), x(P-Q)}` (exact 1-bit supplementary
storage lower bound in `What-must-survive`, resolved by carrying `x(P-Q)`). -/
theorem x_only_addition_fiber_ambiguity_iff
    {K : Type*} [Field K] (x1 y1 x2 y2 : K)
    (h2 : (2 : K) ≠ 0) (hne : x1 - x2 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) :
    let xp := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    let xm := ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    xp - xm = (-4 * y1 * y2) / (x1 - x2) ^ 2 ∧ xp ≠ xm := by
  intro xp xm
  have hsq : (x2 - x1) ^ 2 = (x1 - x2) ^ 2 := by ring
  have hne2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hdiff : xp - xm = (-4 * y1 * y2) / (x1 - x2) ^ 2 := by
    dsimp only [xp, xm]
    rw [div_pow, div_pow, hsq]
    apply (eq_div_iff hne2).mpr
    rw [sub_mul, sub_mul, sub_mul, sub_mul, sub_mul,
        div_mul_cancel₀ _ hne2, div_mul_cancel₀ _ hne2]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have hz : (-4 * y1 * y2) / (x1 - x2) ^ 2 = 0 := by rw [← hdiff, heq, sub_self]
  have hnum0 : -4 * y1 * y2 = 0 := (div_eq_zero_iff.mp hz).resolve_right hne2
  have h4 : (-4 : K) ≠ 0 := by
    have : (-4 : K) = -(2 * 2) := by ring
    rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
  exact mul_ne_zero (mul_ne_zero h4 hy1) hy2 hnum0

end PQCATG.ECCKummerAndGroupLaw

end
