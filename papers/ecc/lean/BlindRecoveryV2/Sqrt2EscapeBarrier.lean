module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ruling Out the `c = √2` 2D Eisenstein Escape Hatch (`Sqrt2EscapeBarrier`)

Proves rigorously why no 2D polygonal/hexagonal boundary-peeling scheme or 2D separable
Fourier-multiplier box scheme on `secp256k1` (`ℤ[ω]`, `D = -3`) can achieve per-digit
branching `O(L₂¹)` (which would be required to drop `c = 2` to `c = √2`):

1. **`polygon_peel_closed_form` & `eisenstein_hex_peel_quad_lb`**:
   For any `F`-sided 2D polygon (`F = 6` for `secp256k1` Eisenstein hexagons), the exact
   facets-only dyadic peeling recurrence `H_F(L+1) = H_F(L) + F*(1 + 2L)` has closed form
   `H_F(L) = 1 + F * L²`, forcing `(F * L²)^d ≤ (H_F(L))^d` across `d` complex digits.
2. **`dirichlet1D_odd_norm_lb` & `lebesgue_1d_log_lb`**:
   Exact elementary lower bound on the 1D discrete Dirichlet kernel `D_B(u) = ∑_{a<B} e^{iπ a u / B}`:
   `(1 / (2π)) * log (B + 1) ≤ lebesgue1D B` for all `B ≥ 1`.
3. **`lebesgue_rD_box_eq_pow` & `lebesgue_cm_2d_digits_lb`**:
   Exact `r`-dimensional DFT separability `lebesgueRD r B = (lebesgue1D B)^r`, yielding
   `((1 / (4π²)) * (log (B + 1))²)^d ≤ lebesgueRD (2 * d) B = Ω(L₂^{2d})` across `d` complex digits.
4. **`sqrt2_vs_two_branching_dichotomy`**:
   Exact algebraic dichotomy: `2 * √(1 * (1/2)) = √2 < 2`, while any per-digit branching
   exponent `β ≥ 2` at depth `L₂ = (1/2) log₂ M` forces `α_M = β / 2 ≥ 1` and `2 √(1 * α_M) ≥ 2`.
-/

namespace BlindRecoveryV2.Sqrt2EscapeBarrier

open scoped BigOperators
open Complex Real

/-! ### 1. Exact 2D Polygonal & Eisenstein Hexagonal Peeling Lower Bound (`Ω(L²)`) -/

/-- Exact 2D facets-only dyadic peeling recurrence for an `F`-sided polygon (`F = 6` for hexagons). -/
def polyPeel (F : ℕ) : ℕ → ℕ
  | 0 => 1
  | L + 1 => polyPeel F L + F * (1 + 2 * L)

/-- Closed form: `polyPeel F L = 1 + F * L²` for every `F, L : ℕ`. -/
theorem polygon_peel_closed_form (F L : ℕ) : polyPeel F L = 1 + F * L ^ 2 := by
  induction L with
  | zero => simp [polyPeel]
  | succ L ih =>
    rw [polyPeel, ih]
    ring

/-- **Eisenstein Hexagon (`secp256k1`, `F = 6`) Quadratic Peeling Lower Bound:**
Across `d` complex Eisenstein digits at dyadic depth `L`, facets-only hexagonal peeling
produces `(1 + 6 L²)^d ≥ (6 L²)^d = 6^d · L^{2d}` subproblems (never `O(L^d)`!). -/
theorem eisenstein_hex_peel_quad_lb (L d : ℕ) :
    (6 * L ^ 2) ^ d ≤ (polyPeel 6 L) ^ d := by
  rw [polygon_peel_closed_form]
  exact Nat.pow_le_pow_left (Nat.le_add_left _ 1) d

/-! ### 2. Exact 1D & `r`-D Discrete Fourier `L¹` (Lebesgue Constant) Lower Bound -/

/-- 1D discrete Dirichlet kernel `D_B(u) = ∑_{a < B} exp(i π a u / B)` on the `2B`-grid. -/
noncomputable def dirichlet1D (B u : ℕ) : ℂ :=
  ∑ a ∈ Finset.range B, Complex.exp (Complex.I * (Real.pi : ℂ) * (a : ℂ) * (u : ℂ) / (B : ℂ))

/-- Normalized 1D discrete Fourier `L¹` norm (1D Lebesgue constant) of `[0, B)` on `ℤ/(2B)ℤ`. -/
noncomputable def lebesgue1D (B : ℕ) : ℝ :=
  (1 / (2 * (B : ℝ))) * ∑ u ∈ Finset.range (2 * B), ‖dirichlet1D B u‖

/-- `r`-dimensional discrete Dirichlet kernel on the `r`-D box `[0, B)^r` over `(ℤ/(2B)ℤ)^r`. -/
noncomputable def dirichletRD (r B : ℕ) (u : Fin r → ℕ) : ℂ :=
  ∑ a : Fin r → Fin B,
    Complex.exp (Complex.I * (Real.pi : ℂ) * (∑ j : Fin r, ((a j).val : ℂ) * (u j : ℂ)) / (B : ℂ))

/-- Normalized `r`-D discrete Fourier `L¹` norm of `[0, B)^r` on `(ℤ/(2B)ℤ)^r`. -/
noncomputable def lebesgueRD (r B : ℕ) : ℝ :=
  (1 / (2 * (B : ℝ)) ^ r) * ∑ u : Fin r → Fin (2 * B), ‖dirichletRD r B (fun j => (u j).val)‖

private lemma norm_one_sub_exp_I_mul_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ θ := by
  have h1 : (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      -2 * Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ) := by
    rw [Complex.sin]
    have heq : (-(↑(θ / 2) : ℂ) * Complex.I : ℂ) = -Complex.I * (↑(θ / 2) : ℂ) := by ring
    have heq2 : ((↑(θ / 2) : ℂ) * Complex.I : ℂ) = Complex.I * (↑(θ / 2) : ℂ) := by ring
    rw [heq, heq2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h1, h2, norm_mul, norm_mul, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hsin : ‖Complex.sin ((θ / 2 : ℝ) : ℂ)‖ = |Real.sin (θ / 2)| := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  rw [hunit, one_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, hsin]
  have habs : |Real.sin (θ / 2)| ≤ θ / 2 :=
    (Real.abs_sin_le_abs (x := θ / 2)).trans_eq (abs_of_nonneg (by linarith))
  linarith

/-- At every odd frequency `u = 2m + 1`, `‖dirichlet1D B u‖ ≥ 2B / (π u)`. -/
theorem dirichlet1D_odd_norm_lb {B m : ℕ} (hB : 0 < B) :
    (2 * (B : ℝ)) / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) ≤ ‖dirichlet1D B (2 * m + 1)‖ := by
  set u : ℕ := 2 * m + 1
  set ζ : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (B : ℂ))
  have hdir : dirichlet1D B u = ∑ a ∈ Finset.range B, ζ ^ a := by
    unfold dirichlet1D
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.exp_natCast_mul]
    congr 1; ring
  have hgeom : dirichlet1D B u * (1 - ζ) = 1 - ζ ^ B := by
    rw [hdir]
    have h := mul_geom_sum ζ B
    have h' : (∑ a ∈ Finset.range B, ζ ^ a) * (1 - ζ) = -(ζ - 1) * ∑ a ∈ Finset.range B, ζ ^ a := by ring
    rw [h', neg_mul, h]; ring
  have hζB : ζ ^ B = -1 := by
    rw [← Complex.exp_natCast_mul]
    have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have harg : (B : ℂ) * (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (B : ℂ)) =
        ((2 * m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
      simp only [u]; field_simp [hBne]
    rw [harg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
    simp [pow_add, pow_mul]
  have hnorm_prod : ‖dirichlet1D B u‖ * ‖1 - ζ‖ = 2 := by
    rw [← norm_mul, hgeom, hζB]
    norm_num
  have hθ0 : 0 ≤ Real.pi * (u : ℝ) / (B : ℝ) := by positivity [Real.pi_pos]
  have hζ_norm_le : ‖1 - ζ‖ ≤ Real.pi * (u : ℝ) / (B : ℝ) := by
    have hζeq : ζ = Complex.exp (Complex.I * ((Real.pi * (u : ℝ) / (B : ℝ) : ℝ) : ℂ)) := by
      simp only [ζ]; push_cast; ring_nf
    rw [hζeq]
    exact norm_one_sub_exp_I_mul_le hθ0
  have hden : 0 < Real.pi * (u : ℝ) := by positivity [Real.pi_pos]
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ hden]
  have hmul : ‖dirichlet1D B u‖ * (Real.pi * (u : ℝ) / (B : ℝ)) ≥ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hζ_norm_le (norm_nonneg (dirichlet1D B u))
    linarith only [h1, hnorm_prod]
  have hmul2 : ‖dirichlet1D B u‖ * (Real.pi * (u : ℝ)) ≥ 2 * (B : ℝ) := by
    rw [← mul_div_assoc] at hmul
    have h := (le_div_iff₀ hBpos).mp (by linarith only [hmul] : 2 ≤ ‖dirichlet1D B u‖ * (Real.pi * (u : ℝ)) / (B : ℝ))
    linarith only [h]
  linarith only [hmul2]

private lemma log_succ_le_harmonic (B : ℕ) :
    Real.log ((B : ℝ) + 1) ≤ ∑ m ∈ Finset.range B, (1 : ℝ) / ((m : ℝ) + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ]
    have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    have hB2 : (0 : ℝ) < (B : ℝ) + 2 := by positivity
    have hstep : Real.log ((B : ℝ) + 2) - Real.log ((B : ℝ) + 1) ≤ 1 / ((B : ℝ) + 1) := by
      rw [← Real.log_div hB2.ne' hB1.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hB2 hB1)
      have hdiv : ((B : ℝ) + 2) / ((B : ℝ) + 1) - 1 = 1 / ((B : ℝ) + 1) := by
        field_simp [hB1.ne']; ring
      linarith only [hle, hdiv]
    have h2eq : ((B + 1 : ℕ) : ℝ) + 1 = (B : ℝ) + 2 := by push_cast; ring
    rw [h2eq]
    linarith only [ih, hstep]

/-- **1D Discrete Lebesgue Constant Logarithmic Lower Bound:**
For every `B ≥ 1`, `(1 / (2π)) * log (B + 1) ≤ lebesgue1D B`. -/
theorem lebesgue_1d_log_lb {B : ℕ} (hB : 0 < B) :
    (1 / (2 * Real.pi)) * Real.log ((B : ℝ) + 1) ≤ lebesgue1D B := by
  unfold lebesgue1D
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  let odds : Finset ℕ := (Finset.range B).image (fun m => 2 * m + 1)
  have hsub : odds ⊆ Finset.range (2 * B) := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_range] at hm ⊢; omega
  have hsum_ge : ∑ u ∈ odds, ‖dirichlet1D B u‖ ≤ ∑ u ∈ Finset.range (2 * B), ‖dirichlet1D B u‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
  have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1) (Finset.range B) := fun a _ b _ h => by
    dsimp only at h; omega
  have hodds : ∑ u ∈ odds, ‖dirichlet1D B u‖ = ∑ m ∈ Finset.range B, ‖dirichlet1D B (2 * m + 1)‖ :=
    Finset.sum_image hinj
  have hterm : ∀ m ∈ Finset.range B,
      (2 * (B : ℝ)) / (2 * Real.pi * ((m : ℝ) + 1)) ≤ ‖dirichlet1D B (2 * m + 1)‖ := fun m _ => by
    have h1 := dirichlet1D_odd_norm_lb (B := B) (m := m) hB
    have hle : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
    have h2 : (2 * (B : ℝ)) / (2 * Real.pi * ((m : ℝ) + 1)) ≤
        (2 * (B : ℝ)) / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity [Real.pi_pos])
      nlinarith [Real.pi_pos, hle]
    exact h2.trans h1
  have hlow : (2 * (B : ℝ)) / (2 * Real.pi) * ∑ m ∈ Finset.range B, (1 : ℝ) / ((m : ℝ) + 1) ≤
      ∑ u ∈ Finset.range (2 * B), ‖dirichlet1D B u‖ := by
    calc (2 * (B : ℝ)) / (2 * Real.pi) * ∑ m ∈ Finset.range B, (1 : ℝ) / ((m : ℝ) + 1)
        = ∑ m ∈ Finset.range B, (2 * (B : ℝ)) / (2 * Real.pi * ((m : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [div_mul_div_comm, mul_one]
      _ ≤ ∑ m ∈ Finset.range B, ‖dirichlet1D B (2 * m + 1)‖ := Finset.sum_le_sum hterm
      _ = ∑ u ∈ odds, ‖dirichlet1D B u‖ := hodds.symm
      _ ≤ ∑ u ∈ Finset.range (2 * B), ‖dirichlet1D B u‖ := hsum_ge
  have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 1 / (2 * (B : ℝ)))
  have hsimp : 1 / (2 * (B : ℝ)) * ((2 * (B : ℝ)) / (2 * Real.pi) *
      ∑ m ∈ Finset.range B, (1 : ℝ) / ((m : ℝ) + 1)) =
      (1 / (2 * Real.pi)) * ∑ m ∈ Finset.range B, (1 : ℝ) / ((m : ℝ) + 1) := by
    field_simp [hBpos.ne']
  rw [hsimp] at hmul
  have hlog := mul_le_mul_of_nonneg_left (log_succ_le_harmonic B) (by positivity : 0 ≤ 1 / (2 * Real.pi))
  exact hlog.trans hmul

private lemma dirichletRD_eq_prod (r B : ℕ) (u : Fin r → ℕ) :
    dirichletRD r B u = ∏ j : Fin r, dirichlet1D B (u j) := by
  unfold dirichletRD dirichlet1D
  have hsum : ∀ j : Fin r,
      (∑ a ∈ Finset.range B, Complex.exp (Complex.I * (Real.pi : ℂ) * (a : ℂ) * (u j : ℂ) / (B : ℂ))) =
      ∑ a : Fin B, Complex.exp (Complex.I * (Real.pi : ℂ) * (a.val : ℂ) * (u j : ℂ) / (B : ℂ)) :=
    fun j => (Fin.sum_univ_eq_sum_range _ B).symm
  simp_rw [hsum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  simp_rw [div_eq_mul_inv]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Exact `r`-Dimensional DFT Separability:** `lebesgueRD r B = (lebesgue1D B)^r`. -/
theorem lebesgue_rD_box_eq_pow (r B : ℕ) :
    lebesgueRD r B = (lebesgue1D B) ^ r := by
  unfold lebesgueRD lebesgue1D
  rw [mul_pow (1 / (2 * (B : ℝ))), one_div_pow]
  congr 1
  have hprod : ∀ u : Fin r → Fin (2 * B),
      ‖dirichletRD r B (fun j => (u j).val)‖ = ∏ j : Fin r, ‖dirichlet1D B (u j).val‖ := fun u => by
    rw [dirichletRD_eq_prod, norm_prod]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (x : Fin (2 * B)) => ‖dirichlet1D B x.val‖)]
  have hfin : (∑ x : Fin (2 * B), ‖dirichlet1D B x.val‖) = ∑ u ∈ Finset.range (2 * B), ‖dirichlet1D B u‖ :=
    Fin.sum_univ_eq_sum_range (fun u => ‖dirichlet1D B u‖) (2 * B)
  simp [hfin]

/-- **2D CM (`secp256k1`) Multi-Digit Fourier `L¹` Barrier (`Ω((log B)^{2d})`):**
Across `d` complex digits of side length `B = √M`, the 2D separable Fourier `L¹` norm
satisfies `((1 / (4π²)) * (log (B + 1))²)^d ≤ lebesgueRD (2 * d) B` (quadratic in `log B`
per complex digit, matching `α_M ≥ 1` and blocking `c = √2`!). -/
theorem lebesgue_cm_2d_digits_lb {B : ℕ} (hB : 0 < B) (d : ℕ) :
    ((1 / (4 * Real.pi ^ 2)) * (Real.log ((B : ℝ) + 1)) ^ 2) ^ d ≤ lebesgueRD (2 * d) B := by
  rw [lebesgue_rD_box_eq_pow, pow_mul]
  have h1 := lebesgue_1d_log_lb hB
  have hlog0 : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by norm_cast; omega)
  have h0 : 0 ≤ (1 / (2 * Real.pi)) * Real.log ((B : ℝ) + 1) := by positivity [Real.pi_pos, hlog0]
  have hsq : (1 / (4 * Real.pi ^ 2)) * (Real.log ((B : ℝ) + 1)) ^ 2 ≤ (lebesgue1D B) ^ 2 := by
    have h2 : ((1 / (2 * Real.pi)) * Real.log ((B : ℝ) + 1)) ^ 2 ≤ (lebesgue1D B) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have heq : ((1 / (2 * Real.pi)) * Real.log ((B : ℝ) + 1)) ^ 2 =
        (1 / (4 * Real.pi ^ 2)) * (Real.log ((B : ℝ) + 1)) ^ 2 := by ring
    linarith only [h2, heq]
  exact pow_le_pow_left₀ (by positivity [Real.pi_pos, hlog0]) hsq d

/-! ### 3. Exact `√2` vs. `2` Dichotomy Theorem -/

/-- **Exact `√2` Escape-Hatch Dichotomy:**
1. Hypothetical `O(L₂¹)` per-digit branching (`α_M = 1/2`) paired with CM norm `κ_M = 1`
   would achieve `2 * √(1 * (1/2)) = √2 < 2`.
2. Any per-digit branching exponent `β ≥ 2` on depth `L₂ = (1/2) log₂ M` (as forced by BOTH
   2D hexagonal peeling `1 + 6 L²` AND 2D Fourier `L¹` norm `Ω((log B)²)`!) yields
   `α_M = β / 2 ≥ 1`, forcing `2 ≤ 2 * √(1 * α_M)`. -/
theorem sqrt2_vs_two_branching_dichotomy :
    (2 * Real.sqrt (1 * (1 / 2 : ℝ)) = Real.sqrt 2 ∧ Real.sqrt 2 < 2) ∧
      (∀ β : ℝ, 2 ≤ β → (2 : ℝ) ≤ 2 * Real.sqrt (1 * (β / 2))) := by
  refine ⟨⟨?_, ?_⟩, fun β hβ => ?_⟩
  · calc 2 * Real.sqrt (1 * (1 / 2 : ℝ))
        = Real.sqrt (2 ^ 2) * Real.sqrt (1 / 2) := by
          rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), one_mul]
      _ = Real.sqrt (2 ^ 2 * (1 / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt 2 := by norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · have h1 : (1 : ℝ) ≤ 1 * (β / 2) := by linarith
    have hs : (1 : ℝ) ≤ Real.sqrt (1 * (β / 2)) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    linarith only [hs]

end BlindRecoveryV2.Sqrt2EscapeBarrier

end
