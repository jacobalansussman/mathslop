module

public import BlindRecoveryV2.HexagonKernelIdentity
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Non-Separable 2D Eisenstein Hexagon Fourier `L¹` Lower Bound (`Ω((log r)²)`)

Phase 3 of the non-separable 2D Eisenstein hexagon Fourier `L¹` lower bound:
uses `HexagonKernelIdentity.hexKernel_odd_norm_ge` to prove unconditionally that the
normalized 2D discrete Fourier `L¹` norm of the `secp256k1` Eisenstein hexagon `H_r`
satisfies `(1 / (16 π²)) * (log ((r + 1) / 3 + 1))² ≤ lebesgueHex r`, and across `d`
complex Eisenstein digits `((1 / (16 π²)) * (log ((r + 1) / 3 + 1))²)^d ≤ (lebesgueHex r)^d`.
-/

namespace BlindRecoveryV2.HexagonFourierLB

open scoped BigOperators
open Complex Real BlindRecoveryV2.HexagonRing BlindRecoveryV2.HexagonKernelIdentity

/-- Normalized 2D discrete Fourier `L¹` norm of `H_r` on the `2(r+1) × 2(r+1)` grid. -/
noncomputable def lebesgueHex (r : ℕ) : ℝ :=
  let N := 2 * (r + 1)
  (1 / ((N : ℝ) ^ 2)) *
    ∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N,
      ‖hexKernel r (Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / ((r + 1 : ℕ) : ℂ)))
        (Complex.exp (Complex.I * (Real.pi : ℂ) * (v : ℂ) / ((r + 1 : ℕ) : ℂ)))‖

private lemma norm_exp_add_one_ge_one {θ : ℝ} (h0 : 0 ≤ θ) (hhi : θ ≤ 2 * Real.pi / 3) :
    1 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ := by
  have hre : 1 / 2 ≤ Real.cos (θ / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) + 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * (Real.cos (θ / 2) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have heq1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := mul_comm _ _
    have heq2 : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) := by ring
    rw [heq1, heq2, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · rw [add_neg_cancel, Complex.exp_zero]
  rw [h1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

private lemma norm_exp_sub_one_le {θ : ℝ} (h0 : 0 ≤ θ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ θ := by
  rw [← norm_neg, neg_sub]
  have hsin : (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-2 * Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ)) := by
    rw [Complex.sin]
    have heq1 : (-(↑(θ / 2) : ℂ) * Complex.I : ℂ) = -(Complex.I * (↑(θ / 2) : ℂ)) := by ring
    have heq2 : ((↑(θ / 2) : ℂ) * Complex.I : ℂ) = Complex.I * (↑(θ / 2) : ℂ) := by ring
    rw [heq1, heq2]
    have hstep : -2 * Complex.I * ((Complex.exp (-(Complex.I * (↑(θ / 2) : ℂ))) -
        Complex.exp (Complex.I * (↑(θ / 2) : ℂ))) * Complex.I / 2) =
        Complex.exp (-(Complex.I * (↑(θ / 2) : ℂ))) - Complex.exp (Complex.I * (↑(θ / 2) : ℂ)) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hstep, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2; push_cast; ring
  rw [hsin, norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    one_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have habs : |Real.sin (θ / 2)| ≤ θ / 2 :=
    (Real.abs_sin_le_abs (x := θ / 2)).trans_eq (abs_of_nonneg (by linarith))
  linarith

private lemma log_succ_le_harmonic_hex (B : ℕ) :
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
    rw [h2eq]; linarith only [ih, hstep]

/-- **Non-Separable 2D Eisenstein Hexagon Fourier `L¹` Lower Bound (`Ω((log r)²)`):**
For EVERY `r : ℕ`, setting `K = (r + 1) / 3`,
`(1 / (16 π²)) * (log (K + 1))² ≤ lebesgueHex r`. -/
theorem lebesgue_eisenstein_hex_log_sq_lb (r : ℕ) :
    (1 / (16 * Real.pi ^ 2)) * (Real.log ((((r + 1) / 3 : ℕ) : ℝ) + 1)) ^ 2 ≤ lebesgueHex r := by
  set K := (r + 1) / 3
  set N := 2 * (r + 1)
  let ζ : ℕ → ℂ := fun u => Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / ((r + 1 : ℕ) : ℂ))
  have hterm : ∀ m < K,
      ((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((m : ℝ) + 1)) ≤ ‖(ζ (2 * m + 1) + 1) / (ζ (2 * m + 1) - 1)‖ ∧
      ‖ζ (2 * m + 1)‖ = 1 ∧ ζ (2 * m + 1) ^ (r + 1) = -1 ∧ ζ (2 * m + 1) ≠ 1 := by
    intro m hm
    set u := 2 * m + 1
    set θ : ℝ := Real.pi * (u : ℝ) / ((r + 1 : ℕ) : ℝ)
    have hζeq : ζ u = Complex.exp (Complex.I * (θ : ℂ)) := by
      simp only [ζ, θ]; push_cast; ring_nf
    have hnorm : ‖ζ u‖ = 1 := by rw [hζeq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have hpow : ζ u ^ (r + 1) = -1 := by
      rw [← Complex.exp_natCast_mul]
      have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have harg : ((r + 1 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ) * (u : ℂ) / ((r + 1 : ℕ) : ℂ)) =
          (u : ℂ) * (Real.pi * Complex.I) := by field_simp [hne]
      rw [harg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]; simp [u, pow_add, pow_mul]
    have hne1 : ζ u ≠ 1 := by
      intro h1; rw [h1, one_pow] at hpow; norm_num at hpow
    have hθ0 : 0 < θ := by positivity [Real.pi_pos]
    have hθhi : θ ≤ 2 * Real.pi / 3 := by
      have hu : (u : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) / 3 := by
        have h3 : 3 * K ≤ r + 1 := Nat.mul_div_le (r + 1) 3
        have : 3 * (2 * m + 1) ≤ 2 * (r + 1) := by omega
        have : (3 : ℝ) * (u : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hrp : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      rw [show θ = Real.pi * (u : ℝ) / ((r + 1 : ℕ) : ℝ) from rfl, div_le_iff₀ hrp]
      nlinarith [Real.pi_pos]
    have hnum : 1 ≤ ‖ζ u + 1‖ := by rw [hζeq]; exact norm_exp_add_one_ge_one hθ0.le hθhi
    have hden_le : ‖ζ u - 1‖ ≤ θ := by rw [hζeq]; exact norm_exp_sub_one_le hθ0.le
    have hden_pos : 0 < ‖ζ u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    have hfrac : 1 / θ ≤ ‖(ζ u + 1) / (ζ u - 1)‖ := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le).trans
        (div_le_div_of_nonneg_right hnum hden_pos.le)
    have hbound : ((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((m : ℝ) + 1)) ≤ 1 / θ := by
      have hu2 : (u : ℝ) ≤ 2 * ((m : ℝ) + 1) := by simp only [u]; push_cast; linarith
      rw [show 1 / θ = ((r + 1 : ℕ) : ℝ) / (Real.pi * (u : ℝ)) by simp only [θ]; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hu2])
    exact ⟨hbound.trans hfrac, hnorm, hpow, hne1⟩
  let odds : Finset ℕ := (Finset.range K).image (fun m => 2 * m + 1)
  have hsub : odds ⊆ Finset.range N := by
    intro u hu; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_range] at hm ⊢; have : 3 * K ≤ r + 1 := Nat.mul_div_le (r + 1) 3; omega
  have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1) (Finset.range K) := fun a _ b _ h => by
    dsimp only at h; omega
  have hsum_ge : ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((m : ℝ) + 1))) *
        (((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((k : ℝ) + 1))) ≤
      ∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N, ‖hexKernel r (ζ u) (ζ v)‖ := by
    calc ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K,
            (((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((m : ℝ) + 1))) *
            (((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((k : ℝ) + 1)))
        ≤ ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K, ‖hexKernel r (ζ (2 * m + 1)) (ζ (2 * k + 1))‖ := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hm1, hmn, hmp, hmne⟩ := hterm m (Finset.mem_range.mp hm)
          obtain ⟨hk1, _, hkp, hkne⟩ := hterm k (Finset.mem_range.mp hk)
          exact (mul_le_mul hm1 hk1 (by positivity [Real.pi_pos]) (norm_nonneg _)).trans
            (hexKernel_odd_norm_ge hmn hmp hkp hmne hkne)
      _ = ∑ u ∈ odds, ∑ v ∈ odds, ‖hexKernel r (ζ u) (ζ v)‖ := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun m _ =>
            (Finset.sum_image (f := fun v => ‖hexKernel r (ζ (2 * m + 1)) (ζ v)‖) hinj).symm
      _ ≤ ∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N, ‖hexKernel r (ζ u) (ζ v)‖ := by
          refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ => norm_nonneg _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hfac : ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((m : ℝ) + 1))) *
        (((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((k : ℝ) + 1))) =
      (((r + 1 : ℕ) : ℝ) / (2 * Real.pi) * ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1)) ^ 2 := by
    have h1d : ((r + 1 : ℕ) : ℝ) / (2 * Real.pi) * ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1) =
        ∑ m ∈ Finset.range K, ((r + 1 : ℕ) : ℝ) / (2 * Real.pi * ((m : ℝ) + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [div_mul_div_comm, mul_one]
    rw [h1d, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  rw [hfac] at hsum_ge
  unfold lebesgueHex
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / ((N : ℝ) ^ 2))
  have hlog0 : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by norm_cast; omega)
  have hsq : (((r + 1 : ℕ) : ℝ) / (2 * Real.pi) * Real.log ((K : ℝ) + 1)) ^ 2 ≤
      (((r + 1 : ℕ) : ℝ) / (2 * Real.pi) * ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity [Real.pi_pos, hlog0])
      (mul_le_mul_of_nonneg_left (log_succ_le_harmonic_hex K) (by positivity [Real.pi_pos])) 2
  have hsimp : (1 / ((N : ℝ) ^ 2)) *
      (((r + 1 : ℕ) : ℝ) / (2 * Real.pi) * Real.log ((K : ℝ) + 1)) ^ 2 =
      (1 / (16 * Real.pi ^ 2)) * (Real.log ((K : ℝ) + 1)) ^ 2 := by
    have hNeq : (N : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) := by simp [N]
    rw [hNeq]
    have hrne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hrne, Real.pi_pos.ne']; ring
  exact (hsimp ▸ mul_le_mul_of_nonneg_left hsq (by positivity)).trans hmul

/-- **Multi-Digit 2D Eisenstein Hexagon Fourier `L¹` Barrier (`Ω((log r)^{2d})`):**
Across `d` complex Eisenstein hexagon digits, the exact Fourier `L¹` norm grows at least
as `((1 / (16 π²)) * (log ((r + 1) / 3 + 1))²)^d` (blocking `c = √2` directly on hexagons!). -/
theorem lebesgue_eisenstein_hex_d_digits_lb (r d : ℕ) :
    ((1 / (16 * Real.pi ^ 2)) * (Real.log ((((r + 1) / 3 : ℕ) : ℝ) + 1)) ^ 2) ^ d ≤
      (lebesgueHex r) ^ d := by
  have hlog0 : 0 ≤ Real.log ((((r + 1) / 3 : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by norm_cast; omega)
  exact pow_le_pow_left₀ (by positivity [Real.pi_pos, hlog0]) (lebesgue_eisenstein_hex_log_sq_lb r) d

end BlindRecoveryV2.HexagonFourierLB

end