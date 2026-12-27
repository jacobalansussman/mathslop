import Signal
/- The scalar phase lemmas are adapted from OpenAI's
   BSD/P2/Amplification/Smooth.lean (Apache 2.0, LICENSE-OpenAI). -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam

open Profile P1 MeasureTheory.Measure
variable {F : Level} {p q : Profile}

open Real
def phase (y : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ := Complex.exp ((center y - 1/2) * t) * f t

lemma norm_phase (y : ℝ) (f : ℝ → ℝ) (t : ℝ) : ‖phase y f t‖ = ‖f t‖ := by
  simp [phase, Complex.norm_exp]

lemma phase_integrable (y : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (phase y f) :=
  hf.mono (by unfold phase; have := hf.1; fun_prop)
    (ae_of_all _ fun _ ↦ (norm_phase ..).le)

lemma phase_conv (y) (f h : ℝ → ℝ) :
    phase y (convolution f h (ContinuousLinearMap.mul ℝ ℝ) volume) =
      convolution (phase y f) (phase y h) (ContinuousLinearMap.mul ℝ ℂ) volume := by
  ext1 t
  rw [phase, convolution_def, convolution_def, ← integral_complex_ofReal,
    ← integral_const_mul]
  congr 1
  ext1 s
  change _ * (((f s * h (t-s) : ℝ) : ℂ)) = _ * phase y h (t-s)
  unfold phase
  rw [Complex.ofReal_mul, mul_mul_mul_comm _ (f s : ℂ), ← Complex.exp_add,
    ← mul_add]
  simp

def coeff (p : Profile) (F : Level) (y : ℝ) (g : F.G) : ℂ :=
  ∫ t, phase y (p.signalDown F g) t

lemma coeffConv (hp : p.AtLevel F) (hq : q.AtLevel F) (y : ℝ) (g : F.G) :
    coeff (p.convolve q) F y g =
      (Fintype.card F.G : ℂ)⁻¹ * ∑ h, coeff p F y h * coeff q F y (h⁻¹*g) := by
  unfold coeff
  let k := fun h : F.G => convolution (p.signalDown F h) (q.signalDown F (h⁻¹*g))
    (ContinuousLinearMap.mul ℝ ℝ) volume
  have hk (h : F.G) : Integrable (k h) :=
    Integrable.integrable_convolution _ (p.integrable_balDown_slice F h)
      (q.integrable_balDown_slice F (h⁻¹*g))
  have eq : phase y ((p.convolve q).signalDown F g) =
      fun t => (Fintype.card F.G : ℂ)⁻¹ * ∑ h, phase y (k h) t := by
    rw [signalConv hp hq g]
    ext1 t
    simp only [phase, Pi.smul_apply,smul_eq_mul,Finset.sum_apply, Complex.ofReal_mul,
      Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum, ← Finset.mul_sum]
    rw [mul_left_comm]
  rw [eq, integral_const_mul, integral_finsetSum _ (fun i _ => phase_integrable y (hk i))]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  dsimp only [k]
  rw [phase_conv]
  exact integral_convolution _ (phase_integrable y (p.integrable_balDown_slice F h))
    (phase_integrable y (q.integrable_balDown_slice F (h⁻¹*g)))

/-- OpenAI's Fourier transform uses the inverse group element, so the
    order of the factors in the matrix product is reversed. -/
theorem fourierProduct (hp : p.AtLevel F) (hq : q.AtLevel F) (r : Irr F.G) (y : ℝ) :
    (p.convolve q).fourier F r y = q.fourier F r y * p.fourier F r y := by
  change r.fourier (coeff _ _ _) = r.fourier (coeff q F y) * r.fourier (coeff p F y)
  have eq : coeff (p.convolve q) F y = (Fintype.card F.G : ℂ)⁻¹ •
      ∑ h : F.G, coeff p F y h • (fun g => coeff q F y (h⁻¹*g)) := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, coeffConv hp hq]
  rw [eq, map_smul, _root_.map_sum, Irr.fourier_apply r (coeff p F y),
    Nat.card_eq_fintype_card, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [map_smul,Irr.fourier_mul_left,Matrix.mul_smul]

end SACPlus
