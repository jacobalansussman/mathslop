import Chop

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam

theorem integralProduct {f g : TimeAxis → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ z, ∫ x, f x * g (x⁻¹ * z)) = (∫ x, f x) * ∫ y, g y := by
  have h : Integrable (fun z : TimeAxis × TimeAxis => f z.1 * g (z.1⁻¹ * z.2))
      (volume.prod volume) :=
    (measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable (hf.mul_prod hg)
  rw [integral_integral_swap (f := fun z x : TimeAxis => f x * g (x⁻¹ * z)) h.swap, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [integral_const_mul, integral_mul_left_eq_self])

theorem muProduct (a d : Profile) : (a.convolve d).mu = a.mu * d.mu :=
  integralProduct a.integrable d.integrable

theorem nuProduct (a d : Profile) : (a.convolve d).nu = a.nu * d.nu := by
  refine Eq.trans ?_ (integralProduct a.integrable_R d.integrable_R)
  unfold Profile.nu
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Profile.convolve_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [TimeType.mul_R, TimeType.inv_R]
  have := x.R_ne_zero
  field_simp

theorem productSupport {a d : Profile} {z : TimeAxis}
    (h : (a.convolve d) z ≠ 0) : ∃ x y : TimeAxis, a x ≠ 0 ∧ d y ≠ 0 ∧ x*y = z := by
  by_contra! hc
  apply h
  rw [Profile.convolve_apply]
  have hh : (fun x : TimeAxis => a x * d (x⁻¹ * z)) = 0 := by
    funext x
    by_cases hx : a x = 0
    · simp [hx]
    by_cases hy : d (x⁻¹ * z) = 0
    · simp [hy]
    exact (hc x _ hx hy (mul_inv_cancel_left ..)).elim
  rw [hh]
  simp

end SACPlus
