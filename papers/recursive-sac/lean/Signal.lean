import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.Analysis.Convolution
import Chop

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam

open Profile P1 MeasureTheory.Measure
variable {F : Level} {p q : Profile}

theorem downConv (hp : p.AtLevel F) (hq : q.AtLevel F) (z : F.Time) :
    (p.convolve q).balDown F z = ∫ x, p.balDown F x * q.balDown F (x⁻¹ * z) := by
  rw [balDown_eq, bal_convolve]
  rw [← integral_res F (f := fun x => p.balDown F x * q.balDown F (x⁻¹ * z)) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hp.balDown_resTime, ← hq.balDown_resTime (x⁻¹ * F.liftTime z),
    map_mul,map_inv,Level.resTime_liftTime]

theorem signalConv (hp : p.AtLevel F) (hq : q.AtLevel F) (g : F.G) :
    (p.convolve q).signalDown F g = (Fintype.card F.G : ℝ)⁻¹ •
      ∑ h : F.G, convolution (p.signalDown F h) (q.signalDown F (h⁻¹*g))
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext t
  let z : F.Time := ⟨t,g⟩
  change (p.convolve q).balDown F z = _
  obtain ⟨C,hC⟩ := q.bounded_bal
  have hi : Integrable (fun x : F.Time => p.balDown F x * q.balDown F (x⁻¹ * z)) :=
    (p.integrable_balDown F).mul_bdd
      (by apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,balDown_eq]; exact hC _ )
  rw [downConv hp hq,TimeType.integral_eq_sum hi, Pi.smul_apply,Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [convolution_def]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change p.signalDown F h s * q.signalDown F (h⁻¹*g) (-s+t) =
    p.signalDown F h s * q.signalDown F (h⁻¹*g) (t-s)
  rw [neg_add_eq_sub]

end SACPlus
