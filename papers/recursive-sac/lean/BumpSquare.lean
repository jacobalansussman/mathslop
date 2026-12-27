import Divisor
import Mathlib.Analysis.Calculus.ContDiff.Convolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam


open scoped ContDiff

/-- The scalar time convolution gives a smooth seam for this family.
    No group action or smoothing result for a general BV profile is required. -/
theorem bumpSquare (r : ℝ) :
    let a := r • bump 0 1
    (a.convolve a.toProfile).Smooth := by
  let a := r • bump 0 1
  have hc : a.Compact := (bump_compact _ _).smul _
  let f : ℝ → ℝ := fun t => a ⟨t,1⟩
  have eq (z : TimeAxis) : a z = f z.t := by
    simp only [a,f,Seam.bump,toProfile_smul, Profile.smul_apply,plateau_apply]
  have hf : ContDiff ℝ ∞ f := a.smooth.contDiff _
  have hc' : HasCompactSupport f := by
    obtain ⟨B,hB⟩ := hc
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨Icc (-B) B,isCompact_Icc,fun t ht =>
      Classical.byContradiction fun hn => ht (abs_le.mp (hB ⟨t,1⟩ hn))⟩
  apply Profile.Smooth.of_compact (hc.convolve hc)
  intro g
  have he : (fun t => (a.convolve a.toProfile) ⟨t,g⟩) =
      convolution f f (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext t
    rw [Profile.convolve_apply, MeasureTheory.convolution_def]
    refine Eq.trans ?_ (Profile.integral_comp_of_mp
      (TimeType.measurePreserving_t (G := GQ)) (f := fun s : ℝ => f s * f (t-s))
      (by have := hf.continuous; fun_prop))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [eq,eq,TimeType.mul_t,TimeType.inv_t,neg_add_eq_sub]
  rw [he]
  exact hc'.contDiff_convolution_right _ hf.continuous.locallyIntegrable hf

def balanced (a d c : Seam) : Twist (Fin 3) Pole Seam :=
  let V := chart (0 : Fin 3 → Pole) a d c
  V - Twist.rectangle (fun i => V.width i • Pole.H)

lemma balanced_width (a d c : Seam) : (balanced a d c).width = 0 := by
  simp only [balanced,Twist.width_sub]
  ext i
  simp

lemma balanced_edges (a d c : Seam) :
    (balanced a d c).seam 0 1 = a ∧ (balanced a d c).seam 1 2 = d ∧
      (balanced a d c).seam 0 2 = c := by
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  simp [balanced,chart,SeamTuple.pair_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm]

end SACPlus
