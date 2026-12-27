import PathTrace
import Cells
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs

/- The integration argument adapts OpenAI's BSD/P2/Seam/Rigidity.lean
   (Apache 2.0, LICENSE-OpenAI). Here the guard and the profile against
   which one integrates are different and have nested supports. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam


open Rx
variable {F : Level} {g s : Seam} {r : Profile} {A : Finset (Place F)} {η : ℝ}

structure CostLaws : Prop where
  kernel {F : Level} {r s : Profile} : r.Phase F → s.Phase F →
    (∀ᵐ z, r z * s z = 0) → ∀ w : Place F, Integrable fun x => r.down F x * potential F w s x
  sum {F : Level} {r s : Profile} : r.Phase F → s.Phase F →
    (∀ᵐ z, r z * s z = 0) → HasSum (fun w => seamContact F w r s)
      (r.mu*s.nu + s.mu*r.nu - r.cross s)
  duration {F : Level} {s : Seam} (hs : Left s) (U : ℝ) (w : Place F)
      {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x : F.Time, ∀ g : Seam, Piece F (d^2) x g →
      tsupport (g.down F) ⊆ slab F U → ∀ y ∈ tsupport (g.down F),
        cost F w (ofSeam g) (ofSeam s) ≤ ENNReal.ofReal (potential F w s y + η)

variable (H : CostLaws)
include H in
theorem integratedCost (hg : g.Phase F) (hs : s.Phase F)
    (hr : r.Phase F) (hd : apart g s) (supp : ∀ z, r z ≠ 0 → g z ≠ 0)
    (ha : ∀ w ∉ A, cost F w (ofSeam g) (ofSeam s) = 0) (hη : 0 < η)
    (hb : ∀ w ∈ A, ∀ y, g.down F y ≠ 0 →
      cost F w (ofSeam g) (ofSeam s) ≤ ENNReal.ofReal (potential F w s y + η)) :
    ∃ pin : Cut Pole, costEdges g s pin.val ∧
      r.mu * (mass pin.val - η * ∑ w ∈ A, F.mass w) ≤
        r.mu * s.nu + s.mu * r.nu - r.cross s.toProfile := by
  let G := leastGuard F (ofSeam g) (ofSeam s)
  have gg : GuardsAt F (ofSeam g) (ofSeam s) G :=
    (finiteCosts_apart hg.nonneg hs.nonneg hd hg.compact hs.compact).guardsAt
      ((atLevel_ofSeam ..).mpr hg.level) ((atLevel_ofSeam ..).mpr hs.level)
  refine ⟨⟨G,gg.nonneg⟩,⟨G,rfl,gg.guards⟩,?_⟩
  have width : G.width = ∑ w ∈ A, G.down F w * F.mass w := by
    conv_lhs => rw [← gg.pin.pin_eq, gg.level.width_pin]
    refine finsum_eq_sum_of_support_subset _ (fun w hw => ?_)
    by_contra h
    exact left_ne_zero_of_mul hw (leastGuard_zero (ha _ h))
  have hd' : ∀ᵐ z, r z * s z = 0 := ae_of_all _ fun z =>
    mul_eq_zero.mpr ((hd z).imp_left fun hz => Classical.byContradiction (fun h => supp z h hz))
  have pot (w : Place F) (y) : 0 ≤ potential F w s y :=
    mul_nonneg y.R_pos.le (integral_nonneg fun _ => hs.nonneg _)
  have pos (w : Place F) : 0 ≤ seamContact F w r s :=
    mul_nonneg (F.mass_pos w).le (integral_nonneg fun _ => mul_nonneg (hr.nonneg _) (pot w _))
  refine le_trans ?_ (sum_le_hasSum A (fun w _ => pos w) (H.sum hr hs hd'))
  change r.mu * (G.width - _) ≤ _
  rw [width, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← sub_mul, ← mul_assoc, mul_comm _ (F.mass w)]
  refine mul_le_mul_of_nonneg_left ?_ (F.mass_pos w).le
  rw [hr.level.mu_eq, ← integral_mul_const]
  refine integral_mono ((r.integrable_down F).mul_const _) (H.kernel hr hs hd' w)
    (fun y => ?_)
  by_cases hy : r.down F y = 0
  · simp [hy]
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (hr.nonneg _)
  exact leastGuard_le (add_nonneg (pot w y) hη.le) (hb w hw y (supp _ hy))

end SACPlus
