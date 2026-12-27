import Spectrum
import Boundary
import Window

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam


variable (L : PacketLaws)

def pathTrace : Seam →+ Seam →+ Seam →+ ℝ :=
  AddMonoidHom.mk' (fun a : Seam =>
    AddMonoidHom.mk' (fun d : Seam =>
      AddMonoidHom.mk' (fun c : Seam => (a.convolve d.toProfile).cross c.toProfile)
        (by
          intro c e
          rw [toProfile_add,Profile.cross_comm, L.add c.bv e.bv (d.bv.convolve _),
            Profile.cross_comm c.toProfile,Profile.cross_comm e.toProfile]))
      (by
        intro d e
        ext c
        exact (congrArg (fun p : Profile => p.cross c.toProfile)
          (Profile.convolve_add a.toProfile d.toProfile e.toProfile)).trans
          (L.add (d.bv.convolve _) (e.bv.convolve _) c.bv)))
    (by
      intro a b
      ext d c
      exact (congrArg (fun p : Profile => p.cross c.toProfile)
        (Profile.add_convolve a.toProfile b.toProfile d.toProfile)).trans
        (L.add (d.bv.convolve _) (d.bv.convolve _) c.bv))

lemma traceApply (a d c : Seam) :
    pathTrace L a d c = (a.convolve d.toProfile).cross c.toProfile := rfl

lemma tracePrice (a d c : Seam) :
    price (pathTrace L) a d c =
      (a.convolve d.toProfile).mu * c.nu + c.mu * (a.convolve d.toProfile).nu -
      (a.convolve d.toProfile).cross c.toProfile := by
  rw [price,traceApply,Seam.mass_rev,Seam.mass_rev,Seam.mass_rev,muProduct,nuProduct]
  simp only [Seam.mass_eq]
  ring

include L in
lemma decayProduct {a d : ℕ → Seam}
    (h : Tendsto (fun n => 2 * (a n).energy * (d n).energy) atTop (𝓝 0)) :
    Tendsto (fun n => ((a n).convolve (d n).toProfile).energy) atTop (𝓝 0) :=
  squeeze_zero (fun _ => Profile.energy_nonneg _)
    (fun n => energyProduct L (a n).bv (d n).bv) h

include L in
lemma decayCross {a b : ℕ → Profile} (ha : ∀ n, (a n).BV) (hb : ∀ n, (b n).BV)
    (h : Tendsto (fun n => 2 * Real.sqrt (a n).energy * Real.sqrt (b n).energy)
      atTop (𝓝 0)) : Tendsto (fun n => (a n).cross (b n)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact L.cs (ha n) (hb n)) h

variable [Nulls Seam]

theorem thinOfEnergy {f : ℕ → Seam}
    (h : Tendsto (fun n => (f n).energy) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ n, ∃ a b : ℝ, Allowance (f n) a b ∧ a ≤ e n ∧ b ≤ e n) :
    Thin (pathTrace L) f := by
  refine ⟨⟨e,he,ha⟩,fun x y => ?_⟩
  have u := decayProduct L (a := f) (d := fun _ => x) (by
    simpa using ((h.const_mul 2).mul_const x.energy))
  have v := decayProduct L (a := fun _ => x) (d := f) (by
    simpa using h.const_mul (2*x.energy))
  simp only [traceApply]
  refine ⟨decayCross L (fun _ => x.bv.convolve _) (fun _ => y.bv) ?_,
    decayCross L (fun n => (f n).bv.convolve _) (fun _ => y.bv) ?_,
    decayCross L (fun _ => y.bv.convolve _) (fun n => (f n).bv) ?_⟩
  · simpa using ((u.sqrt.const_mul 2).mul_const (Real.sqrt y.energy))
  · simpa using ((v.sqrt.const_mul 2).mul_const (Real.sqrt y.energy))
  · simpa using h.sqrt.const_mul (2*Real.sqrt (x.convolve y.toProfile).energy)

end SACPlus
