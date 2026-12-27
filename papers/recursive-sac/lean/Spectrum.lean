import FourierProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam

open Profile P1 MeasureTheory.Measure
variable {F : Level} {p q : Profile}


open scoped Matrix Matrix.Norms.Frobenius P1.HilbertSchmidt

/-- The spectral identities needed below, collected so the argument is
    independent of the construction of Artin multiplicities. -/
structure PacketLaws : Prop where
  spec {p : Profile} {F : Level} (hp : p.AtLevel F) :
    p.energy = (∑ r : Irr F.G, ∑' y : ℝ, (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2) / 2
  summ {p : Profile} (hp : p.BV) (F : Level) (r : Irr F.G) :
    Summable (fun y : ℝ => (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2)
  plus (p q : Profile) (F : Level) (r : Irr F.G) (y : ℝ) :
    (p+q).fourier F r y = p.fourier F r y + q.fourier F r y
  cs {p q : Profile} (hp : p.BV) (hq : q.BV) :
    |p.cross q| ≤ 2 * Real.sqrt p.energy * Real.sqrt q.energy
  add {p q s : Profile} (hp : p.BV) (hq : q.BV) (hs : s.BV) :
    (p+q).cross s = p.cross s + q.cross s
  bound {p : Profile} {F : Level} (hp : p.BV) (hpF : p.AtLevel F) (r : Irr F.G) (y : ℝ) :
    (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2 ≤ 2 * p.energy

variable (L : PacketLaws)

lemma matrixPolar {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (‖A+B‖^2 - ‖A‖^2 - ‖B‖^2)/2 = (Bᴴ * A).trace.re := by
  rw [add_comm A B, norm_add_sq (𝕜 := ℂ), inner_matrix_complex,
    Matrix.trace_mul_comm Bᴴ A]
  change (‖B‖^2 + 2 * (A * Bᴴ).trace.re + ‖A‖^2 - ‖A‖^2 - ‖B‖^2)/2 = _
  ring

def orderedSum (F : Level) (a d c : Profile) : ℝ :=
  ∑ r : Irr F.G, ∑' y : ℝ, (mult r y : ℝ) *
    ((c.fourier F r y)ᴴ * (d.fourier F r y * a.fourier F r y)).trace.re

include L in
theorem traceIdentity {a d c : Profile} (ha : a.AtLevel F) (hd : d.AtLevel F)
    (hc : c.AtLevel F) (bd : d.BV) (bc : c.BV) :
    (a.convolve d).cross c = orderedSum F a d c := by
  let u := a.convolve d
  have hu : u.AtLevel F := hd.convolve _
  have bu : u.BV := bd.convolve _
  change u.cross c = _
  rw [cross,L.spec (hu.add hc),L.spec hu,L.spec hc, ← sub_div, ← sub_div,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have i := L.summ (bu.add bc) F r
  have j := L.summ bu F r
  have k := L.summ bc F r
  rw [← i.tsum_sub j, ← (i.sub j).tsum_sub k, ← tsum_div_const]
  refine tsum_congr (fun y => ?_)
  simp only [L.plus,← mul_sub, mul_div_assoc,matrixPolar,u,
    fourierProduct ha hd]

include L in
theorem energyProduct (bp : p.BV) (bq : q.BV) :
    (p.convolve q).energy ≤ (2 * p.energy) * q.energy := by
  obtain ⟨K,hp,hq⟩ := p.common_level q
  have b := bq.convolve p
  rw [L.spec (hq.convolve p),L.spec hq, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _ => ?_)) (by positivity)
  rw [← tsum_mul_left]
  refine (L.summ b K r).tsum_le_tsum (fun y => ?_) ((L.summ bq K r).mul_left _)
  rw [fourierProduct hp hq]
  by_cases hy : mult r y = 0
  · simp [hy]
  have hn : (1:ℝ) ≤ mult r y := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
  have he := (le_mul_of_one_le_left (sq_nonneg _) hn).trans (L.bound bp hp r y)
  calc
    _ ≤ (mult r y : ℝ) * (‖q.fourier K r y‖ * ‖p.fourier K r y‖)^2 := by
      gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = ‖p.fourier K r y‖^2 * ((mult r y : ℝ) * ‖q.fourier K r y‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

end SACPlus
