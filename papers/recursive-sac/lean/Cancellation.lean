import PathTrace


set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam


variable (L : PacketLaws)


variable [Nulls Seam] [SeamSite Seam]

structure PadLaws : Prop where
  pad (p : Seam) : ∃ u : Seam, 0 ≤ u ∧ (∀ z, u z ≠ 0 → 1 ≤ z.t) ∧ u - p ∈ nulls Seam
  compare {p q : Seam} : p - q ∈ nulls Seam → p.energy = q.energy
  decay (p : Seam) : Tendsto (fun T : ℝ => (p - p.cut T).energy) atTop (𝓝 0)
  bill (F : Level) : ∃ k, ∃ C > 0, ∀ q : Seam, q.AtLevel F →
    ∃ a b : ℝ, Allowance q a b ∧ max a b ≤ C * q.decayNorm (1/4) k

variable (B : PadLaws)
include B

omit [SeamSite Seam] in
theorem tailSmall (p x : Seam) (h : p - (-x) ∈ nulls Seam) :
    Thin (pathTrace L) (fun n => x + p.cut n) := by
  let f := fun n : ℕ => -(x + p.cut n)
  let q := fun n : ℕ => p - p.cut n
  have dif (n) : f n - q n ∈ nulls Seam := by
    convert (nulls Seam).neg_mem h using 1
    dsimp [f,q]
    abel
  have eh : Tendsto (fun n => (f n).energy) atTop (𝓝 0) :=
    ((B.decay p).comp tendsto_natCast_atTop_atTop).congr
      (fun n => (B.compare (dif n)).symm)
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨k,C,_,hc⟩ := B.bill F
  have hl : Tendsto (fun n => C * (q n).decayNorm (1/4) k) atTop (𝓝 0) := by
    simpa [q,Function.comp_def] using
      (((p.tendsto_cut_tail_norm (by norm_num : (1:ℝ)/4 ≤ 1/2) k).comp
        tendsto_natCast_atTop_atTop).const_mul C)
  have thin : Thin (pathTrace L) f := by
    refine thinOfEnergy L eh _ hl (fun n => ?_)
    obtain ⟨a,b,ha,hh⟩ := hc (q n) (hF.sub (cut_atLevel hF _))
    exact ⟨a,b,ha.congr (dif n),max_le_iff.mp hh⟩
  simpa only [f,neg_neg] using thin.neg

omit [SeamSite Seam] in
theorem raisesRight : Raises Right (Thin (pathTrace L)) := by
  intro x
  obtain ⟨p,hp,hr,hn⟩ := B.pad (-x)
  refine ⟨fun n => p.cut n, fun n => ⟨cut_nonneg hp _,cut_compact _ _,fun z hz => ?_⟩,
    tailSmall L B p x hn⟩
  exact hr z (right_ne_zero_of_mul hz)

theorem raisesLeft : Raises Left (Thin (pathTrace L)) := by
  intro x
  obtain ⟨p,hp,hr,hn⟩ := B.pad (rev (-x))
  have h : rev p - (-x) ∈ nulls Seam := by
    simpa only [map_sub,SeamFlip.rev_rev] using SeamSite.rev_mem_nulls hn
  refine ⟨fun n => (rev p).cut n, fun n =>
    ⟨cut_nonneg (rev_nonneg.mpr hp) _,cut_compact _ _,fun z hz => ?_⟩,
    tailSmall L B (rev p) x h⟩
  have hr' : rev p z ≠ 0 := right_ne_zero_of_mul hz
  rw [toProfile_rev,Profile.transpose_apply] at hr'
  have hh := hr _ (right_ne_zero_of_mul hr')
  rw [TimeType.inv_t] at hh
  linarith

end SACPlus
