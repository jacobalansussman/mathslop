import BumpSquare

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam



structure Scaling : Prop where
  pos (p : Profile) : p.BV → p.Compact → 0 < p.mu → 0 < p.energy
  scale (p : Profile) (r : ℝ) : (r • p).energy = r^2 * p.energy
  diag (p : Profile) : p.cross p = 2 * p.energy
  lin {p q : Profile} : p.BV → q.BV → ∀ r : ℝ, p.cross (r • q) = r * p.cross q

def AtEnergy (E : ℝ) (s : Seam) : Prop := 0 ≤ s ∧ s.Compact ∧ s.energy = E
variable (G : Scaling) {E : ℝ}

include G in
lemma scaleTo (hE : 0 < E) {s : Seam} (hs : 0 ≤ s) (hc : s.Compact)
    (hp : 0 < s.energy) : ∃ r : ℝ, 0 < r ∧ AtEnergy E (r • s) := by
  let r := Real.sqrt (E / s.energy)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hE hp)
  refine ⟨r,hr,smul_nonneg hr.le hs,hc.smul _,?_⟩
  rw [toProfile_smul,G.scale,Real.sq_sqrt (div_pos hE hp).le,div_mul_cancel₀ _ hp.ne']

variable [Nulls Seam] (L : PacketLaws) (B : PadLaws)

include G B in
set_option maxHeartbeats 1100000 in
theorem signWitness (hE : 0 < E) :
    ∃ a u v w : Seam, AtEnergy E a ∧ AtEnergy E u ∧ AtEnergy E v ∧ AtEnergy E w ∧
      0 < pathTrace L a a u ∧ pathTrace L a a v < 0 ∧ pathTrace L a a w = 0 := by
  let b := bump 0 1
  have mb : b.mu = 1 := bump_mu _ zero_lt_one
  have cb : b.Compact := bump_compact _ _
  obtain ⟨r,hr,ha⟩ := scaleTo G hE (bump_nonneg 0 1) cb
    (G.pos _ b.bv cb (mb.symm ▸ zero_lt_one))
  let a := r • b
  have ma : 0 < a.mu := by
    change 0 < (r • b).mu
    rw [toProfile_smul, Profile.mu_smul, mb, mul_one]
    exact hr
  let q : Seam := ⟨a.convolve a.toProfile, bumpSquare r⟩
  have mq : 0 < q.mu := (mul_pos ma ma).trans_eq (muProduct ..).symm
  have cq : q.Compact := ha.2.1.convolve ha.2.1
  have nq : 0 ≤ q := Profile.convolve_nonneg ha.1 ha.1
  have eq := G.pos _ q.bv cq mq
  let T := pathTrace L a a
  have diag : 0 < T q := (mul_pos (by norm_num : (0:ℝ) < 2) eq).trans_eq (G.diag q.toProfile).symm
  have lin (s : Seam) (c : ℝ) : T (c • s) = c * T s := G.lin q.bv s.bv _
  obtain ⟨f,hf,small⟩ := raisesRight L B q
  have lim := (small.2 a a).2.2
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds diag)).exists
  change T (q + f n) < T q at hn
  rw [map_add] at hn
  let v := f n
  have tv : T v < 0 := by change T (f n) < 0; linarith only [hn]
  have ev : 0 < v.energy := by
    refine (Profile.energy_nonneg _).lt_of_ne fun hv => ?_
    have h : |T v| ≤ 2 * Real.sqrt q.energy * Real.sqrt v.energy := L.cs q.bv v.bv
    rw [← hv,Real.sqrt_zero,mul_zero,abs_of_neg tv] at h
    exact (neg_pos.mpr tv).not_ge h
  have nv : 0 ≤ v := (hf n).1
  let w := (-T v) • q + (T q) • v
  have nw : 0 ≤ w := add_nonneg (smul_nonneg (neg_pos.mpr tv).le nq)
    (smul_nonneg diag.le nv)
  have cw : w.Compact := (cq.smul _).add ((hf n).2.1.smul _)
  have mw : 0 < w.mu := by
    simp only [w,toProfile_add,toProfile_smul,Profile.mu_add,Profile.mu_smul]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr tv) mq)
      (mul_nonneg diag.le (Profile.mu_nonneg nv))
  have tw : T w = 0 := by unfold w; rw [map_add,lin,lin]; ring
  obtain ⟨i,hi,ui⟩ := scaleTo G hE nq cq eq
  obtain ⟨j,hj,vj⟩ := scaleTo G hE nv (hf n).2.1 ev
  obtain ⟨k,_,wk⟩ := scaleTo G hE nw cw (G.pos _ w.bv cw mw)
  refine ⟨a,i • q,j • v,k • w,ha,ui,vj,wk,?_,?_,?_⟩
  · exact (mul_pos hi diag).trans_eq (lin q i).symm
  · exact (lin v j).trans_lt (mul_neg_of_pos_of_neg hj tv)
  · exact (lin w k).trans (by rw [tw,mul_zero])

end SACPlus
