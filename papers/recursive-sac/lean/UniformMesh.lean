import Costs


set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam


open Rx

variable {F : Level} {a d c : Seam} {ε : ℝ}
variable (L : PacketLaws) (H : CostLaws)

/-- Local guard data and cost, without any categorical input. -/
def Priced (a d c : Seam) (ε : ℝ) : Prop :=
  ∃ g : Cut Seam, ∃ r : Cut Pole, edge g.val ∧
    a.toProfile.transpose.Triangle d.toProfile g.val.toProfile ∧ apart g.val c ∧
    costEdges g.val c r.val ∧ mass r.val * mass d * mass a ≤
      price (pathTrace L) a d c + ε * mass a * mass d

include H in
set_option maxHeartbeats 1200000 in
theorem uniformMesh (ha : Right a) (hd : Right d) (hc : Left c)
    (fc : c.AtLevel F) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
      ∀ x ∈ tsupport (a.down F), ∀ y ∈ tsupport (d.down F),
      ∀ i j : Seam, Piece F t x i → Piece F t y j → i ≤ a → j ≤ d → Priced L i j c ε := by
  obtain ⟨M,hm⟩ := rightRange ha F
  obtain ⟨N,hn⟩ := rightRange hd F
  let U := M + N + 1
  have rf : 0 ≤ roof U := plateau_nonneg _ _ _ _
  have fin := (finiteCosts_apart (F := F) rf hc.1 (roofApart hc U)
    (plateau_compact ..) hc.2.1).finite
  let A := fin.toFinset
  let C := ∑ w ∈ A, F.mass w
  have lim : Tendsto (fun η : ℝ => η*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const C
  obtain ⟨η,hη,hη'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (lim.eventually (ge_mem_nhds he))).exists
  change 0 < η at hη
  have bound := (eventually_all_finset A).mpr (fun w _ => H.duration hc U w hη)
  obtain ⟨δ,hb,hδ⟩ := (bound.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let t := δ^2/4
  have ht : 0 < t := div_pos (sq_pos_of_pos hδ.1) (by norm_num)
  have hδ' : δ^2 ≤ 1 := by nlinarith [hδ.1,hδ.2]
  refine ⟨t,ht,fun x hx y hy i j hi hj ia _ => ?_⟩
  let g := tent F t (x*y)
  have hg : Piece F (δ^2) (x*y) g := by
    convert tentPiece ht (x*y) using 1
    unfold t; ring
  have lo : 2 ≤ (x*y).t := by rw [TimeType.mul_t]; linarith [(hm x hx).1,(hn y hy).1]
  have up : (x*y).t + 1 ≤ U := by
    rw [TimeType.mul_t]; unfold U; linarith [(hm x hx).2,(hn y hy).2]
  have le := hg.underRoof hδ' lo up
  have sep : apart g c := fun z => (roofApart hc U z).imp_left
    (fun e => le_antisymm ((le z).trans_eq e) (hg.phase.nonneg z))
  have cs : c.Phase F := ⟨hc.1,hc.2.1,fc,c.bv⟩
  have p := hi.phase.convolve hj.phase
  have hh : ∀ w ∉ A, cost F w (ofSeam g) (ofSeam c) = 0 := by
    intro w hw
    have hz : cost F w (ofSeam (roof U)) (ofSeam c) = 0 := by simpa [A] using hw
    exact nonpos_iff_eq_zero.mp ((cost_mono ((ofSeam_le_ofSeam ..).mpr le) le_rfl).trans_eq hz)
  obtain ⟨r,cost,pr⟩ := integratedCost H hg.phase cs p sep (tentSupport ht hi hj) hh hη
    (fun w hw z hz => hb w hw (x*y) g hg (hg.inSlab hδ' lo up) z (subset_tsupport _ hz))
  refine ⟨⟨g,hg.phase.nonneg⟩,r,hg.phase.compact,
    tentTriangle ht hi hj (ha.below hi.phase.nonneg ia),sep,cost,?_⟩
  rw [tracePrice]
  have hp : 0 ≤ (i.convolve j.toProfile).mu := p.mu_nonneg
  have less := mul_le_mul_of_nonneg_left hη' hp
  change (i.convolve j.toProfile).mu * (mass r.val - η * C) ≤ _ at pr
  rw [muProduct] at less pr ⊢
  simp only [Seam.mass_eq]
  linarith only [less,pr]

end SACPlus
