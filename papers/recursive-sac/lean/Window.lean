import Tent

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam

variable {F : Level} {x y : F.Time} {a d : Seam} {t : ℝ}

variable {c : Seam} {U : ℝ}

def slab (F : Level) (U : ℝ) : Set F.Time := TimeType.t ⁻¹' Icc 1 U
def roof (U : ℝ) := plateau 0 1 U (U+1)

lemma slabCompact (F : Level) (U : ℝ) : IsCompact (slab F U) :=
  TimeType.isCompact_preimage_t isCompact_Icc

lemma slabDisjoint (hc : Left c) (F : Level) (U : ℝ) :
    Disjoint (slab F U) (tsupport (c.down F)) := by
  have h : tsupport (c.down F) ⊆ TimeType.t ⁻¹' Iic (-1) :=
    closure_minimal (fun z hz => hc.2.2 (F.liftTime z) hz)
      (isClosed_Iic.preimage TimeType.continuous_t)
  refine disjoint_left.mpr fun z hz hz' => ?_
  have hi : z.t ≤ -1 := h hz'
  have lo : 1 ≤ z.t := hz.1
  linarith

lemma roofApart (hc : Left c) (U : ℝ) : apart (roof U) c := by
  intro z
  by_cases hz : roof U z = 0
  · exact Or.inl hz
  refine Or.inr (Classical.byContradiction fun he => ?_)
  have hl := (plateau_support hz).1
  linarith [hc.2.2 z he]

lemma rightRange (ha : Right a) (F : Level) :
    ∃ U : ℝ, ∀ x ∈ tsupport (a.down F), x.t ∈ Icc 1 U := by
  obtain ⟨U,hU⟩ := ha.2.1
  refine ⟨U,?_⟩
  change tsupport (a.down F) ⊆ TimeType.t ⁻¹' Icc 1 U
  exact closure_minimal (fun z hz =>
    ⟨ha.2.2 (F.liftTime z) hz,le_of_abs_le (hU (F.liftTime z) hz)⟩)
    (isClosed_Icc.preimage TimeType.continuous_t)

lemma Right.below (h : Right a) {b : Seam} (hb : 0 ≤ b) (le : b ≤ a) : Right b := by
  have step : ∀ z, a z = 0 → b z = 0 :=
    fun z hz => le_antisymm ((le z).trans_eq hz) (hb z)
  exact ⟨hb,h.2.1.mono step,fun z hz => h.2.2 z (mt (step z) hz)⟩

lemma Piece.closed (h : Piece F t x a) {z : F.Time} (hz : z ∈ tsupport (a.down F)) :
    |z.t - x.t| ≤ t/2 ∧ z.g = x.g := by
  have sub : tsupport (a.down F) ⊆
      {v : F.Time | |v.t - x.t| ≤ t/2 ∧ v.g = x.g} := by
    refine closure_minimal (fun v hv => ?_)
      ((isClosed_le (TimeType.continuous_t.sub continuous_const).abs continuous_const).inter
        (isClosed_eq TimeType.continuous_g continuous_const))
    obtain ⟨ht,hg⟩ := h.loc (F.liftTime v) hv
    exact ⟨ht, (congrArg TimeType.g (F.resTime_liftTime v)).symm.trans hg⟩
  exact sub hz

lemma Piece.inSlab (h : Piece F t x a) (ht : t ≤ 1)
    (hx : 2 ≤ x.t) (hu : x.t + 1 ≤ U) : tsupport (a.down F) ⊆ slab F U := by
  intro z hz
  have hh := abs_le.mp (h.closed hz).1
  change 1 ≤ z.t ∧ z.t ≤ U
  constructor <;> linarith

lemma Piece.underRoof (h : Piece F t x a) (ht : t ≤ 1)
    (hx : 2 ≤ x.t) (hu : x.t + 1 ≤ U) : a ≤ roof U := by
  intro z
  by_cases hz : a z = 0
  · rw [hz]
    exact plateau_nonneg _ _ _ _ z
  have hh := abs_le.mp (h.loc z hz).1
  have hs : z.t ∈ Icc 1 U := by constructor <;> linarith
  change a z ≤ trPlateau 0 1 U (U+1) z.t
  rw [trPlateau.one (by norm_num) (by linarith) hs]
  exact (h.height z).trans ht

end SACPlus
