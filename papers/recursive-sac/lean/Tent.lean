import MassConv

set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus
open MeasureTheory BSD.Common Seam

variable {F : Level} {x y : F.Time} {a d : Seam} {t : ℝ}

def Right (a : Seam) : Prop := 0 ≤ a ∧ a.Compact ∧ ∀ z, a z ≠ 0 → 1 ≤ z.t
def Left (c : Seam) : Prop := 0 ≤ c ∧ c.Compact ∧ ∀ z, c z ≠ 0 → z.t ≤ -1

def tent (F : Level) (t : ℝ) (x : F.Time) : Seam :=
  (2*t) • colPlateau F x.g (x.t-2*t) (x.t-t) (x.t+t) (x.t+2*t)

theorem tentPiece (ht : 0 < t) (x : F.Time) : Piece F (4*t) x (tent F t x) := by
  have phase : (tent F t x).Phase F :=
    ⟨smul_nonneg (by positivity : 0 ≤ 2*t) (colPlateau_nonneg _ _ _ _ _ _),
     (colPlateau_compact ..).smul _, (colPlateau_atLevel ..).smul _, (tent F t x).bv⟩
  refine ⟨phase, fun z => ?_, fun z hz => ?_⟩
  · simp only [tent,toProfile_smul,Profile.smul_apply,colPlateau_apply]
    split
    · exact (mul_le_of_le_one_right (by positivity) (trPlateau.le_one ..)).trans (by linarith)
    · simp; linarith
  · simp only [tent,toProfile_smul,Profile.smul_apply] at hz
    obtain ⟨⟨lo,hi⟩,he⟩ := colPlateau_support (right_ne_zero_of_mul hz)
    exact ⟨abs_le.mpr (by constructor <;> linarith),he⟩

theorem tentFloor (ht : 0 < t) (ha : Piece F t x a) (hd : Piece F t y d)
    {u v : TimeAxis} (hu : a u ≠ 0) (hv : d v ≠ 0) :
    tent F t (x*y) (u*v) = 2*t := by
  obtain ⟨h₁,e₁⟩ := ha.loc _ hu
  obtain ⟨h₂,e₂⟩ := hd.loc _ hv
  have h : F.res (u*v).g = (x*y).g := by
    change F.res (u.g*v.g) = x.g*y.g
    rw [map_mul,e₁,e₂]
  simp only [tent,toProfile_smul,Profile.smul_apply,colPlateau_apply,_root_.ite_eq_left h,TimeType.mul_t]
  rw [trPlateau.one (by linarith) (by linarith) (by
    rw [abs_le] at h₁ h₂
    constructor <;> linarith),mul_one]

theorem tentTriangle (ht : 0 < t) (ha : Piece F t x a) (hd : Piece F t y d)
    (hr : Right a) :
    a.toProfile.transpose.Triangle d.toProfile (tent F t (x*y)).toProfile := by
  intro u v w h₁ h₂
  rw [Profile.thick_transpose] at h₁ ⊢
  have hu := (Profile.thick_pos ..).mp h₁
  have hv := (Profile.thick_pos ..).mp h₂
  have ge : 1 ≤ (v/u).R := Real.one_le_exp (by linarith [hr.2.2 _ hu.ne'])
  rw [TimeType.div_R, le_div_iff₀ u.R_pos,one_mul] at ge
  have eq := tentFloor ht ha hd hu.ne' hv.ne'
  rw [div_mul_div_cancel] at eq
  unfold Profile.thick
  rw [eq]
  calc
    _ ≤ v.R*t + v.R*t := add_le_add
      (mul_le_mul_of_nonneg_left (ha.height _) v.R_pos.le)
      (mul_le_mul ge (hd.height _) hv.le v.R_pos.le)
    _ = _ := by ring

theorem tentSupport (ht : 0 < t) (ha : Piece F t x a) (hd : Piece F t y d)
    (z : TimeAxis) (hz : (a.convolve d.toProfile) z ≠ 0) :
    tent F t (x*y) z ≠ 0 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := productSupport hz
  rw [tentFloor ht ha hd hu hv]
  positivity

end SACPlus
