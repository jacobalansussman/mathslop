import Divisor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Discrepancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Shard.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Energy
set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus

open CategoryTheory BSD.Common BSD.P2.Synthetic
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] Preorder.smallCategory

theorem packets : PacketLaws where
  spec := fun h => h.energy_eq
  summ := fun h => h.fourier_summable
  plus := Profile.fourier_add
  cs := fun h k => h.abs_cross_le k
  add := fun h k l => h.cross_add_left k l
  bound := fun h k => h.fourier_le_energy k

theorem padding : PadLaws where
  pad p := ⟨p.pad 1 0,p.pad_nonneg 1 0,
    fun _ hz => by simpa using Seam.pad_support hz,p.pad_nulls 1 0⟩
  compare := fun h => Seam.energy_eq_of_sub_mem_nulls h
  decay p := p.tendsto_energy_sub_cut
  bill F := by
    obtain ⟨k,C,hC,h⟩ := Seam.allowance_by_packet F (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    refine ⟨k,C,hC,fun q hq => ?_⟩
    let j (g : F.G) := (F.surjective_res g).choose
    have hd := (q.smooth.hasDecay (by norm_num : (1:ℝ)/4 ≤ 1/2)).decay
    obtain ⟨a,b,hb,hm⟩ := h (q.signalDown F) (hd.reindex j) q hq (fun _ _ _ => rfl)
    exact ⟨a,b,hb,hm.trans (mul_le_mul_of_nonneg_left (hd.norm_reindex j _) hC.le)⟩

theorem prices : CostLaws where
  kernel := fun h k d => h.integrable_potential k d
  sum := fun h k d => h.hasSum_seamContact k d
  duration := by
    intro F s hs U w η hη
    have bound := Seam.Shard.duration_bound (slabCompact F U) hs.1 hs.2.1
      s.smooth.continuous (slabDisjoint hs F U) w hη
    filter_upwards [bound] with d hd x g hg sub
    refine hd g.toProfile ⟨hg.phase.nonneg,fun z => hg.height (F.liftTime z),sub,?_⟩
    intro y z hy hz
    obtain ⟨uy,ey⟩ := hg.closed hy
    obtain ⟨uz,ez⟩ := hg.closed hz
    rw [abs_le] at uy uz
    exact ⟨ey.trans ez.symm,abs_le.mpr (by constructor <;> linarith)⟩

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {R : ChDiagram (Divisor (Fin 3)) (Ind C)} {l : ℝ}

/-- Three axes, all signed seams and ordinary poles. The geometric input
    is exactly OpenAI's Stat, as for their Synthetic.Stat.forest. -/
theorem arithmeticTriangle (s : Stat R l) (V : Divisor (Fin 3)) :
    euler R V = l * (V.width 0 * V.width 1 * V.width 2
      - (V.seam 0 1).energy * V.width 2 - (V.seam 1 2).energy * V.width 0
      - (V.seam 0 2).energy * V.width 1
      - ((V.seam 0 1).convolve (V.seam 1 2).toProfile).cross (V.seam 0 2).toProfile) := by
  rw [s.euler_eq]
  exact allTwists packets prices padding (fun _ h => h.toParent)
    s.frame s.worksOn s.agrees V

/-- At every common level, the correction is the ordered matrix trace sum. -/
theorem arithmeticTriangleTrace (s : Stat R l) (V : Divisor (Fin 3))
    (F : Level) (h : common F V) :
    euler R V = l * (V.width 0 * V.width 1 * V.width 2
      - (V.seam 0 1).energy * V.width 2 - (V.seam 1 2).energy * V.width 0
      - (V.seam 0 2).energy * V.width 1
      - orderedSum F (V.seam 0 1).toProfile (V.seam 1 2).toProfile (V.seam 0 2).toProfile) := by
  rw [← traceAt packets h]
  exact arithmeticTriangle s V

theorem orderedSumIndependent (V : Divisor (Fin 3)) {F K : Level}
    (h : common F V) (k : common K V) :
    orderedSum F (V.seam 0 1).toProfile (V.seam 1 2).toProfile (V.seam 0 2).toProfile =
    orderedSum K (V.seam 0 1).toProfile (V.seam 1 2).toProfile (V.seam 0 2).toProfile :=
  (traceAt packets h).symm.trans (traceAt packets k)

variable [MonoidalCategory C] [TensorExact C] {W : Wire C}

/-- Every normalized synthetic system, on every three-axis divisor.
    A common level always exists and the value is independent of that choice. -/
theorem normalizedTriangle (S : Synthetic.System W 1 (Fin 3)) (V : Divisor (Fin 3)) :
    euler S.R V = V.width 0 * V.width 1 * V.width 2
      - (V.seam 0 1).energy * V.width 2 - (V.seam 1 2).energy * V.width 0
      - (V.seam 0 2).energy * V.width 1
      - orderedSum (commonExists V).choose (V.seam 0 1).toProfile
        (V.seam 1 2).toProfile (V.seam 0 2).toProfile := by
  rw [arithmeticTriangleTrace S.stat_one V _ (commonExists V).choose_spec, one_mul]

end SACPlus
