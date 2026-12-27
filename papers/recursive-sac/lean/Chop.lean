import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Conv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass

/- The localization and division arguments are adapted from OpenAI's
   BSD/P2/Seam/Rigidity.lean, Apache 2.0 (see LICENSE-OpenAI).
   This version retains the center of each neighborhood. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.P2 Filter Topology Set
open scoped Classical
namespace SACPlus

open BSD BSD.SharedCat BSD.Common Seam

theorem pinWidth (r : ℝ) (hr : 0 ≤ r) : ∃ p : Cut Pole, mass p.val = r :=
  ⟨⟨r • Pole.H, smul_nonneg hr Pole.H_nonneg⟩, by simp⟩

variable {F : Level} {r : Seam}

structure Piece (F : Level) (t : ℝ) (x : F.Time) (p : Seam) : Prop where
  phase : p.Phase F
  height (y : TimeAxis) : p y ≤ t
  loc (y : TimeAxis) : p y ≠ 0 → |y.t - x.t| ≤ t / 2 ∧ F.res y.g = x.g


private lemma peel {x : F.Time} {U : Set F.Time} (h : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∀ p : Seam, p.AtLevel F → 0 ≤ p →
    ∃ q : Seam, q.AtLevel F ∧ 0 ≤ q ∧ q ≤ p ∧
      Function.support (q.down F) ⊆ U ∧ EqOn (q.down F) (p.down F) W := by
  have ht : Tendsto (fun t => (⟨t,x.g⟩ : F.Time)) (𝓝 x.t) (𝓝 x) :=
    (by fun_prop : Continuous (fun t => (⟨t,x.g⟩ : F.Time))).continuousAt
  obtain ⟨a,d,⟨ha,hd⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht h)
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨c,hc,hcd⟩ := exists_between hd
  refine ⟨{z | z.t ∈ Icc b c ∧ z.g = x.g}, ?_, fun p hp hp0 => ?_⟩
  · exact inter_mem (TimeType.continuous_t.continuousAt (Icc_mem_nhds hb hc))
      (TimeType.continuous_g.continuousAt (by simp [nhds_discrete] : {x.g} ∈ 𝓝 x.g))
  let q := (p.color F x.g).win _ (P1.decay_trPlateau a b c d).1
  have val (z : F.Time) :
      q.down F z = trPlateau a b c d z.t * if z.g = x.g then p.down F z else 0 := by
    have e : F.res (F.liftTime z).g = z.g := congrArg TimeType.g (F.resTime_liftTime z)
    simp [Profile.down, q, e]
  refine ⟨q, atLevel_win (color_atLevel hp le_rfl) ..,
    fun z => mul_nonneg (trPlateau.nonneg ..) (color_nonneg hp0 F x.g z), ?_, ?_, ?_⟩
  · intro z
    simp only [q, win_apply, color_apply]
    split
    · exact mul_le_of_le_one_left (hp0 z) (trPlateau.le_one ..)
    · rw [mul_zero]; exact hp0 z
  · rintro ⟨t,g⟩ hq
    rw [Function.mem_support, val] at hq
    have hg : g = x.g := by by_contra h'; simp [h'] at hq
    subst g
    exact hu (trPlateau.support_subset (left_ne_zero_of_mul hq))
  · rintro z ⟨hz,e⟩
    simp [val,e,trPlateau.one hab hcd hz]

private lemma localize (hr : r.AtLevel F) (hr0 : 0 ≤ r) (hK : r.Compact)
    (M : AddSubmonoid Seam)
    (h : ∀ x ∈ tsupport (r.down F), ∃ U ∈ 𝓝 x, ∀ p : Seam, p.AtLevel F → 0 ≤ p → p ≤ r →
      Function.support (p.down F) ⊆ U → p ∈ M) :
    r ∈ M := by
  have claim := (hK.hasCompactSupport_down F).induction_on
    (p := fun W => ∀ (p : Seam), p.AtLevel F → 0 ≤ p → p ≤ r →
      (∀ q : Seam, q.AtLevel F → 0 ≤ q → q ≤ p → (∀ z ∈ W, q.down F z = 0) → q ∈ M) →
      p ∈ M)
  refine claim ?_ ?_ ?_ ?_ r hr hr0 le_rfl ?_
  · intro p hp hp0 _ finish
    exact finish p hp hp0 le_rfl (by simp)
  · intro A B hAB ih p hp hp0 hr finish
    exact ih p hp hp0 hr fun q hq hq0 hqp e =>
      finish q hq hq0 hqp (fun z hz => e z (hAB hz))
  · intro A B ha hb p hp hp0 hr finish
    refine ha p hp hp0 hr fun q hq hq0 hqp e =>
      hb q hq hq0 (hqp.trans hr) fun t ht ht0 htq e' =>
        finish t ht ht0 (htq.trans hqp) ?_
    rintro z (hz | hz)
    · exact le_antisymm ((htq (F.liftTime z)).trans_eq (e z hz)) (ht0 _)
    exact e' z hz
  · intro x hx
    obtain ⟨U,hU,good⟩ := h x hx
    obtain ⟨W,hW,cut⟩ := peel hU
    refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, fun p hp hp0 hr finish => ?_⟩
    obtain ⟨q,hq,hq0,hqp,hs,e⟩ := cut p hp hp0
    rw [← sub_add_cancel p q]
    refine M.add_mem (finish _ (hp.sub hq) (sub_nonneg.mpr hqp) (sub_le_self _ hq0) ?_)
      (good q hq hq0 (hqp.trans hr) hs)
    intro z hz
    exact sub_eq_zero.mpr (e hz).symm
  · intro q hq hq0 hqr e
    have : q = 0 := by
      ext z
      change q z = 0
      by_cases hz : r z = 0
      · exact le_antisymm ((hqr z).trans_eq hz) (hq0 _)
      rw [← hr.down_resTime z] at hz
      rw [← hq.down_resTime z, e _ (subset_tsupport _ hz)]
    rw [this]
    exact M.zero_mem

private lemma of_tiny (M : AddSubmonoid Seam) (h : ∀ᶠ a in 𝓝[>] (0:ℝ), a • r ∈ M) :
    r ∈ M := by
  have t : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => by rw [mem_Ioi]; positivity)
  obtain ⟨n,hn⟩ := (t.eventually h).exists
  have hh := M.nsmul_mem hn (n+1)
  rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, one_div,
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at hh


theorem chop (hr : r.Phase F) {t : ℝ} (ht : 0 < t) (M : AddSubmonoid Seam)
    (absorb : ∀ x ∈ tsupport (r.down F), ∀ q : Seam, Piece F t x q → q ≤ r → q ∈ M) :
    r ∈ M := by
  refine localize hr.level hr.nonneg hr.compact M (fun x hx => ?_)
  let U := {y : F.Time | y.t ∈ Icc (x.t-t/2) (x.t+t/2) ∧ y.g = x.g}
  have u : U ∈ 𝓝 x :=
    inter_mem (TimeType.continuous_t.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
      (TimeType.continuous_g.continuousAt (by simp [nhds_discrete] : {x.g} ∈ 𝓝 x.g))
  refine ⟨U, u, fun p hp p₀ pr loc => of_tiny _ ?_⟩
  have zero z (hz : r z = 0) : p z = 0 := le_antisymm ((pr z).trans_eq hz) (p₀ z)
  have phase : p.Phase F := ⟨p₀, hr.compact.mono zero, hp, p.bv⟩
  obtain ⟨B,hB⟩ := p.bounded
  have height : ∀ᶠ a in 𝓝[>] (0:ℝ), a*B ≤ t :=
    (by fun_prop : Continuous (fun a => a*B)).continuousWithinAt
      (ge_mem_nhds (by simpa))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, height] with a ha h
  have supp : Function.support ((a • p).down F) ⊆ Function.support (p.down F) :=
    fun _ hy => right_ne_zero_of_mul hy
  have ph := phase.smul ha.1.le
  refine absorb x hx _ ⟨ph, fun y => ?_, fun y hy => ?_⟩
    ((smul_le_of_le_one_left p₀ ha.2.le).trans pr)
  · exact (mul_le_mul_of_nonneg_left (le_of_abs_le (hB y)) ha.1.le).trans h
  · change (a • p.toProfile) y ≠ 0 at hy
    rw [← ph.level.down_resTime y] at hy
    obtain ⟨⟨h₁,h₂⟩,e⟩ := loc (supp hy)
    change x.t-t/2 ≤ y.t at h₁
    change y.t ≤ x.t+t/2 at h₂
    exact ⟨abs_le.mpr (by constructor <;> linarith),e⟩

end SACPlus
