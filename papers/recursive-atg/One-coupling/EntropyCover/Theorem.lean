import EntropyCover.Paths
import EntropyCover.Matching

/-! A fractional Plünnecke inequality in arbitrary abelian groups. -/
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace EntropyCover

variable {ι G : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {B : ι → Finset G}

theorem sum_mem {s : Finset ι} {z : G} :
    z ∈ ∑ i ∈ s, B i ↔ ∃ f : ι → G, (∀ ⦃i⦄, i ∈ s → f i ∈ B i) ∧ ∑ i ∈ s, f i = z := by
  change z ∈ (↑(∑ i ∈ s, B i) : Set G) ↔ _
  rw [Finset.coe_sum]
  simpa only [exists_prop,Finset.mem_coe] using Set.mem_finset_sum s (fun i => (B i : Set G)) z

theorem sums_nonempty (hb : ∀ i, (B i).Nonempty) (s : Finset ι) :
    (∑ i ∈ s, B i).Nonempty := by
  choose f hf using hb
  exact ⟨∑ i ∈ s, f i, sum_mem.mpr ⟨f,fun i _ => hf i,rfl⟩⟩

theorem val_mem (s : Finset ι) (x : Path A B) :
    val s x ∈ A + ∑ i ∈ s, B i :=
  mem_add.mpr ⟨_,x.1.property,_,sum_mem.mpr
    ⟨fun i => (x.2 i).val,fun i _ => (x.2 i).property,rfl⟩,rfl⟩

theorem layer_mono (A : Finset G) (hb : ∀ i, (B i).Nonempty) :
    Monotone (fun s : Finset ι => (A + ∑ i ∈ s, B i).card) := by
  intro s t st
  have h := Finset.card_le_card_add_right (s := A + ∑ i ∈ s, B i) (sums_nonempty hb (t \ s))
  rw [add_assoc, add_comm (∑ i ∈ s, B i), sum_sdiff st] at h
  exact h

variable [Fintype ι]

/-- Every distribution on the path space obeys this endpoint bound, even when
its own intermediate entropies are not submodular. -/
theorem entropy_cover (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (p : Path A B → ℝ) (hp : Law p) {w : Finset ι → ℝ} (hw : Covers w) :
    H p (val univ) - H p (val ∅) ≤
      ∑ s, w s * (log (A + ∑ i ∈ s, B i).card - H p (val ∅)) := by
  obtain ⟨q,hq,h0,h1,sm⟩ := partial_entropy hp
  rw [← h0, ← h1]
  refine fractional sm (fun s => sub_le_sub (H_le hq (val s) _ (ha.add (sums_nonempty hb s)) (val_mem s)) le_rfl) ?_ hw
  intro s t st
  refine sub_le_sub ?_ le_rfl
  exact log_le_log (by exact_mod_cast card_pos.mpr (ha.add (sums_nonempty hb s)))
    (by exact_mod_cast layer_mono A hb st)

theorem endpoints (ha : A.Nonempty) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (bound : ∀ Y ⊆ A, Y.card * s ≤ (Y + ∑ i, B i).card * t) :
    ∃ p : Path A B → ℝ, Law p ∧ H p (val ∅) = log A.card ∧
      log ((A.card : ℝ) * s / t) ≤ H p (val univ) := by
  apply endpoint_laws ha hs ht bound
  · intro x
    simp [val]
  · intro a ha' b hb'
    obtain ⟨f,hf,e⟩ := sum_mem.mp hb'
    refine ⟨(⟨a,ha'⟩, fun i => ⟨f i,hf (mem_univ i)⟩),?_,?_⟩
    · simp [val]
    · simpa only [val] using congrArg (a + ·) e

theorem min_ratio (ha : A.Nonempty) (D : Finset G) :
    ∃ Y ⊆ A, Y.Nonempty ∧ ∀ Z ⊆ A, Z.card * (Y + D).card ≤ (Z + D).card * Y.card := by
  let t := A.powerset.filter (fun s => s.Nonempty)
  have h : A ∈ t := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha⟩
  obtain ⟨Y,hy,m⟩ := exists_min_image t
    (fun s => ((s + D).card : ℝ) / s.card) ⟨A,h⟩
  obtain ⟨sy,ny⟩ := mem_filter.mp hy
  refine ⟨Y,mem_powerset.mp sy,ny,?_⟩
  intro Z hz
  rcases Z.eq_empty_or_nonempty with e|ne
  · simp [e]
  have le := m Z (mem_filter.mpr ⟨mem_powerset.mpr hz,ne⟩)
  have cp := (div_le_div_iff₀ (by exact_mod_cast card_pos.mpr ny : (0:ℝ) < Y.card)
    (by exact_mod_cast card_pos.mpr ne : (0:ℝ) < Z.card)).mp le
  rw [mul_comm] at cp
  exact_mod_cast cp

/-- Conjecture 3.8 of Madiman, Marcus and Tetali. The same nonempty subset
works for every real fractional cover of the finite index type. -/
theorem plunnecke (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    ∃ Y ⊆ A, Y.Nonempty ∧ ∀ w : Finset ι → ℝ, Covers w →
      ((Y + ∑ i, B i).card : ℝ) / Y.card ≤
        ∏ s : Finset ι, (((A + ∑ i ∈ s, B i).card : ℝ) / A.card) ^ w s := by
  obtain ⟨Y,hY,ny,bd⟩ := min_ratio ha (∑ i, B i)
  refine ⟨Y,hY,ny,?_⟩
  intro w hw
  have hs := card_pos.mpr (ny.add (sums_nonempty hb univ))
  have ht := card_pos.mpr ny
  obtain ⟨p,hp,h0,h1⟩ := endpoints ha hs ht bd
  have le := entropy_cover ha hb p hp hw
  rw [h0] at le
  have ac : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have sc : 0 < ((Y + ∑ i, B i).card : ℝ) := by exact_mod_cast hs
  have tc : 0 < (Y.card : ℝ) := by exact_mod_cast ht
  have layer : ∀ s : Finset ι, 0 < ((A + ∑ i ∈ s, B i).card : ℝ) := fun s => by
    exact_mod_cast card_pos.mpr (ha.add (sums_nonempty hb s))
  have fac := fun s => rpow_pos_of_pos (div_pos (layer s) ac) (w s)
  apply (log_le_log_iff (div_pos sc tc) (prod_pos fun s _ => fac s)).mp
  rw [log_prod (fun s _ => (fac s).ne'), log_div sc.ne' tc.ne']
  rw [log_div (mul_pos ac sc).ne' tc.ne', log_mul ac.ne' sc.ne'] at h1
  refine le_trans ?_ (le.trans (le_of_eq ?_))
  · linarith only [h1]
  · refine sum_congr rfl fun s _ => ?_
    rw [log_rpow (div_pos (layer s) ac), log_div (layer s).ne' ac.ne']

end EntropyCover
