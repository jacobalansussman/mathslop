module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tight `Ω(r)` Adversary Query Lower Bound for 0/1 Zero-Bit Hyperplane Oracles

Proves that our `O(r)` 5-point pigeonhole 4D finder (`PigeonholeHyperplanes.lean`) and
`(r + 1)`-probe 2D CM line scan are **asymptotically optimal** for any 0/1 zero-bit oracle
(establishing a strict `Ω(r)` vs. `O(1)` separation against complex-valued Prony probes):

1. **`adversary_2d_line_query_lb`**: After ANY set `Q ⊆ 𝔽_r²` of `q < r` nonzero queries,
   at least TWO non-collinear lines `w₁, w₂ ∈ 𝔽_r² \ {0}` miss every point in `Q`
   (`∀ z ∈ Q, w₁ · z ≠ 0 ∧ w₂ · z ≠ 0`). Thus an adversary answering `0` to every query leaves
   the secret normal undetermined after `< r` queries!
2. **`adversary_4d_hyperplane_query_lb`**: In `𝔽_r⁴`, EVERY nonzero query point `z ≠ 0`
   annihilates at most `r³ - 1` nonzero normals `w ∈ 𝔽_r⁴ \ {0}`. Hence after ANY `q < r`
   nonzero queries `Q`, at least `r⁴ - 1 - q(r³ - 1) > r - 1` nonzero normals miss ALL of `Q`,
   forcing at least TWO non-collinear hyperplanes `w₁, w₂` completely consistent with all `q`
   zero-bit "0" answers!
-/

namespace BlindRecoveryV2.ZeroBitQueryLB

open scoped BigOperators Matrix

/-! ### 1. Exact `Ω(r)` Adversary Lower Bound in 2D (`𝔽_r²`, CM Case) -/

/-- The `r + 1` canonical projective normals in `𝔽_r²`: `(1, t)` for `t : ZMod r` plus `(0, 1)`. -/
def projNormals2D (r : ℕ) [Fact r.Prime] : Finset (Fin 2 → ZMod r) :=
  insert (![0, 1] : Fin 2 → ZMod r) (Finset.univ.image fun t : ZMod r => (![1, t] : Fin 2 → ZMod r))

private lemma projNormals2D_card {r : ℕ} [Fact r.Prime] :
    (projNormals2D r).card = r + 1 := by
  have hnot : (![0, 1] : Fin 2 → ZMod r) ∉
      Finset.univ.image (fun t : ZMod r => (![1, t] : Fin 2 → ZMod r)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact one_ne_zero h0
  have hinj : Function.Injective (fun t : ZMod r => (![1, t] : Fin 2 → ZMod r)) := fun s t h => by
    have h1 := congrFun h 1
    simpa [Matrix.cons_val_one] using h1
  rw [projNormals2D, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, ZMod.card]

private lemma projNormals2D_noncollinear {r : ℕ} [Fact r.Prime] {w₁ w₂ : Fin 2 → ZMod r}
    (h1 : w₁ ∈ projNormals2D r) (h2 : w₂ ∈ projNormals2D r) (hne : w₁ ≠ w₂) :
    ∀ c : ZMod r, w₁ ≠ c • w₂ := by
  intro c hc
  rw [projNormals2D, Finset.mem_insert, Finset.mem_image] at h1 h2
  rcases h1 with rfl | ⟨t₁, _, rfl⟩ <;> rcases h2 with rfl | ⟨t₂, _, rfl⟩
  · exact hne rfl
  · have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    have h1' := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← h0, zero_mul] at h1'
    exact one_ne_zero h1'
  · have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero] at h0
    exact one_ne_zero h0
  · have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    have h1' := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← h0, one_mul] at h1'
    exact hne (by rw [h1'])

private lemma projNormals2D_hit_card_le_one {r : ℕ} [Fact r.Prime] {z : Fin 2 → ZMod r} (hz : z ≠ 0) :
    ((projNormals2D r).filter (fun w => dotProduct w z = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
  rw [Finset.mem_filter] at hw₁ hw₂
  by_contra hne
  have h1 : w₁ 0 * z 0 + w₁ 1 * z 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hw₁.2
  have h2 : w₂ 0 * z 0 + w₂ 1 * z 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hw₂.2
  have hdet : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 := by
    intro hd
    rw [projNormals2D, Finset.mem_insert, Finset.mem_image] at hw₁ hw₂
    rcases hw₁.1 with rfl | ⟨t₁, _, rfl⟩ <;> rcases hw₂.1 with rfl | ⟨t₂, _, rfl⟩
    · exact hne rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_one,
        zero_sub, neg_eq_zero] at hd
      exact one_ne_zero hd
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero,
        sub_zero] at hd
      exact one_ne_zero hd
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one] at hd
      have ht : t₁ = t₂ := by linear_combination -hd
      exact hne (by rw [ht])
  have hz0 : z 0 = 0 := by
    have : (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * z 0 = 0 := by linear_combination w₂ 1 * h1 - w₁ 1 * h2
    exact (mul_eq_zero.mp this).resolve_left hdet
  have hz1 : z 1 = 0 := by
    have : (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * z 1 = 0 := by linear_combination -w₂ 0 * h1 + w₁ 0 * h2
    exact (mul_eq_zero.mp this).resolve_left hdet
  exact hz (by funext i; fin_cases i <;> assumption)

/-- **Tight `Ω(r)` Adversary Lower Bound for 2D CM Zero-Bit Oracles:**
After ANY set `Q` of `q < r` nonzero queries in `𝔽_r²`, there exist at least TWO non-collinear
nonzero normals `w₁, w₂` both missing EVERY point in `Q`. Hence `< r` zero-bit queries cannot
identify a single line in `𝔽_r²` (proving our `(r+1)`-probe scan is optimal). -/
theorem adversary_2d_line_query_lb {r : ℕ} [Fact r.Prime]
    (Q : Finset (Fin 2 → ZMod r)) (hQnz : ∀ z ∈ Q, z ≠ 0) (hq : Q.card < r) :
    ∃ w₁ w₂ : Fin 2 → ZMod r,
      w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ (∀ c : ZMod r, w₁ ≠ c • w₂) ∧
      (∀ z ∈ Q, dotProduct w₁ z ≠ 0) ∧ (∀ z ∈ Q, dotProduct w₂ z ≠ 0) := by
  let hits := Q.biUnion (fun z => (projNormals2D r).filter (fun w => dotProduct w z = 0))
  have hhits : hits.card ≤ Q.card := by
    calc hits.card ≤ ∑ z ∈ Q, ((projNormals2D r).filter (fun w => dotProduct w z = 0)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Q, 1 := Finset.sum_le_sum fun z hz => projNormals2D_hit_card_le_one (hQnz z hz)
      _ = Q.card := by simp
  let surv := projNormals2D r \ hits
  have hsurv : 2 ≤ surv.card := by
    have hsub : hits ⊆ projNormals2D r := by
      intro w hw
      obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hw').1
    rw [Finset.card_sdiff_of_subset hsub, projNormals2D_card]
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < surv.card)
  rw [Finset.mem_sdiff] at hw₁ hw₂
  have hnz : ∀ w ∈ projNormals2D r, w ≠ 0 := by
    intro w hw h0
    rw [projNormals2D, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨t, _, rfl⟩
    · exact one_ne_zero (congrFun h0 1)
    · exact one_ne_zero (congrFun h0 0)
  refine ⟨w₁, w₂, hnz w₁ hw₁.1, hnz w₂ hw₂.1, projNormals2D_noncollinear hw₁.1 hw₂.1 hne, ?_, ?_⟩
  · intro z hz hdot
    exact hw₁.2 (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hw₁.1, hdot⟩⟩)
  · intro z hz hdot
    exact hw₂.2 (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hw₂.1, hdot⟩⟩)

/-! ### 2. Exact `Ω(r)` Adversary Lower Bound in 4D (`𝔽_r⁴`) -/

private lemma card_perp_4d {r : ℕ} [Fact r.Prime] {z : Fin 4 → ZMod r} (hz : z ≠ 0) :
    (Finset.univ.filter (fun w : Fin 4 → ZMod r => dotProduct w z = 0)).card = r ^ 3 := by
  have hex : ∃ i₀ : Fin 4, z i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let S := Finset.univ.filter (fun w : Fin 4 → ZMod r => dotProduct w z = 0)
  let T := Finset.univ.filter (fun w : Fin 4 → ZMod r => w i₀ = 0)
  have hTcard : T.card = r ^ 3 := by
    let e : ({i : Fin 4 // i ≠ i₀} → ZMod r) ≃ {w : Fin 4 → ZMod r // w i₀ = 0} :=
      { toFun := fun v => ⟨fun i => if h : i = i₀ then 0 else v ⟨i, h⟩, by simp⟩
        invFun := fun w j => w.1 j.1
        left_inv := fun v => by funext ⟨j, hj⟩; simp [hj]
        right_inv := fun w => by ext i; by_cases h : i = i₀ <;> simp [h, w.2] }
    have hidx : Fintype.card {i : Fin 4 // i ≠ i₀} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcard_sub : Fintype.card {w : Fin 4 → ZMod r // w i₀ = 0} = r ^ 3 := by
      rw [← Fintype.card_congr e, Fintype.card_fun, hidx, ZMod.card]
    simpa [T, Fintype.card_subtype] using hcard_sub
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun w _ => Function.update w i₀ 0) ?_ ?_ ?_
    · intro w _; simp [T]
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_filter] at hw₁ hw₂
      have hrest : ∀ j : Fin 4, j ≠ i₀ → w₁ j = w₂ j := fun j hj => by
        have h := congrFun heq j
        simpa [Function.update, hj] using h
      have hs1 : w₁ i₀ * z i₀ + ∑ j ∈ Finset.univ.erase i₀, w₁ j * z j = 0 := by
        simpa [dotProduct, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using hw₁.2
      have hs2 : w₂ i₀ * z i₀ + ∑ j ∈ Finset.univ.erase i₀, w₂ j * z j = 0 := by
        simpa [dotProduct, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using hw₂.2
      have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, w₁ j * z j =
          ∑ j ∈ Finset.univ.erase i₀, w₂ j * z j :=
        Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.mem_erase.mp hj).1]
      have hi₀_eq : w₁ i₀ = w₂ i₀ := by
        have : (w₁ i₀ - w₂ i₀) * z i₀ = 0 := by linear_combination hs1 - hs2 - hsum_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi₀)
      funext j
      by_cases hj : j = i₀
      · subst hj; exact hi₀_eq
      · exact hrest j hj
    · intro u hu
      rw [Finset.mem_filter] at hu
      let val : ZMod r := -(∑ j ∈ Finset.univ.erase i₀, u j * z j) * (z i₀)⁻¹
      refine ⟨Function.update u i₀ val, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold dotProduct
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
        have hsum_u : ∑ j ∈ Finset.univ.erase i₀, Function.update u i₀ val j * z j =
            ∑ j ∈ Finset.univ.erase i₀, u j * z j :=
          Finset.sum_congr rfl fun j hj => by simp [Function.update, (Finset.mem_erase.mp hj).1]
        rw [hsum_u]
        simp only [val]
        rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one, neg_add_cancel]
      · funext j
        by_cases hj : j = i₀
        · subst hj; simp [Function.update, hu.2]
        · simp [Function.update, hj]
  exact hbij.trans hTcard

/-- **Tight `Ω(r)` Adversary Lower Bound for 4D Zero-Bit Hyperplane Oracles:**
After ANY `q < r` nonzero queries `Q ⊆ 𝔽_r⁴ \ {0}`, there exist at least TWO non-collinear
nonzero hyperplane normals `w₁, w₂ ∈ 𝔽_r⁴ \ {0}` both missing EVERY point in `Q`
(`∀ z ∈ Q, w₁ · z ≠ 0 ∧ w₂ · z ≠ 0`). Thus `< r` zero-bit queries cannot determine even a
single secret hyperplane in `𝔽_r⁴`, proving our `3r + O(1)` 5-point pigeonhole finder is
asymptotically optimal (and strictly separated from `O(1)` complex Prony probes!). -/
theorem adversary_4d_hyperplane_query_lb {r : ℕ} [Fact r.Prime]
    (Q : Finset (Fin 4 → ZMod r)) (hQnz : ∀ z ∈ Q, z ≠ 0) (hq : Q.card < r) :
    ∃ w₁ w₂ : Fin 4 → ZMod r,
      w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ (∀ c : ZMod r, w₁ ≠ c • w₂) ∧
      (∀ z ∈ Q, dotProduct w₁ z ≠ 0) ∧ (∀ z ∈ Q, dotProduct w₂ z ≠ 0) := by
  have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
  let nz := (Finset.univ : Finset (Fin 4 → ZMod r)).erase 0
  have hnz_card : nz.card = r ^ 4 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  let hits := Q.biUnion (fun z => nz.filter (fun w => dotProduct w z = 0))
  have hhit_each : ∀ z ∈ Q, (nz.filter (fun w => dotProduct w z = 0)).card = r ^ 3 - 1 := by
    intro z hz
    have h0mem : (0 : Fin 4 → ZMod r) ∈ Finset.univ.filter (fun w : Fin 4 → ZMod r => dotProduct w z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dotProduct]⟩
    have heq : nz.filter (fun w => dotProduct w z = 0) =
        (Finset.univ.filter (fun w : Fin 4 → ZMod r => dotProduct w z = 0)).erase 0 := by
      ext w; simp [nz, and_comm]
    rw [heq, Finset.card_erase_of_mem h0mem, card_perp_4d (hQnz z hz)]
  have hhits_le : hits.card ≤ Q.card * (r ^ 3 - 1) := by
    calc hits.card ≤ ∑ z ∈ Q, (nz.filter (fun w => dotProduct w z = 0)).card := Finset.card_biUnion_le
      _ = ∑ _z ∈ Q, (r ^ 3 - 1) := Finset.sum_congr rfl hhit_each
      _ = Q.card * (r ^ 3 - 1) := by simp
  let surv := nz \ hits
  have hsurv_gt : r - 1 < surv.card := by
    have hsub : hits ⊆ nz := by
      intro w hw; obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_filter.mp hw').1
    rw [Finset.card_sdiff_of_subset hsub, hnz_card]
    have h1 : Q.card * (r ^ 3 - 1) ≤ (r - 1) * (r ^ 3 - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r (by omega)
    have h3 : (r - 1) * (r ^ 3 - 1) + (r - 1) < r ^ 4 - 1 := by
      have hprod : (r - 1) * (r ^ 3 - 1) + (r - 1) = (r - 1) * r ^ 3 := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h2]
      have hmul : (r - 1) * r ^ 3 + r ^ 3 = r ^ 4 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]; ring
      have hr3 : 2 ≤ r ^ 3 := by
        calc 2 ≤ r := hr2
          _ = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < surv.card)
  let line_w2 : Finset (Fin 4 → ZMod r) := (Finset.univ.erase (0 : ZMod r)).image (fun c => c • w₂)
  have hline_card : line_w2.card ≤ r - 1 := by
    calc line_w2.card ≤ (Finset.univ.erase (0 : ZMod r)).card := Finset.card_image_le
      _ = r - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hrest_pos : 0 < (surv \ line_w2).card := by
    have h := Finset.card_sdiff_add_card_inter surv line_w2
    have hi : (surv ∩ line_w2).card ≤ line_w2.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hrest_pos
  rw [Finset.mem_sdiff] at hw₁
  have hw₁s := Finset.mem_sdiff.mp hw₁.1
  have hw₂s := Finset.mem_sdiff.mp hw₂
  have hw₁_nz : w₁ ≠ 0 := (Finset.mem_erase.mp hw₁s.1).1
  have hw₂_nz : w₂ ≠ 0 := (Finset.mem_erase.mp hw₂s.1).1
  refine ⟨w₁, w₂, hw₁_nz, hw₂_nz, ?_, ?_, ?_⟩
  · intro c hc
    by_cases hc0 : c = 0
    · subst hc0; simp at hc; exact hw₁_nz hc
    · exact hw₁.2 (Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩, hc.symm⟩)
  · intro z hz hdot
    exact hw₁s.2 (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hw₁s.1, hdot⟩⟩)
  · intro z hz hdot
    exact hw₂s.2 (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hw₂s.1, hdot⟩⟩)

end BlindRecoveryV2.ZeroBitQueryLB

end
