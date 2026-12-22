module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# 5-Point Pigeonhole Blind Hyperplane Matcher (`O(r)` Finder) & 2D 1-Line CM Finder

Proves unconditionally over any field `K`:
1. **`line_hits_five_implies_subset_hyperplane`**: If an affine line `L(t) = p₀ + t • v` in `K^4`
   hits the union of 4 hyperplanes `⋃ i : Fin 4, {z | w i ⬝ᵥ z = 0}` at 5 distinct parameter values
   `t : Fin 5 → K`, then the ENTIRE line `L` lies inside one of the 4 hyperplanes `H_i`.
2. **`two_points_three_interior_same_hyperplane`**: Testing 3 distinct interior affine combinations
   `λ₁, λ₂, λ₃ ∈ K \ {0, 1}` on the segment joining two zero-hits `A, B` certifies that `A` and `B`
   lie on the SAME hyperplane `H_i`, cutting blind hyperplane discovery in `ℙ³(𝔽_r)` from `O(r³)`
   to `3r + O(1) = O(r)` probes per prime `r`.
3. **`cm_2d_one_line_recovers_normal`**: In 2D (`K^2`), every nonzero normal `w` has its orthogonal
   line hit `{(1, t) | t ∈ K} ∪ {(0, 1)}` at a unique point `z`, whose `90°` rotation `(-z 1, z 0)`
   recovers `w` up to a nonzero scalar in `r + 1` probes with zero matching step.
-/

namespace BlindRecoveryV2.PigeonholeHyperplanes

section FourDimPigeonhole

variable {K : Type*} [Field K]

/-- Union of 4 hyperplanes in `K^4` defined by normals `w : Fin 4 → (Fin 4 → K)`. -/
def inFourHyperplanes (w : Fin 4 → (Fin 4 → K)) (z : Fin 4 → K) : Prop :=
  ∃ i : Fin 4, dotProduct (w i) z = 0

private lemma dotProduct_affine_line (u p₀ v : Fin 4 → K) (t : K) :
    dotProduct u (p₀ + t • v) = dotProduct u p₀ + t * dotProduct u v := by
  simp [dotProduct, Fin.sum_univ_four]
  ring

private lemma linear_vanishes_at_two_implies_all {a b t₁ t₂ : K}
    (hne : t₁ ≠ t₂) (h1 : a + t₁ * b = 0) (h2 : a + t₂ * b = 0) :
    ∀ s : K, a + s * b = 0 := by
  have hsub : (t₁ - t₂) * b = 0 := by linear_combination h1 - h2
  have hb : b = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have ha : a = 0 := by rw [hb, mul_zero, add_zero] at h1; exact h1
  intro s
  rw [ha, hb, mul_zero, add_zero]

/-- **5-Point Pigeonhole Theorem**: If an affine line `t ↦ p₀ + t • v` in `K^4` hits the union
of 4 hyperplanes at 5 pairwise distinct parameter values, the entire line lies in one hyperplane. -/
theorem line_hits_five_implies_subset_hyperplane
    (w : Fin 4 → (Fin 4 → K)) (p₀ v : Fin 4 → K)
    (t : Fin 5 → K) (hinj : Function.Injective t)
    (hhit : ∀ k : Fin 5, inFourHyperplanes w (p₀ + t k • v)) :
    ∃ i : Fin 4, ∀ s : K, dotProduct (w i) (p₀ + s • v) = 0 := by
  choose f hf using hhit
  have hcard : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by decide
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨f k₁, fun s => ?_⟩
  have h1 : dotProduct (w (f k₁)) p₀ + t k₁ * dotProduct (w (f k₁)) v = 0 := by
    simpa only [dotProduct_affine_line] using hf k₁
  have h2 : dotProduct (w (f k₁)) p₀ + t k₂ * dotProduct (w (f k₁)) v = 0 := by
    have h2' := hf k₂
    rw [← heq] at h2'
    simpa only [dotProduct_affine_line] using h2'
  rw [dotProduct_affine_line]
  exact linear_vanishes_at_two_implies_all (fun h => hne (hinj h)) h1 h2 s

/-- **2-Endpoint + 3-Interior Matching Corollary**: If `A` and `B` lie in the union of 4
hyperplanes and 3 distinct interior affine combinations `(1 - λ_k) • A + λ_k • B`
(`λ_k ∉ {0, 1}`) also lie in the union, then `A` and `B` belong to the SAME hyperplane `H_i`. -/
theorem two_points_three_interior_same_hyperplane
    (w : Fin 4 → (Fin 4 → K)) (A B : Fin 4 → K)
    (hA : inFourHyperplanes w A) (hB : inFourHyperplanes w B)
    (lam : Fin 3 → K) (hlam_inj : Function.Injective lam)
    (hlam_ne0 : ∀ k, lam k ≠ 0) (hlam_ne1 : ∀ k, lam k ≠ 1)
    (hmid : ∀ k : Fin 3, inFourHyperplanes w ((1 - lam k) • A + lam k • B)) :
    ∃ i : Fin 4, dotProduct (w i) A = 0 ∧ dotProduct (w i) B = 0 := by
  let v : Fin 4 → K := B - A
  have hcomb : ∀ s : K, A + s • v = (1 - s) • A + s • B := fun s => by
    ext j; simp [v]; ring
  have hB_eq : A + v = B := by ext j; simp [v]
  let t : Fin 5 → K := ![0, 1, lam 0, lam 1, lam 2]
  have ht_inj : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢
    · exact absurd hab.symm (hlam_ne0 0)
    · exact absurd hab.symm (hlam_ne0 1)
    · exact absurd hab.symm (hlam_ne0 2)
    · exact absurd hab.symm (hlam_ne1 0)
    · exact absurd hab.symm (hlam_ne1 1)
    · exact absurd hab.symm (hlam_ne1 2)
    · exact absurd hab (hlam_ne0 0)
    · exact absurd hab (hlam_ne1 0)
    · exact absurd (hlam_inj hab) (by decide)
    · exact absurd (hlam_inj hab) (by decide)
    · exact absurd hab (hlam_ne0 1)
    · exact absurd hab (hlam_ne1 1)
    · exact absurd (hlam_inj hab) (by decide)
    · exact absurd (hlam_inj hab) (by decide)
    · exact absurd hab (hlam_ne0 2)
    · exact absurd hab (hlam_ne1 2)
    · exact absurd (hlam_inj hab) (by decide)
    · exact absurd (hlam_inj hab) (by decide)
  have hhit : ∀ k : Fin 5, inFourHyperplanes w (A + t k • v) := by
    intro k
    fin_cases k
    · simpa [t] using hA
    · simpa [t, hB_eq] using hB
    · simpa [t, hcomb] using hmid 0
    · simpa [t, hcomb] using hmid 1
    · simpa [t, hcomb] using hmid 2
  obtain ⟨i, hi⟩ := line_hits_five_implies_subset_hyperplane w A v t ht_inj hhit
  refine ⟨i, ?_, ?_⟩
  · simpa using hi 0
  · have h1 := hi 1
    simpa [hB_eq] using h1

end FourDimPigeonhole

section TwoDimOneLine

variable {K : Type*} [Field K]

/-- Canonical 1-line projective scan set in `K^2`: `{(1, t) | t ∈ K} ∪ {(0, 1)}` (`|K| + 1` points). -/
def inOneLineScan (z : Fin 2 → K) : Prop :=
  z 0 = 1 ∨ (z 0 = 0 ∧ z 1 = 1)

/-- **2D CM 1-Line Recovery (`r + 1` probes, zero matching step)**:
Every nonzero normal `w : Fin 2 → K` has a unique orthogonal point `z` in `inOneLineScan`,
and rotating `z` to `![-z 1, z 0]` recovers `w` up to a nonzero scalar multiple. -/
theorem cm_2d_one_line_recovers_normal (w : Fin 2 → K) (hw : w ≠ 0) :
    ∃ z : Fin 2 → K, inOneLineScan z ∧ dotProduct w z = 0 ∧
      (∀ z' : Fin 2 → K, inOneLineScan z' → dotProduct w z' = 0 → z' = z) ∧
      ∃ c : K, c ≠ 0 ∧ (![-z 1, z 0] : Fin 2 → K) = c • w := by
  by_cases h1 : w 1 = 0
  · have h0 : w 0 ≠ 0 := fun h0 => hw (by ext j; fin_cases j <;> simp [h0, h1])
    refine ⟨![0, 1], Or.inr ⟨rfl, rfl⟩, by simp [dotProduct, Fin.sum_univ_two, h1], ?_,
      -(w 0)⁻¹, neg_ne_zero.mpr (inv_ne_zero h0), ?_⟩
    · intro z' hz' hdot
      simp only [dotProduct, Fin.sum_univ_two, h1, zero_mul, add_zero] at hdot
      have hz0 : z' 0 = 0 := (mul_eq_zero.mp hdot).resolve_left h0
      rcases hz' with h1' | ⟨_, hz1⟩
      · exact absurd (hz0.symm.trans h1') zero_ne_one
      · ext j; fin_cases j <;> simp [hz0, hz1]
    · ext j; fin_cases j <;> simp [h1, inv_mul_cancel₀ h0]
  · let t : K := -(w 0) * (w 1)⁻¹
    refine ⟨![1, t], Or.inl rfl, ?_, ?_, (w 1)⁻¹, inv_ne_zero h1, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, t]
      field_simp [h1]
      ring
    · intro z' hz' hdot
      simp only [dotProduct, Fin.sum_univ_two] at hdot
      rcases hz' with hz0 | ⟨hz0, hz1⟩
      · have hz1 : z' 1 = t := by
          rw [hz0, mul_one] at hdot
          have : w 1 * z' 1 = -(w 0) := by linear_combination hdot
          simp only [t]
          field_simp [h1]
          linear_combination this
        ext j; fin_cases j <;> simp [hz0, hz1]
      · rw [hz0, hz1, mul_zero, zero_add, mul_one] at hdot
        exact absurd hdot h1
    · ext j; fin_cases j <;> simp [t]
      · ring
      · exact (inv_mul_cancel₀ h1).symm

end TwoDimOneLine

end BlindRecoveryV2.PigeonholeHyperplanes

end
