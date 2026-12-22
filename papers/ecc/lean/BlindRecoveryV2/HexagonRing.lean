module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# 2D Eisenstein Hexagon (`secp256k1`) 6-Edge Boundary Decomposition & Geometric Helpers

Phase 1 of the exact non-separable 2D Eisenstein hexagon Fourier `L¹` lower bound:
defines `eisensteinHex r = {(a, b) ∈ ℤ² : |a| ≤ r, |b| ≤ r, |a + b| ≤ r}` and
`hexKernel r z w = ∑_{(a,b) ∈ H_r} z^a w^b`, proves the disjoint 6-edge boundary ring
decomposition `hexKernel_succ`, and supplies the 3 telescoping geometric-sum identities.
-/

namespace BlindRecoveryV2.HexagonRing

open scoped BigOperators
open Complex

/-- The 2D Eisenstein hexagon `H_r = {(a, b) ∈ ℤ² : |a| ≤ r, |b| ≤ r, |a + b| ≤ r}`. -/
def eisensteinHex (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
    fun p => -(r : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r

/-- 2D Laurent exponential sum `K_r(z, w) = ∑_{(a,b) ∈ H_r} z^a w^b`. -/
noncomputable def hexKernel (r : ℕ) (z w : ℂ) : ℂ :=
  ∑ p ∈ eisensteinHex r, z ^ p.1 * w ^ p.2

lemma mem_eisensteinHex {r : ℕ} {p : ℤ × ℤ} :
    p ∈ eisensteinHex r ↔
      -(r : ℤ) ≤ p.1 ∧ p.1 ≤ r ∧ -(r : ℤ) ≤ p.2 ∧ p.2 ≤ r ∧
      -(r : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r := by
  simp only [eisensteinHex, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma eisensteinHex_zero : eisensteinHex 0 = {(0, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_eisensteinHex, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero, neg_zero]
  omega

/-- Disjoint 6-edge boundary ring decomposition `H_{r+1} \ H_r`. -/
private def hexEdge (r : ℕ) (i : Fin 6) : Finset (ℤ × ℤ) :=
  (Finset.range (r + 1)).image fun k : ℕ =>
    match i with
    | ⟨0, _⟩ => ((r + 1 : ℤ), -(r + 1 : ℤ) + (k : ℤ))
    | ⟨1, _⟩ => ((r + 1 : ℤ) - (k : ℤ), (k : ℤ))
    | ⟨2, _⟩ => (-(k : ℤ), (r + 1 : ℤ))
    | ⟨3, _⟩ => (-(r + 1 : ℤ), (r + 1 : ℤ) - (k : ℤ))
    | ⟨4, _⟩ => (-(r + 1 : ℤ) + (k : ℤ), -(k : ℤ))
    | ⟨5, _⟩ => ((k : ℤ), -(r + 1 : ℤ))

theorem hexKernel_succ (r : ℕ) (z w : ℂ) :
    hexKernel (r + 1) z w = hexKernel r z w +
      ∑ k ∈ Finset.range (r + 1),
        (z ^ (r + 1 : ℤ) * w ^ (-(r + 1 : ℤ) + k) +
         z ^ ((r + 1 : ℤ) - k) * w ^ (k : ℤ) +
         z ^ (-(k : ℤ)) * w ^ (r + 1 : ℤ) +
         z ^ (-(r + 1 : ℤ)) * w ^ ((r + 1 : ℤ) - k) +
         z ^ (-(r + 1 : ℤ) + k) * w ^ (-(k : ℤ)) +
         z ^ (k : ℤ) * w ^ (-(r + 1 : ℤ))) := by
  have hsub : eisensteinHex r ⊆ eisensteinHex (r + 1) := by
    intro p hp; rw [mem_eisensteinHex] at hp ⊢; push_cast; omega
  have hring : eisensteinHex (r + 1) \ eisensteinHex r =
      Finset.univ.biUnion (hexEdge r) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_sdiff, mem_eisensteinHex, Finset.mem_biUnion, Finset.mem_univ, true_and,
      hexEdge, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      push_cast at h1
      by_cases ha1 : a = (r : ℤ) + 1
      · by_cases hb : b ≤ -1
        · exact ⟨⟨0, by decide⟩, (b + r + 1).toNat, by omega, by ext <;> dsimp <;> omega⟩
        · exact ⟨⟨1, by decide⟩, b.toNat, by omega, by ext <;> dsimp <;> omega⟩
      · by_cases hab1 : a + b = (r : ℤ) + 1
        · by_cases hb : b ≤ r
          · exact ⟨⟨1, by decide⟩, b.toNat, by omega, by ext <;> dsimp <;> omega⟩
          · exact ⟨⟨2, by decide⟩, (-a).toNat, by omega, by ext <;> dsimp <;> omega⟩
        · by_cases ha2 : a = -((r : ℤ) + 1)
          · by_cases hb : 1 ≤ b
            · exact ⟨⟨3, by decide⟩, (r + 1 - b).toNat, by omega, by ext <;> dsimp <;> omega⟩
            · exact ⟨⟨4, by decide⟩, (-b).toNat, by omega, by ext <;> dsimp <;> omega⟩
          · by_cases hb1 : b = (r : ℤ) + 1
            · exact ⟨⟨2, by decide⟩, (-a).toNat, by omega, by ext <;> dsimp <;> omega⟩
            · by_cases hab2 : a + b = -((r : ℤ) + 1)
              · by_cases hb : -r ≤ b
                · exact ⟨⟨4, by decide⟩, (-b).toNat, by omega, by ext <;> dsimp <;> omega⟩
                · exact ⟨⟨5, by decide⟩, a.toNat, by omega, by ext <;> dsimp <;> omega⟩
              · exact ⟨⟨5, by decide⟩, a.toNat, by omega, by ext <;> dsimp <;> omega⟩
    · rintro ⟨⟨i, hi⟩, k, hk, hmk⟩
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Prod.mk.injEq] at hmk; push_cast; omega)
  have hdisj : Pairwise fun i j : Fin 6 => Disjoint (hexEdge r i) (hexEdge r j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [hexEdge, Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h1 with ⟨k1, hk1, hm1⟩
    rcases h2 with ⟨k2, hk2, hm2⟩
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (simp only [Prod.mk.injEq] at hm1 hm2; omega)
  have hedge_sum : ∀ i : Fin 6,
      ∑ p ∈ hexEdge r i, z ^ p.1 * w ^ p.2 =
        ∑ k ∈ Finset.range (r + 1),
          match i with
          | ⟨0, _⟩ => z ^ (r + 1 : ℤ) * w ^ (-(r + 1 : ℤ) + k)
          | ⟨1, _⟩ => z ^ ((r + 1 : ℤ) - k) * w ^ (k : ℤ)
          | ⟨2, _⟩ => z ^ (-(k : ℤ)) * w ^ (r + 1 : ℤ)
          | ⟨3, _⟩ => z ^ (-(r + 1 : ℤ)) * w ^ ((r + 1 : ℤ) - k)
          | ⟨4, _⟩ => z ^ (-(r + 1 : ℤ) + k) * w ^ (-(k : ℤ))
          | ⟨5, _⟩ => z ^ (k : ℤ) * w ^ (-(r + 1 : ℤ)) := by
    intro i
    unfold hexEdge
    rw [Finset.sum_image (fun k1 _ k2 _ heq => by fin_cases i <;> (simp only [Prod.mk.injEq] at heq; omega))]
    fin_cases i <;> rfl
  unfold hexKernel
  rw [← Finset.sum_sdiff hsub, hring, Finset.sum_biUnion (fun i _ j _ hij => hdisj hij),
    add_comm]
  congr 1
  simp_rw [hedge_sum, Fin.sum_univ_six, ← Finset.sum_add_distrib]

lemma geom_zpow_mul (a : ℂ) (n : ℕ) :
    (a - 1) * ∑ k ∈ Finset.range n, a ^ (k : ℤ) = a ^ (n : ℤ) - 1 := by
  have h : ∑ k ∈ Finset.range n, a ^ (k : ℤ) = ∑ k ∈ Finset.range n, a ^ k :=
    Finset.sum_congr rfl fun k _ => zpow_natCast a k
  rw [h, mul_geom_sum, zpow_natCast]

lemma geom_ratio_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    (z - w) * ∑ k ∈ Finset.range n, z ^ ((n : ℤ) - k) * w ^ (k : ℤ) =
      z ^ ((n : ℤ) + 1) - z * w ^ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ k ∈ Finset.range n, z ^ (((n + 1 : ℕ) : ℤ) - k) * w ^ (k : ℤ) =
        z * ∑ k ∈ Finset.range n, z ^ ((n : ℤ) - k) * w ^ (k : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : ((n + 1 : ℕ) : ℤ) - (k : ℤ) = 1 + ((n : ℤ) - (k : ℤ)) := by push_cast; ring
      rw [hexp, zpow_add₀ hz, zpow_one]; ring
    rw [hshift, mul_add, ← mul_assoc, mul_comm (z - w) z, mul_assoc, ih]
    have hlast : ((n + 1 : ℕ) : ℤ) - (n : ℤ) = 1 := by push_cast; ring
    have hp1 : ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 := by push_cast; ring
    have hp2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hlast, zpow_one, hp1, zpow_add_one₀ hz, zpow_add_one₀ hz, hp2, zpow_add_one₀ hw,
      zpow_add_one₀ hz]
    ring

lemma geom_inv_ratio_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    (z - w) * ∑ k ∈ Finset.range n, z ^ (-(n : ℤ) + k) * w ^ (-(k : ℤ)) =
      w ^ (1 - (n : ℤ)) - z ^ (-(n : ℤ)) * w := by
  have hrew : ∑ k ∈ Finset.range n, z ^ (-(n : ℤ) + k) * w ^ (-(k : ℤ)) =
      z ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, (z * w⁻¹) ^ (k : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [zpow_add₀ hz, mul_zpow, inv_zpow, zpow_neg]; ring
  rw [hrew]
  have hfac : z - w = w * (z * w⁻¹ - 1) := by field_simp [hw]
  rw [hfac, show w * (z * w⁻¹ - 1) * (z ^ (-(n : ℤ)) * ∑ k ∈ Finset.range n, (z * w⁻¹) ^ (k : ℤ)) =
      w * z ^ (-(n : ℤ)) * ((z * w⁻¹ - 1) * ∑ k ∈ Finset.range n, (z * w⁻¹) ^ (k : ℤ)) by ring,
    geom_zpow_mul _ n, mul_zpow, inv_zpow]
  have hzz : z ^ (-(n : ℤ)) * z ^ (n : ℤ) = 1 := by rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
  have hww : w ^ (1 - (n : ℤ)) = w * (w ^ (n : ℤ))⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hw, zpow_one, zpow_neg]
  rw [mul_sub, mul_one, hww]
  linear_combination (w * (w ^ (n : ℤ))⁻¹) * hzz

end BlindRecoveryV2.HexagonRing

end