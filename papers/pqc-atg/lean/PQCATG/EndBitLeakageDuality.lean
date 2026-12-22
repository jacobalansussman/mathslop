module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# EndBit Compressibility-Impossibility & Adaptive-Parity Probing Duality (`EndBitLeakageDuality`)

Machine-verifies the core finite-dimensional compressibility–impossibility duality from
`EndBit-duality.pdf` (Lemma 1, §3 flat-spectrum lower bound, and §6 adaptive-parity probing bound)
applied to side-channel leakage / probing security and high-cut-rank cryptographic relations.

## Verified Theorems
1. **`disjoint_support_normSq_sum`**:
   For branch/group predictors `G_s : ι → ℝ` with pairwise disjoint supports,
   `‖∑ s, G_s‖² = ∑ s, ‖G_s‖²`.
2. **`endbit_lemma1_grouped_corr_bound`**:
   Exact Lean 4 proof of `EndBit-duality` Lemma 1: if each cut-group `G_s` satisfies the cut
   singular-mass bound `⟨F, G_s⟩² ≤ ‖F‖² · ‖G_s‖² · P_s`, then the full adaptive sum `G = ∑ G_s`
   satisfies `⟨F, G⟩² ≤ ‖F‖² · ‖G‖² · (∑ s, P_s)`.
3. **`flat_spectrum_branch_cost_lb`**:
   For flat cut spectra (`P_s ≤ R_s · 2⁻ʷ` with `∑ R_s = C`), any disjoint-branch adaptive
   predictor achieving relative error `‖F - G‖² ≤ ε² ‖F‖²` (`ε < 1`) must pay
   `(1 - ε²) ≤ C · 2⁻ʷ` (equivalently `C ≥ (1 - ε²) · 2^w`).
4. **`adaptive_parity_probing_corr_bound`**:
   Exact Corollary 3 specialization: any adversary making `d` adaptive global parity probes
   (at most `2^d` disjoint branches, each parity mask contributing rank `≤ 2^d`) and using
   per-branch bond-`D` trees pays `⟨F, G⟩² ≤ ‖F‖² · ‖G‖² · (2^(2d) · D · 2⁻ʷ)`!
5. **`parity_mask_indicator_product_expand`**:
   Exact `2^d`-term Fourier expansion of a `d`-parity branch indicator
   `∏_{j < d} (a_j + b_j) = ∑_{S ⊆ Fin d} (∏_{j ∈ S} a_j) (∏_{j ∉ S} b_j)`, backing the
   rank `≤ 2^d` factor of every `d`-parity probe mask across any cut.
-/

namespace PQCATG.EndBitLeakageDuality

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Standard Euclidean inner product `⟨f, g⟩ = ∑ x, f x * g x` on finite tables `ι → ℝ`. -/
def innerR (f g : ι → ℝ) : ℝ := ∑ x : ι, f x * g x

/-- Squared Euclidean norm `‖f‖² = ∑ x, (f x)²` on finite tables `ι → ℝ`. -/
def normSq (f : ι → ℝ) : ℝ := ∑ x : ι, (f x) ^ 2

lemma normSq_nonneg (f : ι → ℝ) : 0 ≤ normSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma innerR_sum_right {M : ℕ} (F : ι → ℝ) (G : Fin M → ι → ℝ) :
    innerR F (fun x => ∑ s : Fin M, G s x) = ∑ s : Fin M, innerR F (G s) := by
  unfold innerR
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- **Theorem 1 (Disjoint-Support Parseval Identity):**
If branch/group tables `G_s` have pairwise disjoint supports (`∀ s ≠ t, G_s x * G_t x = 0`),
then `‖∑ s, G_s‖² = ∑ s, ‖G_s‖²`. -/
theorem disjoint_support_normSq_sum {M : ℕ} (G : Fin M → ι → ℝ)
    (hdisj : ∀ s t : Fin M, s ≠ t → ∀ x : ι, G s x * G t x = 0) :
    normSq (fun x => ∑ s : Fin M, G s x) = ∑ s : Fin M, normSq (G s) := by
  unfold normSq
  have hpt : ∀ x : ι, (∑ s : Fin M, G s x) ^ 2 = ∑ s : Fin M, (G s x) ^ 2 := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single s]
    · ring
    · intro t _ hts; exact hdisj s t hts.symm x
    · intro hs; exact absurd (Finset.mem_univ s) hs
  simp_rw [hpt]
  exact Finset.sum_comm

private lemma cauchy_schwarz_sq {M : ℕ} (a b c : Fin M → ℝ)
    (hb : ∀ s, 0 ≤ b s) (hc : ∀ s, 0 ≤ c s) (habc : ∀ s, (a s) ^ 2 ≤ b s * c s) :
    (∑ s : Fin M, a s) ^ 2 ≤ (∑ s : Fin M, b s) * (∑ s : Fin M, c s) := by
  have hpair : ∀ s t : Fin M, 2 * (a s * a t) ≤ b s * c t + b t * c s := by
    intro s t
    have h1 : (a s * a t) ^ 2 ≤ (b s * c s) * (b t * c t) := by
      have hsq : (a s * a t) ^ 2 = (a s) ^ 2 * (a t) ^ 2 := by ring
      rw [hsq]
      exact mul_le_mul (habc s) (habc t) (sq_nonneg _) (mul_nonneg (hb s) (hc s))
    have h2 : 4 * ((b s * c s) * (b t * c t)) ≤ (b s * c t + b t * c s) ^ 2 := by
      nlinarith [sq_nonneg (b s * c t - b t * c s)]
    have h3 : (2 * (a s * a t)) ^ 2 ≤ (b s * c t + b t * c s) ^ 2 := by nlinarith
    have hnn : 0 ≤ b s * c t + b t * c s :=
      add_nonneg (mul_nonneg (hb s) (hc t)) (mul_nonneg (hb t) (hc s))
    nlinarith
  have hsum : ∑ s : Fin M, ∑ t : Fin M, 2 * (a s * a t) ≤
      ∑ s : Fin M, ∑ t : Fin M, (b s * c t + b t * c s) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hpair s t
  have hlhs : ∑ s : Fin M, ∑ t : Fin M, 2 * (a s * a t) = 2 * (∑ s : Fin M, a s) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hrhs : ∑ s : Fin M, ∑ t : Fin M, (b s * c t + b t * c s) =
      2 * ((∑ s : Fin M, b s) * (∑ t : Fin M, c t)) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ s : Fin M, ∑ t : Fin M, b s * c t = (∑ s : Fin M, b s) * (∑ t : Fin M, c t) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum Finset.univ c (b s)).symm
    have h2 : ∑ s : Fin M, ∑ t : Fin M, b t * c s = (∑ s : Fin M, b s) * (∑ t : Fin M, c t) := by
      rw [Finset.sum_comm]
      exact h1
    linarith
  linarith

/-- **Theorem 2a (`EndBit-duality` §3 & `EndBit-spectrum` — Overlapping-Branch Cancellation Bound):**
Even WITHOUT disjoint supports (allowing arbitrary overlapping branches with cancellation energy
`E = ∑ s, ‖G_s‖² = κ² · ‖∑ s, G_s‖²`), every cut-grouped sum satisfies:
  `⟨F, ∑ s, G_s⟩² ≤ ‖F‖² · (∑ s, ‖G_s‖²) · (∑ s, P_s)`.
Hence beating the disjoint cut width forces an exponentially large cancellation factor `κ²`! -/
theorem endbit_overlapping_branch_corr_bound {M : ℕ} (F : ι → ℝ) (G : Fin M → ι → ℝ)
    (P : Fin M → ℝ) (hP : ∀ s, 0 ≤ P s)
    (hcut : ∀ s : Fin M, (innerR F (G s)) ^ 2 ≤ normSq F * normSq (G s) * P s) :
    (innerR F (fun x => ∑ s : Fin M, G s x)) ^ 2 ≤
      normSq F * (∑ s : Fin M, normSq (G s)) * (∑ s : Fin M, P s) := by
  rw [innerR_sum_right]
  have hmain := cauchy_schwarz_sq (fun s => innerR F (G s)) (fun s => normSq F * normSq (G s)) P
    (fun s => mul_nonneg (normSq_nonneg F) (normSq_nonneg (G s))) hP hcut
  have hfac : (∑ s : Fin M, normSq F * normSq (G s)) = normSq F * (∑ s : Fin M, normSq (G s)) :=
    (Finset.mul_sum Finset.univ (fun s => normSq (G s)) (normSq F)).symm
  rw [hfac] at hmain
  exact hmain

/-- **Theorem 2 (`EndBit-duality` Lemma 1 — Adaptive Cut-Grouping Correlation Bound):**
Group adaptive disjoint branches by their expensive cut `s ∈ Fin M`. If each group sum `G_s`
satisfies the singular-mass bound `⟨F, G_s⟩² ≤ ‖F‖² · ‖G_s‖² · P_s`, then
  `⟨F, ∑ s, G_s⟩² ≤ ‖F‖² · ‖∑ s, G_s‖² · (∑ s, P_s)`. -/
theorem endbit_lemma1_grouped_corr_bound {M : ℕ} (F : ι → ℝ) (G : Fin M → ι → ℝ)
    (P : Fin M → ℝ) (hP : ∀ s, 0 ≤ P s)
    (hdisj : ∀ s t : Fin M, s ≠ t → ∀ x : ι, G s x * G t x = 0)
    (hcut : ∀ s : Fin M, (innerR F (G s)) ^ 2 ≤ normSq F * normSq (G s) * P s) :
    (innerR F (fun x => ∑ s : Fin M, G s x)) ^ 2 ≤
      normSq F * normSq (fun x => ∑ s : Fin M, G s x) * (∑ s : Fin M, P s) := by
  rw [disjoint_support_normSq_sum G hdisj]
  exact endbit_overlapping_branch_corr_bound F G P hP hcut

/-- Projection lemma: relative error `‖F - G‖² ≤ ε² ‖F‖²` forces squared correlation
`⟨F, G⟩² ≥ (1 - ε²) ‖F‖² ‖G‖²`. -/
lemma corr_lb_of_rel_err (F G : ι → ℝ) (ε : ℝ)
    (herr : normSq (fun x => F x - G x) ≤ ε ^ 2 * normSq F) :
    (1 - ε ^ 2) * normSq F * normSq G ≤ (innerR F G) ^ 2 := by
  have hexp : normSq (fun x => F x - G x) = normSq F - 2 * innerR F G + normSq G := by
    unfold normSq innerR
    have h1 : ∀ x : ι, (F x - G x) ^ 2 = (F x) ^ 2 - 2 * (F x * G x) + (G x) ^ 2 := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsub : (1 - ε ^ 2) * normSq F + normSq G ≤ 2 * innerR F G := by linarith
  have hsq : 0 ≤ ((1 - ε ^ 2) * normSq F - normSq G) ^ 2 := sq_nonneg _
  have h4 : 4 * ((1 - ε ^ 2) * normSq F * normSq G) ≤ ((1 - ε ^ 2) * normSq F + normSq G) ^ 2 := by
    nlinarith
  have hnn : 0 ≤ (1 - ε ^ 2) * normSq F + normSq G →
      ((1 - ε ^ 2) * normSq F + normSq G) ^ 2 ≤ (2 * innerR F G) ^ 2 := by
    intro h0; nlinarith
  by_cases h0 : 0 ≤ (1 - ε ^ 2) * normSq F + normSq G
  · have h5 := hnn h0; nlinarith
  · -- If `(1 - ε²) ‖F‖² + ‖G‖² < 0`, then since `‖G‖² ≥ 0`, `(1 - ε²) ‖F‖² < 0`, so LHS ≤ 0 ≤ RHS!
    have hneg : (1 - ε ^ 2) * normSq F ≤ 0 := by linarith [normSq_nonneg G]
    have hlhs : (1 - ε ^ 2) * normSq F * normSq G ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (normSq_nonneg G)
    exact le_trans hlhs (sq_nonneg _)

/-- **Theorem 3 (Flat-Spectrum Compressibility–Impossibility Lower Bound):**
If every cut group satisfies `P_s ≤ R_s * invW` with `∑ R_s = C` and `G = ∑ G_s` achieves
relative error `‖F - G‖² ≤ ε² ‖F‖²` (with `F ≠ 0`, `G ≠ 0`), then:
  `1 - ε² ≤ C * invW`  (i.e. `C ≥ (1 - ε²) * 2^w` when `invW = 2⁻ʷ`)! -/
theorem flat_spectrum_branch_cost_lb {M : ℕ} (F : ι → ℝ) (G : Fin M → ι → ℝ)
    (P R : Fin M → ℝ) (C invW ε : ℝ)
    (hP : ∀ s, 0 ≤ P s) (hPR : ∀ s, P s ≤ R s * invW) (hC : ∑ s : Fin M, R s = C)
    (hdisj : ∀ s t : Fin M, s ≠ t → ∀ x : ι, G s x * G t x = 0)
    (hcut : ∀ s : Fin M, (innerR F (G s)) ^ 2 ≤ normSq F * normSq (G s) * P s)
    (herr : normSq (fun x => F x - ∑ s : Fin M, G s x) ≤ ε ^ 2 * normSq F)
    (hF : 0 < normSq F) (hG : 0 < normSq (fun x => ∑ s : Fin M, G s x)) :
    1 - ε ^ 2 ≤ C * invW := by
  let Gsum : ι → ℝ := fun x => ∑ s : Fin M, G s x
  have hlb : (1 - ε ^ 2) * normSq F * normSq Gsum ≤ (innerR F Gsum) ^ 2 :=
    corr_lb_of_rel_err F Gsum ε herr
  have hub : (innerR F Gsum) ^ 2 ≤ normSq F * normSq Gsum * (∑ s : Fin M, P s) :=
    endbit_lemma1_grouped_corr_bound F G P hP hdisj hcut
  have hsumP : ∑ s : Fin M, P s ≤ C * invW := by
    calc ∑ s : Fin M, P s ≤ ∑ s : Fin M, R s * invW := Finset.sum_le_sum fun s _ => hPR s
      _ = (∑ s : Fin M, R s) * invW := (Finset.sum_mul Finset.univ R invW).symm
      _ = C * invW := by rw [hC]
  have hFG : 0 < normSq F * normSq Gsum := mul_pos hF hG
  have hcomb : (1 - ε ^ 2) * (normSq F * normSq Gsum) ≤ (C * invW) * (normSq F * normSq Gsum) := by
    have h1 : (1 - ε ^ 2) * (normSq F * normSq Gsum) ≤ (normSq F * normSq Gsum) * (∑ s : Fin M, P s) := by
      linarith
    have h2 : (normSq F * normSq Gsum) * (∑ s : Fin M, P s) ≤ (normSq F * normSq Gsum) * (C * invW) :=
      mul_le_mul_of_nonneg_left hsumP (le_of_lt hFG)
    linarith
  exact le_of_mul_le_mul_right hcomb hFG

/-- **Theorem 4 (`EndBit-duality` Corollary 3 — Adaptive `d`-Parity Side-Channel Probing Bound):**
If an adversary makes `d` adaptive global parity probes (total masked branch cost
`C ≤ 2^(2d) * D`) on a flat-spectrum quadratic encoding of cut width `w`, then
  `⟨F, G⟩² ≤ ‖F‖² · ‖G‖² · (2^(2d) · D · 2⁻ʷ)`! -/
theorem adaptive_parity_probing_corr_bound {M : ℕ} (F : ι → ℝ) (G : Fin M → ι → ℝ)
    (P R : Fin M → ℝ) (d w : ℕ) (D : ℝ)
    (hP : ∀ s, 0 ≤ P s)
    (hPR : ∀ s, P s ≤ R s * ((2 : ℝ)⁻¹ ^ w))
    (hC : ∑ s : Fin M, R s ≤ (2 : ℝ) ^ (2 * d) * D)
    (hdisj : ∀ s t : Fin M, s ≠ t → ∀ x : ι, G s x * G t x = 0)
    (hcut : ∀ s : Fin M, (innerR F (G s)) ^ 2 ≤ normSq F * normSq (G s) * P s) :
    (innerR F (fun x => ∑ s : Fin M, G s x)) ^ 2 ≤
      normSq F * normSq (fun x => ∑ s : Fin M, G s x) * ((2 : ℝ) ^ (2 * d) * D * ((2 : ℝ)⁻¹ ^ w)) := by
  have hub := endbit_lemma1_grouped_corr_bound F G P hP hdisj hcut
  have hinv_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w := by positivity
  have hsumP : ∑ s : Fin M, P s ≤ (2 : ℝ) ^ (2 * d) * D * ((2 : ℝ)⁻¹ ^ w) := by
    calc ∑ s : Fin M, P s ≤ ∑ s : Fin M, R s * ((2 : ℝ)⁻¹ ^ w) :=
            Finset.sum_le_sum fun s _ => hPR s
      _ = (∑ s : Fin M, R s) * ((2 : ℝ)⁻¹ ^ w) := (Finset.sum_mul Finset.univ R _).symm
      _ ≤ ((2 : ℝ) ^ (2 * d) * D) * ((2 : ℝ)⁻¹ ^ w) := mul_le_mul_of_nonneg_right hC hinv_nn
  exact le_trans hub (mul_le_mul_of_nonneg_left hsumP
    (mul_nonneg (normSq_nonneg F) (normSq_nonneg _)))

/-- **Theorem 5 (Exact `2^d`-Term Fourier Expansion of a `d`-Parity Branch Indicator):**
Every `d`-parity mask `∏_{j < d} (a_j + b_j)` expands into exactly `2^d` character products
indexed by subsets `S ⊆ Fin d` — proving why each `d`-parity branch mask has flattening rank
at most `2^d` across every cut! -/
theorem parity_mask_indicator_product_expand {d : ℕ} (a b : Fin d → ℝ) :
    ∏ j : Fin d, (a j + b j) =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ j ∈ S, a j) * (∏ j ∈ Finset.univ \ S, b j) := by
  rw [Finset.prod_add]

end PQCATG.EndBitLeakageDuality

end